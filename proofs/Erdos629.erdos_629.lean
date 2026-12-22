import FormalConjectures.ErdosProblems.«629»

/-! A binomial-sum formula for the list-colouring threshold.
The alternating sums are over families of Boolean vectors, not over graphs or list assignments.
For a family of vectors the inner sum counts signed lists met by all its vectors.
The outer sum counts ordered tuples for which no vector meets every list. -/
namespace OMA
open Finset SimpleGraph

def cap (k : ℕ) : ℕ := 2 * (2*k).choose k

def agree (d : ℕ) (T : Finset (Fin d → Bool)) (b : Bool) : Finset (Fin d) :=
  univ.filter fun i => ∀ x ∈ T, x i ≠ b

def avail (k d : ℕ) (T : Finset (Fin d → Bool)) : ℤ :=
  ∑ U ∈ T.powerset, (-1 : ℤ)^U.card *
    ((agree d U false).card.choose k + (agree d U true).card.choose k : ℕ)

def count (k d m : ℕ) : ℤ :=
  ∑ T : Finset (Fin d → Bool), (-1 : ℤ)^T.card * (avail k d T)^m

end OMA

def OMA.answer : ℕ → ℕ := fun k =>
  ∑ m ∈ Finset.range (OMA.cap k), 1 / ((OMA.count k (k * OMA.cap k) m).toNat + 1)

namespace OMA
open Finset SimpleGraph

abbrev Signed (k d : ℕ) := Bool × {s : Finset (Fin d) // s.card = k}

abbrev Meets {k d : ℕ} (x : Fin d → Bool) (s : Signed k d) : Prop :=
  ∃ i ∈ s.2.val, x i = s.1

noncomputable def filt {α : Type} [Fintype α] (P : α → Prop) : Finset α := by
  classical exact univ.filter P

@[local simp] lemma mem_filt {α : Type} [Fintype α] {P : α → Prop} {a : α} : a ∈ filt P ↔ P a := by
  classical simp [filt]

lemma mem_inter {α ι : Type} [Fintype α] [DecidableEq α] {T : Finset ι} {S : ι → Finset α} {a : α} :
    a ∈ T.inf S ↔ ∀ i ∈ T, a ∈ S i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => simp [ih]

lemma ie {α ι : Type} [Fintype α] (T : Finset ι) (P : ι → α → Prop) :
    (↑(filt fun a => ∀ i ∈ T, ¬ P i a).card : ℤ) =
      ∑ U ∈ T.powerset, (-1 : ℤ)^U.card * (filt fun a => ∀ i ∈ U, P i a).card := by
  classical
  have h (U : Finset ι) : U.inf (fun i => filt (P i)) = filt (fun a => ∀ i ∈ U, P i a) := by
    ext a
    simp [mem_inter]
  have h' : T.inf (fun i => (filt (P i))ᶜ) = filt (fun a => ∀ i ∈ T, ¬ P i a) := by
    ext a
    simp [mem_inter]
  simpa only [h, h'] using (Finset.inclusion_exclusion_card_inf_compl T (fun i => filt (P i)))

def missSide (k d : ℕ) (U : Finset (Fin d → Bool)) (b : Bool) : Finset (Signed k d) :=
  ((agree d U b).powersetCard k).attach.map ⟨fun s => (b, ⟨s.val, (mem_powersetCard.mp s.property).2⟩),
    fun _ _ h => Subtype.ext (congrArg (fun s : Signed k d => s.2.val) h)⟩

@[local simp] lemma mem_missSide {k d : ℕ} {U : Finset (Fin d → Bool)} {b : Bool} {s : Signed k d} :
    s ∈ missSide k d U b ↔ s.1 = b ∧ s.2.val ⊆ agree d U b := by
  constructor
  · intro h
    obtain ⟨z, _, rfl⟩ := mem_map.mp h
    exact ⟨rfl, (mem_powersetCard.mp z.property).1⟩
  · rintro ⟨hb, h⟩
    exact mem_map.mpr ⟨⟨s.2.val, mem_powersetCard.mpr ⟨h, s.2.property⟩⟩, mem_attach _ _,
      Prod.ext hb.symm (Subtype.ext rfl)⟩

lemma miss_card (k d : ℕ) (U : Finset (Fin d → Bool)) :
    (filt fun s : Signed k d => ∀ x ∈ U, ¬ Meets x s).card =
      (agree d U false).card.choose k + (agree d U true).card.choose k := by
  classical
  have heq : (filt fun s : Signed k d => ∀ x ∈ U, ¬ Meets x s) =
    missSide k d U false ∪ missSide k d U true := by
    ext s
    simp only [mem_filt, mem_union, mem_missSide]
    have hs : (∀ x ∈ U, ¬ Meets x s) ↔ s.2.val ⊆ agree d U s.1 := by
      simp only [Meets, agree, subset_iff, mem_filter, mem_univ, true_and, not_exists, not_and]
      exact ⟨fun h i hi x hx => h x hx i hi, fun h x hx i hi => h hi x hx⟩
    rw [hs]
    cases hb : s.1 <;> simp
  rw [heq, Finset.card_union_of_disjoint]
  · simp [missSide]
  · refine Finset.disjoint_left.mpr ?_
    intro s h₀ h₁
    simpa using ((mem_missSide.mp h₀).1.symm.trans (mem_missSide.mp h₁).1)

lemma avail_card (k d : ℕ) (T : Finset (Fin d → Bool)) :
    avail k d T = (filt fun s : Signed k d => ∀ x ∈ T, Meets x s).card := by
  classical
  simpa only [avail, not_not, miss_card] using (ie T (fun x s : _ => ¬ Meets (k := k) x s)).symm

lemma count_card (k d m : ℕ) : count k d m = (filt
    fun L : Fin m → Signed k d => ¬ ∃ x, ∀ v, Meets x (L v)).card := by
  classical
  have h (T : Finset (Fin d → Bool)) :
      (filt fun L : Fin m → Signed k d => ∀ x ∈ T, ∀ v, Meets x (L v)).card =
        (filt fun s : Signed k d => ∀ x ∈ T, Meets x s).card ^ m := by
    let A := filt fun s : Signed k d => ∀ x ∈ T, Meets x s
    have hEq : (filt fun L : Fin m → Signed k d => ∀ x ∈ T, ∀ v, Meets x (L v)) =
        Fintype.piFinset (fun _ : Fin m => A) := by
      ext L
      simp only [mem_filt, Fintype.mem_piFinset, A]
      exact ⟨fun h v x hx => h x hx v, fun h x hx v => h v x hx⟩
    rw [hEq, Fintype.card_piFinset]
    simp [A]
  simpa only [count, mem_univ, true_implies, not_exists, powerset_univ, h, Nat.cast_pow, ← avail_card] using
    (ie (univ : Finset (Fin d → Bool)) (fun x (L : Fin m → Signed k d) => ∀ v, Meets x (L v))).symm

lemma chr_iff {m k : ℕ} (G : SimpleGraph (Fin m)) :
    k < G.listChromaticNumber ↔ ¬ G.IsKChoosable k := by
  classical
  have hmono {a b : ℕ} (hab : a ≤ b) (ha : G.IsKChoosable a) : G.IsKChoosable b := by
    intro L hL
    have hsub (v : Fin m) : ∃ s ⊆ L v, s.card = a := Finset.exists_subset_card_eq (by rw [hL]; exact hab)
    choose s hs hs' using hsub
    obtain ⟨f, hf⟩ := ha s hs'
    exact ⟨f, fun v => hs v (hf v)⟩
  have hall : G.IsKChoosable m := by
    intro L hL
    have hh (s : Finset (Fin m)) : s.card ≤ (s.biUnion L).card := by
      by_cases h : s.Nonempty
      · obtain ⟨v, hv⟩ := h
        calc
          s.card ≤ m := by simpa using (card_le_univ s)
          _ = (L v).card := (hL v).symm
          _ ≤ (s.biUnion L).card := card_le_card (subset_biUnion_of_mem L hv)
      · simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨f, hfi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).1 hh
    exact ⟨Coloring.mk f (fun hadj heq => G.ne_of_adj hadj (hfi heq)), hf⟩
  unfold SimpleGraph.listChromaticNumber
  constructor
  · intro h hc
    exact (not_lt_of_ge (Nat.sInf_le (show k ∈ {t | G.IsKChoosable t} from hc))) h
  · intro hk
    apply lt_of_not_ge
    intro ha
    have hh : ({t | G.IsKChoosable t} : Set ℕ).Nonempty := ⟨m, hall⟩
    exact hk (hmono ha (show sInf {t | G.IsKChoosable t} ∈ {t | G.IsKChoosable t} from Nat.sInf_mem hh))

lemma bad {m k d : ℕ} {L : Fin m → Signed k d} (hL : ¬ ∃ x, ∀ v, Meets x (L v)) :
    ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  classical
  let G : SimpleGraph (Fin m) := { Adj := fun i j => (L i).1 ≠ (L j).1, symm.symm := fun _ _ => Ne.symm }
  refine ⟨G, ⟨Coloring.mk (fun v => if (L v).1 then (1 : Fin 2) else 0) ?_⟩, (chr_iff G).2 ?_⟩
  · intro i j hij heq
    change (L i).1 ≠ (L j).1 at hij
    cases h₁ : (L i).1 <;> cases h₂ : (L j).1 <;> simp_all
  · intro hk
    obtain ⟨C, hC⟩ := hk (fun v => (L v).2.val.map Fin.valEmbedding) (fun v => by simp [(L v).2.property])
    apply hL
    refine ⟨fun i => decide (∃ v, C v = (i : ℕ) ∧ (L v).1 = true), ?_⟩
    intro v
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp (hC v)
    refine ⟨i, hi, ?_⟩
    cases hs : (L v).1
    · simp only [decide_eq_false_iff_not]
      rintro ⟨w, hw, hw'⟩
      exact C.valid (show G.Adj v w from by simp [G, hs, hw']) (heq.symm.trans hw.symm)
    · exact decide_eq_true ⟨v, heq.symm, hs⟩

lemma signed {m k d : ℕ} (hd : m * k ≤ d) {G : SimpleGraph (Fin m)}
    (hg : G.Colorable 2) (hk : k < G.listChromaticNumber) :
    ∃ L : Fin m → Signed k d, ¬ ∃ x, ∀ v, Meets x (L v) := by
  classical
  obtain ⟨C⟩ := hg
  have hn := (chr_iff G).1 hk
  unfold SimpleGraph.IsKChoosable at hn
  push Not at hn
  obtain ⟨L, cardL, hL⟩ := hn
  let U := (univ : Finset (Fin m)).biUnion L
  have hU : U.card ≤ d := by
    dsimp [U]
    refine le_trans Finset.card_biUnion_le ?_
    simpa [cardL] using hd
  let e : (↑U : Type) ↪ Fin d := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).toEmbedding.trans (Fin.castLEEmb hU)
  let S (v : Fin m) := ((L v).subtype (· ∈ U)).map e
  have sub (v : Fin m) : L v ⊆ U := subset_biUnion_of_mem L (mem_univ v)
  have cardS (v : Fin m) : (S v).card = k := by
    simp [S, Finset.card_subtype, Finset.filter_eq_self.mpr (sub v), cardL]
  refine ⟨fun v => (decide (C v = 1), ⟨S v, cardS v⟩), ?_⟩
  rintro ⟨x, hx⟩
  have hex (v : Fin m) : ∃ a : (↑U : Type), (a : ℕ) ∈ L v ∧ x (e a) = decide (C v = 1) := by
    obtain ⟨i, hi, hei⟩ := hx v
    change i ∈ S v at hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨a, Finset.mem_subtype.mp ha, hei⟩
  choose a ha hb using hex
  have valid : ∀ ⦃v w⦄, G.Adj v w → (a v).val ≠ (a w).val := by
    intro v w hvw heq
    have hh : a v = a w := Subtype.ext heq
    have hbb : decide (C v = 1) = decide (C w = 1) := (hb v).symm.trans (hh ▸ hb w)
    have hne := C.valid hvw
    revert hbb hne
    generalize C v = i, C w = j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨v, hv⟩ := hL (Coloring.mk (fun v => (a v).val) (fun hvw => valid hvw))
  exact hv (ha v)

lemma bounded (k : ℕ) : ∃ G : SimpleGraph (Fin (cap k)), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  classical
  let e : Signed k (2*k) ≃ Fin (cap k) := Fintype.equivFinOfCardEq (by simp [cap])
  apply bad (L := e.symm)
  rintro ⟨x, hx⟩
  let A := univ.filter fun i => x i = false
  have hs : A.card + Aᶜ.card = 2*k := by simp [Finset.card_add_card_compl]
  rcases em (k ≤ A.card) with h | h
  · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq h
    obtain ⟨i, hi, hei⟩ := hx (e (true, ⟨S, hSc⟩))
    rw [e.symm_apply_apply] at hi hei
    exact Bool.noConfusion ((mem_filter.mp (hS hi)).2.symm.trans hei)
  · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show k ≤ Aᶜ.card by omega)
    obtain ⟨i, hi, hei⟩ := hx (e (false, ⟨S, hSc⟩))
    rw [e.symm_apply_apply] at hi hei
    exact (Finset.mem_compl.mp (hS hi)) (mem_filter.mpr ⟨mem_univ _, hei⟩)

lemma extend {k d a m : ℕ} (ham : a ≤ m)
    (h : ∃ L : Fin a → Signed k d, ¬ ∃ x, ∀ v, Meets x (L v)) :
    ∃ L : Fin m → Signed k d, ¬ ∃ x, ∀ v, Meets x (L v) := by
  classical
  obtain ⟨L, hL⟩ := h
  have hv : ∃ v, ¬ Meets (fun _ => false) (L v) := not_forall.mp (fun hs => hL ⟨_, hs⟩)
  obtain ⟨v₀, _⟩ := hv
  refine ⟨fun v => if h : v.val < a then L ⟨v.val, h⟩ else L v₀, ?_⟩
  rintro ⟨x, hx⟩
  apply hL
  refine ⟨x, fun v => ?_⟩
  simpa [v.isLt] using hx (Fin.castLE ham v)

lemma formula (k : ℕ) : Erdos629.n k = answer k := by
  classical
  let B := cap k
  let d := k * B
  obtain ⟨G, hG, hkG⟩ := bounded k
  have hb : Erdos629.n k ≤ B := Erdos629.n_le G hG hkG
  let W := {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}
  have hw : W.Nonempty := ⟨B, G, hG, hkG⟩
  have hw' : Erdos629.n k ∈ W := Nat.sInf_mem hw
  obtain ⟨G₀, hg₀, hk₀⟩ := hw'
  have H (m : ℕ) : (∃ L : Fin m → Signed k d, ¬ ∃ x, ∀ v, Meets x (L v)) ↔ Erdos629.n k ≤ m := by
    constructor
    · rintro ⟨L, hL⟩
      obtain ⟨G', hg', hk'⟩ := bad hL
      exact Erdos629.n_le G' hg' hk'
    · intro hm
      apply extend hm
      exact signed (by simpa [d, Nat.mul_comm] using Nat.mul_le_mul_right k hb) hg₀ hk₀
  have hz (m : ℕ) : (count k d m).toNat = 0 ↔ m < Erdos629.n k := by
    rw [count_card, Int.toNat_natCast, Finset.card_eq_zero, ← not_nonempty_iff_eq_empty,
      ← not_le, ← H]
    simp only [Finset.Nonempty, mem_filt]
  change Erdos629.n k = ∑ m ∈ range B, 1 / ((count k d m).toNat + 1)
  have hsum : (∑ m ∈ range B, 1 / ((count k d m).toNat + 1)) =
      ∑ m ∈ range B, if m < Erdos629.n k then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases hs : m < Erdos629.n k
    · simp [hs, (hz m).2 hs]
    · simp only [if_neg hs]
      have hn : (count k d m).toNat ≠ 0 := fun h => hs ((hz m).1 h)
      exact Nat.div_eq_of_lt (by omega)
  rw [hsum, ← Finset.sum_filter]
  have heq : (range B).filter (fun m => m < Erdos629.n k) = range (Erdos629.n k) := by
    ext m
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h hb, h⟩⟩
  simp [heq]

end OMA

theorem OMA.solution : Erdos629.erdos_629.answer = OMA.answer → type_of% @Erdos629.erdos_629 := by
  intro h
  rw [h]
  exact funext OMA.formula
