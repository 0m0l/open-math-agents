import OMAReductions.R_arxiv_2305_11749_R1_H2_R1
open Bool renaming false_eq_true → 𝓘
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_image → 𝒢,mem_union_right → 𝒥,mem_union_left → 𝒦,mem_univ → 𝒩,sum_congr → 𝒪,card_image_of_injective → 𝒯,mem_product → 𝒰,mem_compl → 𝒱,card_filter → 𝒲,mem_union → 𝒳,card_union_of_disjoint → 𝒵,mem_singleton → 𝒶,disjoint_left → 𝒷,sum_const → 𝒹,mem_insert → 𝒽,sum_le_sum → 𝒾,card_univ → 𝒿,mem_sdiff → 𝓀,card_le_card → 𝓃,filter_subset → 𝓇,sum_le_sum_of_subset_of_nonneg → 𝓊,card_sdiff_add_card_eq_card → 𝓋,sum_const_zero → 𝓍,filter_congr → 𝓐,card_le_univ → 𝓑,image_image → 𝓔,card_add_card_compl → 𝓖,sum_comm → 𝓜,disjoint_right → 𝓠,sum_div → 𝓢,union_subset → 𝓣,card_product → 𝓥,eq_of_subset_of_card_le → 𝓦,sum_lt_sum_of_nonempty → 𝓨,card_insert_of_notMem → 𝓩,sum_mul → 𝓪,sum_ite → 𝓫,mul_sum → 𝓬,sum_add_distrib → 𝓭,sum_mul_sum → 𝓰,image_congr → 𝓱,filter_true → 𝓲,sum_union → 𝓷,sum_image → 𝓸,le_max' → 𝓺,univ_nonempty → 𝓾,univ_inter → 𝓿,union_sdiff_of_subset → 𝔀,sum_sub_distrib → 𝔁,sum_product' → 𝔂,sum_nonneg → 𝔃,sum_mul_sq_le_sq_mul_sq → 𝔄,sum_filter → 𝔅,sum_boole → 𝔇,subset_univ → 𝔈,max'_mem → 𝔉,max'_le → 𝔊,filter_mem_eq_inter → 𝔍,filter_false → 𝔎,disjoint_sdiff → 𝔏,card_union_le → 𝔐,card_singleton → 𝔑,card_pos → 𝔒,card_empty → 𝔓
open Fintype renaming card → 𝒬,card_fin → 𝒸,sum_prod_type → 𝓆,card_fun → 𝓈,card_coe → 𝓉,card_prod → 𝓌,card_pos → 𝓚,sum_prod_type' → 𝓛
open Function renaming comp_apply → 𝒴,Injective → 𝓒,comp_assoc → 𝓮
open Nat renaming cast_pos → 𝒻,succ_le_of_lt → 𝓁,mul_le_mul_right → 𝓂,mul_le_mul_left → 𝓅,ceil → 𝓎,cast_le → 𝓏,cast_nonneg → 𝓓,succ_pos → 𝓗,sub_add_cancel → 𝓙,cast_mul → 𝓧,cast_pow → 𝓯,le_ceil → 𝓳,add_lt_add_right → 𝓴,add_le_add_right → 𝓵,add_lt_add_left → 𝓶,lt_succ_of_lt → 𝓹,le_add_right → 𝓻,zero_le → 𝓼,mul_one → 𝓽


-- Credit: @dynamicwebpaige
-- Elementary self-contained proof of H2.R1.H2 (embedding every FitsSixColors
-- 3-graph into any reduced 3-graph with supersaturated forward K_4^(3)-)
-- via interval cloning (Cauchy-Schwarz + hypergraph Ramsey) and adjacent
-- vertex merging (greedy diagonal matrix deletion + hypergraph Ramsey).

namespace OMA.Proof_arxiv_2305_11749_R1_H2_R1_H2

open OMA.S_arxiv_2305_11749
open OMA.R_arxiv_2305_11749_R1_H2_R1

/-!
### Section 1: Ordered 3-graphs, coloring density, and ordered hypergraph Ramsey
-/

abbrev Triples (k : ℕ) := Finset (Fin k × Fin k × Fin k)

def IsOrdered {k : ℕ} (H : Triples k) : Prop :=
  ∀ e ∈ H, e.1 < e.2.1 ∧ e.2.1 < e.2.2

def H2Hyp {M t : ℕ} (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (θ : ℝ) : Prop :=
  ∀ i j k l : Fin M, i < j → j < k → k < l →
    θ * (t : ℝ) ^ 6 ≤
      ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
        (((𝒞.filter           (fun cy : Fin t => (g, cy, b) ∈ A i j k)).card : ℝ) *
         ((𝒞.filter           (fun bl : Fin t => (g, bl, r) ∈ A i j l)).card : ℝ) *
         ((𝒞.filter           (fun v : Fin t => (b, v, r) ∈ A i k l)).card : ℝ))

def tripleValid {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (φ : Fin k → Fin M) (c : (Fin k × Fin k) → Fin t)
    (e : Fin k × Fin k × Fin k) : Prop :=
  (c (e.1, e.2.1), c (e.2.1, e.2.2), c (e.1, e.2.2)) ∈ A (φ e.1) (φ e.2.1) (φ e.2.2)

instance {k M t : ℕ} (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (φ : Fin k → Fin M) (c : (Fin k × Fin k) → Fin t) (e : Fin k × Fin k × Fin k) :
    Decidable (tripleValid A φ c e) := by
  unfold tripleValid
  infer_instance

noncomputable def validCount {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples k) (φ : Fin k → Fin M) : ℕ :=
  (𝒞.filter           (fun c : (Fin k × Fin k) → Fin t =>
    ∀ e ∈ H, tripleValid A φ c e)).card

noncomputable def validDens {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples k) (φ : Fin k → Fin M) : ℝ :=
  (validCount A H φ : ℝ) / ((t : ℝ) ^ (k * k))

def HasDenseCopies {k : ℕ} (H : Triples k) : Prop :=
  ∀ θ : ℝ, 0 < θ →
    ∃ η : ℝ, 0 < η ∧ ∀ M' : ℕ, ∃ M : ℕ,
      ∀ (t : ℕ), 0 < t →
        ∀ A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t),
          H2Hyp A θ →
          ∃ ψ : Fin M' → Fin M, StrictMono ψ ∧
            ∀ φ : Fin k → Fin M', StrictMono φ →
              η ≤ validDens A H (ψ ∘ φ)

lemma strictMono_unique_of_image_eq {k N : ℕ} {f g : Fin k → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : 𝒞.image           f = 𝒞.image           g) : f = g := by
  have hmem : ∀ i : Fin k, ∃ j : Fin k, f i = g j := by
    intro i
    have hi : f i ∈ 𝒞.image           g := by
      rw [← him]
      exact 𝒢.mpr                ⟨i, 𝒩               i, rfl⟩
    rcases 𝒢.mp                hi with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  have hmem' : ∀ j : Fin k, ∃ i : Fin k, g j = f i := by
    intro j
    have hj : g j ∈ 𝒞.image           f := by
      rw [him]
      exact 𝒢.mpr                ⟨j, 𝒩               j, rfl⟩
    rcases 𝒢.mp                hj with ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  have hval : ∀ n (hn : n < k), f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases hmem ⟨n, hn⟩ with ⟨j, hj⟩
      rcases hmem' ⟨n, hn⟩ with ⟨i, hi⟩
      by_cases h1 : j.val < n
      · have heq := ih j.val h1 j.isLt
        have hlt : f ⟨j.val, j.isLt⟩ < f ⟨n, hn⟩ := hf (Fin.mk_lt_mk.mpr h1)
        rw [heq, Fin.eta] at hlt
        exact False.elim ((ne_of_lt hlt) hj.symm)
      · by_cases h2 : i.val < n
        · have heq := ih i.val h2 i.isLt
          have hlt : g ⟨i.val, i.isLt⟩ < g ⟨n, hn⟩ := hg (Fin.mk_lt_mk.mpr h2)
          rw [← heq, Fin.eta] at hlt
          exact False.elim ((ne_of_lt hlt) hi.symm)
        · have hjge : n ≤ j.val := by omega
          have hige : n ≤ i.val := by omega
          have hle1 : g ⟨n, hn⟩ ≤ f ⟨n, hn⟩ := by
            rw [hj]
            exact hg.monotone (Fin.mk_le_mk.mpr hjge)
          have hle2 : f ⟨n, hn⟩ ≤ g ⟨n, hn⟩ := by
            rw [hi]
            exact hf.monotone (Fin.mk_le_mk.mpr hige)
          exact le_antisymm hle2 hle1
  funext x
  exact hval x.val x.isLt

lemma ramsey_ordered_k (k a b : ℕ) :
    ∃ N : ℕ, ∀ P : (Fin k → Fin N) → Prop,
      (∃ ψ : Fin a → Fin N, StrictMono ψ ∧ ∀ φ : Fin k → Fin a, StrictMono φ → P (ψ ∘ φ)) ∨
      (∃ ψ : Fin b → Fin N, StrictMono ψ ∧ ∀ φ : Fin k → Fin b, StrictMono φ → ¬ P (ψ ∘ φ)) := by
  classical
  obtain ⟨N, hN⟩ := ramsey_hypergraph k a b
  refine ⟨N, fun P => ?_⟩
  let c : Finset (Fin N) → Bool := fun s =>
    if hs : s.card = k then
      decide (P (fun i : Fin k => (s.orderIsoOfFin hs i).val))
    else false
  rcases hN c with ⟨S, hScard, hStrue⟩ | ⟨S, hScard, hSfalse⟩
  · left
    let o : Fin a ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro φ hφ
    let f : Fin k → Fin N := fun i => (o (φ i)).val
    have hf : StrictMono f := fun i j hij => o.strictMono (hφ hij)
    let s : Finset (Fin N) := 𝒞.image           f
    have hs_sub : s ⊆ S := by
      intro x hx
      rcases 𝒢.mp                hx with ⟨i, _, rfl⟩
      exact (o (φ i)).property
    have hs_card : s.card = k := by
      rw [𝒯                              _ hf.injective, 𝒿               , 𝒸               ]
    have hctrue := hStrue s hs_sub hs_card
    simp only [c, hs_card, dite_true, decide_eq_true_eq] at hctrue
    let g : Fin k → Fin N := fun i => (s.orderIsoOfFin hs_card i).val
    have hg : StrictMono g := fun i j hij => (s.orderIsoOfFin hs_card).strictMono hij
    have him : 𝒞.image           f = 𝒞.image           g := by
      ext x
      simp only [𝒢               , 𝒩              , true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hx : f i ∈ s := 𝒢.mpr                ⟨i, 𝒩               i, rfl⟩
        let j := (s.orderIsoOfFin hs_card).symm ⟨f i, hx⟩
        refine ⟨j, ?_⟩
        change ((s.orderIsoOfFin hs_card) j).val = f i
        simp [j]
      · rintro ⟨j, rfl⟩
        have hx : g j ∈ s := (s.orderIsoOfFin hs_card j).property
        rcases 𝒢.mp                hx with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
    have hfg : f = g := strictMono_unique_of_image_eq hf hg him
    change P g at hctrue
    rw [← hfg] at hctrue
    exact hctrue
  · right
    let o : Fin b ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro φ hφ
    let f : Fin k → Fin N := fun i => (o (φ i)).val
    have hf : StrictMono f := fun i j hij => o.strictMono (hφ hij)
    let s : Finset (Fin N) := 𝒞.image           f
    have hs_sub : s ⊆ S := by
      intro x hx
      rcases 𝒢.mp                hx with ⟨i, _, rfl⟩
      exact (o (φ i)).property
    have hs_card : s.card = k := by
      rw [𝒯                              _ hf.injective, 𝒿               , 𝒸               ]
    have hcfalse := hSfalse s hs_sub hs_card
    simp only [c, hs_card, dite_true, decide_eq_false_iff_not] at hcfalse
    let g : Fin k → Fin N := fun i => (s.orderIsoOfFin hs_card i).val
    have hg : StrictMono g := fun i j hij => (s.orderIsoOfFin hs_card).strictMono hij
    have him : 𝒞.image           f = 𝒞.image           g := by
      ext x
      simp only [𝒢               , 𝒩              , true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hx : f i ∈ s := 𝒢.mpr                ⟨i, 𝒩               i, rfl⟩
        let j := (s.orderIsoOfFin hs_card).symm ⟨f i, hx⟩
        refine ⟨j, ?_⟩
        change ((s.orderIsoOfFin hs_card) j).val = f i
        simp [j]
      · rintro ⟨j, rfl⟩
        have hx : g j ∈ s := (s.orderIsoOfFin hs_card j).property
        rcases 𝒢.mp                hx with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
    have hfg : f = g := strictMono_unique_of_image_eq hf hg him
    change ¬ P g at hcfalse
    rw [← hfg] at hcfalse
    exact hcfalse

/-!
### Section 2: Finite function splitting and Fubini helpers
-/

def splitFun {α β : Type*} [Fintype α] [DecidableEq α] (U : Finset α) :
    (α → β) ≃ (↥U → β) × (↥Uᶜ → β) where
  toFun f := (fun x => f x.1, fun x => f x.1)
  invFun p a :=
    if h : a ∈ U then p.1 ⟨a, h⟩ else p.2 ⟨a, 𝒱.mpr                h⟩
  left_inv f := by
    funext a
    by_cases h : a ∈ U <;> simp [h]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext x
    · simp [x.2]
    · have hx : x.1 ∉ U := 𝒱.mp                x.2
      simp [hx]

def splitDisj {α β : Type*} [DecidableEq α] {U V : Finset α} (hUV : Disjoint U V) :
    (↥(U ∪ V) → β) ≃ (↥U → β) × (↥V → β) where
  toFun f := (fun x => f ⟨x.1, 𝒦                     V x.2⟩,
              fun x => f ⟨x.1, 𝒥                      U x.2⟩)
  invFun p x :=
    if h : x.1 ∈ U then p.1 ⟨x.1, h⟩
    else p.2 ⟨x.1, (𝒳.mp                x.2).resolve_left h⟩
  left_inv f := by
    funext x
    by_cases h : x.1 ∈ U <;> simp [h]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext x
    · simp [x.2]
    · have hx : x.1 ∉ U := 𝓠.mp                     hUV x.2
      simp [hx]

lemma card_filter_split {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : Finset α) (P : (α → β) → Prop) [DecidablePred P] :
    (𝒞.filter           P).card =
      ∑ f₁ : ↥U → β, (𝒞.filter           (fun f₂ : ↥Uᶜ → β =>
        P ((splitFun U).symm (f₁, f₂)))).card := by
  classical
  have h1 : (𝒞.filter           P).card =
      ∑ f : α → β, if P f then 1 else 0 := by
    rw [𝒲                 ]
  rw [h1]
  rw [← Equiv.sum_comp (splitFun U).symm]
  rw [𝓆                    ]
  apply 𝒪                rfl
  intro f₁ _
  rw [𝒲                 ]

lemma card_filter_split_prod {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : Finset α) (P₁ : (↥U → β) → Prop) (P₂ : (↥Uᶜ → β) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    (𝒞.filter           (fun f : α → β => P₁ (fun x => f x.1) ∧ P₂ (fun x => f x.1))).card =
      (𝒞.filter           P₁).card * (𝒞.filter           P₂).card := by
  classical
  rw [card_filter_split U]
  have hstep : ∀ f₁ : ↥U → β,
      (𝒞.filter           (fun f₂ : ↥Uᶜ → β =>
        P₁ (fun x => (splitFun U).symm (f₁, f₂) x.1) ∧
        P₂ (fun x => (splitFun U).symm (f₁, f₂) x.1))).card =
      if P₁ f₁ then (𝒞.filter           P₂).card else 0 := by
    intro f₁
    have hp1 : ∀ f₂ : ↥Uᶜ → β, (fun x : ↥U => (splitFun U).symm (f₁, f₂) x.1) = f₁ := by
      intro f₂; funext x; simp [splitFun, x.2]
    have hp2 : ∀ f₂ : ↥Uᶜ → β, (fun x : ↥Uᶜ => (splitFun U).symm (f₁, f₂) x.1) = f₂ := by
      intro f₂; funext x
      have hx : x.1 ∉ U := 𝒱.mp                x.2
      simp [splitFun, hx]
    by_cases h : P₁ f₁
    · simp only [h, ite_true, hp1, hp2, true_and]
    · simp only [h, ite_false, hp1, hp2, false_and, 𝔎                  , 𝔓                ]
  simp_rw [hstep]
  rw [𝓫             , 𝓍                    , add_zero, 𝒹               , smul_eq_mul]

lemma card_filter_disj_prod {α β : Type*} [DecidableEq α] [Fintype β]
    {U V : Finset α} (hUV : Disjoint U V)
    (P₁ : (↥U → β) → Prop) (P₂ : (↥V → β) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    (𝒞.filter           (fun f : ↥(U ∪ V) → β =>
      P₁ (fun x => f ⟨x.1, 𝒦                     V x.2⟩) ∧
      P₂ (fun x => f ⟨x.1, 𝒥                      U x.2⟩))).card =
      (𝒞.filter           P₁).card * (𝒞.filter           P₂).card := by
  classical
  have h1 : (𝒞.filter           (fun f : ↥(U ∪ V) → β =>
      P₁ (fun x => f ⟨x.1, 𝒦                     V x.2⟩) ∧
      P₂ (fun x => f ⟨x.1, 𝒥                      U x.2⟩))).card =
      ∑ f : ↥(U ∪ V) → β,
        if P₁ (fun x => f ⟨x.1, 𝒦                     V x.2⟩) ∧
           P₂ (fun x => f ⟨x.1, 𝒥                      U x.2⟩) then 1 else 0 := by
    rw [𝒲                 ]
  rw [h1, ← Equiv.sum_comp (splitDisj hUV).symm, 𝓆                    ]
  have h2 : ∀ f₁ : ↥U → β, ∀ f₂ : ↥V → β,
      (fun x : ↥U => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒦                     V x.2⟩) = f₁ ∧
      (fun x : ↥V => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒥                      U x.2⟩) = f₂ := by
    intro f₁ f₂
    constructor
    · funext x; simp [splitDisj, x.2]
    · funext x
      have hx : x.1 ∉ U := 𝓠.mp                     hUV x.2
      simp [splitDisj, hx]
  have h3 : (∑ f₁ : ↥U → β, ∑ f₂ : ↥V → β,
      if P₁ (fun x => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒦                     V x.2⟩) ∧
         P₂ (fun x => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒥                      U x.2⟩)
      then 1 else 0) =
      ∑ f₁ : ↥U → β, ∑ f₂ : ↥V → β, if P₁ f₁ ∧ P₂ f₂ then 1 else 0 := by
    apply 𝒪                rfl
    intro f₁ _
    apply 𝒪                rfl
    intro f₂ _
    rw [(h2 f₁ f₂).1, (h2 f₁ f₂).2]
  rw [h3]
  have h4 : ∀ f₁ : ↥U → β,
      (∑ f₂ : ↥V → β, if P₁ f₁ ∧ P₂ f₂ then (1 : ℕ) else 0) =
      (if P₁ f₁ then (1 : ℕ) else 0) * (𝒞.filter           P₂).card := by
    intro f₁
    by_cases h : P₁ f₁
    · simp only [h, true_and, ite_true, one_mul]
      rw [← 𝒲                 ]
    · simp only [h, false_and, ite_false, zero_mul, 𝓍                    ]
  simp_rw [h4, ← 𝓪             , ← 𝒲                 ]

lemma card_filter_equiv_domain {α₁ α₂ β : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β]
    (e : α₁ ≃ α₂) (P₁ : (α₁ → β) → Prop) (P₂ : (α₂ → β) → Prop)
    [DecidablePred P₁] [DecidablePred P₂]
    (hiff : ∀ f : α₂ → β, P₁ (f ∘ e) ↔ P₂ f) :
    (𝒞.filter           P₁).card = (𝒞.filter           P₂).card := by
  classical
  let eF : (α₂ → β) ≃ (α₁ → β) := Equiv.arrowCongr e.symm (Equiv.refl β)
  rw [𝒲                 , 𝒲                 ]
  rw [← Equiv.sum_comp eF]
  apply 𝒪                rfl
  intro f _
  have hfe : eF f = f ∘ e := by
    funext x
    simp [eF]
  rw [hfe]
  simp [hiff f]

lemma card_filter_restrict_sub {α β : Type*} [DecidableEq α] [Fintype β]
    {U V : Finset α} (hUV : U ⊆ V)
    (P : (↥U → β) → Prop) [DecidablePred P] :
    (𝒞.filter           (fun f : ↥V → β =>
      P (fun x => f ⟨x.1, hUV x.2⟩))).card =
      (𝒞.filter           P).card * (𝒬            β) ^ (V \ U).card := by
  classical
  have hdisj : Disjoint U (V \ U) := 𝔏                    
  have hunion : U ∪ (V \ U) = V := 𝔀                            hUV
  let eUV : ↥(U ∪ (V \ U)) ≃ ↥V :=
    { toFun := fun x => ⟨x.1, by
        rcases 𝒳.mp                x.2 with h | h
        · exact hUV h
        · exact (𝓀.mp                h).1⟩
      invFun := fun x => ⟨x.1, by
        by_cases h : x.1 ∈ U
        · exact 𝒦                     (V \ U) h
        · exact 𝒥                      U (𝓀.mpr                ⟨x.2, h⟩)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hcard : (𝒞.filter           (fun f : ↥V → β =>
      P (fun x => f ⟨x.1, hUV x.2⟩))).card =
      (𝒞.filter           (fun f : ↥(U ∪ (V \ U)) → β =>
        P (fun x => f ⟨x.1, 𝒦                     (V \ U) x.2⟩) ∧ True)).card := by
    symm
    apply card_filter_equiv_domain eUV
    intro f
    simp [eUV]
  rw [hcard, card_filter_disj_prod hdisj P (fun _ => True)]
  simp only [𝓲                 , 𝒿               , 𝓈               , 𝓉               ]

lemma card_filter_restrict_univ {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : Finset α) (P : (↥U → β) → Prop) [DecidablePred P] :
    (𝒞.filter           (fun f : α → β => P (fun x => f x.1))).card =
      (𝒞.filter           P).card * (𝒬            β) ^ Uᶜ.card := by
  classical
  have h := card_filter_split_prod U P (fun (_ : ↥Uᶜ → β) => True)
  simp only [and_true, 𝓲                 , 𝒿               , 𝓈               ,
    𝓉               ] at h
  exact h

lemma dens_restrict_univ {k t : ℕ} (ht : 0 < t)
    (U : Finset (Fin k × Fin k)) (P : (↥U → Fin t) → Prop) [DecidablePred P] :
    ((𝒞.filter           (fun f : (Fin k × Fin k) → Fin t => P (fun x => f x.1))).card : ℝ) /
        ((t : ℝ) ^ (k * k)) =
      ((𝒞.filter           P).card : ℝ) / ((t : ℝ) ^ U.card) := by
  rw [card_filter_restrict_univ U P]
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒻.mpr            ht
  have hcard_sum : U.card + Uᶜ.card = k * k := by
    have h := 𝓖                          U
    simp only [𝓌                , 𝒸               ] at h
    exact h
  rw [← hcard_sum, pow_add, 𝓧           , 𝓯           , 𝒸               ]
  have hne : (t : ℝ) ^ Uᶜ.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  rw [mul_div_mul_right _ _ hne]

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := 𝔄                              s (fun _ => (1 : ℝ)) f
  simpa using h

/-!
### Section 3: Base case H_0, monotonicity, vertex restriction, and interval cloning
-/

def H0 : Triples 4 :=
  {(0, 1, 2), (0, 1, 3), (0, 2, 3)}

lemma hasDenseCopies_H0 : HasDenseCopies H0 := by
  classical
  intro θ hθ
  refine ⟨min θ 1, lt_min hθ zero_lt_one, fun M' => ⟨M', fun t ht A hA => ?_⟩⟩
  refine ⟨id, strictMono_id, fun φ hφ => ?_⟩
  have h01 : φ 0 < φ 1 := hφ (by decide)
  have h12 : φ 1 < φ 2 := hφ (by decide)
  have h23 : φ 2 < φ 3 := hφ (by decide)
  have hK4 := hA (φ 0) (φ 1) (φ 2) (φ 3) h01 h12 h23
  let U0 : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hU0_card : U0.card = 6 := by decide
  let P0 : (↥U0 → Fin t) → Prop := fun c =>
    (c ⟨(0, 1), by decide⟩, c ⟨(1, 2), by decide⟩, c ⟨(0, 2), by decide⟩) ∈ A (φ 0) (φ 1) (φ 2) ∧
    (c ⟨(0, 1), by decide⟩, c ⟨(1, 3), by decide⟩, c ⟨(0, 3), by decide⟩) ∈ A (φ 0) (φ 1) (φ 3) ∧
    (c ⟨(0, 2), by decide⟩, c ⟨(2, 3), by decide⟩, c ⟨(0, 3), by decide⟩) ∈ A (φ 0) (φ 2) (φ 3)
  have hEq : validDens A H0 (id ∘ φ) = ((𝒞.filter           P0).card : ℝ) / ((t : ℝ) ^ 6) := by
    unfold validDens validCount
    have hfilt : 𝒞.filter           (fun c : (Fin 4 × Fin 4) → Fin t =>
        ∀ e ∈ H0, tripleValid A (id ∘ φ) c e) =
      𝒞.filter           (fun c : (Fin 4 × Fin 4) → Fin t => P0 (fun x => c x.1)) := by
      ext c
      simp only [𝒜                , 𝒩              , true_and, H0, 𝒽                ,
        𝒶                   , forall_eq_or_imp, forall_eq, tripleValid, 𝒴                  ,
        id_eq, P0]
    rw [hfilt, dens_restrict_univ ht U0 P0, hU0_card]
  rw [hEq]
  let e6 : Fin 6 ≃ ↥U0 :=
    { toFun := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
        | ⟨1, _⟩ => ⟨(0, 2), by decide⟩
        | ⟨2, _⟩ => ⟨(0, 3), by decide⟩
        | ⟨3, _⟩ => ⟨(1, 2), by decide⟩
        | ⟨4, _⟩ => ⟨(1, 3), by decide⟩
        | ⟨5, _⟩ => ⟨(2, 3), by decide⟩
      invFun := fun x =>
        if x.1 = (0, 1) then ⟨0, by decide⟩
        else if x.1 = (0, 2) then ⟨1, by decide⟩
        else if x.1 = (0, 3) then ⟨2, by decide⟩
        else if x.1 = (1, 2) then ⟨3, by decide⟩
        else if x.1 = (1, 3) then ⟨4, by decide⟩
        else ⟨5, by decide⟩
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro ⟨x, hx⟩
        fin_cases hx <;> rfl }
  let tupEquiv : (Fin t × Fin t × Fin t × Fin t × Fin t × Fin t) ≃ (↥U0 → Fin t) :=
    { toFun := fun p x =>
        match e6.symm x with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2.1
        | ⟨3, _⟩ => p.2.2.2.1
        | ⟨4, _⟩ => p.2.2.2.2.1
        | ⟨5, _⟩ => p.2.2.2.2.2
      invFun := fun c =>
        (c (e6 ⟨0, by decide⟩), c (e6 ⟨1, by decide⟩), c (e6 ⟨2, by decide⟩),
         c (e6 ⟨3, by decide⟩), c (e6 ⟨4, by decide⟩), c (e6 ⟨5, by decide⟩))
      left_inv := by
        rintro ⟨g, b, r, cy, bl, v⟩
        simp [e6]
      right_inv := by
        intro c
        funext x
        rcases x with ⟨x, hx⟩
        fin_cases hx <;> rfl }
  have hcard_eq :
      ((𝒞.filter           P0).card : ℝ) =
        ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
          (((𝒞.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card : ℝ) *
           ((𝒞.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card : ℝ) *
           ((𝒞.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card : ℝ)) := by
    have hnat : (𝒞.filter           P0).card =
        ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
          ((𝒞.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card *
           (𝒞.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card *
           (𝒞.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card) := by
      rw [𝒲                 , ← Equiv.sum_comp tupEquiv]
      simp only [𝓆                    ]
      apply 𝒪                rfl; intro g _
      apply 𝒪                rfl; intro b _
      apply 𝒪                rfl; intro r _
      have hinner : ∀ cy bl v : Fin t,
          (if P0 (tupEquiv (g, b, r, cy, bl, v)) then (1 : ℕ) else 0) =
          (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then 1 else 0) *
          (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
          (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0) := by
        intro cy bl v
        have hP : P0 (tupEquiv (g, b, r, cy, bl, v)) ↔
            (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) ∧
            (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) ∧
            (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) := by
          dsimp only [P0, tupEquiv, e6]
          rfl
        rw [if_congr hP rfl rfl]
        by_cases h1 : (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) <;>
        by_cases h2 : (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) <;>
        by_cases h3 : (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) <;>
        simp [h1, h2, h3]
      have hsum_inner :
          (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
            if P0 (tupEquiv (g, b, r, cy, bl, v)) then (1 : ℕ) else 0) =
          (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
            (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then 1 else 0) *
            (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
            (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0)) := by
        apply 𝒪                rfl; intro cy _
        apply 𝒪                rfl; intro bl _
        apply 𝒪                rfl; intro v _
        exact hinner cy bl v
      rw [hsum_inner]
      have hfactor :
          (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
            (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
            (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
            (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0)) =
          (𝒞.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card *
          (𝒞.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card *
          (𝒞.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
        calc (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
              (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
              (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
              (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0))
            = ∑ cy : Fin t, ∑ bl : Fin t,
              ((if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
               (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0)) *
              (𝒞.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
              apply 𝒪                rfl; intro cy _
              apply 𝒪                rfl; intro bl _
              rw [← 𝓬             , ← 𝒲                 ]
          _ = (∑ cy : Fin t, ∑ bl : Fin t,
                (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
                (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0)) *
              (𝒞.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
              simp_rw [← 𝓪             ]
          _ = ((𝒞.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card *
               (𝒞.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card) *
              (𝒞.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
              rw [← 𝓰                 , ← 𝒲                 , ← 𝒲                 ]
      exact hfactor
    rw [hnat]
    push_cast
    rfl
  rw [hcard_eq]
  have ht6 : (0 : ℝ) < (t : ℝ) ^ 6 := pow_pos (𝒻.mpr            ht) 6
  rw [le_div_iff₀ ht6]
  have hmin : min θ 1 * (t : ℝ) ^ 6 ≤ θ * (t : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_right (min_le_left θ 1) ht6.le
  exact hmin.trans hK4

lemma hasDenseCopies_mono {k : ℕ} {H' H : Triples k} (hsub : H' ⊆ H)
    (hH : HasDenseCopies H) : HasDenseCopies H' := by
  intro θ hθ
  obtain ⟨η, hη, hM⟩ := hH θ hθ
  refine ⟨η, hη, fun M' => ?_⟩
  obtain ⟨M, hM'⟩ := hM M'
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ, hψ, hdens⟩ := hM' t ht A hA
  refine ⟨ψ, hψ, fun φ hφ => (hdens φ hφ).trans ?_⟩
  unfold validDens validCount
  have ht_pos : (0 : ℝ) < (t : ℝ) ^ (k * k) := pow_pos (𝒻.mpr            ht) _
  apply div_le_div_of_nonneg_right _ ht_pos.le
  exact 𝓏.mpr           (𝓃                   (fun c hc => by
    simp only [𝒜                , 𝒩              , true_and] at hc ⊢
    intro e he
    exact hc e (hsub he)))

def mapTriple {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (e : Fin k₁ × Fin k₁ × Fin k₁) :
    Fin k₂ × Fin k₂ × Fin k₂ :=
  (f e.1, f e.2.1, f e.2.2)

lemma validDens_image_strictMono {k₁ k₂ M t : ℕ} (ht : 0 < t)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (f : Fin k₁ → Fin k₂) (hf : StrictMono f)
    (H₁ : Triples k₁) (φ : Fin k₂ → Fin M) :
    validDens A (H₁.image (mapTriple f)) φ = validDens A H₁ (φ ∘ f) := by
  classical
  let fp : Fin k₁ × Fin k₁ → Fin k₂ × Fin k₂ := fun p => (f p.1, f p.2)
  have hfp_inj : 𝓒                  fp := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [fp, Prod.mk.injEq] at h
    exact Prod.ext (hf.injective h.1) (hf.injective h.2)
  let U : Finset (Fin k₂ × Fin k₂) := 𝒞.image           fp
  have hU_card : U.card = k₁ * k₁ := by
    rw [𝒯                              _ hfp_inj, 𝒿               , 𝓌                ,
      𝒸               ]
  let eU : Fin k₁ × Fin k₁ ≃ ↥U :=
    Equiv.ofBijective (fun p => ⟨fp p, 𝒢.mpr                ⟨p, 𝒩               p, rfl⟩⟩)
      ⟨fun p q h => hfp_inj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         rcases 𝒢.mp                hy with ⟨p, _, rfl⟩
         exact ⟨p, rfl⟩⟩
  let P_U : (↥U → Fin t) → Prop := fun c =>
    ∀ e ∈ H₁,
      (c (eU (e.1, e.2.1)), c (eU (e.2.1, e.2.2)), c (eU (e.1, e.2.2))) ∈
        A (φ (f e.1)) (φ (f e.2.1)) (φ (f e.2.2))
  have h1 : validDens A (H₁.image (mapTriple f)) φ =
      ((𝒞.filter           P_U).card : ℝ) / ((t : ℝ) ^ U.card) := by
    unfold validDens validCount
    have hfilt : 𝒞.filter           (fun c : (Fin k₂ × Fin k₂) → Fin t =>
        ∀ e ∈ H₁.image (mapTriple f), tripleValid A φ c e) =
      𝒞.filter           (fun c : (Fin k₂ × Fin k₂) → Fin t => P_U (fun x => c x.1)) := by
      apply 𝓐                  
      intro c _
      constructor
      · intro hall e he
        have h := hall (mapTriple f e) (𝒢.mpr                ⟨e, he, rfl⟩)
        exact h
      · intro hall e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        exact hall e₀ he₀
    rw [hfilt, dens_restrict_univ ht U P_U]
  rw [h1, hU_card]
  unfold validDens validCount
  congr 1
  congr 1
  symm
  apply card_filter_equiv_domain eU
  intro c
  simp only [tripleValid, 𝒴                  , P_U]

lemma extend_strictMono_along {k₁ k₂ M' : ℕ} (f : Fin k₁ → Fin k₂) (hf : StrictMono f)
    (φ : Fin k₁ → Fin M') (hφ : StrictMono φ) :
    ∃ φ' : Fin k₂ → Fin ((k₂ + 1) * (M' + 1)), StrictMono φ' ∧
      ∀ i : Fin k₁, (φ' (f i)).val = (k₂ + 1) * ((φ i).val + 1) := by
  classical
  let s : Fin k₂ → Finset (Fin k₁) := fun y => 𝒞.filter           (fun i => f i ≤ y)
  let valFn : Fin k₂ → ℕ := fun y =>
    if h : (s y).Nonempty then
      let i := (s y).max' h
      (k₂ + 1) * ((φ i).val + 1) + (y.val - (f i).val)
    else y.val
  have hlt : ∀ y : Fin k₂, valFn y < (k₂ + 1) * (M' + 1) := by
    intro y
    dsimp only [valFn]
    split_ifs with h
    · set i := (s y).max' h
      have hφi : (φ i).val + 1 ≤ M' := 𝓁                 (φ i).isLt
      have hdiff : y.val - (f i).val < k₂ + 1 := by omega
      calc (k₂ + 1) * ((φ i).val + 1) + (y.val - (f i).val)
          < (k₂ + 1) * ((φ i).val + 1) + (k₂ + 1) := 𝓶                   hdiff _
        _ = (k₂ + 1) * (((φ i).val + 1) + 1) := by ring
        _ ≤ (k₂ + 1) * (M' + 1) := 𝓅                   _ (𝓵                    hφi 1)
    · have hy : y.val < k₂ + 1 := 𝓹                 y.isLt
      have h1 : 1 ≤ M' + 1 := 𝓗            M'
      calc y.val < k₂ + 1 := hy
        _ = (k₂ + 1) * 1 := (𝓽           _).symm
        _ ≤ (k₂ + 1) * (M' + 1) := 𝓅                   _ h1
  let φ' : Fin k₂ → Fin ((k₂ + 1) * (M' + 1)) := fun y => ⟨valFn y, hlt y⟩
  have hsm : StrictMono φ' := by
    intro y₁ y₂ hy
    change valFn y₁ < valFn y₂
    dsimp only [valFn]
    have hsub : s y₁ ⊆ s y₂ := fun i hi => by
      simp only [s, 𝒜                , 𝒩              , true_and] at hi ⊢
      exact hi.trans hy.le
    by_cases h₁ : (s y₁).Nonempty
    · have h₂ : (s y₂).Nonempty := h₁.mono hsub
      rw [dif_pos h₁, dif_pos h₂]
      set i₁ := (s y₁).max' h₁
      set i₂ := (s y₂).max' h₂
      have hi₁_mem : i₁ ∈ s y₁ := 𝔉               (s y₁) h₁
      have hi₁_le_y₁ : f i₁ ≤ y₁ := (𝒜.mp                 hi₁_mem).2
      have hi₁_le_i₂ : i₁ ≤ i₂ := 𝓺              (s y₂) i₁ (hsub hi₁_mem)
      rcases lt_or_eq_of_le hi₁_le_i₂ with hlt_i | heq_i
      · have hφ_lt : (φ i₁).val + 1 ≤ (φ i₂).val := 𝓁                 (hφ hlt_i)
        have hdiff : y₁.val - (f i₁).val < k₂ + 1 := by omega
        calc (k₂ + 1) * ((φ i₁).val + 1) + (y₁.val - (f i₁).val)
            < (k₂ + 1) * ((φ i₁).val + 1) + (k₂ + 1) := 𝓶                   hdiff _
          _ = (k₂ + 1) * (((φ i₁).val + 1) + 1) := by ring
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) := 𝓅                   _ (𝓵                    hφ_lt 1)
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) + (y₂.val - (f i₂).val) := 𝓻                _ _
      · rw [← heq_i]
        have hfy₁ : (f i₁).val ≤ y₁.val := hi₁_le_y₁
        have hy_val : y₁.val < y₂.val := hy
        omega
    · rw [dif_neg h₁]
      by_cases h₂ : (s y₂).Nonempty
      · rw [dif_pos h₂]
        set i₂ := (s y₂).max' h₂
        have hy₁ : y₁.val < k₂ + 1 := 𝓹                 y₁.isLt
        have hpos : 1 ≤ (φ i₂).val + 1 := 𝓗            _
        calc y₁.val < k₂ + 1 := hy₁
          _ = (k₂ + 1) * 1 := (𝓽           _).symm
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) := 𝓅                   _ hpos
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) + (y₂.val - (f i₂).val) := 𝓻                _ _
      · rw [dif_neg h₂]
        exact hy
  refine ⟨φ', hsm, fun i => ?_⟩
  change valFn (f i) = (k₂ + 1) * ((φ i).val + 1)
  dsimp only [valFn]
  have hne : (s (f i)).Nonempty := ⟨i, 𝒜.mpr                 ⟨𝒩               i, le_rfl⟩⟩
  rw [dif_pos hne]
  have hmax : (s (f i)).max' hne = i := by
    apply le_antisymm
    · apply 𝔊             
      intro j hj
      exact hf.le_iff_le.mp (𝒜.mp                 hj).2
    · exact 𝓺              (s (f i)) i (𝒜.mpr                 ⟨𝒩               i, le_rfl⟩)
  rw [hmax, Nat.sub_self, add_zero]

lemma hasDenseCopies_restrict {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : StrictMono f)
    {H₁ : Triples k₁} {H₂ : Triples k₂}
    (hsub : H₁.image (mapTriple f) ⊆ H₂) (hH₂ : HasDenseCopies H₂) :
    HasDenseCopies H₁ := by
  intro θ hθ
  obtain ⟨η, hη, hM⟩ := hH₂ θ hθ
  refine ⟨η, hη, fun M' => ?_⟩
  obtain ⟨M, hM'⟩ := hM ((k₂ + 1) * (M' + 1))
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ, hψ, hdens⟩ := hM' t ht A hA
  let shift : Fin M' → Fin ((k₂ + 1) * (M' + 1)) := fun x =>
    ⟨(k₂ + 1) * (x.val + 1), by
      have hx : x.val + 1 ≤ M' := 𝓁                 x.isLt
      have h1 : (k₂ + 1) * (x.val + 1) ≤ (k₂ + 1) * M' := 𝓅                   _ hx
      have h2 : (k₂ + 1) * M' < (k₂ + 1) * M' + (k₂ + 1) := Nat.lt_add_of_pos_right (𝓗            k₂)
      linarith [show (k₂ + 1) * (M' + 1) = (k₂ + 1) * M' + (k₂ + 1) by ring]⟩
  have hshift : StrictMono shift := by
    intro x y hxy
    change (k₂ + 1) * (x.val + 1) < (k₂ + 1) * (y.val + 1)
    exact Nat.mul_lt_mul_of_pos_left (𝓴                    hxy 1) (𝓗            k₂)
  refine ⟨ψ ∘ shift, hψ.comp hshift, fun φ hφ => ?_⟩
  obtain ⟨φ', hφ', hφ'_eq⟩ := extend_strictMono_along f hf φ hφ
  have hcomp : (ψ ∘ φ') ∘ f = (ψ ∘ shift) ∘ φ := by
    funext i
    simp only [𝒴                  ]
    congr 1
    exact Fin.ext (hφ'_eq i)
  have h1 := hdens φ' hφ'
  have h2 : validDens A H₂ (ψ ∘ φ') ≤ validDens A (H₁.image (mapTriple f)) (ψ ∘ φ') := by
    unfold validDens validCount
    have ht_pos : (0 : ℝ) < (t : ℝ) ^ (k₂ * k₂) := pow_pos (𝒻.mpr            ht) _
    apply div_le_div_of_nonneg_right _ ht_pos.le
    exact 𝓏.mpr           (𝓃                   (fun c hc => by
      simp only [𝒜                , 𝒩              , true_and] at hc ⊢
      intro e he
      exact hc e (hsub he)))
  rw [validDens_image_strictMono ht A f hf H₁ (ψ ∘ φ'), hcomp] at h2
  exact h1.trans h2

/-!
### Section 3b: Contiguous interval cloning (Cauchy-Schwarz + hypergraph Ramsey)
-/

def cloneEmb1 (k lo hi : ℕ) (_hlo : lo ≤ hi) (_hhi : hi ≤ k) :
    Fin k → Fin (k + (hi - lo)) := fun x =>
  if _h : x.val < hi then ⟨x.val, by omega⟩
  else ⟨x.val + (hi - lo), by omega⟩

def cloneEmb2 (k lo hi : ℕ) (_hlo : lo ≤ hi) (_hhi : hi ≤ k) :
    Fin k → Fin (k + (hi - lo)) := fun x =>
  if _h : x.val < lo then ⟨x.val, by omega⟩
  else ⟨x.val + (hi - lo), by omega⟩

lemma cloneEmb1_val {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) (x : Fin k) :
    (cloneEmb1 k lo hi hlo hhi x).val = if x.val < hi then x.val else x.val + (hi - lo) := by
  dsimp only [cloneEmb1]
  split_ifs <;> rfl

lemma cloneEmb2_val {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) (x : Fin k) :
    (cloneEmb2 k lo hi hlo hhi x).val = if x.val < lo then x.val else x.val + (hi - lo) := by
  dsimp only [cloneEmb2]
  split_ifs <;> rfl

lemma cloneEmb1_strictMono {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    StrictMono (cloneEmb1 k lo hi hlo hhi) := by
  intro x y hxy
  change (cloneEmb1 k lo hi hlo hhi x).val < (cloneEmb1 k lo hi hlo hhi y).val
  rw [cloneEmb1_val, cloneEmb1_val]
  split_ifs <;> omega

lemma cloneEmb2_strictMono {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    StrictMono (cloneEmb2 k lo hi hlo hhi) := by
  intro x y hxy
  change (cloneEmb2 k lo hi hlo hhi x).val < (cloneEmb2 k lo hi hlo hhi y).val
  rw [cloneEmb2_val, cloneEmb2_val]
  split_ifs <;> omega

def cloneInterval {k : ℕ} (H : Triples k) (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    Triples (k + (hi - lo)) :=
  H.image (mapTriple (cloneEmb1 k lo hi hlo hhi)) ∪
  H.image (mapTriple (cloneEmb2 k lo hi hlo hhi))

lemma sq_sum_fin (B : ℕ) (x : Fin B → ℝ) :
    (∑ p : Fin B, x p) ^ 2 =
      (∑ p : Fin B, (x p) ^ 2) +
      2 * ∑ q ∈ (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter
        (fun r => r.1 < r.2), x q.1 * x q.2 := by
  let Slt := (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter (fun r => r.1 < r.2)
  let Sgt := (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter (fun r => r.2 < r.1)
  let Seq := (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter (fun r => r.1 = r.2)
  have hpart : (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)) = Seq ∪ (Slt ∪ Sgt) := by
    ext ⟨a, b⟩
    simp only [Seq, Slt, Sgt, 𝒳               , 𝒜                , 𝒰                 ,
      𝒩              , true_and, true_iff]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [𝒷                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Seq, Slt, Sgt, 𝒳               , 𝒜                , 𝒰                 ,
      𝒩              , true_and] at h1 h2
    rcases h2 with hlt | hgt <;> subst h1 <;> exact lt_irrefl _ (by assumption)
  have hd2 : Disjoint Slt Sgt := by
    rw [𝒷                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Slt, Sgt, 𝒜                , 𝒰                 , 𝒩              , true_and] at h1 h2
    exact lt_asymm h1 h2
  have hsq : (∑ p : Fin B, x p) ^ 2 =
      ∑ q ∈ (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)), x q.1 * x q.2 := by
    rw [sq, 𝓰                 , ← 𝔂                  ]
  rw [hpart, 𝓷                hd1, 𝓷                hd2] at hsq
  have heq_sum : ∑ q ∈ Seq, x q.1 * x q.2 = ∑ p : Fin B, (x p) ^ 2 := by
    have hmap : Seq = 𝒞.image           (fun p : Fin B => (p, p)) := by
      ext ⟨a, b⟩
      simp only [Seq, 𝒜                , 𝒰                 , 𝒩              , true_and,
        𝒢               , Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨a, rfl, rfl⟩
      · rintro ⟨p, rfl, rfl⟩; rfl
    rw [hmap, 𝓸                (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
    apply 𝒪                rfl
    intro p _
    ring
  have hgt_sum : ∑ q ∈ Sgt, x q.1 * x q.2 = ∑ q ∈ Slt, x q.1 * x q.2 := by
    have hmap : Sgt = Slt.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Sgt, Slt, 𝒜                , 𝒰                 , 𝒩              , true_and,
        𝒢               , Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨b, a, h, rfl, rfl⟩
      · rintro ⟨c, d, h, rfl, rfl⟩; exact h
    rw [hmap, 𝓸                (by intro p _ q _ h; exact Prod.swap_injective h)]
    apply 𝒪                rfl
    intro q _
    simp [mul_comm]
  change (∑ p : Fin B, x p) ^ 2 = (∑ p : Fin B, (x p) ^ 2) + 2 * ∑ q ∈ Slt, x q.1 * x q.2
  rw [hsq, heq_sum, hgt_sum]
  ring

lemma card_pairs_lt_fin (B : ℕ) :
    2 * ((𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter
      (fun r => r.1 < r.2)).card + B = B * B := by
  let Slt := (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter (fun r => r.1 < r.2)
  let Sgt := (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter (fun r => r.2 < r.1)
  let Seq := (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter (fun r => r.1 = r.2)
  have hpart : (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)) = Seq ∪ (Slt ∪ Sgt) := by
    ext ⟨a, b⟩
    simp only [Seq, Slt, Sgt, 𝒳               , 𝒜                , 𝒰                 ,
      𝒩              , true_and, true_iff]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [𝒷                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Seq, Slt, Sgt, 𝒳               , 𝒜                , 𝒰                 ,
      𝒩              , true_and] at h1 h2
    rcases h2 with hlt | hgt <;> subst h1 <;> exact lt_irrefl _ (by assumption)
  have hd2 : Disjoint Slt Sgt := by
    rw [𝒷                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Slt, Sgt, 𝒜                , 𝒰                 , 𝒩              , true_and] at h1 h2
    exact lt_asymm h1 h2
  have htot : (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).card = B * B := by
    simp
  have hseq : Seq.card = B := by
    have hmap : Seq = 𝒞.image           (fun p : Fin B => (p, p)) := by
      ext ⟨a, b⟩
      simp only [Seq, 𝒜                , 𝒰                 , 𝒩              , true_and,
        𝒢               , Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨a, rfl, rfl⟩
      · rintro ⟨p, rfl, rfl⟩; rfl
    rw [hmap, 𝒯                              _ (fun a b h => (Prod.mk.inj h).1)]
    simp
  have hsgt : Sgt.card = Slt.card := by
    have hmap : Sgt = Slt.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Sgt, Slt, 𝒜                , 𝒰                 , 𝒩              , true_and,
        𝒢               , Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨b, a, h, rfl, rfl⟩
      · rintro ⟨c, d, h, rfl, rfl⟩; exact h
    rw [hmap, 𝒯                              _ Prod.swap_injective]
  rw [hpart, 𝒵                             hd1, 𝒵                             hd2,
    hseq, hsgt] at htot
  change 2 * Slt.card + B = B * B
  omega

lemma clone_validDens_factor {k lo hi M t : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) (ht : 0 < t)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples k) (ψ_pq : Fin (k + (hi - lo)) → Fin M) :
    let U_S : Finset (Fin k × Fin k) :=
      𝒞.filter           (fun p => (p.1.val < lo ∨ hi ≤ p.1.val) ∧ (p.2.val < lo ∨ hi ≤ p.2.val))
    let extFrac : (Fin k → Fin M) → (↥U_S → Fin t) → ℝ := fun ψ c_S =>
      ((𝒞.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
        ∀ e ∈ H, tripleValid A ψ ((splitFun U_S).symm (c_S, c_T)) e)).card : ℝ) /
      ((t : ℝ) ^ U_Sᶜ.card)
    validDens A (cloneInterval H lo hi hlo hhi) ψ_pq =
      (∑ c_S : ↥U_S → Fin t,
        extFrac (ψ_pq ∘ cloneEmb1 k lo hi hlo hhi) c_S *
        extFrac (ψ_pq ∘ cloneEmb2 k lo hi hlo hhi) c_S) / ((t : ℝ) ^ U_S.card) := by
  classical
  let len := hi - lo
  let k' := k + len
  let ι₁ := cloneEmb1 k lo hi hlo hhi
  let ι₂ := cloneEmb2 k lo hi hlo hhi
  have hι₁ : StrictMono ι₁ := cloneEmb1_strictMono hlo hhi
  have hι₂ : StrictMono ι₂ := cloneEmb2_strictMono hlo hhi
  let U_S : Finset (Fin k × Fin k) :=
    𝒞.filter           (fun p => (p.1.val < lo ∨ hi ≤ p.1.val) ∧ (p.2.val < lo ∨ hi ≤ p.2.val))
  let U_S' : Finset (Fin k' × Fin k') :=
    𝒞.filter           (fun p =>
      (p.1.val < lo ∨ hi + len ≤ p.1.val) ∧ (p.2.val < lo ∨ hi + len ≤ p.2.val))
  have hι_eq_S : ∀ x : Fin k, (x.val < lo ∨ hi ≤ x.val) → ι₁ x = ι₂ x := by
    intro x hx
    apply Fin.ext
    dsimp only [ι₁, ι₂, cloneEmb1, cloneEmb2]
    rcases hx with hlt | hge
    · have h1 : x.val < hi := lt_of_lt_of_le hlt hlo
      simp [hlt, h1]
    · have h1 : ¬ x.val < hi := not_lt.mpr hge
      have h2 : ¬ x.val < lo := not_lt.mpr (le_trans hlo hge)
      simp [h1, h2]
  have hι₁_mem_S' : ∀ x : Fin k, (x.val < lo ∨ hi ≤ x.val) →
      ((ι₁ x).val < lo ∨ hi + len ≤ (ι₁ x).val) := by
    intro x hx
    dsimp only [ι₁, cloneEmb1]
    rcases hx with hlt | hge
    · have h1 : x.val < hi := lt_of_lt_of_le hlt hlo
      simp [h1, hlt]
    · have h1 : ¬ x.val < hi := not_lt.mpr hge
      simp only [h1, dite_false]
      right; omega
  let mapP₁ : Fin k × Fin k → Fin k' × Fin k' := fun p => (ι₁ p.1, ι₁ p.2)
  let mapP₂ : Fin k × Fin k → Fin k' × Fin k' := fun p => (ι₂ p.1, ι₂ p.2)
  have hmapP₁_inj : 𝓒                  mapP₁ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [mapP₁, Prod.mk.injEq] at h
    exact Prod.ext (hι₁.injective h.1) (hι₁.injective h.2)
  have hmapP₂_inj : 𝓒                  mapP₂ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [mapP₂, Prod.mk.injEq] at h
    exact Prod.ext (hι₂.injective h.1) (hι₂.injective h.2)
  have hS'_eq : U_S' = U_S.image mapP₁ := by
    ext ⟨a, b⟩
    simp only [U_S', U_S, 𝒜                , 𝒩              , true_and, 𝒢               ,
      mapP₁, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb⟩
      let x : Fin k := if h : a.val < lo then ⟨a.val, by omega⟩ else ⟨a.val - len, by omega⟩
      let y : Fin k := if h : b.val < lo then ⟨b.val, by omega⟩ else ⟨b.val - len, by omega⟩
      have hx_val : x.val = if a.val < lo then a.val else a.val - len := by
        dsimp only [x]; split_ifs <;> rfl
      have hy_val : y.val = if b.val < lo then b.val else b.val - len := by
        dsimp only [y]; split_ifs <;> rfl
      refine ⟨x, y, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hx_val]; split_ifs <;> omega
      · rw [hy_val]; split_ifs <;> omega
      · apply Fin.ext
        change (cloneEmb1 k lo hi hlo hhi x).val = a.val
        rw [cloneEmb1_val, hx_val]
        split_ifs <;> omega
      · apply Fin.ext
        change (cloneEmb1 k lo hi hlo hhi y).val = b.val
        rw [cloneEmb1_val, hy_val]
        split_ifs <;> omega
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
      exact ⟨hι₁_mem_S' x hx, hι₁_mem_S' y hy⟩
  have hU_S'_card : U_S'.card = U_S.card := by
    rw [hS'_eq, 𝒯                              _ hmapP₁_inj]
  let eS : ↥U_S ≃ ↥U_S' :=
    Equiv.ofBijective
      (fun p => ⟨mapP₁ p.1, by rw [hS'_eq]; exact 𝒢.mpr                ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q h => Subtype.ext (hmapP₁_inj (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ => by
         rw [hS'_eq] at hq
         rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  let V₁ : Finset (Fin k' × Fin k') := U_Sᶜ.image mapP₁
  let V₂ : Finset (Fin k' × Fin k') := U_Sᶜ.image mapP₂
  have hV₁_sub : V₁ ⊆ U_S'ᶜ := by
    intro q hq
    rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
    simp only [𝒱               , U_S, U_S', 𝒜                , 𝒩              , true_and] at hp ⊢
    intro h
    apply hp
    constructor
    · have h1 := h.1
      change (cloneEmb1 k lo hi hlo hhi p.1).val < lo ∨ hi + len ≤ (cloneEmb1 k lo hi hlo hhi p.1).val at h1
      rw [cloneEmb1_val] at h1
      split_ifs at h1 <;> omega
    · have h2 := h.2
      change (cloneEmb1 k lo hi hlo hhi p.2).val < lo ∨ hi + len ≤ (cloneEmb1 k lo hi hlo hhi p.2).val at h2
      rw [cloneEmb1_val] at h2
      split_ifs at h2 <;> omega
  have hV₂_sub : V₂ ⊆ U_S'ᶜ := by
    intro q hq
    rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
    simp only [𝒱               , U_S, U_S', 𝒜                , 𝒩              , true_and] at hp ⊢
    intro h
    apply hp
    constructor
    · have h1 := h.1
      change (cloneEmb2 k lo hi hlo hhi p.1).val < lo ∨ hi + len ≤ (cloneEmb2 k lo hi hlo hhi p.1).val at h1
      rw [cloneEmb2_val] at h1
      split_ifs at h1 <;> omega
    · have h2 := h.2
      change (cloneEmb2 k lo hi hlo hhi p.2).val < lo ∨ hi + len ≤ (cloneEmb2 k lo hi hlo hhi p.2).val at h2
      rw [cloneEmb2_val] at h2
      split_ifs at h2 <;> omega
  have hV_disj : Disjoint V₁ V₂ := by
    rw [𝒷                   ]
    intro q h1 h2
    rcases 𝒢.mp                h1 with ⟨p₁, hp₁, rfl⟩
    rcases 𝒢.mp                h2 with ⟨p₂, hp₂, heq⟩
    simp only [𝒱               , U_S, 𝒜                , 𝒩              , true_and] at hp₁
    simp only [mapP₁, mapP₂, Prod.mk.injEq] at heq
    have h1v : (cloneEmb2 k lo hi hlo hhi p₂.1).val = (cloneEmb1 k lo hi hlo hhi p₁.1).val :=
      congrArg Fin.val heq.1
    have h2v : (cloneEmb2 k lo hi hlo hhi p₂.2).val = (cloneEmb1 k lo hi hlo hhi p₁.2).val :=
      congrArg Fin.val heq.2
    rw [cloneEmb1_val, cloneEmb2_val] at h1v h2v
    split_ifs at h1v h2v <;> omega
  have hV₁_card : V₁.card = U_Sᶜ.card := 𝒯                              _ hmapP₁_inj
  have hV₂_card : V₂.card = U_Sᶜ.card := 𝒯                              _ hmapP₂_inj
  let eV₁ : ↥U_Sᶜ ≃ ↥V₁ :=
    Equiv.ofBijective (fun p => ⟨mapP₁ p.1, 𝒢.mpr                ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q h => Subtype.ext (hmapP₁_inj (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ => by
         rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  let eV₂ : ↥U_Sᶜ ≃ ↥V₂ :=
    Equiv.ofBijective (fun p => ⟨mapP₂ p.1, 𝒢.mpr                ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q h => Subtype.ext (hmapP₂_inj (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ => by
         rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  let extCount : (Fin k → Fin M) → (↥U_S → Fin t) → ℕ := fun ψ c_S =>
    (𝒞.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
      ∀ e ∈ H, tripleValid A ψ ((splitFun U_S).symm (c_S, c_T)) e)).card
  have hmain_count : validCount A (cloneInterval H lo hi hlo hhi) ψ_pq =
      (∑ c_S : ↥U_S → Fin t, extCount (ψ_pq ∘ ι₁) c_S * extCount (ψ_pq ∘ ι₂) c_S) *
        t ^ (U_S'ᶜ \ (V₁ ∪ V₂)).card := by
    unfold validCount
    rw [card_filter_split U_S']
    let eSF : (↥U_S → Fin t) ≃ (↥U_S' → Fin t) := Equiv.arrowCongr eS (Equiv.refl (Fin t))
    rw [← Equiv.sum_comp eSF, 𝓪             ]
    apply 𝒪                rfl
    intro c_S _
    let c_S' : ↥U_S' → Fin t := eSF c_S
    have hcS'_eq : ∀ p : ↥U_S, c_S' (eS p) = c_S p := fun p => by
      simp [c_S', eSF]
    let Q₁ : (↥V₁ → Fin t) → Prop := fun g₁ =>
      ∀ e ∈ H, tripleValid A (ψ_pq ∘ ι₁) ((splitFun U_S).symm (c_S, g₁ ∘ eV₁)) e
    let Q₂ : (↥V₂ → Fin t) → Prop := fun g₂ =>
      ∀ e ∈ H, tripleValid A (ψ_pq ∘ ι₂) ((splitFun U_S).symm (c_S, g₂ ∘ eV₂)) e
    let Q₁₂ : (↥(V₁ ∪ V₂) → Fin t) → Prop := fun g =>
      Q₁ (fun x => g ⟨x.1, 𝒦                     V₂ x.2⟩) ∧
      Q₂ (fun x => g ⟨x.1, 𝒥                      V₁ x.2⟩)
    have hfilt_eq :
        𝒞.filter           (fun c_T' : ↥U_S'ᶜ → Fin t =>
          ∀ e ∈ cloneInterval H lo hi hlo hhi,
            tripleValid A ψ_pq ((splitFun U_S').symm (c_S', c_T')) e) =
        𝒞.filter           (fun c_T' : ↥U_S'ᶜ → Fin t =>
          Q₁₂ (fun x => c_T' ⟨x.1, 𝓣                   hV₁_sub hV₂_sub x.2⟩)) := by
      ext c_T'
      simp only [𝒜                , 𝒩              , true_and, cloneInterval, 𝒳               ,
        𝒢               ]
      have hval₁ : ∀ p : Fin k × Fin k,
          (splitFun U_S').symm (c_S', c_T') (mapP₁ p) =
            (splitFun U_S).symm (c_S, (fun x : ↥V₁ => c_T' ⟨x.1, hV₁_sub x.2⟩) ∘ eV₁) p := by
        intro p
        by_cases hp : p ∈ U_S
        · have hp' : mapP₁ p ∈ U_S' := by rw [hS'_eq]; exact 𝒢.mpr                ⟨p, hp, rfl⟩
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_true]
          exact hcS'_eq ⟨p, hp⟩
        · have hp' : mapP₁ p ∉ U_S' := by
            intro hmem
            rw [hS'_eq] at hmem
            rcases 𝒢.mp                hmem with ⟨q, hq, heq⟩
            exact hp (hmapP₁_inj heq ▸ hq)
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_false, 𝒴                  , eV₁]
          rfl
      have hval₂ : ∀ p : Fin k × Fin k,
          (splitFun U_S').symm (c_S', c_T') (mapP₂ p) =
            (splitFun U_S).symm (c_S, (fun x : ↥V₂ => c_T' ⟨x.1, hV₂_sub x.2⟩) ∘ eV₂) p := by
        intro p
        by_cases hp : p ∈ U_S
        · have hpS := (𝒜.mp                 hp).2
          have hmap_eq : mapP₂ p = mapP₁ p :=
            Prod.ext (hι_eq_S p.1 hpS.1).symm (hι_eq_S p.2 hpS.2).symm
          have hp' : mapP₂ p ∈ U_S' := by
            rw [hmap_eq, hS'_eq]; exact 𝒢.mpr                ⟨p, hp, rfl⟩
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_true]
          have hsub : (⟨mapP₂ p, hp'⟩ : ↥U_S') = eS ⟨p, hp⟩ := Subtype.ext hmap_eq
          rw [hsub]
          exact hcS'_eq ⟨p, hp⟩
        · have hp' : mapP₂ p ∉ U_S' := by
            have hmemV₂ : mapP₂ p ∈ V₂ := 𝒢.mpr                ⟨p, 𝒱.mpr                hp, rfl⟩
            exact 𝒱.mp                (hV₂_sub hmemV₂)
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_false, 𝒴                  , eV₂]
          rfl
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · intro e he
          have h := hall (mapTriple ι₁ e) (Or.inl ⟨e, he, rfl⟩)
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒴                  ] at h ⊢
          rw [← hval₁ (e.1, e.2.1), ← hval₁ (e.2.1, e.2.2), ← hval₁ (e.1, e.2.2)]
          exact h
        · intro e he
          have h := hall (mapTriple ι₂ e) (Or.inr ⟨e, he, rfl⟩)
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒴                  ] at h ⊢
          rw [← hval₂ (e.1, e.2.1), ← hval₂ (e.2.1, e.2.2), ← hval₂ (e.1, e.2.2)]
          exact h
      · rintro ⟨h1, h2⟩ e (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩)
        · have h := h1 e₀ he₀
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒴                  ] at h ⊢
          rw [hval₁ (e₀.1, e₀.2.1), hval₁ (e₀.2.1, e₀.2.2), hval₁ (e₀.1, e₀.2.2)]
          exact h
        · have h := h2 e₀ he₀
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒴                  ] at h ⊢
          rw [hval₂ (e₀.1, e₀.2.1), hval₂ (e₀.2.1, e₀.2.2), hval₂ (e₀.1, e₀.2.2)]
          exact h
    rw [hfilt_eq, card_filter_restrict_sub (𝓣                   hV₁_sub hV₂_sub) Q₁₂,
      card_filter_disj_prod hV_disj Q₁ Q₂, 𝒸               ]
    have hQ₁ : (𝒞.filter           Q₁).card = extCount (ψ_pq ∘ ι₁) c_S := by
      symm
      exact card_filter_equiv_domain eV₁ _ Q₁ (fun _ => Iff.rfl)
    have hQ₂ : (𝒞.filter           Q₂).card = extCount (ψ_pq ∘ ι₂) c_S := by
      symm
      exact card_filter_equiv_domain eV₂ _ Q₂ (fun _ => Iff.rfl)
    rw [hQ₁, hQ₂]
  have hexp_eq :
      U_S.card + U_Sᶜ.card + U_Sᶜ.card + (U_S'ᶜ \ (V₁ ∪ V₂)).card = k' * k' := by
    have h1 : (V₁ ∪ V₂).card + (U_S'ᶜ \ (V₁ ∪ V₂)).card = U_S'ᶜ.card := by
      rw [add_comm]
      exact 𝓋                                  (𝓣                   hV₁_sub hV₂_sub)
    have h2 : (V₁ ∪ V₂).card = U_Sᶜ.card + U_Sᶜ.card := by
      rw [𝒵                             hV_disj, hV₁_card, hV₂_card]
    have h3 : U_S'.card + U_S'ᶜ.card = k' * k' := by
      have h := 𝓖                          U_S'
      simp only [𝓌                , 𝒸               ] at h
      exact h
    omega
  dsimp only
  unfold validDens
  rw [hmain_count]
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒻.mpr            ht
  have hne1 : (t : ℝ) ^ (U_S'ᶜ \ (V₁ ∪ V₂)).card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  have hne2 : (t : ℝ) ^ U_Sᶜ.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  have hne3 : (t : ℝ) ^ U_S.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  push_cast
  have hpow : (t : ℝ) ^ (k' * k') =
      ((t : ℝ) ^ U_S.card * ((t : ℝ) ^ U_Sᶜ.card * (t : ℝ) ^ U_Sᶜ.card)) *
        (t : ℝ) ^ (U_S'ᶜ \ (V₁ ∪ V₂)).card := by
    rw [← hexp_eq, pow_add, pow_add, pow_add]
    ring
  rw [hpow, mul_div_mul_right _ _ hne1]
  have hsum_div :
      (∑ c_S : ↥U_S → Fin t,
        ((extCount (ψ_pq ∘ ι₁) c_S : ℝ) / (t : ℝ) ^ U_Sᶜ.card) *
        ((extCount (ψ_pq ∘ ι₂) c_S : ℝ) / (t : ℝ) ^ U_Sᶜ.card)) =
      (∑ c_S : ↥U_S → Fin t, (extCount (ψ_pq ∘ ι₁) c_S : ℝ) * (extCount (ψ_pq ∘ ι₂) c_S : ℝ)) /
        ((t : ℝ) ^ U_Sᶜ.card * (t : ℝ) ^ U_Sᶜ.card) := by
    rw [𝓢             ]
    apply 𝒪                rfl
    intro c_S _
    ring
  rw [hsum_div, div_div, mul_comm ((t : ℝ) ^ U_S.card)]

lemma hasDenseCopies_clone_interval {k : ℕ} (H : Triples k)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ k)
    (hH : HasDenseCopies H) :
    HasDenseCopies (cloneInterval H lo hi hlo hhi) := by
  classical
  let len := hi - lo
  let k' := k + len
  intro θ hθ
  obtain ⟨η, hη, hM_H⟩ := hH θ hθ
  let η' : ℝ := η ^ 2 / 2
  have hη' : 0 < η' := by positivity
  let B : ℕ := max 2 (𝓎        (2 / η ^ 2) + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_gt : (2 / η ^ 2 : ℝ) < (B : ℝ) := by
    have h1 : (2 / η ^ 2 : ℝ) ≤ (𝓎        (2 / η ^ 2) : ℝ) := 𝓳           _
    have h2 : 𝓎        (2 / η ^ 2) + 1 ≤ B := le_max_right _ _
    have h3 : (𝓎        (2 / η ^ 2) : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast h2
    linarith
  let N_bad : ℕ := (k - len) + B * len
  refine ⟨η', hη', fun M' => ?_⟩
  obtain ⟨N_ram, hRam⟩ := ramsey_ordered_k k' M' N_bad
  obtain ⟨M, hM⟩ := hM_H N_ram
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ_ram, hψ_ram, hH_dens⟩ := hM t ht A hA
  let P : (Fin k' → Fin N_ram) → Prop := fun φ =>
    η' ≤ validDens A (cloneInterval H lo hi hlo hhi) (ψ_ram ∘ φ)
  rcases hRam P with ⟨ρ, hρ, hgood⟩ | ⟨ρ, hρ, hbad⟩
  · refine ⟨ψ_ram ∘ ρ, hψ_ram.comp hρ, fun φ hφ => ?_⟩
    simpa [P, 𝓮                  ] using hgood φ hφ
  · exfalso
    -- Construct B single embeddings ψ_p and pair embeddings ψ_pq inside Fin N_bad
    let ψ_p : Fin B → Fin k → Fin N_bad := fun p x =>
      if h1 : x.val < lo then ⟨x.val, by omega⟩
      else if h2 : x.val < hi then
        ⟨lo + p.val * len + (x.val - lo), by
          have hp : p.val + 1 ≤ B := 𝓁                 p.isLt
          have hmul : (p.val + 1) * len ≤ B * len := 𝓂                    len hp
          have hexp : (p.val + 1) * len = p.val * len + len := by ring
          omega⟩
      else
        ⟨x.val + (B - 1) * len, by
          have hmul : B * len = (B - 1) * len + len := by
            have hB1 : 1 ≤ B := by omega
            calc B * len = ((B - 1) + 1) * len := by rw [𝓙                  hB1]
              _ = (B - 1) * len + len := by ring
          omega⟩
    have hψ_p_val : ∀ p x, (ψ_p p x).val =
        if x.val < lo then x.val
        else if x.val < hi then lo + p.val * len + (x.val - lo)
        else x.val + (B - 1) * len := by
      intro p x
      dsimp only [ψ_p]
      split_ifs <;> rfl
    have hψ_p_sm : ∀ p : Fin B, StrictMono (ψ_p p) := by
      intro p x y hxy
      change (ψ_p p x).val < (ψ_p p y).val
      rw [hψ_p_val, hψ_p_val]
      have hp : p.val + 1 ≤ B := 𝓁                 p.isLt
      have hmul1 : p.val * len + len ≤ B * len := by
        have h := 𝓂                    len hp
        linarith [show (p.val + 1) * len = p.val * len + len by ring]
      have hmul2 : B * len = (B - 1) * len + len := by
        have hB1 : 1 ≤ B := by omega
        calc B * len = ((B - 1) + 1) * len := by rw [𝓙                  hB1]
          _ = (B - 1) * len + len := by ring
      split_ifs <;> omega
    let ψ_pq : ∀ p q : Fin B, p < q → Fin k' → Fin N_bad := fun p q hpq y =>
      if h1 : y.val < lo then ⟨y.val, by omega⟩
      else if h2 : y.val < hi then
        ⟨lo + p.val * len + (y.val - lo), by
          have hp : p.val + 1 ≤ B := 𝓁                 p.isLt
          have hmul : (p.val + 1) * len ≤ B * len := 𝓂                    len hp
          have hexp : (p.val + 1) * len = p.val * len + len := by ring
          omega⟩
      else if h3 : y.val < hi + len then
        ⟨lo + q.val * len + (y.val - hi), by
          have hq : q.val + 1 ≤ B := 𝓁                 q.isLt
          have hmul : (q.val + 1) * len ≤ B * len := 𝓂                    len hq
          have hexp : (q.val + 1) * len = q.val * len + len := by ring
          omega⟩
      else
        ⟨y.val + (B - 2) * len, by
          have hmul : B * len = (B - 2) * len + 2 * len := by
            calc B * len = ((B - 2) + 2) * len := by rw [𝓙                  hB2]
              _ = (B - 2) * len + 2 * len := by ring
          omega⟩
    have hψ_pq_val : ∀ p q hpq y, (ψ_pq p q hpq y).val =
        if y.val < lo then y.val
        else if y.val < hi then lo + p.val * len + (y.val - lo)
        else if y.val < hi + len then lo + q.val * len + (y.val - hi)
        else y.val + (B - 2) * len := by
      intro p q hpq y
      dsimp only [ψ_pq]
      split_ifs <;> rfl
    have hψ_pq_sm : ∀ (p q : Fin B) (hpq : p < q), StrictMono (ψ_pq p q hpq) := by
      intro p q hpq x y hxy
      change (ψ_pq p q hpq x).val < (ψ_pq p q hpq y).val
      rw [hψ_pq_val p q hpq, hψ_pq_val p q hpq]
      have hpmul : p.val * len + len ≤ q.val * len := by
        have h1 : p.val + 1 ≤ q.val := 𝓁                 hpq
        have h2 := 𝓂                    len h1
        linarith [show (p.val + 1) * len = p.val * len + len by ring]
      have hqmul : q.val * len + len ≤ B * len := by
        have h1 : q.val + 1 ≤ B := 𝓁                 q.isLt
        have h2 := 𝓂                    len h1
        linarith [show (q.val + 1) * len = q.val * len + len by ring]
      have hBmul : B * len = (B - 2) * len + 2 * len := by
        calc B * len = ((B - 2) + 2) * len := by rw [𝓙                  hB2]
          _ = (B - 2) * len + 2 * len := by ring
      split_ifs <;> omega
    have hcomp1 : ∀ (p q : Fin B) (hpq : p < q),
        ψ_pq p q hpq ∘ cloneEmb1 k lo hi hlo hhi = ψ_p p := by
      intro p q hpq
      funext x
      apply Fin.ext
      change (ψ_pq p q hpq (cloneEmb1 k lo hi hlo hhi x)).val = (ψ_p p x).val
      rw [hψ_pq_val p q hpq, hψ_p_val, cloneEmb1_val]
      have hBmul1 : (B - 1) * len = len + (B - 2) * len := by
        have h1 : B - 1 = 1 + (B - 2) := by omega
        rw [h1]; ring
      split_ifs <;> omega
    have hcomp2 : ∀ (p q : Fin B) (hpq : p < q),
        ψ_pq p q hpq ∘ cloneEmb2 k lo hi hlo hhi = ψ_p q := by
      intro p q hpq
      funext x
      apply Fin.ext
      change (ψ_pq p q hpq (cloneEmb2 k lo hi hlo hhi x)).val = (ψ_p q x).val
      rw [hψ_pq_val p q hpq, hψ_p_val, cloneEmb2_val]
      have hBmul1 : (B - 1) * len = len + (B - 2) * len := by
        have h1 : B - 1 = 1 + (B - 2) := by omega
        rw [h1]; ring
      split_ifs <;> omega
    let U_S : Finset (Fin k × Fin k) :=
      𝒞.filter           (fun p => (p.1.val < lo ∨ hi ≤ p.1.val) ∧ (p.2.val < lo ∨ hi ≤ p.2.val))
    let f : Fin B → (↥U_S → Fin t) → ℝ := fun p c_S =>
      ((𝒞.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
        ∀ e ∈ H, tripleValid A (ψ_ram ∘ ρ ∘ ψ_p p) ((splitFun U_S).symm (c_S, c_T)) e)).card : ℝ) /
      ((t : ℝ) ^ U_Sᶜ.card)
    have hf_le1 : ∀ p c_S, f p c_S ≤ 1 := by
      intro p c_S
      dsimp only [f]
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ U_Sᶜ.card := pow_pos (𝒻.mpr            ht) _
      rw [div_le_one ht_pos]
      have hc : (𝒞.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
          ∀ e ∈ H, tripleValid A (ψ_ram ∘ ρ ∘ ψ_p p) ((splitFun U_S).symm (c_S, c_T)) e)).card ≤
          t ^ U_Sᶜ.card := by
        have h := 𝓑                   (𝒞.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
          ∀ e ∈ H, tripleValid A (ψ_ram ∘ ρ ∘ ψ_p p) ((splitFun U_S).symm (c_S, c_T)) e))
        rw [𝓈               , 𝓉               , 𝒸               ] at h
        exact h
      exact_mod_cast hc
    have hf_nn : ∀ p c_S, 0 ≤ f p c_S := fun p c_S => by
      dsimp only [f]; positivity
    have hdens_p : ∀ p : Fin B,
        (∑ c_S : ↥U_S → Fin t, f p c_S) / ((t : ℝ) ^ U_S.card) =
          validDens A H (ψ_ram ∘ ρ ∘ ψ_p p) := by
      intro p
      unfold validDens validCount
      rw [card_filter_split U_S]
      have hcard_sum : U_S.card + U_Sᶜ.card = k * k := by
        have h := 𝓖                          U_S
        simp only [𝓌                , 𝒸               ] at h
        exact h
      rw [← hcard_sum, pow_add, Nat.cast_sum]
      simp only [f, ← 𝓢             , div_div, mul_comm ((t : ℝ) ^ U_S.card)]
    have hmean : (B : ℝ) * η * (t : ℝ) ^ U_S.card ≤
        ∑ c_S : ↥U_S → Fin t, ∑ p : Fin B, f p c_S := by
      rw [𝓜              ]
      have hterm : ∀ p : Fin B, η * (t : ℝ) ^ U_S.card ≤ ∑ c_S : ↥U_S → Fin t, f p c_S := by
        intro p
        have h1 : η ≤ validDens A H (ψ_ram ∘ (ρ ∘ ψ_p p)) := hH_dens (ρ ∘ ψ_p p) (hρ.comp (hψ_p_sm p))
        have h2 : ψ_ram ∘ (ρ ∘ ψ_p p) = ψ_ram ∘ ρ ∘ ψ_p p := rfl
        rw [h2, ← hdens_p p] at h1
        have ht_pos : (0 : ℝ) < (t : ℝ) ^ U_S.card := pow_pos (𝒻.mpr            ht) _
        exact (le_div_iff₀ ht_pos).mp h1
      calc (B : ℝ) * η * (t : ℝ) ^ U_S.card
          = ∑ _p : Fin B, η * (t : ℝ) ^ U_S.card := by
            rw [𝒹               , 𝒿               , 𝒸               , nsmul_eq_mul]; ring
        _ ≤ ∑ p : Fin B, ∑ c_S : ↥U_S → Fin t, f p c_S :=
            𝒾                 (fun p _ => hterm p)
    have hCS : ((B : ℝ) * η * (t : ℝ) ^ U_S.card) ^ 2 ≤
        ((t : ℝ) ^ U_S.card) * ∑ c_S : ↥U_S → Fin t, (∑ p : Fin B, f p c_S) ^ 2 := by
      have hcard : ((𝒞           : Finset (↥U_S → Fin t)).card : ℝ) = (t : ℝ) ^ U_S.card := by
        rw [𝒿               , 𝓈               , 𝓉               , 𝒸               , 𝓯           ]
      have hsq := sq_sum_le_card_mul_sum_sq (𝒞           : Finset (↥U_S → Fin t))
        (fun c_S => ∑ p : Fin B, f p c_S)
      rw [hcard] at hsq
      have hnn : 0 ≤ (B : ℝ) * η * (t : ℝ) ^ U_S.card := by positivity
      exact (pow_le_pow_left₀ hnn hmean 2).trans hsq
    let Slt := (𝒞           ×ˢ 𝒞           : Finset (Fin B × Fin B)).filter (fun r => r.1 < r.2)
    have hexp_sum :
        ∑ c_S : ↥U_S → Fin t, (∑ p : Fin B, f p c_S) ^ 2 ≤
          (B : ℝ) * (t : ℝ) ^ U_S.card +
          2 * ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S := by
      have h1 : ∀ c_S : ↥U_S → Fin t,
          (∑ p : Fin B, f p c_S) ^ 2 ≤
            (B : ℝ) + 2 * ∑ q ∈ Slt, f q.1 c_S * f q.2 c_S := by
        intro c_S
        rw [sq_sum_fin B (fun p => f p c_S)]
        have hdiag : ∑ p : Fin B, (f p c_S) ^ 2 ≤ (B : ℝ) := by
          calc ∑ p : Fin B, (f p c_S) ^ 2
              ≤ ∑ _p : Fin B, (1 : ℝ) := by
                apply 𝒾                
                intro p _
                have hle := hf_le1 p c_S
                have hnn := hf_nn p c_S
                nlinarith
            _ = (B : ℝ) := by simp
        linarith
      calc ∑ c_S : ↥U_S → Fin t, (∑ p : Fin B, f p c_S) ^ 2
          ≤ ∑ c_S : ↥U_S → Fin t, ((B : ℝ) + 2 * ∑ q ∈ Slt, f q.1 c_S * f q.2 c_S) :=
            𝒾                 (fun c_S _ => h1 c_S)
        _ = (∑ _c_S : ↥U_S → Fin t, (B : ℝ)) +
            2 * ∑ c_S : ↥U_S → Fin t, ∑ q ∈ Slt, f q.1 c_S * f q.2 c_S := by
            rw [𝓭                     , ← 𝓬             ]
        _ = (B : ℝ) * (t : ℝ) ^ U_S.card +
            2 * ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S := by
            rw [𝒹               , 𝒿               , 𝓈               , 𝓉               ,
              𝒸               , nsmul_eq_mul, 𝓯           , mul_comm ((t : ℝ) ^ U_S.card)]
            congr 2
            exact 𝓜              
    have hbad_pair : ∀ q ∈ Slt,
        ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S < η' * (t : ℝ) ^ U_S.card := by
      intro q hq
      have hlt : q.1 < q.2 := (𝒜.mp                 hq).2
      have hnot := hbad (ψ_pq q.1 q.2 hlt) (hψ_pq_sm q.1 q.2 hlt)
      dsimp only [P] at hnot
      push Not at hnot
      have hfac := clone_validDens_factor hlo hhi ht A H (ψ_ram ∘ (ρ ∘ ψ_pq q.1 q.2 hlt))
      have hc1 : (ψ_ram ∘ (ρ ∘ ψ_pq q.1 q.2 hlt)) ∘ cloneEmb1 k lo hi hlo hhi =
          ψ_ram ∘ ρ ∘ ψ_p q.1 := by
        change ψ_ram ∘ ρ ∘ (ψ_pq q.1 q.2 hlt ∘ cloneEmb1 k lo hi hlo hhi) = ψ_ram ∘ ρ ∘ ψ_p q.1
        rw [hcomp1 q.1 q.2 hlt]
      have hc2 : (ψ_ram ∘ (ρ ∘ ψ_pq q.1 q.2 hlt)) ∘ cloneEmb2 k lo hi hlo hhi =
          ψ_ram ∘ ρ ∘ ψ_p q.2 := by
        change ψ_ram ∘ ρ ∘ (ψ_pq q.1 q.2 hlt ∘ cloneEmb2 k lo hi hlo hhi) = ψ_ram ∘ ρ ∘ ψ_p q.2
        rw [hcomp2 q.1 q.2 hlt]
      dsimp only at hfac
      rw [hc1, hc2] at hfac
      rw [hfac] at hnot
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ U_S.card := pow_pos (𝒻.mpr            ht) _
      exact (div_lt_iff₀ ht_pos).mp hnot
    have hSlt_ne : Slt.Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [Slt]
    have hsum_bad :
        ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S <
          (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card) := by
      calc ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S
          < ∑ _q ∈ Slt, η' * (t : ℝ) ^ U_S.card := 𝓨                             hSlt_ne hbad_pair
        _ = (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card) := by
            rw [𝒹               , nsmul_eq_mul]
    have htU_pos : (0 : ℝ) < (t : ℝ) ^ U_S.card := pow_pos (𝒻.mpr            ht) _
    have hcomb : (B : ℝ) ^ 2 * η ^ 2 * (t : ℝ) ^ U_S.card <
        (B : ℝ) * (t : ℝ) ^ U_S.card + 2 * (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card) := by
      have h1 : ((B : ℝ) * η * (t : ℝ) ^ U_S.card) ^ 2 <
          ((t : ℝ) ^ U_S.card) *
            ((B : ℝ) * (t : ℝ) ^ U_S.card + 2 * (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card)) := by
        apply lt_of_le_of_lt hCS
        apply mul_lt_mul_of_pos_left _ htU_pos
        linarith
      have h2 : ((B : ℝ) * η * (t : ℝ) ^ U_S.card) ^ 2 =
          ((t : ℝ) ^ U_S.card) * ((B : ℝ) ^ 2 * η ^ 2 * (t : ℝ) ^ U_S.card) := by ring
      rw [h2] at h1
      exact lt_of_mul_lt_mul_left h1 htU_pos.le
    have hdiv : (B : ℝ) ^ 2 * η ^ 2 < (B : ℝ) + 2 * (Slt.card : ℝ) * η' := by
      have h1 : ((B : ℝ) ^ 2 * η ^ 2) * (t : ℝ) ^ U_S.card <
          ((B : ℝ) + 2 * (Slt.card : ℝ) * η') * (t : ℝ) ^ U_S.card := by
        linarith
      exact lt_of_mul_lt_mul_right h1 htU_pos.le
    have hSlt_card : 2 * (Slt.card : ℝ) ≤ (B : ℝ) ^ 2 := by
      have h := card_pairs_lt_fin B
      have hr : (2 : ℝ) * (Slt.card : ℝ) + (B : ℝ) = (B : ℝ) * (B : ℝ) := by exact_mod_cast h
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := 𝓓               B
      nlinarith
    have hfinal : (B : ℝ) ^ 2 * (η ^ 2 / 2) < (B : ℝ) := by
      have hη'_eq : η' = η ^ 2 / 2 := rfl
      have h1 : 2 * (Slt.card : ℝ) * η' ≤ (B : ℝ) ^ 2 * (η ^ 2 / 2) := by
        rw [hη'_eq]
        exact mul_le_mul_of_nonneg_right hSlt_card (by positivity)
      linarith
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hB_lt : (B : ℝ) * (η ^ 2 / 2) < 1 := by
      have h1 : (B : ℝ) * ((B : ℝ) * (η ^ 2 / 2)) < (B : ℝ) * 1 := by linarith
      exact lt_of_mul_lt_mul_left h1 hB_pos.le
    have hcontra : 1 < (B : ℝ) * (η ^ 2 / 2) := by
      have hη2 : 0 < η ^ 2 := pow_pos hη 2
      have h1 := (div_lt_iff₀ hη2).mp hB_gt
      linarith
    linarith

/-!
### Section 4: Constructing the universal 3-partite link K3m and multi-left Um
-/

def K3m (m : ℕ) : Triples (3 * m + 1) :=
  𝒞.filter           (fun e : Fin (3 * m + 1) × Fin (3 * m + 1) × Fin (3 * m + 1) =>
    e.1.val = 0 ∧ 0 < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
    (e.2.1.val - 1) % 3 < (e.2.2.val - 1) % 3)

lemma K3m_one_eq_H0 : K3m 1 = H0 := by
  decide

lemma hasDenseCopies_K3m : ∀ m : ℕ, 1 ≤ m → HasDenseCopies (K3m m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [K3m_one_eq_H0]
      exact hasDenseCopies_H0
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hPrev : HasDenseCopies (K3m m) := ih hm1
      -- Step A: clone the last vertex 3*m (lo = 3*m, hi = 3*m + 1)
      have hloA : 3 * m ≤ 3 * m + 1 := by omega
      have hhiA : 3 * m + 1 ≤ 3 * m + 1 := le_rfl
      let HA := cloneInterval (K3m m) (3 * m) (3 * m + 1) hloA hhiA
      have hHA : HasDenseCopies HA :=
        hasDenseCopies_clone_interval (K3m m) (3 * m) (3 * m + 1) hloA hhiA hPrev
      -- Step B: clone [3*m - 1, 3*m + 1) inside HA, then restrict to 3*m + 3
      have hloB : 3 * m - 1 ≤ 3 * m + 1 := by omega
      have hhiB : 3 * m + 1 ≤ 3 * m + 1 + (3 * m + 1 - 3 * m) := by omega
      let HB_raw := cloneInterval HA (3 * m - 1) (3 * m + 1) hloB hhiB
      have hHB_raw : HasDenseCopies HB_raw :=
        hasDenseCopies_clone_interval HA (3 * m - 1) (3 * m + 1) hloB hhiB hHA
      let roleB : ℕ → ℕ := fun x =>
        if x ≤ 3 * m then (x - 1) % 3
        else if x = 3 * m + 1 then 1
        else 2
      let HB : Triples (3 * m + 3) :=
        𝒞.filter           (fun e : Fin (3 * m + 3) × Fin (3 * m + 3) × Fin (3 * m + 3) =>
          e.1.val = 0 ∧ 0 < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
          roleB e.2.1.val < roleB e.2.2.val)
      let fB : Fin (3 * m + 3) →
          Fin ((3 * m + 1 + (3 * m + 1 - 3 * m)) + ((3 * m + 1) - (3 * m - 1))) := fun x =>
        if h : x.val < 3 * m + 2 then ⟨x.val, by omega⟩
        else ⟨x.val + 1, by omega⟩
      have hfB_val : ∀ x, (fB x).val = if x.val < 3 * m + 2 then x.val else x.val + 1 := by
        intro x; dsimp only [fB]; split_ifs <;> rfl
      have hfB_sm : StrictMono fB := by
        intro x y hxy
        change (fB x).val < (fB y).val
        rw [hfB_val, hfB_val]
        split_ifs <;> omega
      have hHB_sub : HB.image (mapTriple fB) ⊆ HB_raw := by
        intro e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        rcases e₀ with ⟨a, b, c⟩
        simp only [HB, 𝒜                , 𝒩              , true_and] at he₀
        rcases he₀ with ⟨ha0, hbpos, hbc, hrole⟩
        dsimp only [HB_raw, cloneInterval]
        by_cases hc_le : c.val ≤ 3 * m
        · apply 𝒦                    
          refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩), ?_, ?_⟩
          · dsimp only [HA, cloneInterval]
            apply 𝒦                    
            refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩), ?_, ?_⟩
            · simp only [K3m, 𝒜                , 𝒩              , true_and]
              have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
              have hrc : roleB c.val = (c.val - 1) % 3 := by dsimp only [roleB]; split_ifs; omega
              omega
            · simp only [mapTriple, Prod.mk.injEq]
              refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                (rw [cloneEmb1_val]; dsimp only; split_ifs <;> omega)
          · simp only [mapTriple, Prod.mk.injEq]
            refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
              (rw [cloneEmb1_val, hfB_val]; dsimp only; split_ifs <;> omega)
        · by_cases hc1 : c.val = 3 * m + 1
          · have hrb0 : (b.val - 1) % 3 = 0 := by
              have hrc : roleB c.val = 1 := by dsimp only [roleB]; split_ifs; omega
              have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
              omega
            have hble : b.val ≤ 3 * m - 2 := by omega
            apply 𝒥                     
            refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m - 1, by omega⟩), ?_, ?_⟩
            · dsimp only [HA, cloneInterval]
              apply 𝒦                    
              refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m - 1, by omega⟩), ?_, ?_⟩
              · simp only [K3m, 𝒜                , 𝒩              , true_and]
                have hmod : (3 * m - 1 - 1) % 3 = 1 := by omega
                omega
              · simp only [mapTriple, Prod.mk.injEq]
                refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                  (rw [cloneEmb1_val]; dsimp only; split_ifs <;> omega)
            · simp only [mapTriple, Prod.mk.injEq]
              refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                (rw [cloneEmb2_val, hfB_val]; dsimp only; split_ifs <;> omega)
          · have hc2 : c.val = 3 * m + 2 := by omega
            by_cases hb1 : b.val = 3 * m + 1
            · apply 𝒥                     
              refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨3 * m - 1, by omega⟩, ⟨3 * m + 1, by omega⟩), ?_, ?_⟩
              · dsimp only [HA, cloneInterval]
                apply 𝒥                     
                refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨3 * m - 1, by omega⟩, ⟨3 * m, by omega⟩), ?_, ?_⟩
                · simp only [K3m, 𝒜                , 𝒩              , true_and]
                  omega
                · simp only [mapTriple, Prod.mk.injEq]
                  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                    (rw [cloneEmb2_val]; dsimp only; split_ifs <;> omega)
              · simp only [mapTriple, Prod.mk.injEq]
                refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                  (rw [cloneEmb2_val, hfB_val]; dsimp only; split_ifs <;> omega)
            · have hblt : b.val < 3 * m := by
                have hrc : roleB c.val = 2 := by dsimp only [roleB]; split_ifs; omega
                have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
                omega
              apply 𝒦                    
              refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m + 1, by omega⟩), ?_, ?_⟩
              · dsimp only [HA, cloneInterval]
                apply 𝒥                     
                refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m, by omega⟩), ?_, ?_⟩
                · simp only [K3m, 𝒜                , 𝒩              , true_and]
                  have hrc : roleB c.val = 2 := by dsimp only [roleB]; split_ifs; omega
                  have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
                  omega
                · simp only [mapTriple, Prod.mk.injEq]
                  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                    (rw [cloneEmb2_val]; dsimp only; split_ifs <;> omega)
              · simp only [mapTriple, Prod.mk.injEq]
                refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                  (rw [cloneEmb1_val, hfB_val]; dsimp only; split_ifs <;> omega)
      have hHB : HasDenseCopies HB := hasDenseCopies_restrict fB hfB_sm hHB_sub hHB_raw
      -- Step C: clone [1, 3*m + 1) inside HB (size 3*m + 3 -> 6*m + 3), then restrict to K3m (m + 1)
      have hloC : 1 ≤ 3 * m + 1 := by omega
      have hhiC : 3 * m + 1 ≤ 3 * m + 3 := by omega
      let HC_raw := cloneInterval HB 1 (3 * m + 1) hloC hhiC
      have hHC_raw : HasDenseCopies HC_raw :=
        hasDenseCopies_clone_interval HB 1 (3 * m + 1) hloC hhiC hHB
      let fC : Fin (3 * (m + 1) + 1) → Fin ((3 * m + 3) + ((3 * m + 1) - 1)) := fun x =>
        if h : x.val ≤ 3 * m + 1 then ⟨x.val, by omega⟩
        else ⟨x.val + (3 * m - 1), by omega⟩
      have hfC_val : ∀ x, (fC x).val = if x.val ≤ 3 * m + 1 then x.val else x.val + (3 * m - 1) := by
        intro x; dsimp only [fC]; split_ifs <;> rfl
      have hfC_sm : StrictMono fC := by
        intro x y hxy
        change (fC x).val < (fC y).val
        rw [hfC_val, hfC_val]
        split_ifs <;> omega
      have hHC_sub : (K3m (m + 1)).image (mapTriple fC) ⊆ HC_raw := by
        intro e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        rcases e₀ with ⟨a, b, c⟩
        simp only [K3m, 𝒜                , 𝒩              , true_and] at he₀
        rcases he₀ with ⟨ha0, hbpos, hbc, hmod⟩
        dsimp only [HC_raw, cloneInterval]
        by_cases hb_new : b.val = 3 * m + 1
        · apply 𝒥                     
          refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨c.val - 1, by omega⟩), ?_, ?_⟩
          · simp only [HB, 𝒜                , 𝒩              , true_and]
            refine ⟨by omega, by omega, ?_⟩
            dsimp only [roleB]
            split_ifs <;> omega
          · simp only [mapTriple, Prod.mk.injEq]
            refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
              (rw [cloneEmb2_val, hfC_val]; dsimp only; split_ifs <;> omega)
        · have hc_ne : c.val ≠ 3 * m + 1 := by omega
          let b' : Fin (3 * m + 3) :=
            if h : b.val ≤ 3 * m then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
          let c' : Fin (3 * m + 3) :=
            if h : c.val ≤ 3 * m then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩
          have hb'_val : b'.val = if b.val ≤ 3 * m then b.val else b.val - 1 := by
            dsimp only [b']; split_ifs <;> rfl
          have hc'_val : c'.val = if c.val ≤ 3 * m then c.val else c.val - 1 := by
            dsimp only [c']; split_ifs <;> rfl
          apply 𝒦                    
          refine 𝒢.mpr                ⟨(⟨0, by omega⟩, b', c'), ?_, ?_⟩
          · simp only [HB, 𝒜                , 𝒩              , true_and]
            refine ⟨?_, ?_, ?_⟩
            · rw [hb'_val]; split_ifs <;> omega
            · rw [hb'_val, hc'_val]; split_ifs <;> omega
            · dsimp only [roleB]; rw [hb'_val, hc'_val]; split_ifs <;> omega
          · simp only [mapTriple, Prod.mk.injEq]
            refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
            · rw [cloneEmb1_val, hfC_val]; dsimp only; split_ifs <;> omega
            · rw [cloneEmb1_val, hfC_val, hb'_val]; split_ifs <;> omega
            · rw [cloneEmb1_val, hfC_val, hc'_val]; split_ifs <;> omega
      exact hasDenseCopies_restrict fC hfC_sm hHC_sub hHC_raw

def roleW (s x : ℕ) : ℕ :=
  if x = 0 then 3
  else if x ≤ 4 * s then (x - 1) % 4
  else (x - 4 * s - 1) % 3

def Wm (m s : ℕ) : Triples (1 + 3 * m + s) :=
  𝒞.filter           (fun e : Fin (1 + 3 * m + s) × Fin (1 + 3 * m + s) × Fin (1 + 3 * m + s) =>
    roleW s e.1.val = 3 ∧
    e.1.val < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
    roleW s e.2.1.val < roleW s e.2.2.val ∧ roleW s e.2.2.val < 3)

lemma hasDenseCopies_Wm (m : ℕ) (hm : 1 ≤ m) :
    ∀ s : ℕ, s ≤ m → HasDenseCopies (Wm m s) := by
  intro s hs
  induction s with
  | zero =>
    let e0 : Fin (1 + 3 * m + 0) → Fin (3 * m + 1) := fun x => ⟨x.val, by omega⟩
    have he0_sm : StrictMono e0 := fun x y hxy => hxy
    have hsub : (Wm m 0).image (mapTriple e0) ⊆ K3m m := by
      intro e he
      rcases 𝒢.mp                he with ⟨⟨a, b, c⟩, hmem, rfl⟩
      unfold Wm at hmem
      rw [𝒜                ] at hmem
      have hmem' := hmem.2
      dsimp only [roleW] at hmem'
      unfold K3m
      rw [𝒜                ]
      refine ⟨𝒩               _, ?_⟩
      dsimp only [mapTriple, e0]
      split_ifs at hmem' <;> omega
    exact hasDenseCopies_restrict e0 he0_sm hsub (hasDenseCopies_K3m m hm)
  | succ s ih =>
    have hs_lt : s < m := by omega
    have hPrev : HasDenseCopies (Wm m s) := ih (by omega)
    have hlo : 0 ≤ 4 * s + 4 := 𝓼           _
    have hhi : 4 * s + 4 ≤ 1 + 3 * m + s := by omega
    let W_raw := cloneInterval (Wm m s) 0 (4 * s + 4) hlo hhi
    have hW_raw : HasDenseCopies W_raw :=
      hasDenseCopies_clone_interval (Wm m s) 0 (4 * s + 4) hlo hhi hPrev
    let fS : Fin (1 + 3 * m + (s + 1)) → Fin ((1 + 3 * m + s) + (4 * s + 4 - 0)) := fun x =>
      if h : x.val ≤ 4 * s + 4 then ⟨x.val, by omega⟩
      else ⟨x.val + (4 * s + 3), by omega⟩
    have hfS_val : ∀ x, (fS x).val = if x.val ≤ 4 * s + 4 then x.val else x.val + (4 * s + 3) := by
      intro x; dsimp only [fS]; split_ifs <;> rfl
    have hfS_sm : StrictMono fS := by
      intro x y hxy
      change (fS x).val < (fS y).val
      rw [hfS_val, hfS_val]
      split_ifs <;> omega
    have hW_sub : (Wm m (s + 1)).image (mapTriple fS) ⊆ W_raw := by
      intro e he
      rcases 𝒢.mp                he with ⟨⟨a, b, c⟩, hmem, rfl⟩
      unfold Wm at hmem
      rw [𝒜                ] at hmem
      have hmem2 := hmem.2
      dsimp only at hmem2
      rcases hmem2 with ⟨ha3, hab, hbc, hrbc, hrc3⟩
      dsimp only [W_raw, cloneInterval]
      have hb_ne : b.val ≠ 4 * s + 4 := by
        intro heq
        have hr : roleW (s + 1) b.val = 3 := by dsimp only [roleW]; rw [heq]; split_ifs <;> omega
        omega
      have hc_ne : c.val ≠ 4 * s + 4 := by
        intro heq
        have hr : roleW (s + 1) c.val = 3 := by dsimp only [roleW]; rw [heq]; split_ifs <;> omega
        omega
      by_cases ha_new : a.val = 4 * s + 4
      · apply 𝒥                     
        refine 𝒢.mpr               
          ⟨(⟨0, by omega⟩, ⟨b.val - 1, by omega⟩, ⟨c.val - 1, by omega⟩), ?_, ?_⟩
        · unfold Wm
          rw [𝒜                ]
          refine ⟨𝒩               _, ?_⟩
          dsimp only
          refine ⟨by dsimp only [roleW]; simp, by omega, by omega, ?_, ?_⟩
          · dsimp only [roleW] at hrbc hrc3 ⊢; split_ifs at hrbc hrc3 ⊢ <;> omega
          · dsimp only [roleW] at hrc3 ⊢; split_ifs at hrc3 ⊢ <;> omega
        · simp only [mapTriple, Prod.mk.injEq]
          refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
            (rw [cloneEmb2_val, hfS_val]; dsimp only; split_ifs <;> omega)
      · have ha_lt : a.val < 4 * s + 4 := by
          dsimp only [roleW] at ha3
          split_ifs at ha3 <;> omega
        let b' : Fin (1 + 3 * m + s) :=
          if h : b.val < 4 * s + 4 then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
        let c' : Fin (1 + 3 * m + s) :=
          if h : c.val < 4 * s + 4 then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩
        have hb'_val : b'.val = if b.val < 4 * s + 4 then b.val else b.val - 1 := by
          dsimp only [b']; split_ifs <;> rfl
        have hc'_val : c'.val = if c.val < 4 * s + 4 then c.val else c.val - 1 := by
          dsimp only [c']; split_ifs <;> rfl
        have hr_a : roleW s a.val = 3 := by
          dsimp only [roleW] at ha3 ⊢
          split_ifs at ha3 ⊢ <;> omega
        have hr_b : roleW s b'.val = roleW (s + 1) b.val := by
          dsimp only [roleW]; rw [hb'_val]; split_ifs <;> omega
        have hr_c : roleW s c'.val = roleW (s + 1) c.val := by
          dsimp only [roleW]; rw [hc'_val]; split_ifs <;> omega
        apply 𝒦                    
        refine 𝒢.mpr                ⟨(⟨a.val, by omega⟩, b', c'), ?_, ?_⟩
        · unfold Wm
          rw [𝒜                ]
          refine ⟨𝒩               _, ?_⟩
          dsimp only
          refine ⟨hr_a, ?_, ?_, ?_, ?_⟩
          · rw [hb'_val]; split_ifs <;> omega
          · rw [hb'_val, hc'_val]; split_ifs <;> omega
          · rw [hr_b, hr_c]; exact hrbc
          · rw [hr_c]; exact hrc3
        · simp only [mapTriple, Prod.mk.injEq]
          refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
          · rw [cloneEmb1_val, hfS_val]; dsimp only; split_ifs <;> omega
          · rw [cloneEmb1_val, hfS_val, hb'_val]; split_ifs <;> omega
          · rw [cloneEmb1_val, hfS_val, hc'_val]; split_ifs <;> omega
    exact hasDenseCopies_restrict fS hfS_sm hW_sub hW_raw

def Um (m : ℕ) : Triples (4 * m) :=
  𝒞.filter           (fun e : Fin (4 * m) × Fin (4 * m) × Fin (4 * m) =>
    e.1.val % 4 = 3 ∧
    e.1.val < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
    e.2.1.val % 4 < e.2.2.val % 4 ∧ e.2.2.val % 4 < 3)

lemma hasDenseCopies_Um (m : ℕ) (hm : 1 ≤ m) : HasDenseCopies (Um m) := by
  let f : Fin (4 * m) → Fin (1 + 3 * m + m) := fun x => ⟨x.val + 1, by omega⟩
  have hf : StrictMono f := fun x y hxy => 𝓴                    hxy 1
  have hsub : (Um m).image (mapTriple f) ⊆ Wm m m := by
    intro e he
    rcases 𝒢.mp                he with ⟨⟨a, b, c⟩, hmem, rfl⟩
    unfold Um at hmem
    rw [𝒜                ] at hmem
    rcases hmem.2 with ⟨ha3, hab, hbc, hrbc, hrc3⟩
    dsimp only at ha3 hab hbc hrbc hrc3
    unfold Wm
    rw [𝒜                ]
    refine ⟨𝒩               _, ?_⟩
    dsimp only [mapTriple, f, roleW]
    have ha0 : a.val + 1 ≠ 0 := by omega
    have haM : a.val + 1 ≤ 4 * m := by omega
    have hb0 : b.val + 1 ≠ 0 := by omega
    have hbM : b.val + 1 ≤ 4 * m := by omega
    have hc0 : c.val + 1 ≠ 0 := by omega
    have hcM : c.val + 1 ≤ 4 * m := by omega
    simp only [ha0, haM, hb0, hbM, hc0, hcM, ite_false, ite_true]
    omega
  exact hasDenseCopies_restrict f hf hsub (hasDenseCopies_Wm m hm m le_rfl)

/-!
### Section 5: Diagonal Matrix Lemma (greedy disjoint-mass deletion)
-/

lemma card_pairs_lt_finset {α : Type*} [LinearOrder α] (I : Finset α) :
    2 * ((I ×ˢ I).filter (fun r : α × α => r.1 < r.2)).card + I.card = I.card * I.card := by
  let Slt := (I ×ˢ I).filter (fun r : α × α => r.1 < r.2)
  let Sgt := (I ×ˢ I).filter (fun r : α × α => r.2 < r.1)
  let Seq := (I ×ˢ I).filter (fun r : α × α => r.1 = r.2)
  have hpart : I ×ˢ I = Seq ∪ (Slt ∪ Sgt) := by
    ext ⟨a, b⟩
    simp only [Seq, Slt, Sgt, 𝒳               , 𝒜                , 𝒰                 ]
    constructor
    · intro hab
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inr (Or.inl ⟨hab, h⟩)
      · exact Or.inl ⟨hab, h⟩
      · exact Or.inr (Or.inr ⟨hab, h⟩)
    · rintro (⟨hab, _⟩ | ⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
  have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [𝒷                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Seq, Slt, Sgt, 𝒳               , 𝒜                ] at h1 h2
    rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · rw [h1.2] at hlt; exact lt_irrefl _ hlt
    · rw [h1.2] at hgt; exact lt_irrefl _ hgt
  have hd2 : Disjoint Slt Sgt := by
    rw [𝒷                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Slt, Sgt, 𝒜                ] at h1 h2
    exact lt_asymm h1.2 h2.2
  have htot : (I ×ˢ I).card = I.card * I.card := 𝓥                   I I
  have hseq : Seq.card = I.card := by
    have hmap : Seq = I.image (fun p : α => (p, p)) := by
      ext ⟨a, b⟩
      simp only [Seq, 𝒜                , 𝒰                 , 𝒢               , Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨p, hp, rfl, rfl⟩; exact ⟨⟨hp, hp⟩, rfl⟩
    rw [hmap, 𝒯                              _ (fun a b h => (Prod.mk.inj h).1)]
  have hsgt : Sgt.card = Slt.card := by
    have hmap : Sgt = Slt.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Sgt, Slt, 𝒜                , 𝒰                 , 𝒢               , Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨b, a, ⟨⟨hb, ha⟩, h⟩, rfl, rfl⟩
      · rintro ⟨c, d, ⟨⟨hc, hd⟩, h⟩, rfl, rfl⟩; exact ⟨⟨hd, hc⟩, h⟩
    rw [hmap, 𝒯                              _ Prod.swap_injective]
  rw [hpart, 𝒵                             hd1, 𝒵                             hd2,
    hseq, hsgt] at htot
  change 2 * Slt.card + I.card = I.card * I.card
  omega

lemma sum_filter_pair_eq {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
    [Fintype Y₁] [DecidableEq Y₁]
    (G : Finset (Y₀ × Y₁)) (A : Finset Y₀) (B : Finset Y₁) (Z : Finset Y₁) :
    (∑ y₀ : Y₀,
      if y₀ ∈ A then ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B)).card : ℝ) else 0) =
    ((G.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B)).card : ℝ) := by
  have hnat :
      (∑ y₀ : Y₀,
        if y₀ ∈ A then (Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B)).card else 0) =
      (G.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B)).card := by
    have h1 : ∀ y₀ : Y₀,
        (if y₀ ∈ A then (Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B)).card else 0) =
        ∑ y₁ : Y₁, if (y₀, y₁) ∈ G ∧ y₀ ∈ A ∧ y₁ ∈ Z ∧ y₁ ∈ B then 1 else 0 := by
      intro y₀
      by_cases hy₀ : y₀ ∈ A
      · simp only [hy₀, ite_true, true_and, 𝒲                 ]
        rw [← 𝔅                ]
        have hsum : (∑ y₁ ∈ 𝒞          , if (y₀, y₁) ∈ G ∧ y₁ ∈ Z ∧ y₁ ∈ B then (1 : ℕ) else 0) =
            (𝒞.filter           (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ Z ∧ y₁ ∈ B)).card := by
          rw [𝒲                 ]
        rw [hsum]
        have hfeq : Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B) =
            𝒞.filter           (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ Z ∧ y₁ ∈ B) := by
          ext y₁
          simp only [𝒜                , 𝒩              , true_and]
          tauto
        rw [hfeq, 𝒹               , smul_eq_mul, mul_one]
      · simp [hy₀]
    simp_rw [h1]
    rw [← 𝓛                     ]
    have h2 : (∑ p : Y₀ × Y₁, if p ∈ G ∧ p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B then (1 : ℕ) else 0) =
        (𝒞.filter           (fun p : Y₀ × Y₁ => p ∈ G ∧ p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B)).card := by
      rw [𝒲                 ]
    rw [h2]
    congr 1
    ext p
    simp only [𝒜                , 𝒩              , true_and]
  exact_mod_cast hnat

lemma exists_ge_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (hsum : (𝒬            α : ℝ) * c ≤ ∑ a : α, f a) :
    ∃ a : α, c ≤ f a := by
  by_contra h
  push Not at h
  have hlt : ∑ a : α, f a < ∑ _a : α, c :=
    𝓨                             𝓾                    (fun a _ => h a)
  rw [𝒹               , 𝒿               , nsmul_eq_mul] at hlt
  linarith

set_option maxHeartbeats 600000 in
lemma diagonal_matrix_finset {α : ℝ} (hα : 0 < α) (_hα1 : α ≤ 1) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
        [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₀] [Nonempty Y₁]
        (G : Finset (Y₀ × Y₁)) (R₀ : Fin K → Finset Y₀) (R₁ : Fin K → Finset Y₁),
        (∀ u₁ u₂ : Fin K, u₁ < u₂ →
          α * (𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ) ≤
            ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ R₁ u₂)).card : ℝ)) →
        ∃ u : Fin K,
          δ * (𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ) ≤
            ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)).card : ℝ) := by
  let steps : ℕ := 𝓎        (16 / α) + 1
  have hsteps_pos : 0 < steps := 𝓗            _
  have hsteps_gt : (16 / α : ℝ) < (steps : ℝ) := by
    have h1 : (16 / α : ℝ) ≤ (𝓎        (16 / α) : ℝ) := 𝓳           _
    have h2 : (𝓎        (16 / α) : ℝ) + 1 = (steps : ℝ) := by
      dsimp only [steps]; push_cast; rfl
    linarith
  let δ : ℝ := α ^ 3 / (4096 * (steps : ℝ))
  have hδ : 0 < δ := by positivity
  let factor : ℕ := 𝓎        (32 / α) + 1
  have hfactor_pos : 0 < factor := 𝓗            _
  have hfactor_gt : (32 / α : ℝ) < (factor : ℝ) := by
    have h1 : (32 / α : ℝ) ≤ (𝓎        (32 / α) : ℝ) := 𝓳           _
    have h2 : (𝓎        (32 / α) : ℝ) + 1 = (factor : ℝ) := by
      dsimp only [factor]; push_cast; rfl
    linarith
  let K : ℕ := 4 * factor ^ steps
  refine ⟨K, δ, hδ, ?_⟩
  intro Y₀ Y₁ _ _ _ _ _ _ G R₀ R₁ hOff
  let n₀ : ℝ := (𝒬            Y₀ : ℝ)
  let n₁ : ℝ := (𝒬            Y₁ : ℝ)
  have hn₀ : 0 < n₀ := 𝒻.mpr            𝓚               
  have hn₁ : 0 < n₁ := 𝒻.mpr            𝓚               
  by_contra hNoDiag
  push Not at hNoDiag
  have hstep_drop : ∀ r : ℕ, r ≤ steps →
      ∃ (I : Finset (Fin K)) (Z : Finset Y₁),
        4 * factor ^ (steps - r) ≤ I.card ∧
        (Z.card : ℝ) ≤ (1 - (r : ℝ) * (α / 16)) * n₁ ∧
        ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ < u₂ →
          (α - (r : ℝ) * (96 * δ / α ^ 2)) * n₀ * n₁ ≤
            ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u₂)).card : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨𝒞          , 𝒞          , ?_, ?_, ?_⟩
      · simp [K]
      · simp [n₁]
      · intro u₁ _ u₂ _ hlt
        simp only [Nat.cast_zero, zero_mul, sub_zero, 𝒩              , true_and]
        exact hOff u₁ u₂ hlt
    | succ r ih =>
      intro hr_le
      obtain ⟨I, Z, hIcard, hZcard, hIoff⟩ := ih (by omega)
      have hpow_ge : 1 ≤ factor ^ (steps - r) := Nat.one_le_pow _ _ hfactor_pos
      have hN4 : 4 ≤ I.card := by
        have h1 : 4 * 1 ≤ 4 * factor ^ (steps - r) := 𝓅                   4 hpow_ge
        omega
      let N : ℝ := (I.card : ℝ)
      have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < I.card by omega)
      let Pairs := (I ×ˢ I).filter (fun q : Fin K × Fin K => q.1 < q.2)
      have hPairs_id : 2 * Pairs.card + I.card = I.card * I.card := card_pairs_lt_finset I
      have hN2_le_3P : N ^ 2 ≤ 3 * (Pairs.card : ℝ) := by
        have hid : 2 * (Pairs.card : ℝ) + N = N * N := by dsimp only [N]; exact_mod_cast hPairs_id
        have hN4r : (4 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN4
        nlinarith
      have hPairs_pos : (0 : ℝ) < (Pairs.card : ℝ) := by nlinarith
      have hr_loss : (r : ℝ) * (96 * δ / α ^ 2) ≤ α / 2 := by
        have hr_lt : (r : ℝ) ≤ (steps : ℝ) := by exact_mod_cast (show r ≤ steps by omega)
        have hsteps_rpos : (0 : ℝ) < (steps : ℝ) := 𝒻.mpr            hsteps_pos
        have hα2 : 0 < α ^ 2 := pow_pos hα 2
        have hval : 96 * δ / α ^ 2 = (96 / 4096) * α / (steps : ℝ) := by
          dsimp only [δ]
          field_simp
        rw [hval]
        have hmul : (r : ℝ) * ((96 / 4096) * α / (steps : ℝ)) ≤
            (steps : ℝ) * ((96 / 4096) * α / (steps : ℝ)) :=
          mul_le_mul_of_nonneg_right hr_lt (by positivity)
        have hsimp : (steps : ℝ) * ((96 / 4096) * α / (steps : ℝ)) = (96 / 4096) * α := by
          field_simp
        linarith
      have hOff_half : ∀ q ∈ Pairs,
          (α / 2) * n₀ * n₁ ≤
            ((G.filter (fun p => p.1 ∈ R₀ q.1 ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ q.2)).card : ℝ) := by
        intro q hq
        simp only [Pairs, 𝒜                , 𝒰                 ] at hq
        have h1 := hIoff q.1 hq.1.1 q.2 hq.1.2 hq.2
        have h2 : (α / 2) * n₀ * n₁ ≤ (α - (r : ℝ) * (96 * δ / α ^ 2)) * n₀ * n₁ := by
          have hnn : 0 ≤ n₀ * n₁ := mul_nonneg hn₀.le hn₁.le
          have h3 := mul_le_mul_of_nonneg_right (show α / 2 ≤ α - (r : ℝ) * (96 * δ / α ^ 2) by linarith) hnn
          linarith
        exact h2.trans h1
      let g : Y₀ → ℝ := fun y₀ =>
        ∑ q ∈ Pairs, if y₀ ∈ R₀ q.1 then
          ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ q.2)).card : ℝ) else 0
      let b : Y₀ → ℝ := fun y₀ =>
        ∑ u ∈ I, if y₀ ∈ R₀ u then
          ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ u)).card : ℝ) else 0
      have hsum_g : (Pairs.card : ℝ) * (α / 2) * n₀ * n₁ ≤ ∑ y₀ : Y₀, g y₀ := by
        calc (Pairs.card : ℝ) * (α / 2) * n₀ * n₁
            = ∑ _q ∈ Pairs, (α / 2) * n₀ * n₁ := by
              rw [𝒹               , nsmul_eq_mul]; ring
          _ ≤ ∑ q ∈ Pairs, ((G.filter (fun p => p.1 ∈ R₀ q.1 ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ q.2)).card : ℝ) :=
              𝒾                 (fun q hq => hOff_half q hq)
          _ = ∑ q ∈ Pairs, ∑ y₀ : Y₀,
                if y₀ ∈ R₀ q.1 then
                  ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ q.2)).card : ℝ) else 0 := by
              apply 𝒪                rfl
              intro q _
              exact (sum_filter_pair_eq G (R₀ q.1) (R₁ q.2) Z).symm
          _ = ∑ y₀ : Y₀, g y₀ := 𝓜              
      have hsum_b : ∑ y₀ : Y₀, b y₀ ≤ N * δ * n₀ * n₁ := by
        calc ∑ y₀ : Y₀, b y₀
            = ∑ u ∈ I, ∑ y₀ : Y₀,
                if y₀ ∈ R₀ u then
                  ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ u)).card : ℝ) else 0 := 𝓜              
          _ = ∑ u ∈ I, ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u)).card : ℝ) := by
              apply 𝒪                rfl
              intro u _
              exact sum_filter_pair_eq G (R₀ u) (R₁ u) Z
          _ ≤ ∑ u ∈ I, ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)).card : ℝ) := by
              apply 𝒾                
              intro u _
              exact 𝓏.mpr           (𝓃                   (fun p hp => by
                simp only [𝒜                ] at hp ⊢
                exact ⟨hp.1, hp.2.1, hp.2.2.2⟩))
          _ ≤ ∑ _u ∈ I, δ * n₀ * n₁ := 𝒾                 (fun u _ => (hNoDiag u).le)
          _ = N * δ * n₀ * n₁ := by rw [𝒹               , nsmul_eq_mul]; ring
      let C : ℝ := (Pairs.card : ℝ) * α / (4 * N * δ)
      have hC_pos : 0 < C := by positivity
      have hCb : C * ∑ y₀ : Y₀, b y₀ ≤ (Pairs.card : ℝ) * (α / 4) * n₀ * n₁ := by
        have h1 := mul_le_mul_of_nonneg_left hsum_b hC_pos.le
        have h2 : C * (N * δ * n₀ * n₁) = (Pairs.card : ℝ) * (α / 4) * n₀ * n₁ := by
          dsimp only [C]
          field_simp
        linarith
      have hdiff_sum : n₀ * ((Pairs.card : ℝ) * (α / 4) * n₁) ≤ ∑ y₀ : Y₀, (g y₀ - C * b y₀) := by
        rw [𝔁                     , ← 𝓬             ]
        linarith
      obtain ⟨y₀, hy₀⟩ := exists_ge_avg (fun y => g y - C * b y) ((Pairs.card : ℝ) * (α / 4) * n₁) hdiff_sum
      let I' : Finset (Fin K) := I.filter (fun u => y₀ ∈ R₀ u)
      let S : Finset Y₁ := Z.filter (fun y₁ => (y₀, y₁) ∈ G)
      have hb_nn : 0 ≤ b y₀ := by
        apply 𝔃                
        intro u _
        split_ifs <;> positivity
      have hg_ge : (Pairs.card : ℝ) * (α / 4) * n₁ ≤ g y₀ := by
        have hCb_nn : 0 ≤ C * b y₀ := mul_nonneg hC_pos.le hb_nn
        linarith
      have hg_le_S : g y₀ ≤ (I'.card : ℝ) * N * (S.card : ℝ) := by
        have hterm : ∀ q ∈ Pairs,
            (if y₀ ∈ R₀ q.1 then ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ q.2)).card : ℝ) else 0) ≤
            (if q.1 ∈ I' then (S.card : ℝ) else 0) := by
          intro q hq
          have hq1 : q.1 ∈ I := (𝒰.mp                  (𝒜.mp                 hq).1).1
          by_cases hmem : y₀ ∈ R₀ q.1
          · have hq1' : q.1 ∈ I' := 𝒜.mpr                 ⟨hq1, hmem⟩
            simp only [hmem, hq1', ite_true]
            exact 𝓏.mpr           (𝓃                   (fun y₁ hy₁ => by
              simp only [S, 𝒜                ] at hy₁ ⊢
              exact ⟨hy₁.1, hy₁.2.1⟩))
          · have hq1' : q.1 ∉ I' := fun h => hmem (𝒜.mp                 h).2
            simp [hmem, hq1']
        calc g y₀
            ≤ ∑ q ∈ Pairs, if q.1 ∈ I' then (S.card : ℝ) else 0 := 𝒾                 hterm
          _ ≤ ∑ q ∈ I ×ˢ I, if q.1 ∈ I' then (S.card : ℝ) else 0 :=
              𝓊                                     (𝓇                    _ _) (fun _ _ _ => by split_ifs <;> positivity)
          _ = ((I ×ˢ I).filter (fun q => q.1 ∈ I')).card * (S.card : ℝ) := by
              rw [𝓫             , 𝓍                    , add_zero, 𝒹               , nsmul_eq_mul]
          _ = (I'.card : ℝ) * N * (S.card : ℝ) := by
              have hfeq : (I ×ˢ I).filter (fun q => q.1 ∈ I') = I' ×ˢ I := by
                ext ⟨a, b⟩
                simp only [I', 𝒜                , 𝒰                 ]
                tauto
              rw [hfeq, 𝓥                  , 𝓧           ]
      have hg_le_P : g y₀ ≤ (Pairs.card : ℝ) * n₁ := by
        calc g y₀
            ≤ ∑ _q ∈ Pairs, n₁ := by
              apply 𝒾                
              intro q _
              split_ifs
              · exact 𝓏.mpr           (𝓑                   _)
              · exact hn₁.le
          _ = (Pairs.card : ℝ) * n₁ := by rw [𝒹               , nsmul_eq_mul]
      have hIS : (α / 12) * N * n₁ ≤ (I'.card : ℝ) * (S.card : ℝ) := by
        have h1 : (N ^ 2 / 3) * (α / 4) * n₁ ≤ (Pairs.card : ℝ) * (α / 4) * n₁ := by
          have hnn : 0 ≤ (α / 4) * n₁ := by positivity
          have h := mul_le_mul_of_nonneg_right (show N ^ 2 / 3 ≤ (Pairs.card : ℝ) by linarith) hnn
          linarith
        have h2 : N * ((α / 12) * N * n₁) ≤ N * ((I'.card : ℝ) * (S.card : ℝ)) := by
          have h3 : N * ((α / 12) * N * n₁) = (N ^ 2 / 3) * (α / 4) * n₁ := by ring
          have h4 : N * ((I'.card : ℝ) * (S.card : ℝ)) = (I'.card : ℝ) * N * (S.card : ℝ) := by ring
          linarith
        exact le_of_mul_le_mul_left h2 hN_pos
      have hS_ge : (α / 16) * n₁ ≤ (S.card : ℝ) := by
        have hI'_le : (I'.card : ℝ) ≤ N := 𝓏.mpr           (𝓃                   (𝓇                    _ _))
        have h1 : (I'.card : ℝ) * (S.card : ℝ) ≤ N * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hI'_le (𝓓               _)
        have h2 : N * ((α / 12) * n₁) ≤ N * (S.card : ℝ) := by linarith
        have h3 : (α / 12) * n₁ ≤ (S.card : ℝ) := le_of_mul_le_mul_left h2 hN_pos
        linarith
      have hI'_ge : (α / 12) * N ≤ (I'.card : ℝ) := by
        have hS_le : (S.card : ℝ) ≤ n₁ := 𝓏.mpr           (𝓑                   S)
        have h1 : (I'.card : ℝ) * (S.card : ℝ) ≤ (I'.card : ℝ) * n₁ :=
          mul_le_mul_of_nonneg_left hS_le (𝓓               _)
        have h2 : ((α / 12) * N) * n₁ ≤ (I'.card : ℝ) * n₁ := by linarith
        exact le_of_mul_le_mul_right h2 hn₁
      have hb_le : b y₀ ≤ (4 * δ / α) * N * n₁ := by
        have h1 : C * b y₀ ≤ (Pairs.card : ℝ) * n₁ := by
          have hnn : 0 ≤ (Pairs.card : ℝ) * (α / 4) * n₁ := by positivity
          linarith
        have h2 : (Pairs.card : ℝ) * (α / (4 * N * δ) * b y₀) ≤ (Pairs.card : ℝ) * n₁ := by
          have hCeq : C * b y₀ = (Pairs.card : ℝ) * (α / (4 * N * δ) * b y₀) := by
            dsimp only [C]; ring
          linarith
        have h3 : α / (4 * N * δ) * b y₀ ≤ n₁ := le_of_mul_le_mul_left h2 hPairs_pos
        have h4 : b y₀ ≤ (4 * N * δ / α) * n₁ := by
          have hpos : 0 < α / (4 * N * δ) := by positivity
          have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * N * δ / α by positivity)
          have h6 : (4 * N * δ / α) * (α / (4 * N * δ) * b y₀) = b y₀ := by field_simp
          linarith
        linarith [show (4 * N * δ / α) * n₁ = (4 * δ / α) * N * n₁ by ring]
      have hb_eq_I' : b y₀ = ∑ u ∈ I', ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) := by
        dsimp only [b]
        rw [𝓫             , 𝓍                    , add_zero]
        apply 𝒪                rfl
        intro u _
        congr 2
        ext y₁
        simp only [S, 𝒜                ]
        tauto
      let τ : ℝ := (96 * δ / α ^ 2) * n₁
      have hτ_pos : 0 < τ := by positivity
      let I_bad : Finset (Fin K) := I'.filter (fun u => τ < ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ))
      have hI_bad_le : (I_bad.card : ℝ) ≤ (α / 24) * N := by
        have h1 : (I_bad.card : ℝ) * τ ≤ b y₀ := by
          rw [hb_eq_I']
          calc (I_bad.card : ℝ) * τ
              = ∑ _u ∈ I_bad, τ := by rw [𝒹               , nsmul_eq_mul]
            _ ≤ ∑ u ∈ I_bad, ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) :=
                𝒾                 (fun u hu => (𝒜.mp                 hu).2.le)
            _ ≤ ∑ u ∈ I', ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) :=
                𝓊                                     (𝓇                    _ _)
                  (fun _ _ _ => 𝓓               _)
        have h2 : (I_bad.card : ℝ) * τ ≤ ((α / 24) * N) * τ := by
          have heq : ((α / 24) * N) * τ = (4 * δ / α) * N * n₁ := by
            dsimp only [τ]
            field_simp
            ring
          linarith
        exact le_of_mul_le_mul_right h2 hτ_pos
      let I_next : Finset (Fin K) := I' \ I_bad
      let Z_next : Finset Y₁ := Z \ S
      refine ⟨I_next, Z_next, ?_, ?_, ?_⟩
      · have hcard_next : (I_next.card : ℝ) = (I'.card : ℝ) - (I_bad.card : ℝ) := by
          have hsub : I_bad ⊆ I' := 𝓇                    _ _
          have h := 𝓋                                  hsub
          have hr : (I_next.card : ℝ) + (I_bad.card : ℝ) = (I'.card : ℝ) := by exact_mod_cast h
          linarith
        have hnext_ge : (α / 24) * N ≤ (I_next.card : ℝ) := by linarith
        have hstep_pow : (steps - r) = (steps - (r + 1)) + 1 := by omega
        have hN_ge_r : (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * (factor : ℝ) ≤ N := by
          have h1 : (4 * factor ^ (steps - r) : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hIcard
          rw [hstep_pow, pow_succ] at h1
          linarith
        have hmul_fac : (1 : ℝ) ≤ (α / 24) * (factor : ℝ) := by
          have h1 := (div_lt_iff₀ hα).mp hfactor_gt
          linarith
        have htarget_r : (4 * factor ^ (steps - (r + 1)) : ℝ) ≤ (I_next.card : ℝ) := by
          have h1 : (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * ((α / 24) * (factor : ℝ)) ≤ (I_next.card : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left hN_ge_r (show 0 ≤ α / 24 by positivity)
            linarith
          have h3 : (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * 1 ≤
              (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * ((α / 24) * (factor : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_fac (by positivity)
          linarith
        exact_mod_cast htarget_r
      · have hZsub : S ⊆ Z := 𝓇                    _ _
        have hZnext : (Z_next.card : ℝ) = (Z.card : ℝ) - (S.card : ℝ) := by
          have h := 𝓋                                  hZsub
          have hr : (Z_next.card : ℝ) + (S.card : ℝ) = (Z.card : ℝ) := by exact_mod_cast h
          linarith
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      · intro u₁ hu₁ u₂ hu₂ hlt
        have hu₁I : u₁ ∈ I := (𝒜.mp                 (𝓀.mp                hu₁).1).1
        have hu₂I' : u₂ ∈ I' := (𝓀.mp                hu₂).1
        have hu₂I : u₂ ∈ I := (𝒜.mp                 hu₂I').1
        have hu₂_not_bad : u₂ ∉ I_bad := (𝓀.mp                hu₂).2
        have hS_u₂ : ((S.filter (fun y₁ => y₁ ∈ R₁ u₂)).card : ℝ) ≤ τ := by
          by_contra hgt
          push Not at hgt
          exact hu₂_not_bad (𝒜.mpr                 ⟨hu₂I', hgt⟩)
        have hprev := hIoff u₁ hu₁I u₂ hu₂I hlt
        let GoodOld := G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u₂)
        let GoodNew := G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z_next ∧ p.2 ∈ R₁ u₂)
        let Lost := (𝒞           : Finset Y₀) ×ˢ (S.filter (fun y₁ => y₁ ∈ R₁ u₂))
        have hcov : GoodOld ⊆ GoodNew ∪ Lost := by
          intro p hp
          simp only [GoodOld, GoodNew, Lost, Z_next, 𝒳               , 𝒜                ,
            𝓀               , 𝒰                 , 𝒩              , true_and] at hp ⊢
          by_cases hpS : p.2 ∈ S
          · exact Or.inr ⟨hpS, hp.2.2.2⟩
          · exact Or.inl ⟨hp.1, hp.2.1, ⟨hp.2.2.1, hpS⟩, hp.2.2.2⟩
        have hcard_le : GoodOld.card ≤ GoodNew.card + Lost.card :=
          (𝓃                   hcov).trans (𝔐                    _ _)
        have hLost : (Lost.card : ℝ) ≤ n₀ * τ := by
          rw [𝓥                  , 𝒿               , 𝓧           ]
          exact mul_le_mul_of_nonneg_left hS_u₂ hn₀.le
        have hcard_r : (GoodOld.card : ℝ) ≤ (GoodNew.card : ℝ) + (Lost.card : ℝ) := by
          exact_mod_cast hcard_le
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        have hτ_mul : n₀ * τ = (96 * δ / α ^ 2) * n₀ * n₁ := by dsimp only [τ]; ring
        linarith
  obtain ⟨_, Z, _, hZcard, _⟩ := hstep_drop steps le_rfl
  have hZnn : (0 : ℝ) ≤ (Z.card : ℝ) := 𝓓               _
  have hneg : (1 - (steps : ℝ) * (α / 16)) * n₁ < 0 := by
    have h1 := (div_lt_iff₀ hα).mp hsteps_gt
    have h2 : 1 - (steps : ℝ) * (α / 16) < 0 := by linarith
    exact mul_neg_of_neg_of_pos h2 hn₁
  linarith

lemma diagonal_matrix_real {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ K : ℕ, ∃ δ' : ℝ, 0 < δ' ∧
      ∀ {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
        [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₀] [Nonempty Y₁]
        (w : Y₀ → Y₁ → ℝ) (f₀ : Fin K → Y₀ → ℝ) (f₁ : Fin K → Y₁ → ℝ),
        (∀ y₀ y₁, 0 ≤ w y₀ y₁ ∧ w y₀ y₁ ≤ 1) →
        (∀ u y₀, 0 ≤ f₀ u y₀ ∧ f₀ u y₀ ≤ 1) →
        (∀ u y₁, 0 ≤ f₁ u y₁ ∧ f₁ u y₁ ≤ 1) →
        (∀ u₁ u₂ : Fin K, u₁ < u₂ →
          η * (𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ) ≤
            ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁) →
        ∃ u : Fin K,
          δ' * (𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ) ≤
            ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u y₀ * f₁ u y₁ := by
  classical
  have hα : 0 < η / 4 := by positivity
  have hα1 : η / 4 ≤ 1 := by linarith
  obtain ⟨K, δ, hδ, hFin⟩ := diagonal_matrix_finset hα hα1
  refine ⟨K, (η ^ 3 / 128) * δ, by positivity, ?_⟩
  intro Y₀ Y₁ _ _ _ _ _ _ w f₀ f₁ hw hf₀ hf₁ hOff
  let n₀ : ℝ := (𝒬            Y₀ : ℝ)
  let n₁ : ℝ := (𝒬            Y₁ : ℝ)
  let G : Finset (Y₀ × Y₁) := 𝒞.filter           (fun p => η / 8 ≤ w p.1 p.2)
  let R₀ : Fin K → Finset Y₀ := fun u => 𝒞.filter           (fun y₀ => η / 4 ≤ f₀ u y₀)
  let R₁ : Fin K → Finset Y₁ := fun u => 𝒞.filter           (fun y₁ => η / 4 ≤ f₁ u y₁)
  have hOff_fin : ∀ u₁ u₂ : Fin K, u₁ < u₂ →
      (η / 4) * n₀ * n₁ ≤ ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ R₁ u₂)).card : ℝ) := by
    intro u₁ u₂ hlt
    have hsum := hOff u₁ u₂ hlt
    let Good := G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ R₁ u₂)
    have hpt : ∀ p : Y₀ × Y₁,
        w p.1 p.2 * f₀ u₁ p.1 * f₁ u₂ p.2 ≤
          (if p ∈ Good then (1 : ℝ) else 0) + (5 / 8) * η := by
      intro p
      have hwb := hw p.1 p.2
      have hf₀b := hf₀ u₁ p.1
      have hf₁b := hf₁ u₂ p.2
      by_cases hG : η / 8 ≤ w p.1 p.2
      · by_cases h0 : η / 4 ≤ f₀ u₁ p.1
        · by_cases h1 : η / 4 ≤ f₁ u₂ p.2
          · have hmem : p ∈ Good := by
              simp only [Good, G, R₀, R₁, 𝒜                , 𝒩              , true_and]
              exact ⟨hG, h0, h1⟩
            simp only [hmem, ite_true]
            have hle1 : w p.1 p.2 * f₀ u₁ p.1 * f₁ u₂ p.2 ≤ 1 := by
              have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ 1 := by nlinarith
              have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
              nlinarith
            linarith
          · have hnot : p ∉ Good := by
              simp only [Good, G, R₀, R₁, 𝒜                , 𝒩              , true_and]
              intro h; exact h1 h.2.2
            simp only [hnot, ite_false, zero_add]
            have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ 1 := by nlinarith
            have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
            have hf1lt : f₁ u₂ p.2 ≤ η / 4 := le_of_not_ge h1
            nlinarith
        · have hnot : p ∉ Good := by
            simp only [Good, G, R₀, R₁, 𝒜                , 𝒩              , true_and]
            intro h; exact h0 h.2.1
          simp only [hnot, ite_false, zero_add]
          have hf0lt : f₀ u₁ p.1 ≤ η / 4 := le_of_not_ge h0
          have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ η / 4 := by nlinarith
          have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
          nlinarith
      · have hnot : p ∉ Good := by
          simp only [Good, G, R₀, R₁, 𝒜                , 𝒩              , true_and]
          intro h; exact hG h.1
        simp only [hnot, ite_false, zero_add]
        have hwlt : w p.1 p.2 ≤ η / 8 := le_of_not_ge hG
        have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ η / 8 := by nlinarith
        have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
        nlinarith
    have htot :
        ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁ ≤
          (Good.card : ℝ) + (5 / 8) * η * n₀ * n₁ := by
      rw [← 𝓛                     ]
      calc ∑ p : Y₀ × Y₁, w p.1 p.2 * f₀ u₁ p.1 * f₁ u₂ p.2
          ≤ ∑ p : Y₀ × Y₁, ((if p ∈ Good then (1 : ℝ) else 0) + (5 / 8) * η) :=
            𝒾                 (fun p _ => hpt p)
        _ = (∑ p : Y₀ × Y₁, if p ∈ Good then (1 : ℝ) else 0) +
            (∑ _p : Y₀ × Y₁, (5 / 8) * η) := 𝓭                     
        _ = (Good.card : ℝ) + (5 / 8) * η * n₀ * n₁ := by
            rw [𝔇               , 𝔍                         , 𝓿                ,
              𝒹               , 𝒿               , 𝓌                , nsmul_eq_mul, 𝓧           ]
            ring
    have hnn : 0 ≤ n₀ * n₁ := by positivity
    linarith [show η * n₀ * n₁ - (5 / 8) * η * n₀ * n₁ = (3 / 8) * η * n₀ * n₁ by ring,
      show (η / 4) * n₀ * n₁ ≤ (3 / 8) * η * n₀ * n₁ by nlinarith]
  obtain ⟨u, hu⟩ := hFin G R₀ R₁ hOff_fin
  refine ⟨u, ?_⟩
  let Good := G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)
  rw [← 𝓛                     ]
  have hlow : (Good.card : ℝ) * (η ^ 3 / 128) ≤
      ∑ p : Y₀ × Y₁, w p.1 p.2 * f₀ u p.1 * f₁ u p.2 := by
    calc (Good.card : ℝ) * (η ^ 3 / 128)
        = ∑ _p ∈ Good, (η ^ 3 / 128) := by rw [𝒹               , nsmul_eq_mul]
      _ ≤ ∑ p ∈ Good, w p.1 p.2 * f₀ u p.1 * f₁ u p.2 := by
          apply 𝒾                
          intro p hp
          simp only [Good, G, R₀, R₁, 𝒜                , 𝒩              , true_and] at hp
          have h12 : (η / 8) * (η / 4) ≤ w p.1 p.2 * f₀ u p.1 :=
            mul_le_mul hp.1 hp.2.1 (by positivity) (by linarith)
          have h123 : ((η / 8) * (η / 4)) * (η / 4) ≤ (w p.1 p.2 * f₀ u p.1) * f₁ u p.2 :=
            mul_le_mul h12 hp.2.2 (by positivity) (mul_nonneg (by linarith) (by linarith))
          linarith [show ((η / 8) * (η / 4)) * (η / 4) = η ^ 3 / 128 by ring]
      _ ≤ ∑ p : Y₀ × Y₁, w p.1 p.2 * f₀ u p.1 * f₁ u p.2 := by
          apply 𝓊                                     (𝔈                  _)
          intro p _ _
          exact mul_nonneg (mul_nonneg (hw p.1 p.2).1 (hf₀ u p.1).1) (hf₁ u p.2).1
  have hmul : ((η ^ 3 / 128) * δ) * n₀ * n₁ ≤ (Good.card : ℝ) * (η ^ 3 / 128) := by
    have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ η ^ 3 / 128 by positivity)
    linarith [show (δ * n₀ * n₁) * (η ^ 3 / 128) = ((η ^ 3 / 128) * δ) * n₀ * n₁ by ring]
  exact hmul.trans hlow

/-!
### Section 6: Adjacent vertex merging via diagonal matrix lemma and hypergraph Ramsey
-/

lemma card_filter_splitDisj {α β : Type*} [DecidableEq α] [Fintype β]
    {U V : Finset α} (hUV : Disjoint U V)
    (P : (↥(U ∪ V) → β) → Prop) [DecidablePred P] :
    (𝒞.filter           P).card =
      ∑ f₁ : ↥U → β, (𝒞.filter           (fun f₂ : ↥V → β =>
        P ((splitDisj hUV).symm (f₁, f₂)))).card := by
  classical
  rw [𝒲                 , ← Equiv.sum_comp (splitDisj hUV).symm, 𝓆                    ]
  apply 𝒪                rfl
  intro f₁ _
  rw [𝒲                 ]

lemma filter_card_div_le_one {α : Type*} [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (U : Finset α) (P : (↥U → Fin t) → Prop) [DecidablePred P] :
    0 ≤ ((𝒞.filter           P).card : ℝ) / ((t : ℝ) ^ U.card) ∧
    ((𝒞.filter           P).card : ℝ) / ((t : ℝ) ^ U.card) ≤ 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) ^ U.card := pow_pos (𝒻.mpr            ht) _
  constructor
  · positivity
  · rw [div_le_one ht_pos]
    have hle : (𝒞.filter           P).card ≤ t ^ U.card := by
      have h1 : (𝒞.filter           P).card ≤ (𝒞           : Finset (↥U → Fin t)).card :=
        𝓑                   _
      simpa [𝓈               , 𝒸               , 𝓉               ] using h1
    exact_mod_cast hle

def mergeMap {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin (k + 1)) : Fin k :=
  if _h : x.val ≤ a then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

lemma mergeMap_val {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin (k + 1)) :
    (mergeMap a ha x).val = if x.val ≤ a then x.val else x.val - 1 := by
  dsimp only [mergeMap]; split_ifs <;> rfl

lemma mergeMap_eq_a_iff {k : ℕ} (a : ℕ) (ha : a < k) (y : Fin (k + 1)) :
    (mergeMap a ha y).val = a ↔ y.val = a ∨ y.val = a + 1 := by
  rw [mergeMap_val]
  split_ifs <;> omega

def mergePair {k : ℕ} (a : ℕ) (ha : a < k) (p : Fin (k + 1) × Fin (k + 1)) : Fin k × Fin k :=
  (mergeMap a ha p.1, mergeMap a ha p.2)

def mergeAdjacent {k : ℕ} (H : Triples (k + 1)) (a : ℕ) (ha : a < k) : Triples k :=
  H.image (mapTriple (mergeMap a ha))

def tripleVerts {k : ℕ} (e : Fin k × Fin k × Fin k) : Finset (Fin k) :=
  {e.1, e.2.1, e.2.2}

def triplePairs {k : ℕ} (e : Fin k × Fin k × Fin k) : Finset (Fin k × Fin k) :=
  {(e.1, e.2.1), (e.2.1, e.2.2), (e.1, e.2.2)}

lemma pair_verts_mem {k : ℕ} {e : Fin k × Fin k × Fin k} {p : Fin k × Fin k}
    (hp : p ∈ triplePairs e) : p.1 ∈ tripleVerts e ∧ p.2 ∈ tripleVerts e := by
  simp only [triplePairs, tripleVerts, 𝒽                , 𝒶                   ] at hp ⊢
  rcases hp with rfl | rfl | rfl <;> tauto

def CanMerge {k : ℕ} (H : Triples (k + 1)) (a : ℕ) (ha : a < k) : Prop :=
  let va : Fin (k + 1) := ⟨a, by omega⟩
  let vb : Fin (k + 1) := ⟨a + 1, by omega⟩
  (∀ e ∈ H, ¬ (va ∈ tripleVerts e ∧ vb ∈ tripleVerts e)) ∧
  (∀ e₁ ∈ H, va ∈ tripleVerts e₁ → ∀ e₂ ∈ H, vb ∈ tripleVerts e₂ →
    ∀ p₁ ∈ triplePairs e₁, ∀ p₂ ∈ triplePairs e₂,
      mergePair a ha p₁ ≠ mergePair a ha p₂)

def liftA {k : ℕ} (a : ℕ) (_ha : a < k) (x : Fin k) : Fin (k + 1) :=
  if _h : x.val ≤ a then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩

def liftB {k : ℕ} (a : ℕ) (_ha : a < k) (x : Fin k) : Fin (k + 1) :=
  if _h : x.val < a then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩

lemma liftA_val {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    (liftA a ha x).val = if x.val ≤ a then x.val else x.val + 1 := by
  dsimp only [liftA]; split_ifs <;> rfl

lemma liftB_val {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    (liftB a ha x).val = if x.val < a then x.val else x.val + 1 := by
  dsimp only [liftB]; split_ifs <;> rfl

lemma mergeMap_liftA {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    mergeMap a ha (liftA a ha x) = x := by
  apply Fin.ext
  rw [mergeMap_val, liftA_val]
  split_ifs <;> omega

lemma mergeMap_liftB {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    mergeMap a ha (liftB a ha x) = x := by
  apply Fin.ext
  rw [mergeMap_val, liftB_val]
  split_ifs <;> omega

lemma liftA_mergeMap {k : ℕ} (a : ℕ) (ha : a < k) (y : Fin (k + 1)) (hy : y.val ≠ a + 1) :
    liftA a ha (mergeMap a ha y) = y := by
  apply Fin.ext
  rw [liftA_val, mergeMap_val]
  split_ifs <;> omega

lemma liftB_mergeMap {k : ℕ} (a : ℕ) (ha : a < k) (y : Fin (k + 1)) (hy : y.val ≠ a) :
    liftB a ha (mergeMap a ha y) = y := by
  apply Fin.ext
  rw [liftB_val, mergeMap_val]
  split_ifs <;> omega

lemma liftA_eq_liftB_of_ne {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) (hx : x.val ≠ a) :
    liftA a ha x = liftB a ha x := by
  apply Fin.ext
  rw [liftA_val, liftB_val]
  split_ifs <;> omega

def sub1 {k M : ℕ} (a : ℕ) (ψ_base : Fin k → Fin M) (u : Fin M) : Fin k → Fin M :=
  fun x => if x.val = a then u else ψ_base x

def sub2 {k M : ℕ} (a : ℕ) (ha : a < k) (ψ_base : Fin k → Fin M) (u₁ u₂ : Fin M) :
    Fin (k + 1) → Fin M :=
  fun y =>
    if y.val = a then u₁
    else if y.val = a + 1 then u₂
    else ψ_base (mergeMap a ha y)

lemma sub2_of_ne_vb {k M : ℕ} (a : ℕ) (ha : a < k) (ψ_base : Fin k → Fin M)
    (u₁ u₂ : Fin M) (y : Fin (k + 1)) (hy : y.val ≠ a + 1) :
    sub2 a ha ψ_base u₁ u₂ y = sub1 a ψ_base u₁ (mergeMap a ha y) := by
  dsimp only [sub2, sub1]
  have hiff := mergeMap_eq_a_iff a ha y
  by_cases hya : y.val = a
  · have hma : (mergeMap a ha y).val = a := hiff.mpr (Or.inl hya)
    simp [hya, hma]
  · have hma : (mergeMap a ha y).val ≠ a := fun h => by
      rcases hiff.mp h with h1 | h2
      · exact hya h1
      · exact hy h2
    simp [hya, hy, hma]

lemma sub2_of_ne_va {k M : ℕ} (a : ℕ) (ha : a < k) (ψ_base : Fin k → Fin M)
    (u₁ u₂ : Fin M) (y : Fin (k + 1)) (hy : y.val ≠ a) :
    sub2 a ha ψ_base u₁ u₂ y = sub1 a ψ_base u₂ (mergeMap a ha y) := by
  dsimp only [sub2, sub1]
  have hiff := mergeMap_eq_a_iff a ha y
  by_cases hyb : y.val = a + 1
  · have hma : (mergeMap a ha y).val = a := hiff.mpr (Or.inr hyb)
    simp [hyb, hma]
  · have hma : (mergeMap a ha y).val ≠ a := fun h => by
      rcases hiff.mp h with h1 | h2
      · exact hy h1
      · exact hyb h2
    simp [hy, hyb, hma]

lemma sub1_of_ne_a {k M : ℕ} (a : ℕ) (ψ_base : Fin k → Fin M) (u : Fin M)
    (x : Fin k) (hx : x.val ≠ a) :
    sub1 a ψ_base u x = ψ_base x := by
  dsimp only [sub1]
  simp [hx]

lemma tripleValid_congr {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    {φ₁ φ₂ : Fin k → Fin M} {c₁ c₂ : (Fin k × Fin k) → Fin t}
    {e : Fin k × Fin k × Fin k}
    (hφ : ∀ v ∈ tripleVerts e, φ₁ v = φ₂ v)
    (hc : ∀ p ∈ triplePairs e, c₁ p = c₂ p) :
    tripleValid A φ₁ c₁ e ↔ tripleValid A φ₂ c₂ e := by
  have hv1 : φ₁ e.1 = φ₂ e.1 := hφ e.1 (by simp [tripleVerts])
  have hv2 : φ₁ e.2.1 = φ₂ e.2.1 := hφ e.2.1 (by simp [tripleVerts])
  have hv3 : φ₁ e.2.2 = φ₂ e.2.2 := hφ e.2.2 (by simp [tripleVerts])
  have hp1 : c₁ (e.1, e.2.1) = c₂ (e.1, e.2.1) := hc _ (by simp [triplePairs])
  have hp2 : c₁ (e.2.1, e.2.2) = c₂ (e.2.1, e.2.2) := hc _ (by simp [triplePairs])
  have hp3 : c₁ (e.1, e.2.2) = c₂ (e.1, e.2.2) := hc _ (by simp [triplePairs])
  unfold tripleValid
  rw [hv1, hv2, hv3, hp1, hp2, hp3]

lemma tripleValid_merge_congr {k M t : ℕ} (a : ℕ) (ha : a < k)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    {φ₁ φ₂ : Fin k → Fin M} {c₁ c₂ : (Fin k × Fin k) → Fin t}
    {e : Fin (k + 1) × Fin (k + 1) × Fin (k + 1)}
    (hφ : ∀ v ∈ tripleVerts e, φ₁ (mergeMap a ha v) = φ₂ (mergeMap a ha v))
    (hc : ∀ p ∈ triplePairs e, c₁ (mergePair a ha p) = c₂ (mergePair a ha p)) :
    tripleValid A φ₁ c₁ (mapTriple (mergeMap a ha) e) ↔
      tripleValid A φ₂ c₂ (mapTriple (mergeMap a ha) e) := by
  apply tripleValid_congr
  · intro v hv
    simp only [mapTriple, tripleVerts, 𝒽                , 𝒶                   ] at hv
    rcases hv with rfl | rfl | rfl
    · exact hφ e.1 (by simp [tripleVerts])
    · exact hφ e.2.1 (by simp [tripleVerts])
    · exact hφ e.2.2 (by simp [tripleVerts])
  · intro q hq
    simp only [mapTriple, triplePairs, 𝒽                , 𝒶                   ] at hq
    rcases hq with rfl | rfl | rfl
    · exact hc (e.1, e.2.1) (by simp [triplePairs])
    · exact hc (e.2.1, e.2.2) (by simp [triplePairs])
    · exact hc (e.1, e.2.2) (by simp [triplePairs])

lemma tripleValid_orig_iff_merge {k M t : ℕ} (a : ℕ) (ha : a < k)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    {φ_orig : Fin (k + 1) → Fin M} {φ_merg : Fin k → Fin M}
    {c_orig : (Fin (k + 1) × Fin (k + 1)) → Fin t} {c_merg : (Fin k × Fin k) → Fin t}
    {e : Fin (k + 1) × Fin (k + 1) × Fin (k + 1)}
    (hφ : ∀ v ∈ tripleVerts e, φ_orig v = φ_merg (mergeMap a ha v))
    (hc : ∀ p ∈ triplePairs e, c_orig p = c_merg (mergePair a ha p)) :
    tripleValid A φ_orig c_orig e ↔
      tripleValid A φ_merg c_merg (mapTriple (mergeMap a ha) e) := by
  have hv1 := hφ e.1 (by simp [tripleVerts])
  have hv2 := hφ e.2.1 (by simp [tripleVerts])
  have hv3 := hφ e.2.2 (by simp [tripleVerts])
  have hp1 := hc (e.1, e.2.1) (by simp [triplePairs])
  have hp2 := hc (e.2.1, e.2.2) (by simp [triplePairs])
  have hp3 := hc (e.1, e.2.2) (by simp [triplePairs])
  unfold tripleValid
  simp only [mapTriple]
  rw [hv1, hv2, hv3, hp1, hp2, hp3]
  rfl

set_option maxHeartbeats 600000 in
lemma merge_validDens_factor {k M t : ℕ} (a : ℕ) (ha : a < k) (ht : 0 < t)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples (k + 1)) (hCan : CanMerge H a ha)
    (ψ_base : Fin k → Fin M) :
    ∃ (Y₀ Y₁ : Type) (_ : Fintype Y₀) (_ : DecidableEq Y₀)
      (_ : Fintype Y₁) (_ : DecidableEq Y₁) (_ : Nonempty Y₀) (_ : Nonempty Y₁)
      (w : Y₀ → Y₁ → ℝ) (f₀ : Fin M → Y₀ → ℝ) (f₁ : Fin M → Y₁ → ℝ),
      (∀ y₀ y₁, 0 ≤ w y₀ y₁ ∧ w y₀ y₁ ≤ 1) ∧
      (∀ u y₀, 0 ≤ f₀ u y₀ ∧ f₀ u y₀ ≤ 1) ∧
      (∀ u y₁, 0 ≤ f₁ u y₁ ∧ f₁ u y₁ ≤ 1) ∧
      (∀ u₁ u₂ : Fin M,
        validDens A H (sub2 a ha ψ_base u₁ u₂) =
          (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁) /
            ((𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ))) ∧
      (∀ u : Fin M,
        validDens A (mergeAdjacent H a ha) (sub1 a ψ_base u) =
          (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u y₀ * f₁ u y₁) /
            ((𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ))) := by
  classical
  let va : Fin (k + 1) := ⟨a, by omega⟩
  let vb : Fin (k + 1) := ⟨a + 1, by omega⟩
  let H_a : Triples (k + 1) := H.filter (fun e => va ∈ tripleVerts e)
  let H_b : Triples (k + 1) := H.filter (fun e => vb ∈ tripleVerts e)
  let H_S : Triples (k + 1) := H.filter (fun e => va ∉ tripleVerts e ∧ vb ∉ tripleVerts e)
  let P_S : Finset (Fin k × Fin k) :=
    𝒞.filter           (fun q => q.1.val ≠ a ∧ q.2.val ≠ a)
  let E_aS : Finset (Fin k × Fin k) :=
    P_S.filter (fun q => ∃ e ∈ H_a, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  let E_bS : Finset (Fin k × Fin k) :=
    P_S.filter (fun q => ∃ e ∈ H_b, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  let E_restS : Finset (Fin k × Fin k) := P_S \ (E_aS ∪ E_bS)
  let E_aPriv : Finset (Fin k × Fin k) :=
    P_Sᶜ.filter (fun q => ∃ e ∈ H_a, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  let E_bPriv : Finset (Fin k × Fin k) :=
    P_Sᶜ.filter (fun q => ∃ e ∈ H_b, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  have hDisj_abS : Disjoint E_aS E_bS := by
    rw [𝒷                   ]
    intro q h1 h2
    rcases (𝒜.mp                 h1).2 with ⟨e₁, he₁, p₁, hp₁, hq₁⟩
    rcases (𝒜.mp                 h2).2 with ⟨e₂, he₂, p₂, hp₂, hq₂⟩
    have he₁' := 𝒜.mp                 he₁
    have he₂' := 𝒜.mp                 he₂
    exact hCan.2 e₁ he₁'.1 he₁'.2 e₂ he₂'.1 he₂'.2 p₁ hp₁ p₂ hp₂ (hq₁.trans hq₂.symm)
  have hDisj_abPriv : Disjoint E_aPriv E_bPriv := by
    rw [𝒷                   ]
    intro q h1 h2
    rcases (𝒜.mp                 h1).2 with ⟨e₁, he₁, p₁, hp₁, hq₁⟩
    rcases (𝒜.mp                 h2).2 with ⟨e₂, he₂, p₂, hp₂, hq₂⟩
    have he₁' := 𝒜.mp                 he₁
    have he₂' := 𝒜.mp                 he₂
    exact hCan.2 e₁ he₁'.1 he₁'.2 e₂ he₂'.1 he₂'.2 p₁ hp₁ p₂ hp₂ (hq₁.trans hq₂.symm)
  have hDisj_rest_priv : Disjoint E_restS (E_aPriv ∪ E_bPriv) := by
    rw [𝒷                   ]
    intro q h1 h2
    have hqS : q ∈ P_S := (𝓀.mp                h1).1
    rcases 𝒳.mp                h2 with h | h
    · exact 𝒱.mp                (𝒜.mp                 h).1 hqS
    · exact 𝒱.mp                (𝒜.mp                 h).1 hqS
  let U_S5 : Finset (Fin k × Fin k) := E_aS ∪ E_bS
  let U_T5 : Finset (Fin k × Fin k) := E_restS ∪ (E_aPriv ∪ E_bPriv)
  let U_M : Finset (Fin k × Fin k) := U_S5 ∪ U_T5
  have hDisj_ST : Disjoint U_S5 U_T5 := by
    rw [𝒷                   ]
    intro q h1 h2
    have hqS : q ∈ P_S := by
      rcases 𝒳.mp                h1 with h | h
      · exact (𝒜.mp                 h).1
      · exact (𝒜.mp                 h).1
    rcases 𝒳.mp                h2 with hr | hp
    · exact (𝓀.mp                hr).2 h1
    · rcases 𝒳.mp                hp with h | h
      · exact 𝒱.mp                (𝒜.mp                 h).1 hqS
      · exact 𝒱.mp                (𝒜.mp                 h).1 hqS
  have hPS_sub_UM : P_S ⊆ U_M := by
    intro q hq
    by_cases h1 : q ∈ U_S5
    · exact 𝒦                     _ h1
    · exact 𝒥                      _ (𝒦                     _ (𝓀.mpr                ⟨hq, h1⟩))
  have hCard_UM :
      U_M.card = E_aS.card + E_bS.card + E_restS.card + E_aPriv.card + E_bPriv.card := by
    rw [𝒵                             hDisj_ST,
      𝒵                             hDisj_abS,
      𝒵                             hDisj_rest_priv,
      𝒵                             hDisj_abPriv]
    ring
  let Y₀ : Type := ↥E_aS → Fin t
  let Y₁ : Type := ↥E_bS → Fin t
  let c0 : Fin t := ⟨0, ht⟩
  have hNe0 : Nonempty Y₀ := ⟨fun _ => c0⟩
  have hNe1 : Nonempty Y₁ := ⟨fun _ => c0⟩
  let extS : Y₀ → Y₁ → (↥E_restS → Fin t) → (Fin k × Fin k) → Fin t := fun y₀ y₁ z q =>
    if h1 : q ∈ E_aS then y₀ ⟨q, h1⟩
    else if h2 : q ∈ E_bS then y₁ ⟨q, h2⟩
    else if h3 : q ∈ E_restS then z ⟨q, h3⟩
    else c0
  let extA : Y₀ → (↥E_aPriv → Fin t) → (Fin k × Fin k) → Fin t := fun y₀ pa q =>
    if h1 : q ∈ E_aS then y₀ ⟨q, h1⟩
    else if h2 : q ∈ E_aPriv then pa ⟨q, h2⟩
    else c0
  let extB : Y₁ → (↥E_bPriv → Fin t) → (Fin k × Fin k) → Fin t := fun y₁ pb q =>
    if h1 : q ∈ E_bS then y₁ ⟨q, h1⟩
    else if h2 : q ∈ E_bPriv then pb ⟨q, h2⟩
    else c0
  let cntS : Y₀ → Y₁ → ℕ := fun y₀ y₁ =>
    (𝒞.filter           (fun z : ↥E_restS → Fin t =>
      ∀ e ∈ H_S, tripleValid A ψ_base (extS y₀ y₁ z) (mapTriple (mergeMap a ha) e))).card
  let cntA : Fin M → Y₀ → ℕ := fun u y₀ =>
    (𝒞.filter           (fun pa : ↥E_aPriv → Fin t =>
      ∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u) (extA y₀ pa) (mapTriple (mergeMap a ha) e))).card
  let cntB : Fin M → Y₁ → ℕ := fun u y₁ =>
    (𝒞.filter           (fun pb : ↥E_bPriv → Fin t =>
      ∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u) (extB y₁ pb) (mapTriple (mergeMap a ha) e))).card
  let w : Y₀ → Y₁ → ℝ := fun y₀ y₁ => (cntS y₀ y₁ : ℝ) / ((t : ℝ) ^ E_restS.card)
  let f₀ : Fin M → Y₀ → ℝ := fun u y₀ => (cntA u y₀ : ℝ) / ((t : ℝ) ^ E_aPriv.card)
  let f₁ : Fin M → Y₁ → ℝ := fun u y₁ => (cntB u y₁ : ℝ) / ((t : ℝ) ^ E_bPriv.card)
  let cExt : (↥U_M → Fin t) → (Fin k × Fin k) → Fin t := fun c q =>
    if h : q ∈ U_M then c ⟨q, h⟩ else c0
  let P_five : Fin M → Fin M → (↥U_M → Fin t) → Prop := fun u₁ u₂ c =>
    (∀ e ∈ H_S, tripleValid A ψ_base (cExt c) (mapTriple (mergeMap a ha) e)) ∧
    (∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u₁) (cExt c) (mapTriple (mergeMap a ha) e)) ∧
    (∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u₂) (cExt c) (mapTriple (mergeMap a ha) e))
  have hpair_S : ∀ e ∈ H_S, ∀ p ∈ triplePairs e, mergePair a ha p ∈ P_S := by
    intro e he p hp
    have hnot := (𝒜.mp                 he).2
    have hv := pair_verts_mem hp
    have hne : ∀ v ∈ tripleVerts e, (mergeMap a ha v).val ≠ a := by
      intro v hvm hma
      rcases (mergeMap_eq_a_iff a ha v).mp hma with h1 | h2
      · exact hnot.1 (by convert hvm; exact Fin.ext h1.symm)
      · exact hnot.2 (by convert hvm; exact Fin.ext h2.symm)
    exact 𝒜.mpr                 ⟨𝒩               _, hne p.1 hv.1, hne p.2 hv.2⟩
  have hpair_a : ∀ e ∈ H_a, ∀ p ∈ triplePairs e,
      mergePair a ha p ∈ E_aS ∨ mergePair a ha p ∈ E_aPriv := by
    intro e he p hp
    by_cases hq : mergePair a ha p ∈ P_S
    · exact Or.inl (𝒜.mpr                 ⟨hq, e, he, p, hp, rfl⟩)
    · exact Or.inr (𝒜.mpr                 ⟨𝒱.mpr                hq, e, he, p, hp, rfl⟩)
  have hpair_b : ∀ e ∈ H_b, ∀ p ∈ triplePairs e,
      mergePair a ha p ∈ E_bS ∨ mergePair a ha p ∈ E_bPriv := by
    intro e he p hp
    by_cases hq : mergePair a ha p ∈ P_S
    · exact Or.inl (𝒜.mpr                 ⟨hq, e, he, p, hp, rfl⟩)
    · exact Or.inr (𝒜.mpr                 ⟨𝒱.mpr                hq, e, he, p, hp, rfl⟩)
  have hPfive_factor : ∀ u₁ u₂ : Fin M,
      ((𝒞.filter           (P_five u₁ u₂)).card : ℝ) / ((t : ℝ) ^ U_M.card) =
        (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁) /
          ((𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ)) := by
    intro u₁ u₂
    have hcount : (𝒞.filter           (P_five u₁ u₂)).card =
        ∑ y₀ : Y₀, ∑ y₁ : Y₁, cntS y₀ y₁ * cntA u₁ y₀ * cntB u₂ y₁ := by
      rw [card_filter_splitDisj hDisj_ST]
      rw [← Equiv.sum_comp (splitDisj hDisj_abS).symm, 𝓆                    ]
      apply 𝒪                rfl; intro y₀ _
      apply 𝒪                rfl; intro y₁ _
      let c_S : ↥U_S5 → Fin t := (splitDisj hDisj_abS).symm (y₀, y₁)
      let QS : (↥E_restS → Fin t) → Prop := fun z =>
        ∀ e ∈ H_S, tripleValid A ψ_base (extS y₀ y₁ z) (mapTriple (mergeMap a ha) e)
      let QA : (↥E_aPriv → Fin t) → Prop := fun pa =>
        ∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u₁) (extA y₀ pa) (mapTriple (mergeMap a ha) e)
      let QB : (↥E_bPriv → Fin t) → Prop := fun pb =>
        ∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u₂) (extB y₁ pb) (mapTriple (mergeMap a ha) e)
      let QAB : (↥(E_aPriv ∪ E_bPriv) → Fin t) → Prop := fun pab =>
        QA (fun q => pab ⟨q.1, 𝒦                     _ q.2⟩) ∧
        QB (fun q => pab ⟨q.1, 𝒥                      _ q.2⟩)
      have hfilt :
          𝒞.filter           (fun c_T : ↥U_T5 → Fin t =>
            P_five u₁ u₂ ((splitDisj hDisj_ST).symm (c_S, c_T))) =
          𝒞.filter           (fun c_T : ↥U_T5 → Fin t =>
            QS (fun q => c_T ⟨q.1, 𝒦                     _ q.2⟩) ∧
            QAB (fun q => c_T ⟨q.1, 𝒥                      _ q.2⟩)) := by
        apply 𝓐                  
        intro c_T _
        let cFull := cExt ((splitDisj hDisj_ST).symm (c_S, c_T))
        have hEqS : ∀ q ∈ P_S,
            cFull q = extS y₀ y₁ (fun x => c_T ⟨x.1, 𝒦                     _ x.2⟩) q := by
          intro q hq
          have hqM : q ∈ U_M := hPS_sub_UM hq
          dsimp only [cFull, cExt, extS]
          rw [dif_pos hqM]
          by_cases h1 : q ∈ E_aS
          · have hqS5 : q ∈ U_S5 := 𝒦                     _ h1
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqS5, h1, c_S, dite_true]
          · by_cases h2 : q ∈ E_bS
            · have hqS5 : q ∈ U_S5 := 𝒥                      _ h2
              simp only [splitDisj, Equiv.coe_fn_symm_mk, hqS5, h1, h2, c_S, dite_true, dite_false]
            · have hqNotS5 : q ∉ U_S5 := fun h => by
                rcases 𝒳.mp                h with ha' | hb'
                · exact h1 ha'
                · exact h2 hb'
              have hqRest : q ∈ E_restS := 𝓀.mpr                ⟨hq, hqNotS5⟩
              simp only [splitDisj, Equiv.coe_fn_symm_mk, hqNotS5, h1, h2, hqRest, dite_false, dite_true]
        have hEqA : ∀ q, q ∈ E_aS ∨ q ∈ E_aPriv →
            cFull q = extA y₀ (fun x => c_T ⟨x.1, 𝒥                      _ (𝒦                     _ x.2)⟩) q := by
          intro q hq
          rcases hq with h1 | h2
          · have hqS5 : q ∈ U_S5 := 𝒦                     _ h1
            have hqM : q ∈ U_M := 𝒦                     _ hqS5
            dsimp only [cFull, cExt, extA]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqS5, h1, c_S, dite_true]
          · have hqNotS5 : q ∉ U_S5 := fun h => by
              have hqS : q ∈ P_S := by
                rcases 𝒳.mp                h with ha' | hb'
                · exact (𝒜.mp                 ha').1
                · exact (𝒜.mp                 hb').1
              exact 𝒱.mp                (𝒜.mp                 h2).1 hqS
            have h1 : q ∉ E_aS := fun h => hqNotS5 (𝒦                     _ h)
            have hqM : q ∈ U_M := 𝒥                      _ (𝒥                      _ (𝒦                     _ h2))
            dsimp only [cFull, cExt, extA]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqNotS5, h1, h2, dite_true, dite_false]
        have hEqB : ∀ q, q ∈ E_bS ∨ q ∈ E_bPriv →
            cFull q = extB y₁ (fun x => c_T ⟨x.1, 𝒥                      _ (𝒥                      _ x.2)⟩) q := by
          intro q hq
          rcases hq with h1 | h2
          · have hqS5 : q ∈ U_S5 := 𝒥                      _ h1
            have hqM : q ∈ U_M := 𝒦                     _ hqS5
            have hnotA : q ∉ E_aS := 𝓠.mp                     hDisj_abS h1
            dsimp only [cFull, cExt, extB]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqS5, h1, hnotA, c_S, dite_true, dite_false]
          · have hqNotS5 : q ∉ U_S5 := fun h => by
              have hqS : q ∈ P_S := by
                rcases 𝒳.mp                h with ha' | hb'
                · exact (𝒜.mp                 ha').1
                · exact (𝒜.mp                 hb').1
              exact 𝒱.mp                (𝒜.mp                 h2).1 hqS
            have h1 : q ∉ E_bS := fun h => hqNotS5 (𝒥                      _ h)
            have hqM : q ∈ U_M := 𝒥                      _ (𝒥                      _ (𝒥                      _ h2))
            dsimp only [cFull, cExt, extB]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqNotS5, h1, h2, dite_true, dite_false]
        have hIffS : (∀ e ∈ H_S, tripleValid A ψ_base cFull (mapTriple (mergeMap a ha) e)) ↔
            QS (fun q => c_T ⟨q.1, 𝒦                     _ q.2⟩) := by
          constructor
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqS _ (hpair_S e he p hp))).mp (hall e he)
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqS _ (hpair_S e he p hp))).mpr (hall e he)
        have hIffA : (∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u₁) cFull (mapTriple (mergeMap a ha) e)) ↔
            QA (fun q => c_T ⟨q.1, 𝒥                      _ (𝒦                     _ q.2)⟩) := by
          constructor
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqA _ (hpair_a e he p hp))).mp (hall e he)
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqA _ (hpair_a e he p hp))).mpr (hall e he)
        have hIffB : (∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u₂) cFull (mapTriple (mergeMap a ha) e)) ↔
            QB (fun q => c_T ⟨q.1, 𝒥                      _ (𝒥                      _ q.2)⟩) := by
          constructor
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqB _ (hpair_b e he p hp))).mp (hall e he)
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqB _ (hpair_b e he p hp))).mpr (hall e he)
        dsimp only [P_five, QAB]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hIffS.mp h1, hIffA.mp h2, hIffB.mp h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨hIffS.mpr h1, hIffA.mpr h2, hIffB.mpr h3⟩⟩
      rw [hfilt, card_filter_disj_prod hDisj_rest_priv QS QAB,
        card_filter_disj_prod hDisj_abPriv QA QB]
      dsimp only [cntS, cntA, cntB, QS, QA, QB]
      ring
    rw [hcount]
    have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒻.mpr            ht
    have hY0 : (𝒬            Y₀ : ℝ) = (t : ℝ) ^ E_aS.card := by
      dsimp only [Y₀]; simp
    have hY1 : (𝒬            Y₁ : ℝ) = (t : ℝ) ^ E_bS.card := by
      dsimp only [Y₁]; simp
    rw [hY0, hY1, hCard_UM]
    have hneS : (t : ℝ) ^ E_restS.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
    have hneA : (t : ℝ) ^ E_aPriv.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
    have hneB : (t : ℝ) ^ E_bPriv.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
    have hsum_eq :
        ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁ =
        (∑ y₀ : Y₀, ∑ y₁ : Y₁, ((cntS y₀ y₁ : ℝ) * (cntA u₁ y₀ : ℝ) * (cntB u₂ y₁ : ℝ))) /
          ((t : ℝ) ^ E_restS.card * (t : ℝ) ^ E_aPriv.card * (t : ℝ) ^ E_bPriv.card) := by
      rw [𝓢             ]
      apply 𝒪                rfl; intro y₀ _
      rw [𝓢             ]
      apply 𝒪                rfl; intro y₁ _
      dsimp only [w, f₀, f₁]
      ring
    rw [hsum_eq, div_div]
    push_cast
    congr 1
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  have hMerged_eq : ∀ u : Fin M,
      validDens A (mergeAdjacent H a ha) (sub1 a ψ_base u) =
        ((𝒞.filter           (P_five u u)).card : ℝ) / ((t : ℝ) ^ U_M.card) := by
    intro u
    unfold validDens validCount
    have hfilt :
        𝒞.filter           (fun c : (Fin k × Fin k) → Fin t =>
          ∀ e ∈ mergeAdjacent H a ha, tripleValid A (sub1 a ψ_base u) c e) =
        𝒞.filter           (fun c : (Fin k × Fin k) → Fin t => P_five u u (fun q => c q.1)) := by
      apply 𝓐                  
      intro c _
      have hcExt : ∀ q ∈ U_M, cExt (fun x => c x.1) q = c q := fun q hq => by
        dsimp only [cExt]; rw [dif_pos hq]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          have heH : e ∈ H := (𝒜.mp                 he).1
          have h1 := hall (mapTriple (mergeMap a ha) e) (𝒢.mpr                ⟨e, heH, rfl⟩)
          have hnot := (𝒜.mp                 he).2
          refine (tripleValid_merge_congr a ha A ?_ ?_).mp h1
          · intro v hv
            have hne : (mergeMap a ha v).val ≠ a := fun hma => by
              rcases (mergeMap_eq_a_iff a ha v).mp hma with hva | hvb
              · exact hnot.1 (by convert hv; exact Fin.ext hva.symm)
              · exact hnot.2 (by convert hv; exact Fin.ext hvb.symm)
            exact sub1_of_ne_a a ψ_base u _ hne
          · intro p hp
            exact (hcExt _ (hPS_sub_UM (hpair_S e he p hp))).symm
        · intro e he
          have heH : e ∈ H := (𝒜.mp                 he).1
          have h1 := hall (mapTriple (mergeMap a ha) e) (𝒢.mpr                ⟨e, heH, rfl⟩)
          refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp h1
          intro p hp
          rcases hpair_a e he p hp with hq | hq
          · exact (hcExt _ (𝒦                     _ (𝒦                     _ hq))).symm
          · exact (hcExt _ (𝒥                      _ (𝒥                      _ (𝒦                     _ hq)))).symm
        · intro e he
          have heH : e ∈ H := (𝒜.mp                 he).1
          have h1 := hall (mapTriple (mergeMap a ha) e) (𝒢.mpr                ⟨e, heH, rfl⟩)
          refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp h1
          intro p hp
          rcases hpair_b e he p hp with hq | hq
          · exact (hcExt _ (𝒦                     _ (𝒥                      _ hq))).symm
          · exact (hcExt _ (𝒥                      _ (𝒥                      _ (𝒥                      _ hq)))).symm
      · rintro ⟨hS, hA, hB⟩ e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        by_cases hva : va ∈ tripleVerts e₀
        · have heA : e₀ ∈ H_a := 𝒜.mpr                 ⟨he₀, hva⟩
          refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp (hA e₀ heA)
          intro p hp
          rcases hpair_a e₀ heA p hp with hq | hq
          · exact hcExt _ (𝒦                     _ (𝒦                     _ hq))
          · exact hcExt _ (𝒥                      _ (𝒥                      _ (𝒦                     _ hq)))
        · by_cases hvb : vb ∈ tripleVerts e₀
          · have heB : e₀ ∈ H_b := 𝒜.mpr                 ⟨he₀, hvb⟩
            refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp (hB e₀ heB)
            intro p hp
            rcases hpair_b e₀ heB p hp with hq | hq
            · exact hcExt _ (𝒦                     _ (𝒥                      _ hq))
            · exact hcExt _ (𝒥                      _ (𝒥                      _ (𝒥                      _ hq)))
          · have heS : e₀ ∈ H_S := 𝒜.mpr                 ⟨he₀, hva, hvb⟩
            refine (tripleValid_merge_congr a ha A ?_ ?_).mp (hS e₀ heS)
            · intro v hv
              have hne : (mergeMap a ha v).val ≠ a := fun hma => by
                rcases (mergeMap_eq_a_iff a ha v).mp hma with h1 | h2
                · exact hva (by convert hv; exact Fin.ext h1.symm)
                · exact hvb (by convert hv; exact Fin.ext h2.symm)
              exact (sub1_of_ne_a a ψ_base u _ hne).symm
            · intro p hp
              exact hcExt _ (hPS_sub_UM (hpair_S e₀ heS p hp))
    rw [hfilt, dens_restrict_univ ht U_M (P_five u u)]
  let liftPairU : Fin k × Fin k → Fin (k + 1) × Fin (k + 1) := fun q =>
    if q ∈ E_bPriv then (liftB a ha q.1, liftB a ha q.2)
    else (liftA a ha q.1, liftA a ha q.2)
  have hmerge_lift : ∀ q : Fin k × Fin k, mergePair a ha (liftPairU q) = q := by
    intro q
    dsimp only [liftPairU, mergePair]
    split_ifs
    · exact Prod.ext (mergeMap_liftB a ha q.1) (mergeMap_liftB a ha q.2)
    · exact Prod.ext (mergeMap_liftA a ha q.1) (mergeMap_liftA a ha q.2)
  have hlift_inj : 𝓒                  liftPairU := fun q₁ q₂ h => by
    have := congrArg (mergePair a ha) h
    rwa [hmerge_lift, hmerge_lift] at this
  let U_orig : Finset (Fin (k + 1) × Fin (k + 1)) := U_M.image liftPairU
  have hUorig_card : U_orig.card = U_M.card := 𝒯                              _ hlift_inj
  let eLift : ↥U_M ≃ ↥U_orig :=
    Equiv.ofBijective
      (fun q => ⟨liftPairU q.1, 𝒢.mpr                ⟨q.1, q.2, rfl⟩⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hlift_inj (congrArg Subtype.val h)),
       fun ⟨p, hp⟩ => by
         rcases 𝒢.mp                hp with ⟨q, hq, rfl⟩
         exact ⟨⟨q, hq⟩, rfl⟩⟩
  have hlift_pair_mem : ∀ e ∈ H, ∀ p ∈ triplePairs e,
      mergePair a ha p ∈ U_M ∧ liftPairU (mergePair a ha p) = p := by
    intro e he p hp
    have hv := pair_verts_mem hp
    by_cases hva : va ∈ tripleVerts e
    · have heA : e ∈ H_a := 𝒜.mpr                 ⟨he, hva⟩
      have hnotb : vb ∉ tripleVerts e := fun h => hCan.1 e he ⟨hva, h⟩
      have hp1 : p.1.val ≠ a + 1 := fun h => hnotb (by convert hv.1; exact Fin.ext h.symm)
      have hp2 : p.2.val ≠ a + 1 := fun h => hnotb (by convert hv.2; exact Fin.ext h.symm)
      rcases hpair_a e heA p hp with hq | hq
      · have hnot : mergePair a ha p ∉ E_bPriv := fun h =>
          𝒱.mp                (𝒜.mp                 h).1 (𝒜.mp                 hq).1
        refine ⟨𝒦                     _ (𝒦                     _ hq), ?_⟩
        dsimp only [liftPairU]
        rw [if_neg hnot]
        dsimp only [mergePair]
        exact Prod.ext (liftA_mergeMap a ha p.1 hp1) (liftA_mergeMap a ha p.2 hp2)
      · have hnot : mergePair a ha p ∉ E_bPriv := 𝒷.mp                    hDisj_abPriv hq
        refine ⟨𝒥                      _ (𝒥                      _ (𝒦                     _ hq)), ?_⟩
        dsimp only [liftPairU]
        rw [if_neg hnot]
        dsimp only [mergePair]
        exact Prod.ext (liftA_mergeMap a ha p.1 hp1) (liftA_mergeMap a ha p.2 hp2)
    · by_cases hvb : vb ∈ tripleVerts e
      · have heB : e ∈ H_b := 𝒜.mpr                 ⟨he, hvb⟩
        have hp1 : p.1.val ≠ a := fun h => hva (by convert hv.1; exact Fin.ext h.symm)
        have hp2 : p.2.val ≠ a := fun h => hva (by convert hv.2; exact Fin.ext h.symm)
        rcases hpair_b e heB p hp with hq | hq
        · have hnot : mergePair a ha p ∉ E_bPriv := fun h =>
            𝒱.mp                (𝒜.mp                 h).1 (𝒜.mp                 hq).1
          have hqPS := (𝒜.mp                 (𝒜.mp                 hq).1).2
          refine ⟨𝒦                     _ (𝒥                      _ hq), ?_⟩
          dsimp only [liftPairU]
          rw [if_neg hnot]
          dsimp only [mergePair] at hqPS ⊢
          rw [liftA_eq_liftB_of_ne a ha _ hqPS.1, liftA_eq_liftB_of_ne a ha _ hqPS.2]
          exact Prod.ext (liftB_mergeMap a ha p.1 hp1) (liftB_mergeMap a ha p.2 hp2)
        · refine ⟨𝒥                      _ (𝒥                      _ (𝒥                      _ hq)), ?_⟩
          dsimp only [liftPairU]
          rw [if_pos hq]
          dsimp only [mergePair]
          exact Prod.ext (liftB_mergeMap a ha p.1 hp1) (liftB_mergeMap a ha p.2 hp2)
      · have heS : e ∈ H_S := 𝒜.mpr                 ⟨he, hva, hvb⟩
        have hqPS : mergePair a ha p ∈ P_S := hpair_S e heS p hp
        have hnot : mergePair a ha p ∉ E_bPriv := fun h =>
          𝒱.mp                (𝒜.mp                 h).1 hqPS
        have hp1 : p.1.val ≠ a + 1 := fun h => hvb (by convert hv.1; exact Fin.ext h.symm)
        have hp2 : p.2.val ≠ a + 1 := fun h => hvb (by convert hv.2; exact Fin.ext h.symm)
        refine ⟨hPS_sub_UM hqPS, ?_⟩
        dsimp only [liftPairU]
        rw [if_neg hnot]
        dsimp only [mergePair]
        exact Prod.ext (liftA_mergeMap a ha p.1 hp1) (liftA_mergeMap a ha p.2 hp2)
  have hOrig_eq : ∀ u₁ u₂ : Fin M,
      validDens A H (sub2 a ha ψ_base u₁ u₂) =
        ((𝒞.filter           (P_five u₁ u₂)).card : ℝ) / ((t : ℝ) ^ U_M.card) := by
    intro u₁ u₂
    let P_orig : (↥U_orig → Fin t) → Prop := fun c =>
      P_five u₁ u₂ (c ∘ eLift)
    have hfilt :
        𝒞.filter           (fun c : (Fin (k + 1) × Fin (k + 1)) → Fin t =>
          ∀ e ∈ H, tripleValid A (sub2 a ha ψ_base u₁ u₂) c e) =
        𝒞.filter           (fun c : (Fin (k + 1) × Fin (k + 1)) → Fin t =>
          P_orig (fun p => c p.1)) := by
      apply 𝓐                  
      intro c _
      have hc_eq : ∀ e ∈ H, ∀ p ∈ triplePairs e,
          c p = cExt ((fun x : ↥U_orig => c x.1) ∘ eLift) (mergePair a ha p) := by
        intro e he p hp
        rcases hlift_pair_mem e he p hp with ⟨hqM, hlift_eq⟩
        dsimp only [cExt, 𝒴                  , eLift]
        rw [dif_pos hqM]
        change c p = c (liftPairU (mergePair a ha p))
        rw [hlift_eq]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          have heH : e ∈ H := (𝒜.mp                 he).1
          have hnot := (𝒜.mp                 he).2
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e heH)).mp (hall e heH)
          intro v hv
          have hv1 : v.val ≠ a := fun h => hnot.1 (by convert hv; exact Fin.ext h.symm)
          have hv2 : v.val ≠ a + 1 := fun h => hnot.2 (by convert hv; exact Fin.ext h.symm)
          have hma : (mergeMap a ha v).val ≠ a := fun h => by
            rcases (mergeMap_eq_a_iff a ha v).mp h with h1 | h2
            · exact hv1 h1
            · exact hv2 h2
          rw [sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2, sub1_of_ne_a a ψ_base u₁ _ hma]
        · intro e he
          have heH : e ∈ H := (𝒜.mp                 he).1
          have hva : va ∈ tripleVerts e := (𝒜.mp                 he).2
          have hnotb : vb ∉ tripleVerts e := fun h => hCan.1 e heH ⟨hva, h⟩
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e heH)).mp (hall e heH)
          intro v hv
          have hv2 : v.val ≠ a + 1 := fun h => hnotb (by convert hv; exact Fin.ext h.symm)
          exact sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2
        · intro e he
          have heH : e ∈ H := (𝒜.mp                 he).1
          have hvb : vb ∈ tripleVerts e := (𝒜.mp                 he).2
          have hnota : va ∉ tripleVerts e := fun h => hCan.1 e heH ⟨h, hvb⟩
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e heH)).mp (hall e heH)
          intro v hv
          have hv1 : v.val ≠ a := fun h => hnota (by convert hv; exact Fin.ext h.symm)
          exact sub2_of_ne_va a ha ψ_base u₁ u₂ v hv1
      · rintro ⟨hS, hA, hB⟩ e he
        by_cases hva : va ∈ tripleVerts e
        · have heA : e ∈ H_a := 𝒜.mpr                 ⟨he, hva⟩
          have hnotb : vb ∉ tripleVerts e := fun h => hCan.1 e he ⟨hva, h⟩
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e he)).mpr (hA e heA)
          intro v hv
          have hv2 : v.val ≠ a + 1 := fun h => hnotb (by convert hv; exact Fin.ext h.symm)
          exact sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2
        · by_cases hvb : vb ∈ tripleVerts e
          · have heB : e ∈ H_b := 𝒜.mpr                 ⟨he, hvb⟩
            refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e he)).mpr (hB e heB)
            intro v hv
            have hv1 : v.val ≠ a := fun h => hva (by convert hv; exact Fin.ext h.symm)
            exact sub2_of_ne_va a ha ψ_base u₁ u₂ v hv1
          · have heS : e ∈ H_S := 𝒜.mpr                 ⟨he, hva, hvb⟩
            refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e he)).mpr (hS e heS)
            intro v hv
            have hv1 : v.val ≠ a := fun h => hva (by convert hv; exact Fin.ext h.symm)
            have hv2 : v.val ≠ a + 1 := fun h => hvb (by convert hv; exact Fin.ext h.symm)
            have hma : (mergeMap a ha v).val ≠ a := fun h => by
              rcases (mergeMap_eq_a_iff a ha v).mp h with h1 | h2
              · exact hv1 h1
              · exact hv2 h2
            rw [sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2, sub1_of_ne_a a ψ_base u₁ _ hma]
    unfold validDens validCount
    rw [hfilt, dens_restrict_univ ht U_orig P_orig, hUorig_card]
    congr 1
    congr 1
    symm
    exact card_filter_equiv_domain eLift (P_five u₁ u₂) P_orig (fun _ => Iff.rfl)
  refine ⟨Y₀, Y₁, inferInstance, inferInstance, inferInstance, inferInstance, hNe0, hNe1,
    w, f₀, f₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro y₀ y₁; exact filter_card_div_le_one ht E_restS _
  · intro u y₀; exact filter_card_div_le_one ht E_aPriv _
  · intro u y₁; exact filter_card_div_le_one ht E_bPriv _
  · intro u₁ u₂; rw [hOrig_eq u₁ u₂, hPfive_factor u₁ u₂]
  · intro u; rw [hMerged_eq u, hPfive_factor u u]

lemma hasDenseCopies_merge_adjacent {k : ℕ} (H : Triples (k + 1))
    (a : ℕ) (ha : a < k) (hCan : CanMerge H a ha)
    (hH : HasDenseCopies H) :
    HasDenseCopies (mergeAdjacent H a ha) := by
  classical
  intro θ hθ
  obtain ⟨η, hη, hM_H⟩ := hH θ hθ
  let η₀ : ℝ := min η 1
  have hη₀ : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀1 : η₀ ≤ 1 := min_le_right η 1
  obtain ⟨K, δ', hδ', hDiag⟩ := diagonal_matrix_real hη₀ hη₀1
  let N_bad : ℕ := k + K
  refine ⟨δ', hδ', fun M' => ?_⟩
  obtain ⟨N_ram, hRam⟩ := ramsey_ordered_k k M' N_bad
  obtain ⟨M, hM⟩ := hM_H N_ram
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ_ram, hψ_ram, hH_dens⟩ := hM t ht A hA
  let P : (Fin k → Fin N_ram) → Prop := fun φ =>
    δ' ≤ validDens A (mergeAdjacent H a ha) (ψ_ram ∘ φ)
  rcases hRam P with ⟨ρ, hρ, hgood⟩ | ⟨ρ, hρ, hbad⟩
  · refine ⟨ψ_ram ∘ ρ, hψ_ram.comp hρ, fun φ hφ => ?_⟩
    simpa [P, 𝓮                  ] using hgood φ hφ
  · exfalso
    let baseBad : Fin k → Fin N_bad := fun x =>
      if _h1 : x.val < a then ⟨x.val, by omega⟩
      else if _h2 : x.val = a then ⟨a, by omega⟩
      else ⟨x.val + K, by omega⟩
    have hbaseBad_val : ∀ x : Fin k, (baseBad x).val =
        if x.val < a then x.val else if x.val = a then a else x.val + K := by
      intro x; dsimp only [baseBad]; split_ifs <;> rfl
    let slot : Fin K → Fin N_bad := fun idx => ⟨a + idx.val, by omega⟩
    let ψ_base : Fin k → Fin M := fun x => ψ_ram (ρ (baseBad x))
    let u_of : Fin K → Fin M := fun idx => ψ_ram (ρ (slot idx))
    obtain ⟨Y₀, Y₁, _, _, _, _, _, _, w, f₀, f₁, hw, hf₀, hf₁, hOrig, hMerg⟩ :=
      merge_validDens_factor a ha ht A H hCan ψ_base
    have hprod_pos : (0 : ℝ) < (𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ) :=
      mul_pos (𝒻.mpr            𝓚               ) (𝒻.mpr            𝓚               )
    have hOff : ∀ idx₁ idx₂ : Fin K, idx₁ < idx₂ →
        η₀ * (𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ) ≤
          ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ (u_of idx₁) y₀ * f₁ (u_of idx₂) y₁ := by
      intro idx₁ idx₂ hlt
      let φ₂ : Fin (k + 1) → Fin N_bad := sub2 a ha baseBad (slot idx₁) (slot idx₂)
      have hφ₂_val : ∀ y : Fin (k + 1), (φ₂ y).val =
          if y.val = a then a + idx₁.val
          else if y.val = a + 1 then a + idx₂.val
          else if y.val < a then y.val
          else (y.val - 1) + K := by
        intro y
        dsimp only [φ₂, sub2, slot]
        by_cases h1 : y.val = a
        · simp [h1]
        · by_cases h2 : y.val = a + 1
          · simp [h2]
          · simp only [h1, h2, ite_false]
            rw [hbaseBad_val, mergeMap_val]
            split_ifs <;> omega
      have hφ₂_sm : StrictMono φ₂ := by
        intro x y hxy
        change (φ₂ x).val < (φ₂ y).val
        rw [hφ₂_val, hφ₂_val]
        have hlt_val : idx₁.val < idx₂.val := hlt
        have hidx1 : idx₁.val < K := idx₁.isLt
        have hidx2 : idx₂.val < K := idx₂.isLt
        split_ifs <;> omega
      have hcomp2 : ψ_ram ∘ (ρ ∘ φ₂) = sub2 a ha ψ_base (u_of idx₁) (u_of idx₂) := by
        funext y
        simp only [𝒴                  , φ₂, sub2, ψ_base, u_of]
        split_ifs <;> rfl
      have hd := hH_dens (ρ ∘ φ₂) (hρ.comp hφ₂_sm)
      rw [hcomp2, hOrig (u_of idx₁) (u_of idx₂)] at hd
      have hd' : η₀ ≤ (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ (u_of idx₁) y₀ * f₁ (u_of idx₂) y₁) /
          ((𝒬            Y₀ : ℝ) * (𝒬            Y₁ : ℝ)) :=
        (min_le_left η 1).trans hd
      have hmul := (le_div_iff₀ hprod_pos).mp hd'
      linarith
    obtain ⟨idx, hidx⟩ := hDiag w (fun i => f₀ (u_of i)) (fun i => f₁ (u_of i)) hw
      (fun i y₀ => hf₀ (u_of i) y₀) (fun i y₁ => hf₁ (u_of i) y₁) hOff
    let φ₁ : Fin k → Fin N_bad := sub1 a baseBad (slot idx)
    have hφ₁_val : ∀ x : Fin k, (φ₁ x).val =
        if x.val = a then a + idx.val
        else if x.val < a then x.val
        else x.val + K := by
      intro x
      dsimp only [φ₁, sub1, slot]
      by_cases h1 : x.val = a
      · simp [h1]
      · simp only [h1, ite_false]
        rw [hbaseBad_val]
        split_ifs <;> omega
    have hφ₁_sm : StrictMono φ₁ := by
      intro x y hxy
      change (φ₁ x).val < (φ₁ y).val
      rw [hφ₁_val, hφ₁_val]
      have hidx_lt : idx.val < K := idx.isLt
      split_ifs <;> omega
    have hcomp1 : ψ_ram ∘ (ρ ∘ φ₁) = sub1 a ψ_base (u_of idx) := by
      funext x
      simp only [𝒴                  , φ₁, sub1, ψ_base, u_of]
      split_ifs <;> rfl
    have hge : δ' ≤ validDens A (mergeAdjacent H a ha) (ψ_ram ∘ (ρ ∘ φ₁)) := by
      rw [hcomp1, hMerg (u_of idx), le_div_iff₀ hprod_pos]
      linarith
    exact hbad φ₁ hφ₁_sm hge

/-!
### Section 7: 4-splitting of FitsSixColors 3-graphs, staged merging, and final proof of H2
-/

lemma hasDenseCopies_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂) {H₁ : Triples k₁} {H₂ : Triples k₂}
    (hH₁ : HasDenseCopies H₁) (hEq : H₂ = H₁.image (mapTriple (Fin.cast hk))) :
    HasDenseCopies H₂ := by
  subst hk
  have hsub : H₂ ⊆ H₁ := by
    rw [hEq]
    intro e he
    rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
    simpa [mapTriple] using he₀
  exact hasDenseCopies_mono hsub hH₁

lemma hasDenseCopies_merge_step {k₁ k₂ : ℕ} (hk : k₂ + 1 = k₁)
    (H₁ : Triples k₁) (a : ℕ) (ha : a < k₂)
    (hCan : CanMerge (H₁.image (mapTriple (Fin.cast hk.symm))) a ha)
    (hH₁ : HasDenseCopies H₁) :
    HasDenseCopies (H₁.image (mapTriple (fun x => mergeMap a ha (Fin.cast hk.symm x)))) := by
  subst hk
  have h1 : H₁.image (mapTriple (Fin.cast rfl)) = H₁ := by
    ext e
    simp only [𝒢               ]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩; simpa [mapTriple] using he₀
    · intro he; exact ⟨e, he, by simp [mapTriple]⟩
  rw [h1] at hCan
  have h2 : H₁.image (mapTriple (fun x => mergeMap a ha (Fin.cast rfl x))) =
      mergeAdjacent H₁ a ha := rfl
  rw [h2]
  exact hasDenseCopies_merge_adjacent H₁ a ha hCan hH₁

def ValidColorTriple (c₁ c₂ c₃ : Color) : Prop :=
  (c₁, c₂, c₃) = (Color.blue, Color.violet, Color.red) ∨
  (c₁, c₂, c₃) = (Color.green, Color.cyan, Color.blue) ∨
  (c₁, c₂, c₃) = (Color.green, Color.black, Color.red)

def isGreen : Color → Bool
  | Color.green => true
  | _ => false

def isBlue : Color → Bool
  | Color.blue => true
  | _ => false

def firstSlotOfColor : Color → ℕ
  | Color.green => 3
  | Color.blue => 3
  | Color.red => 3
  | Color.cyan => 0
  | Color.black => 0
  | Color.violet => 1

def secondSlotOfColor : Color → ℕ
  | Color.green => 0
  | Color.blue => 1
  | Color.cyan => 1
  | Color.red => 2
  | Color.black => 2
  | Color.violet => 2

def splitTriple {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr : Fin m × Fin m × Fin m) : Fin (4 * m) × Fin (4 * m) × Fin (4 * m) :=
  (⟨4 * tr.1.val + 3, by omega⟩,
   if isGreen (χ tr.1 tr.2.1) then ⟨4 * tr.2.1.val, by omega⟩
   else ⟨4 * tr.2.1.val + 1, by omega⟩,
   if isBlue (χ tr.1 tr.2.2) then ⟨4 * tr.2.2.val + 1, by omega⟩
   else ⟨4 * tr.2.2.val + 2, by omega⟩)

lemma splitTriple_vals {m : ℕ} (χ : Fin m → Fin m → Color) (tr : Fin m × Fin m × Fin m) :
    (splitTriple χ tr).1.val = 4 * tr.1.val + 3 ∧
    (splitTriple χ tr).2.1.val = 4 * tr.2.1.val + (if isGreen (χ tr.1 tr.2.1) then 0 else 1) ∧
    (splitTriple χ tr).2.2.val = 4 * tr.2.2.val + (if isBlue (χ tr.1 tr.2.2) then 1 else 2) := by
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [splitTriple]; cases isGreen (χ tr.1 tr.2.1) <;> simp
  · dsimp only [splitTriple]; cases isBlue (χ tr.1 tr.2.2) <;> simp

lemma splitTriple_mem_Um {m : ℕ} (χ : Fin m → Fin m → Color) (tr : Fin m × Fin m × Fin m)
    (h12 : tr.1 < tr.2.1) (h23 : tr.2.1 < tr.2.2)
    (hcol : ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2)) :
    splitTriple χ tr ∈ Um m := by
  unfold Um
  rw [𝒜                ]
  refine ⟨𝒩               _, ?_⟩
  have hvals := splitTriple_vals χ tr
  have h12v : tr.1.val < tr.2.1.val := h12
  have h23v : tr.2.1.val < tr.2.2.val := h23
  rcases hcol with h | h | h
  · have h1 : χ tr.1 tr.2.1 = Color.blue := congrArg Prod.fst h
    have h3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun p => p.2.2) h
    rw [h1, h3] at hvals
    simp only [isGreen, isBlue, 𝓘                 , ite_false] at hvals
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have h1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have h3 : χ tr.1 tr.2.2 = Color.blue := congrArg (fun p => p.2.2) h
    rw [h1, h3] at hvals
    simp only [isGreen, isBlue, ite_true] at hvals
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have h1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have h3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun p => p.2.2) h
    rw [h1, h3] at hvals
    simp only [isGreen, isBlue, 𝓘                 , ite_true, ite_false] at hvals
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma splitTriple_pair_slots {m : ℕ} (χ : Fin m → Fin m → Color) (tr : Fin m × Fin m × Fin m)
    (hcol : ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2))
    {p : Fin (4 * m) × Fin (4 * m)} (hp : p ∈ triplePairs (splitTriple χ tr)) :
    ∃ (u v : Fin m),
      p.1.val / 4 = u.val ∧ p.2.val / 4 = v.val ∧
      p.1.val % 4 = firstSlotOfColor (χ u v) ∧
      p.2.val % 4 = secondSlotOfColor (χ u v) := by
  have hvals := splitTriple_vals χ tr
  simp only [triplePairs, 𝒽                , 𝒶                   ] at hp
  rcases hcol with h | h | h
  · have hc1 : χ tr.1 tr.2.1 = Color.blue := congrArg Prod.fst h
    have hc2 : χ tr.2.1 tr.2.2 = Color.violet := congrArg (fun q => q.2.1) h
    have hc3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun q => q.2.2) h
    rw [hc1, hc3] at hvals
    simp only [isGreen, isBlue, 𝓘                 , ite_false] at hvals
    rcases hp with rfl | rfl | rfl
    · refine ⟨tr.1, tr.2.1, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc1]; dsimp only [firstSlotOfColor]; omega
      · rw [hc1]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.2.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc2]; dsimp only [firstSlotOfColor]; omega
      · rw [hc2]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc3]; dsimp only [firstSlotOfColor]; omega
      · rw [hc3]; dsimp only [secondSlotOfColor]; omega
  · have hc1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have hc2 : χ tr.2.1 tr.2.2 = Color.cyan := congrArg (fun q => q.2.1) h
    have hc3 : χ tr.1 tr.2.2 = Color.blue := congrArg (fun q => q.2.2) h
    rw [hc1, hc3] at hvals
    simp only [isGreen, isBlue, ite_true] at hvals
    rcases hp with rfl | rfl | rfl
    · refine ⟨tr.1, tr.2.1, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc1]; dsimp only [firstSlotOfColor]; omega
      · rw [hc1]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.2.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc2]; dsimp only [firstSlotOfColor]; omega
      · rw [hc2]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc3]; dsimp only [firstSlotOfColor]; omega
      · rw [hc3]; dsimp only [secondSlotOfColor]; omega
  · have hc1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have hc2 : χ tr.2.1 tr.2.2 = Color.black := congrArg (fun q => q.2.1) h
    have hc3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun q => q.2.2) h
    rw [hc1, hc3] at hvals
    simp only [isGreen, isBlue, 𝓘                 , ite_true, ite_false] at hvals
    rcases hp with rfl | rfl | rfl
    · refine ⟨tr.1, tr.2.1, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc1]; dsimp only [firstSlotOfColor]; omega
      · rw [hc1]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.2.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc2]; dsimp only [firstSlotOfColor]; omega
      · rw [hc2]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc3]; dsimp only [firstSlotOfColor]; omega
      · rw [hc3]; dsimp only [secondSlotOfColor]; omega

lemma splitTriple_vert_unique_block {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr : Fin m × Fin m × Fin m) (h12 : tr.1 < tr.2.1) (h23 : tr.2.1 < tr.2.2)
    {x y : Fin (4 * m)} (hx : x ∈ tripleVerts (splitTriple χ tr))
    (hy : y ∈ tripleVerts (splitTriple χ tr)) (hblk : x.val / 4 = y.val / 4) : x = y := by
  have hvals := splitTriple_vals χ tr
  have h12v : tr.1.val < tr.2.1.val := h12
  have h23v : tr.2.1.val < tr.2.2.val := h23
  simp only [tripleVerts, 𝒽                , 𝒶                   ] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (try rfl) <;> (exfalso; split_ifs at hvals <;> omega)

lemma splitTriple_block_set {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr : Fin m × Fin m × Fin m)
    {x : Fin (4 * m)} (hx : x ∈ tripleVerts (splitTriple χ tr)) :
    x.val / 4 = tr.1.val ∨ x.val / 4 = tr.2.1.val ∨ x.val / 4 = tr.2.2.val := by
  have hvals := splitTriple_vals χ tr
  simp only [tripleVerts, 𝒽                , 𝒶                   ] at hx
  rcases hx with rfl | rfl | rfl <;> (split_ifs at hvals <;> omega)

lemma splitTriple_slot_unique {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr₁ tr₂ : Fin m × Fin m × Fin m)
    (h12_1 : tr₁.1 < tr₁.2.1) (h23_1 : tr₁.2.1 < tr₁.2.2)
    (hcol₁ : ValidColorTriple (χ tr₁.1 tr₁.2.1) (χ tr₁.2.1 tr₁.2.2) (χ tr₁.1 tr₁.2.2))
    (h12_2 : tr₂.1 < tr₂.2.1) (h23_2 : tr₂.2.1 < tr₂.2.2)
    (hcol₂ : ValidColorTriple (χ tr₂.1 tr₂.2.1) (χ tr₂.2.1 tr₂.2.2) (χ tr₂.1 tr₂.2.2))
    {x₁ x₂ : Fin (4 * m)}
    (hx₁ : x₁ ∈ tripleVerts (splitTriple χ tr₁))
    (hx₂ : x₂ ∈ tripleVerts (splitTriple χ tr₂))
    (hxb : x₁.val / 4 = x₂.val / 4)
    {p₁ p₂ : Fin (4 * m) × Fin (4 * m)}
    (hp₁ : p₁ ∈ triplePairs (splitTriple χ tr₁))
    (hp₂ : p₂ ∈ triplePairs (splitTriple χ tr₂))
    (hpb1 : p₁.1.val / 4 = p₂.1.val / 4) (hpb2 : p₁.2.val / 4 = p₂.2.val / 4) :
    x₁ = x₂ := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hfs₁, hss₁⟩ := splitTriple_pair_slots χ tr₁ hcol₁ hp₁
  obtain ⟨u₂, v₂, hu₂, hv₂, hfs₂, hss₂⟩ := splitTriple_pair_slots χ tr₂ hcol₂ hp₂
  have hu : u₁ = u₂ := Fin.ext (by omega)
  have hv : v₁ = v₂ := Fin.ext (by omega)
  have hp_eq : p₁ = p₂ := by
    apply Prod.ext
    · apply Fin.ext; subst hu; subst hv; omega
    · apply Fin.ext; subst hu; subst hv; omega
  have hp1_v := pair_verts_mem hp₁
  have hp2_v := pair_verts_mem hp₂
  by_cases h1 : x₁.val / 4 = p₁.1.val / 4
  · have heq1 : x₁ = p₁.1 := splitTriple_vert_unique_block χ tr₁ h12_1 h23_1 hx₁ hp1_v.1 h1
    have heq2 : x₂ = p₂.1 := splitTriple_vert_unique_block χ tr₂ h12_2 h23_2 hx₂ hp2_v.1 (by omega)
    rw [heq1, heq2, hp_eq]
  · by_cases h2 : x₁.val / 4 = p₁.2.val / 4
    · have heq1 : x₁ = p₁.2 := splitTriple_vert_unique_block χ tr₁ h12_1 h23_1 hx₁ hp1_v.2 h2
      have heq2 : x₂ = p₂.2 := splitTriple_vert_unique_block χ tr₂ h12_2 h23_2 hx₂ hp2_v.2 (by omega)
      rw [heq1, heq2, hp_eq]
    · have htr_eq : tr₁ = tr₂ := by
        let w : Fin m := ⟨x₁.val / 4, by omega⟩
        have hwv : w.val = x₁.val / 4 := rfl
        have hne_uv : u₁ ≠ v₁ := by
          have hvals := splitTriple_vals χ tr₁
          have h12v : tr₁.1.val < tr₁.2.1.val := h12_1
          have h23v : tr₁.2.1.val < tr₁.2.2.val := h23_1
          simp only [triplePairs, 𝒽                , 𝒶                   ] at hp₁
          intro heq
          have heqv := congrArg Fin.val heq
          rcases hp₁ with rfl | rfl | rfl <;>
            (dsimp only at hu₁ hv₁; split_ifs at hvals <;> omega)
        have hne_uw : u₁ ≠ w := fun heq => h1 (by have := congrArg Fin.val heq; omega)
        have hne_vw : v₁ ≠ w := fun heq => h2 (by have := congrArg Fin.val heq; omega)
        have hc_uvw : ({u₁, v₁, w} : Finset (Fin m)).card = 3 := by
          rw [𝓩                            (by simp [hne_uv, hne_uw]),
            𝓩                            (by simp [hne_vw]), 𝔑                    ]
        have hS1 : ({tr₁.1, tr₁.2.1, tr₁.2.2} : Finset (Fin m)) = {u₁, v₁, w} := by
          have hsub : ({u₁, v₁, w} : Finset (Fin m)) ⊆ {tr₁.1, tr₁.2.1, tr₁.2.2} := by
            intro z hz
            simp only [𝒽                , 𝒶                   ] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · have hb := splitTriple_block_set χ tr₁ hp1_v.1
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₁ hp1_v.2
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₁ hx₁
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
          have hc2 : ({tr₁.1, tr₁.2.1, tr₁.2.2} : Finset (Fin m)).card = 3 :=
            card_triple_fin h12_1 h23_1
          exact (𝓦                              hsub (by omega)).symm
        have hS2 : ({tr₂.1, tr₂.2.1, tr₂.2.2} : Finset (Fin m)) = {u₁, v₁, w} := by
          have hsub : ({u₁, v₁, w} : Finset (Fin m)) ⊆ {tr₂.1, tr₂.2.1, tr₂.2.2} := by
            intro z hz
            simp only [𝒽                , 𝒶                   ] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · have hb := splitTriple_block_set χ tr₂ hp2_v.1
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₂ hp2_v.2
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₂ hx₂
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
          have hc2 : ({tr₂.1, tr₂.2.1, tr₂.2.2} : Finset (Fin m)).card = 3 :=
            card_triple_fin h12_2 h23_2
          exact (𝓦                              hsub (by omega)).symm
        have hst := sorted_triple_eq h12_1 h23_1 h12_2 h23_2 (hS1.trans hS2.symm)
        exact Prod.ext hst.1 (Prod.ext hst.2.1 hst.2.2)
      subst htr_eq
      exact splitTriple_vert_unique_block χ tr₁ h12_1 h23_1 hx₁ hx₂ hxb

def stageProj (m s : ℕ) (hs : s ≤ 3 * m) (x : Fin (4 * m)) : Fin (4 * m - s) :=
  if _h_end : s = 3 * m then
    ⟨x.val / 4, by omega⟩
  else
    let v := m - 1 - s / 3
    let r := s % 3
    let w := x.val / 4
    let c := x.val % 4
    if _hw1 : w < v then ⟨x.val, by omega⟩
    else if _hw2 : w = v then ⟨4 * v + (if c ≤ r then 0 else c - r), by split_ifs <;> omega⟩
    else ⟨4 * v + (4 - r) + (w - v - 1), by omega⟩

lemma stageProj_val (m s : ℕ) (hs : s ≤ 3 * m) (x : Fin (4 * m)) :
    (stageProj m s hs x).val =
      if s = 3 * m then x.val / 4
      else
        let v := m - 1 - s / 3
        let r := s % 3
        let w := x.val / 4
        let c := x.val % 4
        if w < v then x.val
        else if w = v then 4 * v + (if c ≤ r then 0 else c - r)
        else 4 * v + (4 - r) + (w - v - 1) := by
  dsimp only [stageProj]; split_ifs <;> rfl

lemma stageProj_block (m s : ℕ) (hs : s ≤ 3 * m) (x y : Fin (4 * m))
    (h : stageProj m s hs x = stageProj m s hs y) : x.val / 4 = y.val / 4 := by
  have hv := congrArg Fin.val h
  rw [stageProj_val, stageProj_val] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

lemma stageProj_zero (m : ℕ) (x : Fin (4 * m)) :
    (stageProj m 0 (𝓼           _) x).val = x.val := by
  rw [stageProj_val]
  dsimp only
  split_ifs <;> omega

lemma stageProj_end (m : ℕ) (x : Fin (4 * m)) :
    (stageProj m (3 * m) le_rfl x).val = x.val / 4 := by
  rw [stageProj_val]
  simp

lemma stageProj_step (m s : ℕ) (hs : s < 3 * m) (x : Fin (4 * m)) :
    let v := m - 1 - s / 3
    let hk : (4 * m - (s + 1)) + 1 = 4 * m - s := by omega
    let hv : 4 * v < 4 * m - (s + 1) := by omega
    stageProj m (s + 1) (by omega) x =
      mergeMap (4 * v) hv (Fin.cast hk.symm (stageProj m s (by omega) x)) := by
  intro v hk hv
  apply Fin.ext
  rw [stageProj_val, mergeMap_val, Fin.val_cast, stageProj_val]
  dsimp only
  split_ifs <;> omega

lemma mem_tripleVerts_mapTriple {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    {e : Fin k₁ × Fin k₁ × Fin k₁} {y : Fin k₂}
    (hy : y ∈ tripleVerts (mapTriple f e)) :
    ∃ x ∈ tripleVerts e, f x = y := by
  simp only [mapTriple, tripleVerts, 𝒽                , 𝒶                   ] at hy ⊢
  rcases hy with rfl | rfl | rfl
  · exact ⟨e.1, Or.inl rfl, rfl⟩
  · exact ⟨e.2.1, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨e.2.2, Or.inr (Or.inr rfl), rfl⟩

lemma mem_triplePairs_mapTriple {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    {e : Fin k₁ × Fin k₁ × Fin k₁} {q : Fin k₂ × Fin k₂}
    (hq : q ∈ triplePairs (mapTriple f e)) :
    ∃ p ∈ triplePairs e, (f p.1, f p.2) = q := by
  simp only [mapTriple, triplePairs, 𝒽                , 𝒶                   ] at hq ⊢
  rcases hq with rfl | rfl | rfl
  · exact ⟨(e.1, e.2.1), Or.inl rfl, rfl⟩
  · exact ⟨(e.2.1, e.2.2), Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨(e.1, e.2.2), Or.inr (Or.inr rfl), rfl⟩

lemma hasDenseCopies_of_validColorTriples {m : ℕ} (hm : 1 ≤ m)
    (χ : Fin m → Fin m → Color) (F_ord : Triples m)
    (hOrd : ∀ tr ∈ F_ord, tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
      ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2)) :
    HasDenseCopies F_ord := by
  let F_split : Triples (4 * m) := F_ord.image (splitTriple χ)
  have hSplit_sub : F_split ⊆ Um m := by
    intro e he
    rcases 𝒢.mp                he with ⟨tr, htr, rfl⟩
    rcases hOrd tr htr with ⟨h12, h23, hcol⟩
    exact splitTriple_mem_Um χ tr h12 h23 hcol
  have hSplit_dense : HasDenseCopies F_split :=
    hasDenseCopies_mono hSplit_sub (hasDenseCopies_Um m hm)
  have hStage : ∀ (s : ℕ) (hs : s ≤ 3 * m),
      HasDenseCopies (F_split.image (mapTriple (stageProj m s hs))) := by
    intro s
    induction s with
    | zero =>
      intro hs
      have hEq : F_split.image (mapTriple (stageProj m 0 hs)) =
          F_split.image (mapTriple (Fin.cast (show 4 * m = 4 * m - 0 by omega))) := by
        apply 𝓱                 
        intro e _
        simp only [mapTriple, Prod.mk.injEq]
        exact ⟨Fin.ext (stageProj_zero m e.1), Fin.ext (stageProj_zero m e.2.1),
          Fin.ext (stageProj_zero m e.2.2)⟩
      exact hasDenseCopies_cast (show 4 * m = 4 * m - 0 by omega) hSplit_dense hEq
    | succ s ih =>
      intro hs
      have hs_lt : s < 3 * m := by omega
      let v := m - 1 - s / 3
      let hk : (4 * m - (s + 1)) + 1 = 4 * m - s := by omega
      let hv : 4 * v < 4 * m - (s + 1) := by omega
      let Hs : Triples (4 * m - s) := F_split.image (mapTriple (stageProj m s (by omega)))
      have hHs : HasDenseCopies Hs := ih (by omega)
      let f_cast : Fin (4 * m) → Fin ((4 * m - (s + 1)) + 1) :=
        fun x => Fin.cast hk.symm (stageProj m s (by omega) x)
      have hImg_cast : Hs.image (mapTriple (Fin.cast hk.symm)) =
          F_split.image (mapTriple f_cast) := by
        dsimp only [Hs]
        rw [𝓔                 ]
        rfl
      have hCan : CanMerge (Hs.image (mapTriple (Fin.cast hk.symm))) (4 * v) hv := by
        rw [hImg_cast]
        refine ⟨?_, ?_⟩
        · intro e he ⟨hva, hvb⟩
          rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
          rcases 𝒢.mp                he₀ with ⟨tr, htr, rfl⟩
          rcases hOrd tr htr with ⟨h12, h23, _⟩
          obtain ⟨x₁, hx₁, hfx₁⟩ := mem_tripleVerts_mapTriple f_cast hva
          obtain ⟨x₂, hx₂, hfx₂⟩ := mem_tripleVerts_mapTriple f_cast hvb
          have hstep1 := stageProj_step m s hs_lt x₁
          have hstep2 := stageProj_step m s hs_lt x₂
          have hmeq : stageProj m (s + 1) hs x₁ = stageProj m (s + 1) hs x₂ := by
            rw [hstep1, hstep2]
            change mergeMap (4 * v) hv (f_cast x₁) = mergeMap (4 * v) hv (f_cast x₂)
            rw [hfx₁, hfx₂]
            apply Fin.ext
            rw [mergeMap_val, mergeMap_val]
            dsimp only
            split_ifs <;> omega
          have hblk : x₁.val / 4 = x₂.val / 4 := stageProj_block m (s + 1) hs x₁ x₂ hmeq
          have hx_eq : x₁ = x₂ := splitTriple_vert_unique_block χ tr h12 h23 hx₁ hx₂ hblk
          subst hx_eq
          have hval := congrArg Fin.val (hfx₁.symm.trans hfx₂)
          dsimp only at hval
          omega
        · intro e₁ he₁ hva e₂ he₂ hvb p₁ hp₁ p₂ hp₂ hmeq_p
          rcases 𝒢.mp                he₁ with ⟨e₀₁, he₀₁, rfl⟩
          rcases 𝒢.mp                he₀₁ with ⟨tr₁, htr₁, rfl⟩
          rcases 𝒢.mp                he₂ with ⟨e₀₂, he₀₂, rfl⟩
          rcases 𝒢.mp                he₀₂ with ⟨tr₂, htr₂, rfl⟩
          rcases hOrd tr₁ htr₁ with ⟨h12_1, h23_1, hcol₁⟩
          rcases hOrd tr₂ htr₂ with ⟨h12_2, h23_2, hcol₂⟩
          obtain ⟨x₁, hx₁, hfx₁⟩ := mem_tripleVerts_mapTriple f_cast hva
          obtain ⟨x₂, hx₂, hfx₂⟩ := mem_tripleVerts_mapTriple f_cast hvb
          obtain ⟨q₁, hq₁, hfq₁⟩ := mem_triplePairs_mapTriple f_cast hp₁
          obtain ⟨q₂, hq₂, hfq₂⟩ := mem_triplePairs_mapTriple f_cast hp₂
          have hx_next : stageProj m (s + 1) hs x₁ = stageProj m (s + 1) hs x₂ := by
            rw [stageProj_step m s hs_lt x₁, stageProj_step m s hs_lt x₂]
            change mergeMap (4 * v) hv (f_cast x₁) = mergeMap (4 * v) hv (f_cast x₂)
            rw [hfx₁, hfx₂]
            apply Fin.ext
            rw [mergeMap_val, mergeMap_val]
            dsimp only
            split_ifs <;> omega
          have hxb : x₁.val / 4 = x₂.val / 4 := stageProj_block m (s + 1) hs x₁ x₂ hx_next
          have hq1_next : stageProj m (s + 1) hs q₁.1 = stageProj m (s + 1) hs q₂.1 := by
            rw [stageProj_step m s hs_lt q₁.1, stageProj_step m s hs_lt q₂.1]
            have h1 : f_cast q₁.1 = p₁.1 := congrArg Prod.fst hfq₁
            have h2 : f_cast q₂.1 = p₂.1 := congrArg Prod.fst hfq₂
            change mergeMap (4 * v) hv (f_cast q₁.1) = mergeMap (4 * v) hv (f_cast q₂.1)
            rw [h1, h2]
            exact congrArg Prod.fst hmeq_p
          have hq2_next : stageProj m (s + 1) hs q₁.2 = stageProj m (s + 1) hs q₂.2 := by
            rw [stageProj_step m s hs_lt q₁.2, stageProj_step m s hs_lt q₂.2]
            have h1 : f_cast q₁.2 = p₁.2 := congrArg Prod.snd hfq₁
            have h2 : f_cast q₂.2 = p₂.2 := congrArg Prod.snd hfq₂
            change mergeMap (4 * v) hv (f_cast q₁.2) = mergeMap (4 * v) hv (f_cast q₂.2)
            rw [h1, h2]
            exact congrArg Prod.snd hmeq_p
          have hqb1 : q₁.1.val / 4 = q₂.1.val / 4 := stageProj_block m (s + 1) hs q₁.1 q₂.1 hq1_next
          have hqb2 : q₁.2.val / 4 = q₂.2.val / 4 := stageProj_block m (s + 1) hs q₁.2 q₂.2 hq2_next
          have hx_eq : x₁ = x₂ :=
            splitTriple_slot_unique χ tr₁ tr₂ h12_1 h23_1 hcol₁ h12_2 h23_2 hcol₂
              hx₁ hx₂ hxb hq₁ hq₂ hqb1 hqb2
          subst hx_eq
          have hval := congrArg Fin.val (hfx₁.symm.trans hfx₂)
          dsimp only at hval
          omega
      have hNext := hasDenseCopies_merge_step hk Hs (4 * v) hv hCan hHs
      have hImg_eq : F_split.image (mapTriple (stageProj m (s + 1) hs)) =
          Hs.image (mapTriple (fun x => mergeMap (4 * v) hv (Fin.cast hk.symm x))) := by
        dsimp only [Hs]
        rw [𝓔                  (s := F_split)]
        apply 𝓱                 
        intro e _
        simp only [𝒴                  , mapTriple, Prod.mk.injEq]
        exact ⟨stageProj_step m s hs_lt e.1, stageProj_step m s hs_lt e.2.1,
          stageProj_step m s hs_lt e.2.2⟩
      rw [hImg_eq]
      exact hNext
  have hEnd := hStage (3 * m) le_rfl
  have hEnd_eq : F_ord = (F_split.image (mapTriple (stageProj m (3 * m) le_rfl))).image
      (mapTriple (Fin.cast (show 4 * m - 3 * m = m by omega))) := by
    dsimp only [F_split]
    rw [𝓔                 , 𝓔                 ]
    ext ⟨i, j, k⟩
    simp only [𝒢               , 𝒴                  ]
    constructor
    · intro htr
      refine ⟨(i, j, k), htr, ?_⟩
      have hvals := splitTriple_vals χ (i, j, k)
      dsimp only at hvals
      simp only [mapTriple, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      · rw [Fin.val_cast, stageProj_end]; omega
      · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
      · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
    · rintro ⟨⟨i₀, j₀, k₀⟩, htr₀, heq⟩
      have hvals := splitTriple_vals χ (i₀, j₀, k₀)
      dsimp only at hvals
      have hid : mapTriple (Fin.cast (show 4 * m - 3 * m = m by omega))
          (mapTriple (stageProj m (3 * m) le_rfl) (splitTriple χ (i₀, j₀, k₀))) = (i₀, j₀, k₀) := by
        simp only [mapTriple, Prod.mk.injEq]
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
        · rw [Fin.val_cast, stageProj_end]; omega
        · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
        · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
      rw [hid] at heq
      rwa [← heq]
  exact hasDenseCopies_cast (show 4 * m - 3 * m = m by omega) hEnd hEnd_eq

lemma prove_H2 : OMA.R_arxiv_2305_11749_R1_H2_R1.H2 := by
  classical
  intro m F _hT hSix θ hθ
  by_cases hm3 : m < 3
  · refine ⟨m, fun t ht A _hA => ?_⟩
    refine ⟨Equiv.refl (Fin m), id, fun _ _ => ⟨0, ht⟩, strictMono_id, ?_⟩
    intro i j k hij hjk _
    have hi : i.val < j.val := hij
    have hj : j.val < k.val := hjk
    omega
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨e, _cut, χ, hχ⟩ := hSix
    let F_ord : Triples m :=
      𝒞.filter           (fun tr : Fin m × Fin m × Fin m =>
        tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
        ({e tr.1, e tr.2.1, e tr.2.2} : Finset (Fin m)) ∈ F)
    have hOrd : ∀ tr ∈ F_ord, tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
        ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2) := by
      intro tr htr
      have hm' := (𝒜.mp                 htr).2
      refine ⟨hm'.1, hm'.2.1, ?_⟩
      have hc := hχ tr.1 tr.2.1 tr.2.2 hm'.1 hm'.2.1 hm'.2.2
      rcases hc with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hDense := hasDenseCopies_of_validColorTriples hm1 χ F_ord hOrd
    obtain ⟨η, hη, hM⟩ := hDense θ hθ
    obtain ⟨M, hM'⟩ := hM m
    refine ⟨M, fun t ht A hA => ?_⟩
    obtain ⟨ψ, hψ, hdens⟩ := hM' t ht A hA
    have hge := hdens id strictMono_id
    have hcnt_pos : 0 < validCount A F_ord ψ := by
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ (m * m) := pow_pos (𝒻.mpr            ht) _
      have hreal : (0 : ℝ) < (validCount A F_ord ψ : ℝ) := by
        unfold validDens at hge
        have h1 : η * (t : ℝ) ^ (m * m) ≤ (validCount A F_ord (ψ ∘ id) : ℝ) :=
          (le_div_iff₀ ht_pos).mp hge
        have h2 : 0 < η * (t : ℝ) ^ (m * m) := mul_pos hη ht_pos
        simpa using lt_of_lt_of_le h2 h1
      exact 𝒻.mp            hreal
    unfold validCount at hcnt_pos
    obtain ⟨c, hc⟩ := 𝔒.mp               hcnt_pos
    have hc_valid := (𝒜.mp                 hc).2
    refine ⟨e, ψ, fun i j => c (i, j), hψ, fun i j k hij hjk hmem => ?_⟩
    have htr : (i, j, k) ∈ F_ord :=
      𝒜.mpr                 ⟨𝒩               _, hij, hjk, hmem⟩
    exact hc_valid (i, j, k) htr

end OMA.Proof_arxiv_2305_11749_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2305_11749_R1_H2_R1.H2 :=
  OMA.Proof_arxiv_2305_11749_R1_H2_R1_H2.prove_H2

