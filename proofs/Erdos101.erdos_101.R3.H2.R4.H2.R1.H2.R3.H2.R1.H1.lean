import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R3.H2.R4.H2.R1.H2.R3.H2.R1.H1`:
extracting a 4-colored complete bipartite rectangle `K_{s,s}` with disjoint anchor classes
`A, C, D, E` via 4-coloring averaging and elementary Kővári–Sós–Turán double counting.
-/

-- Credit: @longvvy

namespace Erdos101FourColorKstProof

open EuclideanGeometry
open scoped Classical

/-- Two distinct points `x ≠ y` lying on a line `line[ℝ, a, b]` (with `a ≠ b`) determine that line. -/
private lemma line_eq_of_mem_of_ne {a b x y : ℝ²} (hab : a ≠ b)
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hxy : x ≠ y) :
    line[ℝ, a, b] = line[ℝ, x, y] := by
  have hle : line[ℝ, x, y] ≤ line[ℝ, a, b] := by
    rw [affineSpan_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hdir_le : (line[ℝ, x, y]).direction ≤ (line[ℝ, a, b]).direction :=
    AffineSubspace.direction_le hle
  have hfin_xy : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin_ab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hdir_eq : (line[ℝ, x, y]).direction = (line[ℝ, a, b]).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin_xy, hfin_ab])
  have hmem_xy : x ∈ line[ℝ, x, y] := left_mem_affineSpan_pair ℝ x y
  refine le_antisymm ?_ hle
  intro z hz
  have hsub : z -ᵥ x ∈ (line[ℝ, a, b]).direction := AffineSubspace.vsub_mem_direction hz hx
  rw [← hdir_eq] at hsub
  have := AffineSubspace.vadd_mem_of_mem_direction hsub hmem_xy
  simpa [vsub_vadd] using this

/-- For 4 pairwise distinct elements `x₀, x₁, x₂, x₃` of a finite type `α`, exactly
`Fintype.card (α → Fin 4) / 256` maps `α → Fin 4` assign them `(0, 1, 2, 3)`. -/
private lemma card_four_colorings_fixed {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    256 * (Finset.univ.filter fun col : α → Fin 4 =>
        col x₀ = 0 ∧ col x₁ = 1 ∧ col x₂ = 2 ∧ col x₃ = 3).card =
      Fintype.card (α → Fin 4) := by
  let P (c : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Finset (α → Fin 4) :=
    Finset.univ.filter fun col : α → Fin 4 =>
      col x₀ = c.1 ∧ col x₁ = c.2.1 ∧ col x₂ = c.2.2.1 ∧ col x₃ = c.2.2.2
  have hsame : ∀ c : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      (P c).card = (P (0, 1, 2, 3)).card := by
    intro c
    let shift (c : Fin 4 × Fin 4 × Fin 4 × Fin 4) (col : α → Fin 4) : α → Fin 4 :=
      fun x =>
        if x = x₀ then col x + c.1
        else if x = x₁ then col x + (c.2.1 - 1)
        else if x = x₂ then col x + (c.2.2.1 - 2)
        else if x = x₃ then col x + (c.2.2.2 - 3)
        else col x
    let unshift (c : Fin 4 × Fin 4 × Fin 4 × Fin 4) (col : α → Fin 4) : α → Fin 4 :=
      fun x =>
        if x = x₀ then col x - c.1
        else if x = x₁ then col x - (c.2.1 - 1)
        else if x = x₂ then col x - (c.2.2.1 - 2)
        else if x = x₃ then col x - (c.2.2.2 - 3)
        else col x
    symm
    refine Finset.card_bij (fun col _ => shift c col) ?_ ?_ ?_
    · intro col hcol
      rcases (Finset.mem_filter.mp hcol).2 with ⟨hc0, hc1, hc2, hc3⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · simp [shift, hc0]
      · simp [shift, h01.symm, hc1]
      · simp [shift, h02.symm, h12.symm, hc2]
      · simp [shift, h03.symm, h13.symm, h23.symm, hc3]
    · intro col₁ _ col₂ _ heq
      funext x
      have hx := congrFun heq x
      dsimp only [shift] at hx
      split_ifs at hx
      · exact add_right_cancel hx
      · exact add_right_cancel hx
      · exact add_right_cancel hx
      · exact add_right_cancel hx
      · exact hx
    · intro col hcol
      rcases (Finset.mem_filter.mp hcol).2 with ⟨hc0, hc1, hc2, hc3⟩
      refine ⟨unshift c col, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · simp [unshift, hc0]
        · simp [unshift, h01.symm, hc1]
        · simp [unshift, h02.symm, h12.symm, hc2]
        · simp [unshift, h03.symm, h13.symm, h23.symm, hc3]
      · funext x
        dsimp only [shift, unshift]
        split_ifs <;> abel
  have hpart : (Finset.univ : Finset (α → Fin 4)) =
      Finset.univ.biUnion P := by
    ext col
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    exact ⟨(col x₀, col x₁, col x₂, col x₃), trivial, by simp [P]⟩
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)) : Set _) P := by
    intro c₁ _ c₂ _ hne
    change Disjoint (P c₁) (P c₂)
    rw [Finset.disjoint_left]
    intro col h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨a0, a1, a2, a3⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨b0, b1, b2, b3⟩
    exact hne (Prod.ext (a0.symm.trans b0)
      (Prod.ext (a1.symm.trans b1) (Prod.ext (a2.symm.trans b2) (a3.symm.trans b3))))
  have hcard : Fintype.card (α → Fin 4) =
      ∑ c : Fin 4 × Fin 4 × Fin 4 × Fin 4, (P c).card := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion (fun c₁ h1 c₂ h2 hne => hdisj h1 h2 hne)]
  rw [hcard]
  have hsum : ∑ c : Fin 4 × Fin 4 × Fin 4 × Fin 4, (P c).card =
      ∑ _c : Fin 4 × Fin 4 × Fin 4 × Fin 4, (P (0, 1, 2, 3)).card :=
    Finset.sum_congr rfl fun c _ => hsame c
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h256 : Fintype.card (Fin 4 × Fin 4 × Fin 4 × Fin 4) = 256 := by
    simp [Fintype.card_prod]
  rw [h256]

/-- Descending factorial lower bound: if `m + s ≤ n` then `m ^ s ≤ n.descFactorial s`. -/
private lemma pow_le_descFactorial {n m s : ℕ} (h : m + s ≤ n) :
    m ^ s ≤ n.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.descFactorial_succ]
    have h1 : m ≤ n - s := by omega
    have h2 : m ^ s ≤ n.descFactorial s := ih (by omega)
    calc m ^ s * m = m * m ^ s := by ring
      _ ≤ (n - s) * n.descFactorial s := Nat.mul_le_mul h1 h2

/-- Descending factorial upper bound: `n.descFactorial s ≤ n ^ s`. -/
private lemma descFactorial_le_pow (n s : ℕ) : n.descFactorial s ≤ n ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    calc (n - s) * n.descFactorial s ≤ n * n ^ s := Nat.mul_le_mul (Nat.sub_le n s) ih
      _ = n ^ s * n := by ring

/-- Pure `ℕ` Kővári–Sós–Turán extraction: a bipartite graph on `A₁ × C₁` with `|A₁|, |C₁| ≤ 1024*m`
and `256 * |E| ≥ (1024*m)^2` contains a complete bipartite subgraph `K_{s, s}` once
`m = s * 1024^s + s + 1`. -/
private lemma extract_kss {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ : Finset α} {C₁ : Finset β} {E : Finset (α × β)}
    (hEsub : E ⊆ A₁ ×ˢ C₁)
    {s : ℕ} (hs : 1 ≤ s)
    (hA : A₁.card ≤ 1024 * (s * 1024 ^ s + s + 1))
    (hC : C₁.card ≤ 1024 * (s * 1024 ^ s + s + 1))
    (hdense : (1024 * (s * 1024 ^ s + s + 1)) ^ 2 ≤ 256 * E.card) :
    ∃ A' ⊆ A₁, ∃ C' ⊆ C₁, s ≤ A'.card ∧ s ≤ C'.card ∧
      ∀ a ∈ A', ∀ c ∈ C', (a, c) ∈ E := by
  set m := s * 1024 ^ s + s + 1
  set t := 1024 * m
  let N (a : α) : Finset β := C₁.filter (fun c => (a, c) ∈ E)
  have hE_eq : E.card = ∑ a ∈ A₁, (N a).card := by
    have hfilt : E = (A₁ ×ˢ C₁).filter (fun p => p ∈ E) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun hp => ⟨hEsub hp, hp⟩, fun h => h.2⟩
    rw [hfilt, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [N, Finset.card_filter]
  -- High-degree vertices H = {a ∈ A₁ | 2 * m ≤ (N a).card}
  let H := A₁.filter (fun a => 2 * m ≤ (N a).card)
  let L := A₁.filter (fun a => ¬ (2 * m ≤ (N a).card))
  have hsum_split : ∑ a ∈ A₁, (N a).card = ∑ a ∈ H, (N a).card + ∑ a ∈ L, (N a).card :=
    (Finset.sum_filter_add_sum_filter_not A₁ (fun a => 2 * m ≤ (N a).card) _).symm
  have hL_le : 512 * ∑ a ∈ L, (N a).card ≤ t ^ 2 := by
    calc 512 * ∑ a ∈ L, (N a).card
        = ∑ a ∈ L, 512 * (N a).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _a ∈ L, t := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hlt := (Finset.mem_filter.mp ha).2
          omega
      _ = L.card * t := by simp
      _ ≤ A₁.card * t := Nat.mul_le_mul_right t (Finset.card_filter_le _ _)
      _ ≤ t * t := Nat.mul_le_mul_right t hA
      _ = t ^ 2 := (sq t).symm
  have hH_sum : t ^ 2 ≤ 512 * ∑ a ∈ H, (N a).card := by
    have h512 : 2 * t ^ 2 ≤ 512 * ∑ a ∈ A₁, (N a).card := by
      rw [← hE_eq]; omega
    rw [hsum_split, mul_add] at h512
    omega
  have hH_card : 2 * m ≤ H.card := by
    have hupper : ∑ a ∈ H, (N a).card ≤ H.card * t := by
      calc ∑ a ∈ H, (N a).card
          ≤ ∑ _a ∈ H, C₁.card := Finset.sum_le_sum fun a _ => Finset.card_filter_le _ _
        _ = H.card * C₁.card := by simp
        _ ≤ H.card * t := Nat.mul_le_mul_left _ hC
    have h1 : t * t ≤ (512 * H.card) * t := by
      calc t * t = t ^ 2 := (sq t).symm
        _ ≤ 512 * ∑ a ∈ H, (N a).card := hH_sum
        _ ≤ 512 * (H.card * t) := Nat.mul_le_mul_left 512 hupper
        _ = (512 * H.card) * t := by ring
    have ht_pos : 0 < t := by positivity
    have h2 : t ≤ 512 * H.card := Nat.le_of_mul_le_mul_right h1 ht_pos
    omega
  -- Double-count s-subsets of C₁ inside N(a)
  have hdouble :
      ∑ C' ∈ C₁.powersetCard s, (A₁.filter (fun a => C' ⊆ N a)).card =
        ∑ a ∈ A₁, (N a).card.choose s := by
    have h1 : ∀ a ∈ A₁, (N a).card.choose s =
        ((C₁.powersetCard s).filter (fun C' => C' ⊆ N a)).card := by
      intro a _
      have heq : (C₁.powersetCard s).filter (fun C' => C' ⊆ N a) = (N a).powersetCard s := by
        ext C'
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, hcard⟩, hsub⟩; exact ⟨hsub, hcard⟩
        · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub.trans (Finset.filter_subset _ _), hcard⟩, hsub⟩
      rw [heq, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  -- By contradiction, some C' ∈ C₁.powersetCard s has ≥ s common neighbors in A₁
  have hex : ∃ C' ∈ C₁.powersetCard s, s ≤ (A₁.filter (fun a => C' ⊆ N a)).card := by
    by_contra hall
    push Not at hall
    have hupper_choose : ∑ a ∈ A₁, (N a).card.choose s ≤ C₁.card.choose s * s := by
      rw [← hdouble]
      calc ∑ C' ∈ C₁.powersetCard s, (A₁.filter (fun a => C' ⊆ N a)).card
          ≤ ∑ _C' ∈ C₁.powersetCard s, s := Finset.sum_le_sum fun C' hC' => (hall C' hC').le
        _ = (C₁.powersetCard s).card * s := by simp
        _ = C₁.card.choose s * s := by rw [Finset.card_powersetCard]
    have hupper_desc : ∑ a ∈ A₁, (N a).card.descFactorial s ≤ s * t ^ s := by
      calc ∑ a ∈ A₁, (N a).card.descFactorial s
          = ∑ a ∈ A₁, s.factorial * (N a).card.choose s := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = s.factorial * ∑ a ∈ A₁, (N a).card.choose s := (Finset.mul_sum _ _ _).symm
        _ ≤ s.factorial * (C₁.card.choose s * s) := Nat.mul_le_mul_left _ hupper_choose
        _ = s * (s.factorial * C₁.card.choose s) := by ring
        _ = s * C₁.card.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ s * C₁.card ^ s := Nat.mul_le_mul_left s (descFactorial_le_pow C₁.card s)
        _ ≤ s * t ^ s := Nat.mul_le_mul_left s (Nat.pow_le_pow_left hC s)
    have hlower_desc : 2 * m * m ^ s ≤ ∑ a ∈ A₁, (N a).card.descFactorial s := by
      calc 2 * m * m ^ s
          ≤ H.card * m ^ s := Nat.mul_le_mul_right _ hH_card
        _ = ∑ _a ∈ H, m ^ s := by simp
        _ ≤ ∑ a ∈ H, (N a).card.descFactorial s := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hdeg := (Finset.mem_filter.mp ha).2
            exact pow_le_descFactorial (by omega)
        _ ≤ ∑ a ∈ A₁, (N a).card.descFactorial s :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have ht_pow : s * t ^ s = (s * 1024 ^ s) * m ^ s := by
      dsimp only [t]
      rw [mul_pow]
      ring
    have hcomb : 2 * m * m ^ s ≤ (s * 1024 ^ s) * m ^ s := by
      rw [← ht_pow]
      exact hlower_desc.trans hupper_desc
    have hm_pow_pos : 0 < m ^ s := by positivity
    have hfinal : 2 * m ≤ s * 1024 ^ s := Nat.le_of_mul_le_mul_right hcomb hm_pow_pos
    omega
  rcases hex with ⟨C', hC'mem, hA'card⟩
  rcases Finset.mem_powersetCard.mp hC'mem with ⟨hC'sub, hC'card⟩
  refine ⟨A₁.filter (fun a => C' ⊆ N a), Finset.filter_subset _ _, C', hC'sub,
    hA'card, hC'card.ge, ?_⟩
  intro a ha c hc
  have hsub := (Finset.mem_filter.mp ha).2
  exact (Finset.mem_filter.mp (hsub hc)).2

end Erdos101FourColorKstProof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3_H2_R1.H1 := by
  classical
  open EuclideanGeometry Erdos101FourColorKstProof in
  intro s
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨0, ?_⟩
    intro V B _ f g _ _ _ _
    exact ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _,
      ∅, Finset.empty_subset _, ∅, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      le_rfl, le_rfl, by simp⟩
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  set m := s * 1024 ^ s + s + 1
  set t := 1024 * m
  refine ⟨t, ?_⟩
  intro V B hVB f g hfg hmem hlines hgrid
  rcases hgrid with ⟨A_big, hA_big, C_big, hC_big, hAC_big, hAcard, hCcard, hAClines⟩
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hAcard
  obtain ⟨C₀, hC₀sub, hC₀card⟩ := Finset.exists_subset_card_eq hCcard
  have hA₀B : A₀ ⊆ B := hA₀sub.trans hA_big
  have hC₀B : C₀ ⊆ B := hC₀sub.trans hC_big
  have hAC₀ : Disjoint A₀ C₀ := Disjoint.mono hA₀sub hC₀sub hAC_big
  -- For each (a, c) ∈ A₀ × C₀, choose witness p ∈ V and second-line anchors u, v ∈ B
  have hcell : ∀ x ∈ A₀ ×ˢ C₀,
      ∃ p ∈ V, f p = line[ℝ, x.1, x.2] ∧
        ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ g p = line[ℝ, u, v] := by
    intro x hx
    rcases Finset.mem_product.mp hx with ⟨ha, hc⟩
    have hlin : line[ℝ, x.1, x.2] ∈ V.image f := hAClines x.1 (hA₀sub ha) x.2 (hC₀sub hc)
    rcases Finset.mem_image.mp hlin with ⟨p, hpV, hfp⟩
    have hgp_mem : g p ∈ V.image f ∪ V.image g :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem g hpV)
    rcases hlines (g p) hgp_mem with ⟨u, huB, v, hvB, huv, hgp⟩
    exact ⟨p, hpV, hfp, u, huB, v, hvB, huv, hgp⟩
  let pOf (x : ℝ² × ℝ²) : ℝ² :=
    if h : x ∈ A₀ ×ˢ C₀ then (hcell x h).choose else 0
  let uOf (x : ℝ² × ℝ²) : ℝ² :=
    if h : x ∈ A₀ ×ˢ C₀ then (hcell x h).choose_spec.2.2.choose else 0
  let vOf (x : ℝ² × ℝ²) : ℝ² :=
    if h : x ∈ A₀ ×ˢ C₀ then (hcell x h).choose_spec.2.2.choose_spec.2.choose else 0
  have hcell_spec : ∀ x ∈ A₀ ×ˢ C₀,
      pOf x ∈ V ∧ f (pOf x) = line[ℝ, x.1, x.2] ∧
        uOf x ∈ B ∧ vOf x ∈ B ∧ uOf x ≠ vOf x ∧ g (pOf x) = line[ℝ, uOf x, vOf x] := by
    intro x hx
    dsimp only [pOf, uOf, vOf]
    rw [dif_pos hx, dif_pos hx, dif_pos hx]
    have h1 := (hcell x hx).choose_spec
    have h2 := h1.2.2.choose_spec
    have h3 := h2.2.choose_spec
    exact ⟨h1.1, h1.2.1, h2.1, h3.1, h3.2.1, h3.2.2⟩
  -- Key geometric fact: {x.1, x.2} is disjoint from {uOf x, vOf x}
  have hfour_disj : ∀ x ∈ A₀ ×ˢ C₀,
      x.1 ≠ x.2 ∧ x.1 ≠ uOf x ∧ x.1 ≠ vOf x ∧
        x.2 ≠ uOf x ∧ x.2 ≠ vOf x ∧ uOf x ≠ vOf x := by
    intro x hx
    rcases Finset.mem_product.mp hx with ⟨ha, hc⟩
    have hs := hcell_spec x hx
    have hac : x.1 ≠ x.2 := fun h => Finset.disjoint_left.mp hAC₀ ha (h ▸ hc)
    have hnot_eq : ∀ w ∈ ({x.1, x.2} : Finset ℝ²), w ∈ ({uOf x, vOf x} : Finset ℝ²) → False := by
      intro w hw1 hw2
      have hwB : w ∈ B := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
        rcases hw1 with rfl | rfl
        · exact hA₀B ha
        · exact hC₀B hc
      have hpw : pOf x ≠ w := fun h => Finset.disjoint_left.mp hVB hs.1 (h ▸ hwB)
      have hp_f : pOf x ∈ line[ℝ, x.1, x.2] := hs.2.1 ▸ (hmem (pOf x) hs.1).1
      have hp_g : pOf x ∈ line[ℝ, uOf x, vOf x] := hs.2.2.2.2.2 ▸ (hmem (pOf x) hs.1).2
      have hw_f : w ∈ line[ℝ, x.1, x.2] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
        rcases hw1 with rfl | rfl
        · exact left_mem_affineSpan_pair ℝ x.1 x.2
        · exact right_mem_affineSpan_pair ℝ x.1 x.2
      have hw_g : w ∈ line[ℝ, uOf x, vOf x] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with rfl | rfl
        · exact left_mem_affineSpan_pair ℝ (uOf x) (vOf x)
        · exact right_mem_affineSpan_pair ℝ (uOf x) (vOf x)
      have hfeq : f (pOf x) = line[ℝ, pOf x, w] :=
        hs.2.1.trans (line_eq_of_mem_of_ne hac hp_f hw_f hpw)
      have hgeq : g (pOf x) = line[ℝ, pOf x, w] :=
        hs.2.2.2.2.2.trans (line_eq_of_mem_of_ne hs.2.2.2.2.1 hp_g hw_g hpw)
      have heq_fg : f (pOf x) = g (pOf x) := hfeq.trans hgeq.symm
      exact Finset.disjoint_left.mp hfg (Finset.mem_image_of_mem f hs.1)
        (heq_fg ▸ Finset.mem_image_of_mem g hs.1)
    refine ⟨hac, ?_, ?_, ?_, ?_, hs.2.2.2.2.1⟩
    · intro h; exact hnot_eq x.1 (by simp) (by simp [h])
    · intro h; exact hnot_eq x.1 (by simp) (by simp [h])
    · intro h; exact hnot_eq x.2 (by simp) (by simp [h])
    · intro h; exact hnot_eq x.2 (by simp) (by simp [h])
  -- 4-coloring averaging over col : ↥B → Fin 4
  let good (col : ↥B → Fin 4) (x : ℝ² × ℝ²) : Prop :=
    ∃ (hx : x ∈ A₀ ×ˢ C₀),
      col ⟨x.1, hA₀B (Finset.mem_product.mp hx).1⟩ = 0 ∧
      col ⟨x.2, hC₀B (Finset.mem_product.mp hx).2⟩ = 1 ∧
      col ⟨uOf x, (hcell_spec x hx).2.2.1⟩ = 2 ∧
      col ⟨vOf x, (hcell_spec x hx).2.2.2.1⟩ = 3
  have hcell_count : ∀ x ∈ A₀ ×ˢ C₀,
      256 * (Finset.univ.filter fun col : ↥B → Fin 4 => good col x).card =
        Fintype.card (↥B → Fin 4) := by
    intro x hx
    rcases hfour_disj x hx with ⟨h01, h02, h03, h12, h13, h23⟩
    have hfilt : (Finset.univ.filter fun col : ↥B → Fin 4 => good col x) =
        Finset.univ.filter fun col : ↥B → Fin 4 =>
          col ⟨x.1, hA₀B (Finset.mem_product.mp hx).1⟩ = 0 ∧
          col ⟨x.2, hC₀B (Finset.mem_product.mp hx).2⟩ = 1 ∧
          col ⟨uOf x, (hcell_spec x hx).2.2.1⟩ = 2 ∧
          col ⟨vOf x, (hcell_spec x hx).2.2.2.1⟩ = 3 := by
      ext col
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
    rw [hfilt]
    exact card_four_colorings_fixed
      (fun h => h01 (congrArg Subtype.val h))
      (fun h => h02 (congrArg Subtype.val h))
      (fun h => h03 (congrArg Subtype.val h))
      (fun h => h12 (congrArg Subtype.val h))
      (fun h => h13 (congrArg Subtype.val h))
      (fun h => h23 (congrArg Subtype.val h))
  -- Double count good pairs across all colorings
  have hsum_eq :
      256 * ∑ col : ↥B → Fin 4, ((A₀ ×ˢ C₀).filter fun x => good col x).card =
        t ^ 2 * Fintype.card (↥B → Fin 4) := by
    have hswap : ∑ col : ↥B → Fin 4, ((A₀ ×ˢ C₀).filter fun x => good col x).card =
        ∑ x ∈ A₀ ×ˢ C₀, (Finset.univ.filter fun col : ↥B → Fin 4 => good col x).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ x ∈ A₀ ×ˢ C₀, 256 * (Finset.univ.filter fun col : ↥B → Fin 4 => good col x).card
        = ∑ _x ∈ A₀ ×ˢ C₀, Fintype.card (↥B → Fin 4) :=
            Finset.sum_congr rfl fun x hx => hcell_count x hx
      _ = (A₀ ×ˢ C₀).card * Fintype.card (↥B → Fin 4) := by simp
      _ = t ^ 2 * Fintype.card (↥B → Fin 4) := by
            rw [Finset.card_product, hA₀card, hC₀card, sq]
  -- Pick a coloring with ≥ t^2 / 256 good pairs
  have hex_col : ∃ col : ↥B → Fin 4,
      t ^ 2 ≤ 256 * ((A₀ ×ˢ C₀).filter fun x => good col x).card := by
    by_contra hall
    push Not at hall
    have hnonempty : (Finset.univ : Finset (↥B → Fin 4)).Nonempty :=
      ⟨fun _ => 0, Finset.mem_univ _⟩
    have hlt : ∑ col : ↥B → Fin 4, 256 * ((A₀ ×ˢ C₀).filter fun x => good col x).card <
        ∑ _col : ↥B → Fin 4, t ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hnonempty fun col _ => hall col
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card (↥B → Fin 4)) (t ^ 2)] at hlt
    exact absurd hlt (not_lt_of_ge hsum_eq.ge)
  rcases hex_col with ⟨col, hcol_dense⟩
  let A₁ := A₀.filter fun a => ∃ ha : a ∈ B, col ⟨a, ha⟩ = 0
  let C₁ := C₀.filter fun c => ∃ hc : c ∈ B, col ⟨c, hc⟩ = 1
  let D := B.filter fun u => ∃ hu : u ∈ B, col ⟨u, hu⟩ = 2
  let E_set := B.filter fun v => ∃ hv : v ∈ B, col ⟨v, hv⟩ = 3
  let E_edges := (A₀ ×ˢ C₀).filter fun x => good col x
  have hE_sub : E_edges ⊆ A₁ ×ˢ C₁ := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxAC, ⟨hx', h0, h1, _, _⟩⟩
    rcases Finset.mem_product.mp hxAC with ⟨ha, hc⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨ha, hA₀B ha, h0⟩, Finset.mem_filter.mpr ⟨hc, hC₀B hc, h1⟩⟩
  have hA₁_le : A₁.card ≤ t := (Finset.card_filter_le _ _).trans hA₀card.le
  have hC₁_le : C₁.card ≤ t := (Finset.card_filter_le _ _).trans hC₀card.le
  obtain ⟨A', hA'sub, C', hC'sub, hA'card, hC'card, hA'C'edges⟩ :=
    extract_kss hE_sub hs1 hA₁_le hC₁_le hcol_dense
  have hA'B : A' ⊆ B := (hA'sub.trans (Finset.filter_subset _ _)).trans hA₀B
  have hC'B : C' ⊆ B := (hC'sub.trans (Finset.filter_subset _ _)).trans hC₀B
  have hA'C'_disj : Disjoint A' C' :=
    Disjoint.mono (hA'sub.trans (Finset.filter_subset _ _))
      (hC'sub.trans (Finset.filter_subset _ _)) hAC₀
  have hD_sub : D ⊆ B \ (A' ∪ C') := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huB, _, hcol2⟩
    rw [Finset.mem_sdiff]
    refine ⟨huB, fun hunion => ?_⟩
    rcases Finset.mem_union.mp hunion with huA | huC
    · rcases (Finset.mem_filter.mp (hA'sub huA)).2 with ⟨_, hcol0⟩
      exact absurd (hcol2.symm.trans hcol0) (by decide)
    · rcases (Finset.mem_filter.mp (hC'sub huC)).2 with ⟨_, hcol1⟩
      exact absurd (hcol2.symm.trans hcol1) (by decide)
  have hE_sub_B : E_set ⊆ B \ (A' ∪ C') := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvB, _, hcol3⟩
    rw [Finset.mem_sdiff]
    refine ⟨hvB, fun hunion => ?_⟩
    rcases Finset.mem_union.mp hunion with hvA | hvC
    · rcases (Finset.mem_filter.mp (hA'sub hvA)).2 with ⟨_, hcol0⟩
      exact absurd (hcol3.symm.trans hcol0) (by decide)
    · rcases (Finset.mem_filter.mp (hC'sub hvC)).2 with ⟨_, hcol1⟩
      exact absurd (hcol3.symm.trans hcol1) (by decide)
  have hDE_disj : Disjoint D E_set := by
    rw [Finset.disjoint_left]
    intro w hwD hwE
    rcases (Finset.mem_filter.mp hwD).2 with ⟨_, hcol2⟩
    rcases (Finset.mem_filter.mp hwE).2 with ⟨_, hcol3⟩
    exact absurd (hcol2.symm.trans hcol3) (by decide)
  refine ⟨A', hA'B, C', hC'B, D, hD_sub, E_set, hE_sub_B,
    hA'C'_disj, hDE_disj, hA'card, hC'card, ?_⟩
  intro a ha c hc
  have hedge := hA'C'edges a ha c hc
  rcases Finset.mem_filter.mp hedge with ⟨hxAC, ⟨hx', _, _, hcol2, hcol3⟩⟩
  have hspec := hcell_spec (a, c) hxAC
  refine ⟨pOf (a, c), hspec.1, hspec.2.1, uOf (a, c), ?_, vOf (a, c), ?_, hspec.2.2.2.2.2⟩
  · exact Finset.mem_filter.mpr ⟨hspec.2.2.1, hspec.2.2.1, hcol2⟩
  · exact Finset.mem_filter.mpr ⟨hspec.2.2.2.1, hspec.2.2.2.1, hcol3⟩
