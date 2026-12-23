import OMAStatements.S_arxiv_2406_16647
import Mathlib

/-!
# Reduction of `arxiv-2406.16647` (Conjecture 1.1: minor-monotone parameter for Erdős–Pósa)

-- Credit: @dynamicwebpaige

Proves foundational results and reduces Conjecture 1.1 to two hypotheses:
1. Universal Erdős–Pósa sufficiency: if `HasErdosPosaProperty H Set.univ`, then Conjecture 1.1
   holds for `H` via the constant minor-monotone parameter `p := fun _ => 0`.
2. Isomorphism invariance of `IsMinorModel`, `Packs`, `Covers`, and `HasErdosPosaProperty`.
3. Complete universal Erdős–Pósa proofs for every pattern graph `H` with `H.1 ≤ 3` except
   `K_3 = ⟨3, ⊤⟩`:
   - all edgeless graphs `⟨n, ⊥⟩` (covering `H.1 = 0`, `H.1 = 1`, `2K_1`, `3K_1`),
   - `K_2 = ⟨2, ⊤⟩`,
   - `K_2 + K_1` (3 vertices, 1 edge),
   - `P_3` (3 vertices, 2 edges).
4. Splits `OMA.S_arxiv_2406_16647.main` cleanly into:
   - `H1`: the 1965 Erdős–Pósa Theorem for `K_3`-minors (`HasErdosPosaProperty ⟨3, ⊤⟩ Set.univ`),
   - `H2`: Conjecture 1.1 for pattern graphs with `4 ≤ H.1`.
-/

namespace OMA.R_arxiv_2406_16647_R1

open OMA.S_arxiv_2406_16647

/-! ### Section 1: Universal Erdős–Pósa sufficiency -/

/-- If `H` has the Erdős–Pósa property over all finite graphs (`Set.univ`), then Conjecture 1.1
holds for `H` with the constant minor-monotone parameter `p := fun _ => 0`. -/
lemma conjecture_of_hasErdosPosa_univ {H : FiniteGraph}
    (hEP : HasErdosPosaProperty H Set.univ) :
    ∃ p : FiniteGraph → ℕ,
      (∀ A B, IsMinor A B → p A ≤ p B) ∧
      ∀ C : Set FiniteGraph, MinorClosed C →
        (HasErdosPosaProperty H C ↔ ∃ b : ℕ, ∀ G ∈ C, p G ≤ b) := by
  refine ⟨fun _ => 0, fun _ _ _ => le_rfl, fun C _ => ⟨fun _ => ⟨0, fun _ _ => le_rfl⟩, fun _ => ?_⟩⟩
  obtain ⟨f, hf⟩ := hEP
  exact ⟨f, fun G _ k => hf G (Set.mem_univ G) k⟩

/-! ### Section 2: Isomorphism invariance -/

/-- Pullback of a minor model along a graph isomorphism. -/
lemma isMinorModel_comp_iso {H₁ H₂ G : FiniteGraph} (e : H₁.2 ≃g H₂.2)
    {B : Fin H₂.1 → Set (Fin G.1)} (hB : IsMinorModel H₂ G B) :
    IsMinorModel H₁ G (fun u => B (e u)) := by
  refine ⟨fun u => hB.1 (e u), fun u v huv => hB.2.1 (e u) (e v) (fun h => huv (e.injective h)),
    fun u v hadj => hB.2.2 (e u) (e v) (e.map_rel_iff.mpr hadj)⟩

/-- Packing is invariant under isomorphism of the pattern graph. -/
lemma packs_iff_of_iso {H₁ H₂ G : FiniteGraph} (e : H₁.2 ≃g H₂.2) (k : ℕ) :
    Packs H₁ G k ↔ Packs H₂ G k := by
  constructor
  · rintro ⟨B, hmod, hdisj⟩
    refine ⟨fun i u => B i (e.symm u), fun i => isMinorModel_comp_iso e.symm (hmod i),
      fun i j hij u v => hdisj i j hij (e.symm u) (e.symm v)⟩
  · rintro ⟨B, hmod, hdisj⟩
    refine ⟨fun i u => B i (e u), fun i => isMinorModel_comp_iso e (hmod i),
      fun i j hij u v => hdisj i j hij (e u) (e v)⟩

/-- Covering is invariant under isomorphism of the pattern graph. -/
lemma covers_iff_of_iso {H₁ H₂ G : FiniteGraph} (e : H₁.2 ≃g H₂.2) (S : Finset (Fin G.1)) :
    Covers H₁ G S ↔ Covers H₂ G S := by
  constructor
  · intro hcov B hB
    obtain ⟨u, a, haS, haB⟩ := hcov (fun u => B (e u)) (isMinorModel_comp_iso e hB)
    exact ⟨e u, a, haS, haB⟩
  · intro hcov B hB
    obtain ⟨u, a, haS, haB⟩ := hcov (fun u => B (e.symm u)) (isMinorModel_comp_iso e.symm hB)
    exact ⟨e.symm u, a, haS, haB⟩

/-- `HasErdosPosaProperty` is invariant under isomorphism of the pattern graph. -/
lemma hasErdosPosa_iff_of_iso {H₁ H₂ : FiniteGraph} (e : H₁.2 ≃g H₂.2) (C : Set FiniteGraph) :
    HasErdosPosaProperty H₁ C ↔ HasErdosPosaProperty H₂ C := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun G hG k => ?_⟩
    rcases hf G hG k with hpack | ⟨S, hcard, hcov⟩
    · exact Or.inl ((packs_iff_of_iso e k).mp hpack)
    · exact Or.inr ⟨S, hcard, (covers_iff_of_iso e S).mp hcov⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, fun G hG k => ?_⟩
    rcases hf G hG k with hpack | ⟨S, hcard, hcov⟩
    · exact Or.inl ((packs_iff_of_iso e k).mpr hpack)
    · exact Or.inr ⟨S, hcard, (covers_iff_of_iso e S).mpr hcov⟩

/-! ### Section 3: Bounded-model induction and universal Erdős–Pósa for `H.1 ≤ 3`, `H ≠ K_3` -/

/-- A singleton subset induces a connected subgraph. -/
lemma connected_induce_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) :
    (G.induce ({a} : Set (Fin n))).Connected := by
  have : Nonempty ({a} : Set (Fin n)) := ⟨⟨a, Set.mem_singleton a⟩⟩
  have : Subsingleton ({a} : Set (Fin n)) :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
      rw [Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm)⟩
  exact SimpleGraph.Connected.of_subsingleton

/-- Generic Erdős–Pósa induction: if every `H`-minor model inside a vertex subset `A` implies the
existence of an `H`-minor model supported inside a subset `T ⊆ A` of size at most `m`, then `H`
has the universal Erdős–Pósa property with linear threshold `f k = m * k`. -/
lemma hasErdosPosa_of_bounded_model (H : FiniteGraph) (m : ℕ)
    (hshrink : ∀ (G : FiniteGraph) (A : Finset (Fin G.1)) (B : Fin H.1 → Set (Fin G.1)),
      IsMinorModel H G B → (∀ u, B u ⊆ (A : Set (Fin G.1))) →
      ∃ (T : Finset (Fin G.1)) (B' : Fin H.1 → Set (Fin G.1)),
        T ⊆ A ∧ T.card ≤ m ∧ IsMinorModel H G B' ∧ ∀ u, B' u ⊆ (T : Set (Fin G.1))) :
    HasErdosPosaProperty H Set.univ := by
  classical
  refine ⟨fun k => m * k, fun G _ k => ?_⟩
  have hind : ∀ (r : ℕ) (A : Finset (Fin G.1)),
      (∃ B : Fin r → Fin H.1 → Set (Fin G.1),
        (∀ i, IsMinorModel H G (B i)) ∧
        (∀ i u, B i u ⊆ (A : Set (Fin G.1))) ∧
        (∀ i j, i ≠ j → ∀ u v, Disjoint (B i u) (B j v))) ∨
      ∃ S : Finset (Fin G.1), S.card ≤ m * r ∧
        ∀ B : Fin H.1 → Set (Fin G.1), IsMinorModel H G B →
          (∀ u, B u ⊆ (A : Set (Fin G.1))) → ∃ u : Fin H.1, ∃ a ∈ S, a ∈ B u := by
    intro r
    induction r with
    | zero =>
      intro _
      exact Or.inl ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ r ih =>
      intro A
      by_cases hex : ∃ B : Fin H.1 → Set (Fin G.1),
          IsMinorModel H G B ∧ ∀ u, B u ⊆ (A : Set (Fin G.1))
      · obtain ⟨B₀, hB₀, hB₀A⟩ := hex
        obtain ⟨T, B₁, hTA, hTm, hB₁, hB₁T⟩ := hshrink G A B₀ hB₀ hB₀A
        rcases ih (A \ T) with ⟨B', hB'mod, hB'sub, hB'disj⟩ | ⟨S', hS'card, hS'cov⟩
        · left
          refine ⟨Fin.cons B₁ B', ?_, ?_, ?_⟩
          · intro i
            exact Fin.cases hB₁ hB'mod i
          · intro i u
            refine Fin.cases ?_ ?_ i
            · exact (hB₁T u).trans (Finset.coe_subset.mpr hTA)
            · intro j
              exact (hB'sub j u).trans (Finset.coe_subset.mpr Finset.sdiff_subset)
          · intro i j
            refine Fin.cases ?_ ?_ i
            · refine Fin.cases ?_ ?_ j
              · intro hij
                exact absurd rfl hij
              · intro j' _ u v
                rw [Set.disjoint_left]
                intro x hxu hxv
                have hxT : x ∈ T := hB₁T u hxu
                have hxAT : x ∈ A \ T := hB'sub j' v hxv
                exact (Finset.mem_sdiff.mp hxAT).2 hxT
            · intro i'
              refine Fin.cases ?_ ?_ j
              · intro _ u v
                rw [Set.disjoint_left]
                intro x hxu hxv
                have hxAT : x ∈ A \ T := hB'sub i' u hxu
                have hxT : x ∈ T := hB₁T v hxv
                exact (Finset.mem_sdiff.mp hxAT).2 hxT
              · intro j' hij u v
                exact hB'disj i' j' (fun h => hij (congrArg Fin.succ h)) u v
        · right
          refine ⟨T ∪ S', ?_, ?_⟩
          · have h1 := Finset.card_union_le T S'
            have h2 : m * (r + 1) = m + m * r := by ring
            omega
          · intro B hB hBA
            by_cases hhit : ∃ u : Fin H.1, ∃ a ∈ T, a ∈ B u
            · obtain ⟨u, a, haT, haB⟩ := hhit
              exact ⟨u, a, Finset.mem_union_left S' haT, haB⟩
            · push Not at hhit
              have hBsub : ∀ u, B u ⊆ ((A \ T : Finset (Fin G.1)) : Set (Fin G.1)) := by
                intro u x hx
                rw [Finset.mem_coe, Finset.mem_sdiff]
                exact ⟨hBA u hx, fun hxT => hhit u x hxT hx⟩
              obtain ⟨u, a, haS', haB⟩ := hS'cov B hB hBsub
              exact ⟨u, a, Finset.mem_union_right T haS', haB⟩
      · right
        refine ⟨∅, Nat.zero_le _, fun B hB hBA => ?_⟩
        exact absurd ⟨B, hB, hBA⟩ hex
  rcases hind k Finset.univ with ⟨B, hmod, _, hdisj⟩ | ⟨S, hcard, hcov⟩
  · exact Or.inl ⟨B, hmod, hdisj⟩
  · exact Or.inr ⟨S, hcard, fun B hB => hcov B hB (fun _ _ _ => Finset.mem_univ _)⟩

/-- Every edgeless finite graph `⟨n, ⊥⟩` has the universal Erdős–Pósa property. -/
lemma hasErdosPosa_bot (n : ℕ) : HasErdosPosaProperty ⟨n, ⊥⟩ Set.univ := by
  classical
  refine hasErdosPosa_of_bounded_model ⟨n, ⊥⟩ n (fun G A B hB hBA => ?_)
  have hex : ∀ u : Fin n, ∃ a : Fin G.1, a ∈ B u := fun u => by
    obtain ⟨⟨a, ha⟩⟩ := (hB.1 u).nonempty
    exact ⟨a, ha⟩
  choose a ha using hex
  have ha_inj : Function.Injective a := by
    intro u v huv
    by_contra hne
    exact Set.disjoint_left.mp (hB.2.1 u v hne) (ha u) (huv ▸ ha v)
  let T : Finset (Fin G.1) := Finset.univ.image a
  refine ⟨T, fun u => {a u}, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact hBA u (ha u)
  · calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  · refine ⟨fun u => connected_induce_singleton G.2 (a u), fun u v huv => ?_, fun _ _ h => False.elim h⟩
    rw [Set.disjoint_singleton]
    exact fun h => huv (ha_inj h)
  · intro u x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩

/-- `K_2 = ⟨2, ⊤⟩` has the universal Erdős–Pósa property. -/
lemma hasErdosPosa_K2 : HasErdosPosaProperty ⟨2, ⊤⟩ Set.univ := by
  classical
  refine hasErdosPosa_of_bounded_model ⟨2, ⊤⟩ 2 (fun G A B hB hBA => ?_)
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  obtain ⟨a, ha, b, hb, hab⟩ := hB.2.2 0 1 h01
  let T : Finset (Fin G.1) := {a, b}
  let B' : Fin 2 → Set (Fin G.1) := fun u => if u = 0 then {a} else {b}
  refine ⟨T, B', ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hBA 0 ha
    · exact hBA 1 hb
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · refine ⟨fun u => ?_, fun u v huv => ?_, fun u v hadj => ?_⟩
    · dsimp only [B']
      by_cases h0 : u = 0
      · rw [if_pos h0]
        exact connected_induce_singleton G.2 a
      · rw [if_neg h0]
        exact connected_induce_singleton G.2 b
    · fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · simp [B', hab.ne]
      · simp [B', hab.ne.symm]
      · exact absurd rfl huv
    · fin_cases u <;> fin_cases v
      · exact False.elim (hadj.ne rfl)
      · exact ⟨a, by simp [B'], b, by simp [B'], hab⟩
      · exact ⟨b, by simp [B'], a, by simp [B'], hab.symm⟩
      · exact False.elim (hadj.ne rfl)
  · intro u x hx
    dsimp only [B'] at hx
    split_ifs at hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [T]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [T]

/-- Every 3-vertex graph with a single edge (`K_2 + K_1`) has the universal Erdős–Pósa property. -/
lemma hasErdosPosa_K2_add_K1 (g : SimpleGraph (Fin 3)) (u₀ u₁ u₂ : Fin 3)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hadj : ∀ u v : Fin 3, g.Adj u v ↔ (u = u₀ ∧ v = u₁) ∨ (u = u₁ ∧ v = u₀)) :
    HasErdosPosaProperty ⟨3, g⟩ Set.univ := by
  classical
  have hcov3 : ∀ u : Fin 3, u = u₀ ∨ u = u₁ ∨ u = u₂ := by
    intro u
    have h01' : u₀.1 ≠ u₁.1 := fun h => h01 (Fin.ext h)
    have h02' : u₀.1 ≠ u₂.1 := fun h => h02 (Fin.ext h)
    have h12' : u₁.1 ≠ u₂.1 := fun h => h12 (Fin.ext h)
    have hcases : u.1 = u₀.1 ∨ u.1 = u₁.1 ∨ u.1 = u₂.1 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  refine hasErdosPosa_of_bounded_model ⟨3, g⟩ 3 (fun G A B hB hBA => ?_)
  obtain ⟨a, ha, b, hb, hab⟩ := hB.2.2 u₀ u₁ ((hadj u₀ u₁).mpr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨⟨c, hc⟩⟩ := (hB.1 u₂).nonempty
  have hac : a ≠ c := fun h => Set.disjoint_left.mp (hB.2.1 u₀ u₂ h02) ha (h ▸ hc)
  have hbc : b ≠ c := fun h => Set.disjoint_left.mp (hB.2.1 u₁ u₂ h12) hb (h ▸ hc)
  let T : Finset (Fin G.1) := {a, b, c}
  let B' : Fin 3 → Set (Fin G.1) := fun u => if u = u₀ then {a} else if u = u₁ then {b} else {c}
  refine ⟨T, B', ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hBA u₀ ha
    · exact hBA u₁ hb
    · exact hBA u₂ hc
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  · refine ⟨fun u => ?_, fun u v huv => ?_, fun u v hguv => ?_⟩
    · dsimp only [B']
      by_cases h0 : u = u₀
      · rw [if_pos h0]
        exact connected_induce_singleton G.2 a
      · by_cases h1 : u = u₁
        · rw [if_neg h0, if_pos h1]
          exact connected_induce_singleton G.2 b
        · rw [if_neg h0, if_neg h1]
          exact connected_induce_singleton G.2 c
    · rcases hcov3 u with rfl | rfl | rfl <;> rcases hcov3 v with rfl | rfl | rfl
      · exact absurd rfl huv
      · simp only [B', if_true, h01.symm, if_false, Set.disjoint_singleton]
        exact hab.ne
      · simp only [B', if_true, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hac
      · simp only [B', if_true, h01.symm, if_false, Set.disjoint_singleton]
        exact hab.ne.symm
      · exact absurd rfl huv
      · simp only [B', if_true, h01.symm, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hbc
      · simp only [B', if_true, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hac.symm
      · simp only [B', if_true, h01.symm, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hbc.symm
      · exact absurd rfl huv
    · rcases (hadj u v).mp hguv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, by simp [B'], b, by simp [B', h01.symm], hab⟩
      · exact ⟨b, by simp [B', h01.symm], a, by simp [B'], hab.symm⟩
  · intro u x hx
    dsimp only [B'] at hx
    split_ifs at hx
    · rw [Set.mem_singleton_iff] at hx; subst hx; simp [T]
    · rw [Set.mem_singleton_iff] at hx; subst hx; simp [T]
    · rw [Set.mem_singleton_iff] at hx; subst hx; simp [T]

/-- Every 3-vertex path `P_3` (3 vertices, 2 edges) has the universal Erdős–Pósa property. -/
lemma hasErdosPosa_P3 (g : SimpleGraph (Fin 3)) (u₀ u₁ u₂ : Fin 3)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hadj : ∀ u v : Fin 3, g.Adj u v ↔
      (u = u₀ ∧ v = u₁) ∨ (u = u₁ ∧ v = u₀) ∨ (u = u₁ ∧ v = u₂) ∨ (u = u₂ ∧ v = u₁)) :
    HasErdosPosaProperty ⟨3, g⟩ Set.univ := by
  classical
  have hcov3 : ∀ u : Fin 3, u = u₀ ∨ u = u₁ ∨ u = u₂ := by
    intro u
    have h01' : u₀.1 ≠ u₁.1 := fun h => h01 (Fin.ext h)
    have h02' : u₀.1 ≠ u₂.1 := fun h => h02 (Fin.ext h)
    have h12' : u₁.1 ≠ u₂.1 := fun h => h12 (Fin.ext h)
    have hcases : u.1 = u₀.1 ∨ u.1 = u₁.1 ∨ u.1 = u₂.1 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  refine hasErdosPosa_of_bounded_model ⟨3, g⟩ 3 (fun G A B hB hBA => ?_)
  obtain ⟨a, ha, b₁, hb₁, hab₁⟩ := hB.2.2 u₀ u₁ ((hadj u₀ u₁).mpr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨b₂, hb₂, c, hc, hb₂c⟩ := hB.2.2 u₁ u₂ ((hadj u₁ u₂).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hex_path : ∃ x y z : Fin G.1,
      x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.2.Adj x y ∧ G.2.Adj y z := by
    by_cases hbe : b₁ = b₂
    · subst hbe
      refine ⟨a, b₁, c, hBA u₀ ha, hBA u₁ hb₁, hBA u₂ hc, hab₁.ne, ?_, hb₂c.ne, hab₁, hb₂c⟩
      intro hac
      exact Set.disjoint_left.mp (hB.2.1 u₀ u₂ h02) ha (hac ▸ hc)
    · obtain ⟨w⟩ := hB.1 u₁ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      cases w with
      | nil => exact absurd rfl hbe
      | @cons _ b' _ hstep _ =>
        have hadj_b : G.2.Adj b₁ b'.1 := hstep
        refine ⟨a, b₁, b'.1, hBA u₀ ha, hBA u₁ hb₁, hBA u₁ b'.2, hab₁.ne, ?_, hadj_b.ne, hab₁, hadj_b⟩
        intro hab'
        exact Set.disjoint_left.mp (hB.2.1 u₀ u₁ h01) ha (hab' ▸ b'.2)
  obtain ⟨x, y, z, hxA, hyA, hzA, hxy, hxz, hyz, hGxy, hGyz⟩ := hex_path
  let T : Finset (Fin G.1) := {x, y, z}
  let B' : Fin 3 → Set (Fin G.1) := fun u => if u = u₀ then {x} else if u = u₁ then {y} else {z}
  refine ⟨T, B', ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hxA
    · exact hyA
    · exact hzA
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  · refine ⟨fun u => ?_, fun u v huv => ?_, fun u v hguv => ?_⟩
    · dsimp only [B']
      by_cases h0 : u = u₀
      · rw [if_pos h0]
        exact connected_induce_singleton G.2 x
      · by_cases h1 : u = u₁
        · rw [if_neg h0, if_pos h1]
          exact connected_induce_singleton G.2 y
        · rw [if_neg h0, if_neg h1]
          exact connected_induce_singleton G.2 z
    · rcases hcov3 u with rfl | rfl | rfl <;> rcases hcov3 v with rfl | rfl | rfl
      · exact absurd rfl huv
      · simp only [B', if_true, h01.symm, if_false, Set.disjoint_singleton]
        exact hxy
      · simp only [B', if_true, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hxz
      · simp only [B', if_true, h01.symm, if_false, Set.disjoint_singleton]
        exact hxy.symm
      · exact absurd rfl huv
      · simp only [B', if_true, h01.symm, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hyz
      · simp only [B', if_true, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hxz.symm
      · simp only [B', if_true, h01.symm, h02.symm, h12.symm, if_false, Set.disjoint_singleton]
        exact hyz.symm
      · exact absurd rfl huv
    · rcases (hadj u v).mp hguv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, by simp [B'], y, by simp [B', h01.symm], hGxy⟩
      · exact ⟨y, by simp [B', h01.symm], x, by simp [B'], hGxy.symm⟩
      · exact ⟨y, by simp [B', h01.symm], z, by simp [B', h02.symm, h12.symm], hGyz⟩
      · exact ⟨z, by simp [B', h02.symm, h12.symm], y, by simp [B', h01.symm], hGyz.symm⟩
  · intro u w hw
    dsimp only [B'] at hw
    split_ifs at hw
    · rw [Set.mem_singleton_iff] at hw; subst hw; simp [T]
    · rw [Set.mem_singleton_iff] at hw; subst hw; simp [T]
    · rw [Set.mem_singleton_iff] at hw; subst hw; simp [T]

/-- Complete classification: every finite graph `H` with `H.1 ≤ 3` and `H ≠ ⟨3, ⊤⟩` has the
universal Erdős–Pósa property. -/
lemma hasErdosPosa_of_card_le_three_ne_K3 (H : FiniteGraph) (h3 : H.1 ≤ 3)
    (hne : H ≠ ⟨3, ⊤⟩) : HasErdosPosaProperty H Set.univ := by
  rcases H with ⟨n, g⟩
  dsimp only at h3
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · have hg : g = ⊥ := by
      ext u v
      exact Fin.elim0 u
    subst hg
    exact hasErdosPosa_bot 0
  · have hg : g = ⊥ := by
      ext u v
      fin_cases u; fin_cases v
      simp [SimpleGraph.irrefl]
    subst hg
    exact hasErdosPosa_bot 1
  · by_cases h01 : g.Adj 0 1
    · have hg : g = ⊤ := by
        ext u v
        fin_cases u <;> fin_cases v <;> simp [SimpleGraph.irrefl, h01, h01.symm]
      subst hg
      exact hasErdosPosa_K2
    · have hg : g = ⊥ := by
        ext u v
        fin_cases u <;> fin_cases v
        · simp [SimpleGraph.irrefl]
        · simp [h01]
        · simp [SimpleGraph.adj_comm, h01]
        · simp [SimpleGraph.irrefl]
      subst hg
      exact hasErdosPosa_bot 2
  · have h10 : g.Adj 1 0 ↔ g.Adj 0 1 := g.adj_comm 1 0
    have h21 : g.Adj 2 1 ↔ g.Adj 1 2 := g.adj_comm 2 1
    have h20 : g.Adj 2 0 ↔ g.Adj 0 2 := g.adj_comm 2 0
    by_cases h01 : g.Adj 0 1 <;> by_cases h12 : g.Adj 1 2 <;> by_cases h02 : g.Adj 0 2
    · exfalso
      apply hne
      congr 1
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    · refine hasErdosPosa_P3 g 0 1 2 (by decide) (by decide) (by decide) (fun u v => ?_)
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    · refine hasErdosPosa_P3 g 1 0 2 (by decide) (by decide) (by decide) (fun u v => ?_)
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    · refine hasErdosPosa_K2_add_K1 g 0 1 2 (by decide) (by decide) (by decide) (fun u v => ?_)
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    · refine hasErdosPosa_P3 g 0 2 1 (by decide) (by decide) (by decide) (fun u v => ?_)
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    · refine hasErdosPosa_K2_add_K1 g 1 2 0 (by decide) (by decide) (by decide) (fun u v => ?_)
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    · refine hasErdosPosa_K2_add_K1 g 0 2 1 (by decide) (by decide) (by decide) (fun u v => ?_)
      fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
    · have hg : g = ⊥ := by
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [SimpleGraph.irrefl, h10, h21, h20, h01, h12, h02]
      subst hg
      exact hasErdosPosa_bot 3

/-! ### Section 4: Reduction hypotheses and main theorem -/

/-- The 1965 Erdős–Pósa Theorem for `K_3`-minors (cycles) over all finite graphs. -/
def H1 : Prop :=
  OMA.S_arxiv_2406_16647.HasErdosPosaProperty ⟨3, ⊤⟩ Set.univ

/-- Conjecture 1.1 restricted to pattern graphs `H` with at least `4` vertices. -/
def H2 : Prop :=
  ∀ H : OMA.S_arxiv_2406_16647.FiniteGraph, 4 ≤ H.1 →
    ∃ p : OMA.S_arxiv_2406_16647.FiniteGraph → ℕ,
      (∀ A B, OMA.S_arxiv_2406_16647.IsMinor A B → p A ≤ p B) ∧
      ∀ C : Set OMA.S_arxiv_2406_16647.FiniteGraph, OMA.S_arxiv_2406_16647.MinorClosed C →
        (OMA.S_arxiv_2406_16647.HasErdosPosaProperty H C ↔ ∃ b : ℕ, ∀ G ∈ C, p G ≤ b)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_16647.main := by
  intro h1 h2 H
  by_cases h4 : 4 ≤ H.1
  · exact h2 H h4
  · by_cases hK3 : H = ⟨3, ⊤⟩
    · subst hK3
      exact conjecture_of_hasErdosPosa_univ h1
    · exact conjecture_of_hasErdosPosa_univ
        (hasErdosPosa_of_card_le_three_ne_K3 H (by omega) hK3)

end OMA.R_arxiv_2406_16647_R1
