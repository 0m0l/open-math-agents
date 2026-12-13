import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R1
import Mathlib.Data.Fintype.EquivFin

-- Reduction Erdos1178.erdos_1178.R1.H3.R1.H2.R1 of step Erdos1178.erdos_1178.R1.H3.R1.H2
-- Credit: @zainhash

/-!
Each four-edge block can be lifted to seven distinct color classes. When
a block uses six vertices, split one occurrence of a shared vertex.
Projection preserves the number of edges and cannot enlarge the support
of a configuration. Partition the lifted blocks by their vertex degrees.
-/

namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1

open Finset Filter

/-- A family of at least `e` edges whose union uses at most `v` vertices
forces the exact-cover formulation when the ground set has room. -/
private theorem contains_of_subfamily {n e v : ℕ} {G A : Finset (Finset (Fin n))}
    (hAG : A ⊆ G) (he : e ≤ A.card) (hspan : (A.biUnion id).card ≤ v)
    (hn : v ≤ n) : G.ContainsSubgraph v e := by
  classical
  obtain ⟨S, hAS, hS⟩ := exists_superset_card_eq hspan (by simpa using hn)
  refine ⟨S, hS, he.trans (card_le_card ?_)⟩
  intro a ha
  exact mem_filter.mpr ⟨hAG ha, fun x hx => hAS (mem_biUnion.mpr ⟨a, ha, hx⟩)⟩

private lemma support_at_least_six {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    (hB : B.card = 4) (hu : B.IsUniform 3) (hl : B.IsLinearHypergraph) :
    6 ≤ (B.biUnion id).card := by
  let U := B.biUnion id
  let P := fun a : Finset V => a.powersetCard 2
  have hdisj : (B : Set (Finset V)).Pairwise fun a b => Disjoint (P a) (P b) := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun p hap hbp => ?_
    obtain ⟨hpa, hp⟩ := mem_powersetCard.mp hap
    have hpb := (mem_powersetCard.mp hbp).1
    have hle := card_le_card (subset_inter hpa hpb)
    have hlin := hl ha hb hab
    omega
  have hsubset : B.biUnion P ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨a, ha, hp⟩ := mem_biUnion.mp hp
    obtain ⟨hpa, hpc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨a, ha, hpa hx⟩, hpc⟩
  have hcard : (B.biUnion P).card = 12 := by
    rw [card_biUnion hdisj]
    have hc (a : Finset V) (ha : a ∈ B) : (P a).card = 3 := by
      rw [card_powersetCard, hu a ha]
      decide
    rw [sum_congr rfl hc]
    simp [hB]
  by_contra! h
  have hp := card_le_card hsubset
  rw [hcard, card_powersetCard] at hp
  change U.card < 6 at h
  have hle := Nat.choose_le_choose 2 (show U.card ≤ 5 by omega)
  have h5 : (5 : ℕ).choose 2 = 10 := by decide
  omega

private lemma tagged_support_card {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    (hB : B.card = 4) (hu : B.IsUniform 3) (hl : B.IsLinearHypergraph)
    (hspan : (B.biUnion id).card ≤ 7) :
    ∃ tag : Finset V → V → Bool,
      (B.biUnion fun a => a.image (fun x => (tag a x, x))).card = 7 := by
  let U := B.biUnion id
  by_cases h7 : U.card = 7
  · refine ⟨fun _ _ => false, ?_⟩
    have heq : (B.biUnion fun a => a.image (fun x => (false, x))) = U.image (fun x => (false, x)) := by
      ext z
      simp only [U, mem_image, mem_biUnion, id_eq]
      constructor
      · rintro ⟨a, ha, x, hx, rfl⟩
        exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
      · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩
        exact ⟨a, ha, x, hx, rfl⟩
    rw [heq, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), h7]
  have h6 : U.card = 6 := by
    have := support_at_least_six hB hu hl
    change U.card ≤ 7 at hspan
    change 6 ≤ U.card at this
    omega
  have hinter : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ∃ x ∈ a, x ∈ b := by
    by_contra! h
    have hdisj : (B : Set (Finset V)).Pairwise Disjoint := by
      intro a ha b hb hab
      exact disjoint_left.mpr fun x hxa hxb => h a ha b hb hab x hxa hxb
    have hcard : U.card = 12 := by
      change (B.biUnion (fun a => a)).card = 12
      rw [card_biUnion hdisj, sum_congr rfl (fun a ha => hu a ha)]
      simp [hB]
    omega
  obtain ⟨a, ha, b, hb, hab, x, hxa, hxb⟩ := hinter
  let tag (c : Finset V) (y : V) : Bool := decide (c = a ∧ y = x)
  refine ⟨tag, ?_⟩
  have heq : (B.biUnion fun c => c.image (fun y => (tag c y, y))) =
      insert (true, x) (U.image fun y => (false, y)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨c, hc, hz⟩ := mem_biUnion.mp hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      by_cases h : c = a ∧ y = x
      · simp [tag, h]
      · exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_biUnion.mpr ⟨c, hc, hy⟩, by rw [show tag c y = false from decide_eq_false h]⟩)
    · intro hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨x, hxa, by simp [tag]⟩⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨c, hc, hyc⟩ := mem_biUnion.mp hy
      by_cases h : c = a ∧ y = x
      · rw [h.2]
        exact mem_biUnion.mpr ⟨b, hb, mem_image.mpr ⟨x, hxb, by simp [tag, hab.symm]⟩⟩
      · exact mem_biUnion.mpr ⟨c, hc, mem_image.mpr ⟨y, hyc, by rw [show tag c y = false from decide_eq_false h]⟩⟩
  rw [heq, card_insert_of_notMem (by simp),
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), h6]

private lemma block_colors {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    (hB : B.card = 4) (hu : B.IsUniform 3) (hl : B.IsLinearHypergraph)
    (hspan : (B.biUnion id).card ≤ 7) :
    ∃ color : Finset V → V → Fin 7,
      let T := B.biUnion fun a => a.image (fun x => (color a x, x))
      T.card = 7 ∧ Set.InjOn Prod.fst (T : Set (Fin 7 × V)) := by
  classical
  obtain ⟨tag, htag⟩ := tagged_support_card hB hu hl hspan
  let U := B.biUnion fun a => a.image (fun x => (tag a x, x))
  let ix : U ≃ Fin 7 := Finset.equivFinOfCardEq htag
  let f (z : Bool × V) : Fin 7 × V :=
    (if hz : z ∈ U then ix ⟨z, hz⟩ else 0, z.2)
  have key (z : Bool × V) (hz : z ∈ U) : (f z).1 = ix ⟨z, hz⟩ := by simp [f, hz]
  have hinj : Set.InjOn (Prod.fst ∘ f) (U : Set (Bool × V)) := by
    intro z hz w hw eq
    change z ∈ U at hz
    change w ∈ U at hw
    change (f z).1 = (f w).1 at eq
    rw [key z hz, key w hw] at eq
    exact congrArg Subtype.val (ix.injective eq)
  refine ⟨fun a x => (f (tag a x, x)).1, ?_⟩
  have heq : (B.biUnion fun a => a.image (fun x => ((f (tag a x, x)).1, x))) = U.image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, hz⟩ := mem_biUnion.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(tag a x, x), mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ hx⟩, rfl⟩
    · intro hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨a, ha, hw⟩ := mem_biUnion.mp hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      exact mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ hx⟩
  dsimp only
  rw [heq]
  constructor
  · rw [card_image_of_injOn, htag]
    exact fun z hz w hw h => hinj hz hw (congrArg Prod.fst h)
  · intro z hz w hw eq
    obtain ⟨z', hz', rfl⟩ := mem_image.mp (show z ∈ U.image f from hz)
    obtain ⟨w', hw', rfl⟩ := mem_image.mp (show w ∈ U.image f from hw)
    exact congrArg f (hinj hz' hw' eq)

private lemma lift_blocks {n v e : ℕ} {G : Finset (Finset (Fin n))}
    (hn : v ≤ n) (hu : G.IsUniform 3) (hl : G.IsLinearHypergraph)
    (hfree : ¬ G.ContainsSubgraph v e)
    (D : Finset (Finset (Finset (Fin n)))) (hDG : D.biUnion id = G)
    (hdisj : (D : Set (Finset (Finset (Fin n)))).Pairwise Disjoint)
    (hD : ∀ B ∈ D, B.card = 4 ∧ B.ContainsSubgraph 7 4) :
    ∃ (G' : Finset (Finset (Fin 7 × Fin n))) (D' : Finset (Finset (Finset (Fin 7 × Fin n)))),
      G'.card = G.card ∧ G'.IsUniform 3 ∧ G'.IsLinearHypergraph ∧
      (¬ G'.ContainsSubgraph v e) ∧ D'.biUnion id = G' ∧
      (D' : Set (Finset (Finset (Fin 7 × Fin n)))).Pairwise Disjoint ∧
      ∀ B ∈ D', B.card = 4 ∧ (B.biUnion id).card = 7 ∧
        Set.InjOn Prod.fst (B.biUnion id : Set (Fin 7 × Fin n)) := by
  classical
  have subG {B : Finset (Finset (Fin n))} (hB : B ∈ D) : B ⊆ G := by
    intro a ha
    rw [← hDG]
    exact mem_biUnion.mpr ⟨B, hB, ha⟩
  have colors (B : Finset (Finset (Fin n))) (hB : B ∈ D) :
      ∃ color : Finset (Fin n) → Fin n → Fin 7,
        let T := B.biUnion fun a => a.image (fun x => (color a x, x))
        T.card = 7 ∧ Set.InjOn Prod.fst (T : Set (Fin 7 × Fin n)) := by
    obtain ⟨hc, S, hS, hfilter⟩ := hD B hB
    have hall : B.filter (· ⊆ S) = B := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rwa [hc]
    have hspan : B.biUnion id ⊆ S := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      have haf : a ∈ B.filter (· ⊆ S) := hall.symm ▸ ha
      exact (mem_filter.mp haf).2 hxa
    exact block_colors hc (fun a ha => hu a (subG hB ha))
      (fun _ ha _ hb hab => hl (subG hB ha) (subG hB hb) hab)
      ((card_le_card hspan).trans_eq hS)
  let color (B : Finset (Finset (Fin n))) : Finset (Fin n) → Fin n → Fin 7 :=
    if hB : B ∈ D then (colors B hB).choose else fun _ _ => 0
  let L (B : Finset (Finset (Fin n))) (a : Finset (Fin n)) :=
    a.image fun x => (color B a x, x)
  let liftBlock (B : Finset (Finset (Fin n))) := B.image (L B)
  let D' := D.image liftBlock
  let G' := D'.biUnion id
  let P (a : Finset (Fin 7 × Fin n)) := a.image Prod.snd
  have proj (B : Finset (Finset (Fin n))) (a : Finset (Fin n)) : P (L B a) = a := by
    simp [P, L, image_image, Function.comp_def]
  have one_block {B C : Finset (Finset (Fin n))} (hB : B ∈ D) (hC : C ∈ D)
      {a : Finset (Fin n)} (haB : a ∈ B) (haC : a ∈ C) : B = C := by
    by_contra ne
    exact disjoint_left.mp (hdisj hB hC ne) haB haC
  have mem_lift (x : Finset (Fin 7 × Fin n)) : x ∈ G' ↔
      ∃ B ∈ D, ∃ a ∈ B, L B a = x := by
    constructor
    · intro hx
      obtain ⟨B', hB', hxB'⟩ := mem_biUnion.mp hx
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
      obtain ⟨a, ha, hax⟩ := mem_image.mp hxB'
      exact ⟨B, hB, a, ha, hax⟩
    · rintro ⟨B, hB, a, ha, rfl⟩
      exact mem_biUnion.mpr ⟨liftBlock B, mem_image_of_mem _ hB, mem_image_of_mem _ ha⟩
  have injP : Set.InjOn P (G' : Set (Finset (Fin 7 × Fin n))) := by
    intro x hx y hy eq
    obtain ⟨B, hB, a, ha, rfl⟩ := (mem_lift x).mp hx
    obtain ⟨C, hC, b, hb, rfl⟩ := (mem_lift y).mp hy
    rw [proj, proj] at eq
    subst b
    rw [one_block hB hC ha hb]
  have onto : G'.image P = G := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨B, hB, b, hb, rfl⟩ := (mem_lift x).mp hx
      rw [proj]
      exact subG hB hb
    · intro ha
      rw [← hDG] at ha
      obtain ⟨B, hB, ha⟩ := mem_biUnion.mp ha
      exact mem_image.mpr ⟨L B a, (mem_lift _).mpr ⟨B, hB, a, ha, rfl⟩, proj B a⟩
  have hcard : G'.card = G.card := (card_image_of_injOn injP).symm.trans (congrArg card onto)
  have uni : G'.IsUniform 3 := by
    intro x hx
    obtain ⟨B, hB, a, ha, rfl⟩ := (mem_lift x).mp hx
    change (a.image _).card = 3
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact hu a (subG hB ha)
  have lin : G'.IsLinearHypergraph := by
    intro x hx y hy hxy
    have hPx : P x ∈ G := onto ▸ mem_image_of_mem _ hx
    have hPy : P y ∈ G := onto ▸ mem_image_of_mem _ hy
    have hne : P x ≠ P y := fun eq => hxy (injP hx hy eq)
    have hsub : (x ∩ y).image Prod.snd ⊆ P x ∩ P y := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp ha).1, mem_image_of_mem _ (mem_inter.mp ha).2⟩
    have hsnd : Set.InjOn Prod.snd (x : Set (Fin 7 × Fin n)) := by
      obtain ⟨B, hB, a, ha, rfl⟩ := (mem_lift x).mp hx
      intro i hi j hj heq
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (show i ∈ L B a from hi)
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (show j ∈ L B a from hj)
      exact congrArg (fun t => (color B a t, t)) heq
    rw [← card_image_of_injOn (hsnd.mono inter_subset_left)]
    exact (card_le_card hsub).trans (hl hPx hPy hne)
  have free : ¬ G'.ContainsSubgraph v e := by
    rintro ⟨S, hS, hcount⟩
    let A' := G'.filter (· ⊆ S)
    let A := A'.image P
    have hA' : A' ⊆ G' := filter_subset _ _
    have hA : A ⊆ G := by
      rw [← onto]
      exact image_subset_image hA'
    have hc : A.card = A'.card := card_image_of_injOn (injP.mono hA')
    have hspan : A.biUnion id ⊆ S.image Prod.snd := by
      intro z hz
      obtain ⟨a, ha, haz⟩ := mem_biUnion.mp hz
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (show z ∈ P b from haz)
      exact mem_image_of_mem _ ((mem_filter.mp hb).2 hw)
    exact hfree (contains_of_subfamily hA (hc.symm ▸ hcount)
      ((card_le_card hspan).trans (card_image_le.trans_eq hS)) hn)
  refine ⟨G', D', hcard, uni, lin, free, rfl, ?_, ?_⟩
  · intro B' hB' C' hC' hne
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (show B' ∈ D' from hB')
    obtain ⟨C, hC, rfl⟩ := mem_image.mp (show C' ∈ D' from hC')
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a, ha, hax⟩ := mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := mem_image.mp hy
    have eq : a = b := by rw [← proj B a, ← proj C b, hax, hbx]
    subst b
    exact hne (congrArg liftBlock (one_block hB hC ha hb))
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    have linj : Function.Injective (L B) := fun a b h => by simpa only [proj] using congrArg P h
    constructor
    · exact (card_image_of_injective B linj).trans (hD B hB).1
    · have hcol := (colors B hB).choose_spec
      change ((B.image (L B)).biUnion id).card = 7 ∧
        Set.InjOn Prod.fst ((B.image (L B)).biUnion id : Set (Fin 7 × Fin n))
      rw [image_biUnion]
      simpa only [L, color, dif_pos hB, id_eq] using hcol

/-- The density bound for seven-partite blocks whose vertices have degree at most two. -/
def H1 : Prop :=
  ∀ e : ℕ, 5 ≤ e → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin 7 × Fin n)), G.IsUniform 3 → G.IsLinearHypergraph →
      ¬ G.ContainsSubgraph (e + 3) e →
      (∃ D : Finset (Finset (Finset (Fin 7 × Fin n))), D.biUnion id = G ∧
        (D : Set (Finset (Finset (Fin 7 × Fin n)))).Pairwise Disjoint ∧
        ∀ B ∈ D, B.card = 4 ∧ (B.biUnion id).card = 7 ∧
          Set.InjOn Prod.fst (B.biUnion id : Set (Fin 7 × Fin n)) ∧
          ∀ x : Fin 7 × Fin n, (B.filter (fun a => x ∈ a)).card ≤ 2) →
      (G.card : ℝ) ≤ ε * (n : ℝ)^2

/-- The density bound for seven-partite blocks with a vertex in at least three edges. -/
def H2 : Prop :=
  ∀ e : ℕ, 5 ≤ e → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin 7 × Fin n)), G.IsUniform 3 → G.IsLinearHypergraph →
      ¬ G.ContainsSubgraph (e + 3) e →
      (∃ D : Finset (Finset (Finset (Fin 7 × Fin n))), D.biUnion id = G ∧
        (D : Set (Finset (Finset (Fin 7 × Fin n)))).Pairwise Disjoint ∧
        ∀ B ∈ D, B.card = 4 ∧ (B.biUnion id).card = 7 ∧
          Set.InjOn Prod.fst (B.biUnion id : Set (Fin 7 × Fin n)) ∧
          ∃ x : Fin 7 × Fin n, 3 ≤ (B.filter (fun a => x ∈ a)).card) →
      (G.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1_H3_R1.H2 := by
  intro h1 h2 e he ε hε
  filter_upwards [h1 e he (ε / 2) (half_pos hε), h2 e he (ε / 2) (half_pos hε),
    eventually_ge_atTop (e + 3)] with n bound1 bound2 hn
  intro G hu hl hfree hpack
  obtain ⟨D, hDG, hdisj, hD⟩ := hpack
  obtain ⟨G', D', hcard, hu', hl', hfree', hDG', hdisj', hD'⟩ :=
    lift_blocks hn hu hl hfree D hDG hdisj hD
  classical
  let low (B : Finset (Finset (Fin 7 × Fin n))) : Prop :=
    ∀ x : Fin 7 × Fin n, (B.filter (fun a => x ∈ a)).card ≤ 2
  let D₁ := D'.filter low
  let D₂ := D'.filter (fun B => ¬ low B)
  let G₁ := D₁.biUnion id
  let G₂ := D₂.biUnion id
  have restrict {F : Finset (Finset (Finset (Fin 7 × Fin n)))} (hF : F ⊆ D') :
      (F.biUnion id).IsUniform 3 ∧ (F.biUnion id).IsLinearHypergraph ∧
      (¬ (F.biUnion id).ContainsSubgraph (e + 3) e) ∧
      (F : Set (Finset (Finset (Fin 7 × Fin n)))).Pairwise Disjoint := by
    have sub : F.biUnion id ⊆ G' := by
      rw [← hDG']
      intro a ha
      obtain ⟨B, hB, haB⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨B, hF hB, haB⟩
    refine ⟨fun a ha => hu' a (sub ha), fun _ ha _ hb hne => hl' (sub ha) (sub hb) hne, ?_, ?_⟩
    · rintro ⟨S, hS, hc⟩
      exact hfree' ⟨S, hS, hc.trans (card_le_card (filter_subset_filter _ sub))⟩
    · exact fun _ hB _ hC hne => hdisj' (hF hB) (hF hC) hne
  obtain ⟨hu₁, hl₁, hf₁, hd₁⟩ := restrict (filter_subset low D')
  obtain ⟨hu₂, hl₂, hf₂, hd₂⟩ := restrict (filter_subset (fun B => ¬ low B) D')
  have count₁ := bound1 G₁ hu₁ hl₁ hf₁ ⟨D₁, rfl, hd₁, fun B hB => by
    obtain ⟨hBd, hlow⟩ := mem_filter.mp hB
    obtain ⟨hc, hs, hi⟩ := hD' B hBd
    exact ⟨hc, hs, hi, hlow⟩⟩
  have count₂ := bound2 G₂ hu₂ hl₂ hf₂ ⟨D₂, rfl, hd₂, fun B hB => by
    obtain ⟨hBd, hhigh⟩ := mem_filter.mp hB
    obtain ⟨hc, hs, hi⟩ := hD' B hBd
    refine ⟨hc, hs, hi, ?_⟩
    by_contra! hall
    exact hhigh (fun x => Nat.le_of_lt_succ (hall x))⟩
  have partition : D₁ ∪ D₂ = D' := by
    ext B
    by_cases h : low B <;> simp [D₁, D₂, h]
  have union : G₁ ∪ G₂ = G' := by
    change D₁.biUnion id ∪ D₂.biUnion id = G'
    rw [← union_biUnion, partition, hDG']
  calc
    (G.card : ℝ) = (G'.card : ℝ) := by rw [hcard]
    _ ≤ (G₁.card : ℝ) + (G₂.card : ℝ) := by exact_mod_cast (union ▸ card_union_le G₁ G₂)
    _ ≤ (ε / 2) * (n : ℝ)^2 + (ε / 2) * (n : ℝ)^2 := add_le_add count₁ count₂
    _ = ε * (n : ℝ)^2 := by rw [← add_mul, add_halves]

end OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1
