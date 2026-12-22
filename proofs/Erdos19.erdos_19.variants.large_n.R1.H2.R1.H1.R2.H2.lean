import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2

-- Step Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R2
-- Credit: @sturdy4days

/-!
# Two collisions on a long block in the Erdős–Faber–Lovász problem

Kang, Kelly, Kühn, Methuku and Osthus proved the large-n result in general
(A proof of the Erdős–Faber–Lovász conjecture, Annals of Mathematics 198
(2023), https://arxiv.org/abs/2101.04698). Here we give a direct argument
for the pairwise-collision hypothesis. We use a loose explicit threshold
to simplify the counting. The proof colors the whole family.

Write X for the long block, Y for the m outside points, and F for the
blocks using at least two points of Y. The board of crossing pairs has
rows X and columns Y. At a column y write t for its number of missing rows.
At most two members of F use any row. A matching I of pure outside pairs
can use X's own color, leaving k = |X| + m − 1 other colors.

The proof has three parts.

* For bipartite list edge coloring we prove the local degree bound of
  Borodin, Kostochka and Woodall (List edge and list total colourings of
  multigraphs, Journal of Combinatorial Theory, Series B 71, 1997).
  A minimal nonempty Hall-tight set gives an extreme matching. Removing
  it reduces both local degrees at every edge paying for an outgoing
  neighbor. This yields ranks for Galvin's kernel argument. We also get
  an extension rule for one additional extreme matching.

* The reserve I covers columns of maximum outside degree with t ≤ 2
  and columns one below maximum with t = 0, with at most one exception.
  We choose an initial board matching covering all columns with t ≤ 1
  and the possible exception when needed. After this, the only extra
  condition is one shared outside color between certain pairs of points.
  These are the matched rows of outside degree two and the critical
  columns (maximum outside degree with t = 0, plus the exception).

* Choose one of each designated row's two blocks, grouping compatible
  rows in pairs. If u rows remain pairwise incompatible, both blocks
  from each other row determine distinct ordered point pairs between
  the two blocks of any fixed row. Counting these pairs among the r
  columns with t ≥ 2 gives 2u(u−1) ≤ r². This saves enough colors for
  one fresh color per group in addition to the inherited outside
  coloring. Give each group a matching of pure outside pairs covering
  every critical column, avoiding all points of the group. We order these
  matchings so the available graph is dense enough at each step. Thus
  each designated row shares a color with each critical column.

## Sources and attribution

The imported reductions provide the linearity lemma of @mucoucah, the
outside coloring and assembly results of @animeinc, and underlying
bipartite-coloring work of @sanchan. We reuse the kernel argument, the
no-crossing lemma and parts of the final assembly from @sturdy4days's
sibling proof of H1, adapting the rank and list bounds for this case.
Sibling receipt: https://lefttosolve.com/r/96387
Sibling source: proofs/Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R2.H1.lean
SHA-256: 8fef3201259d0bebe2a49dcf7c25409272178e7e17407db24ace588b1c58f169

The Gale–Shapley and kernel induction code is adapted from Section 3
of @parker-spec's proof, with integer ranks and local list bounds here.
https://github.com/lefttosolve2/open-math-agents/blob/df09ae33a2dbfef09640391a0c4427baf3a9b406/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
These Lean sources are under the Apache License, Version 2.0. See
LICENSE and NOTICE in the repository. Copyright 2026 Guillaume Baud
and the Left to Solve contributors.
-/

/- ## A local list edge-coloring lemma via tight Hall matchings -/

namespace DoubleCollision
open Finset
open scoped Classical

section
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

def deg (E : Finset ι) (p : ι → α) (x : α) := (E.filter (fun f => p f = x)).card

def Matching (M : Finset ι) (p q : ι → α) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → p e ≠ p f ∧ q e ≠ q f

def Rank (E : Finset ι) (p q : ι → α) (B : ι → ℕ) : Prop :=
  ∃ c : ι → ℤ,
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (p e = p f ∨ q e = q f) → c e ≠ c f) ∧
    ∀ e ∈ E, (E.filter (fun f => (p f = p e ∧ c f < c e) ∨
      (q f = q e ∧ c e < c f))).card + 1 ≤ B e

omit [DecidableEq ι] in
lemma rank_flip {E : Finset ι} {p q : ι → α} {B : ι → ℕ} (h : Rank E p q B) :
    Rank E q p B := by
  obtain ⟨c,hc,hd⟩ := h
  refine ⟨fun e => -c e,fun e he f hf hn hs h =>
    hc e he f hf hn hs.symm (neg_inj.mp h),?_⟩
  intro e he
  simpa only [Int.neg_lt_neg_iff,or_comm] using hd e he

omit [DecidableEq ι] in
lemma deg_mono {E M : Finset ι} (h : M ⊆ E) (p : ι → α) (x : α) :
    deg M p x ≤ deg E p x := card_le_card (filter_subset_filter _ h)

lemma deg_drop {E M : Finset ι} (h : M ⊆ E) {p : ι → α} {x : α} (hx : x ∈ M.image p) :
    deg (E \ M) p x < deg E p x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact card_lt_card ⟨filter_subset_filter _ sdiff_subset,fun hb =>
    (mem_sdiff.mp (mem_filter.mp (hb (mem_filter.mpr ⟨h he,rfl⟩))).1).2 he⟩

/-- Put a matching below all the other ranks. Only rows meeting it pay for a
new outgoing edge. On the matching itself the column degree suffices. -/
lemma rank_extend {E M : Finset ι} {p q : ι → α} {B C : ι → ℕ}
    (hm : Matching M p q) (hr : Rank (E \ M) p q C)
    (hmB : ∀ e ∈ M, deg E q (q e) ≤ B e)
    (hcB : ∀ e ∈ E \ M, C e + (if p e ∈ M.image p then 1 else 0) ≤ B e) :
    Rank E p q B := by
  obtain ⟨c,hc,hd⟩ := hr
  obtain ⟨z,_,hz⟩ := exists_min_image (insert 0 (E.image c)) id (insert_nonempty _ _)
  let d (e : ι) := if e ∈ M then z - 1 else c e
  have hlt (e) (he : e ∈ E) : z - 1 < c e := by
    have h : z ≤ c e := hz (c e) (mem_insert_of_mem (mem_image_of_mem c he))
    omega
  have hle (e) (he : e ∈ E) : z - 1 ≤ d e := by
    unfold d
    split
    · exact le_rfl
    exact (hlt e he).le
  refine ⟨d,?_,?_⟩
  · intro e he f hf hne hs
    by_cases hem : e ∈ M <;> by_cases hfm : f ∈ M <;> simp only [d,hem,hfm,↓reduceIte]
    · exact (hs.elim (hm e hem f hfm hne).1 (hm e hem f hfm hne).2).elim
    · exact (hlt f hf).ne
    · exact (hlt e he).ne'
    · exact hc _ (mem_sdiff.mpr ⟨he,hem⟩) _ (mem_sdiff.mpr ⟨hf,hfm⟩) hne hs
  intro e he
  let N := E.filter fun f => (p f = p e ∧ d f < d e) ∨ (q f = q e ∧ d e < d f)
  change N.card + 1 ≤ B e
  by_cases hem : e ∈ M
  · apply le_trans _ (hmB e hem)
    have hen : e ∉ N := by simp [N]
    rw [← card_insert_of_notMem hen]
    apply card_le_card
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_filter.mpr ⟨he,rfl⟩
    obtain ⟨hfe,hf⟩ := mem_filter.mp hf
    rcases hf with h | h
    · exact (not_lt_of_ge (hle f hfe) (by simpa [d,hem] using h.2)).elim
    exact mem_filter.mpr ⟨hfe,h.1⟩
  have he' : e ∈ E \ M := mem_sdiff.mpr ⟨he,hem⟩
  let A := M.filter fun f => p f = p e
  let D := (E \ M).filter fun f => (p f = p e ∧ c f < c e) ∨ (q f = q e ∧ c e < c f)
  have ha : A.card ≤ if p e ∈ M.image p then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨hu,hu'⟩ := mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      by_contra hne
      exact (hm _ hu _ hv hne).1 (hu'.trans hv'.symm)
    · rename_i h
      suffices A = ∅ by simp [this]
      exact eq_empty_iff_forall_notMem.mpr fun f hf =>
        h (mem_image.mpr ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)
  have hn : N ⊆ A ∪ D := by
    intro f hf
    obtain ⟨hfe,hf⟩ := mem_filter.mp hf
    by_cases hfm : f ∈ M
    · apply mem_union_left
      rcases hf with h | h
      · exact mem_filter.mpr ⟨hfm,h.1⟩
      exact (not_lt_of_ge (hle e he) (by simpa [d,hfm] using h.2)).elim
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfe,hfm⟩,
      by simpa only [d,hem,hfm,↓reduceIte] using hf⟩)
  have := (card_le_card hn).trans (card_union_le A D)
  have hd' : D.card + 1 ≤ C e := hd e he'
  have := hcB e he'
  omega

/-- Each nonempty bipartite graph has an extreme matching: every edge whose
row is matched has its column matched, or the same fact holds in reverse. -/
lemma tight_matching {E : Finset ι} {p q : ι → α} (hne : E.Nonempty)
    (hle : (E.image q).card ≤ (E.image p).card) :
    ∃ M ⊆ E, M.Nonempty ∧ Matching M p q ∧
      ∀ e ∈ E, p e ∈ M.image p → q e ∈ M.image q := by
  let X := E.image p
  let N (x : α) := ((E.filter (fun e => p e = x)).image q)
  have hN (x) (hx : x ∈ X) : (N x).Nonempty := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ⟨q e,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩
  let ok (A : Finset α) := A.Nonempty ∧ (A.biUnion N).card ≤ A.card
  have hx : ok X := by
    refine ⟨hne.image _,le_trans (card_le_card ?_) hle⟩
    intro y hy
    obtain ⟨x,_,hy⟩ := mem_biUnion.mp hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_filter.mp he).1
  obtain ⟨A,hA,hmin⟩ := exists_min_image (X.powerset.filter ok) Finset.card
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hx⟩⟩
  obtain ⟨hAX,ha,hneigh⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp hAX
  have hproper (S : Finset α) (hs : S ⊂ A) (hpos : S.Nonempty) :
      S.card < (S.biUnion N).card := by
    by_contra! h
    exact not_le_of_gt (card_lt_card hs)
      (hmin S (mem_filter.mpr ⟨mem_powerset.mpr (hs.1.trans hsub),hpos,h⟩))
  have hge : A.card ≤ (A.biUnion N).card := by
    obtain ⟨x,hx⟩ := ha
    have hn := card_pos.mpr ((hN x (hsub hx)).mono (subset_biUnion_of_mem N hx))
    have hcard := card_erase_of_mem hx
    by_cases h : (A.erase x).Nonempty
    · have ht := hproper _ (erase_ssubset hx) h
      have hu : (A.erase x).biUnion N ⊆ A.biUnion N := by
        intro y hy
        obtain ⟨v,hv,h⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨v,mem_of_mem_erase hv,h⟩
      have := card_le_card hu
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hcard
    omega
  let J (x : A) := N x.val
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion J).card := by
    intro S
    let V := S.image Subtype.val
    have hv : V ⊆ A := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact v.property
    have hv' : V.card = S.card := card_image_of_injective _ Subtype.val_injective
    have hu : V.biUnion N = S.biUnion J := by ext y; simp [V,J]
    rw [← hu,← hv']
    rcases eq_or_ssubset_of_subset hv with h | h
    · exact h ▸ hge
    by_cases hpos : V.Nonempty
    · exact (hproper _ h hpos).le
    simp [not_nonempty_iff_eq_empty.mp hpos]
  obtain ⟨f,hfi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' J).mp hall
  have him : A.attach.image f = A.biUnion N := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp hy
      exact mem_biUnion.mpr ⟨v.val,v.property,hf v⟩
    rw [card_image_of_injective _ hfi,card_attach]
    exact hneigh
  have hpick (x : A) : ∃ e ∈ E, p e = x.val ∧ q e = f x := by
    obtain ⟨e,he,hq⟩ := mem_image.mp (hf x)
    exact ⟨_,(mem_filter.mp he).1,(mem_filter.mp he).2,hq⟩
  choose g hg hgp hgq using hpick
  let M := A.attach.image g
  have hin (x : A) : g x ∈ M := mem_image_of_mem _ (mem_attach A x)
  refine ⟨M,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact hg x
  · obtain ⟨x,hx⟩ := ha
    exact ⟨_,hin ⟨x,hx⟩⟩
  · intro e he d hd hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    obtain ⟨y,_,rfl⟩ := mem_image.mp hd
    rw [hgp,hgp,hgq,hgq]
    exact ⟨fun h => hne (congrArg g (Subtype.ext h)),fun h => hne (congrArg g (hfi h))⟩
  intro e he hp
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hp
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  have hq : q e ∈ A.attach.image f := by
    rw [him]
    exact mem_biUnion.mpr ⟨x.val,x.property,mem_image.mpr
      ⟨e,mem_filter.mpr ⟨he,hu'.symm.trans (hgp x)⟩,rfl⟩⟩
  obtain ⟨v,_,hv⟩ := mem_image.mp hq
  exact mem_image.mpr ⟨_,hin v,(hgq v).trans hv⟩

end
end DoubleCollision

/- ## Galvin's kernel induction and the local degree bound -/

namespace DoubleCollision
open Finset
open scoped Classical

section
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

lemma rank_of_local (E : Finset ι) (p q : ι → α) (B : ι → ℕ)
    (hB : ∀ e ∈ E, max (deg E p (p e)) (deg E q (q e)) ≤ B e) :
    Rank E p q B := by
  induction E using strongInductionOn generalizing p q B with
  | _ E ih =>
    by_cases he : E.Nonempty
    · have step (u v : ι → α)
          (h : ∀ e ∈ E, max (deg E u (u e)) (deg E v (v e)) ≤ B e)
          (hle : (E.image v).card ≤ (E.image u).card) : Rank E u v B := by
        obtain ⟨M,hm,hne,hmatch,ht⟩ := tight_matching he hle
        let C (e) := max (deg (E \ M) u (u e)) (deg (E \ M) v (v e))
        have hrank := ih _ (sdiff_ssubset hm hne) u v C (fun _ _ => le_rfl)
        refine rank_extend hmatch hrank (fun e hme =>
          (le_max_right _ _).trans (h e (hm hme))) ?_
        intro e he'
        have heb := (mem_sdiff.mp he').1
        have := h e heb
        unfold C
        split
        · rename_i hu
          have := deg_drop hm hu
          have := deg_drop hm (ht e heb hu)
          omega
        have := deg_mono (show E \ M ⊆ E from sdiff_subset) u (u e)
        have := deg_mono (show E \ M ⊆ E from sdiff_subset) v (v e)
        omega
      rcases le_total (E.image q).card (E.image p).card with h | h
      · exact step p q hB h
      exact rank_flip (step q p (fun e he => by rw [max_comm];exact hB e he) h)
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ => 0,by simp,by simp⟩

end

/-- Gale-Shapley stable matching / kernel lemma: given a proper integer ranking `c₀` of `E`,
every subset `F ⊆ E` contains a matching `K ⊆ F` dominating every `e ∈ F \ K` in the Galvin
orientation (`f.1 = e.1 ∧ c₀ f < c₀ e` or `f.2 = e.2 ∧ c₀ e < c₀ f`). -/
lemma gale_shapley_kernel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E F : Finset (α × β)} {c₀ : α × β → ℤ}
    (hFE : F ⊆ E)
    (hc₀ : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c₀ e₁ ≠ c₀ e₂) :
    ∃ K ⊆ F,
      (∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ F, e ∉ K → ∃ f ∈ K, (f.1 = e.1 ∧ c₀ f < c₀ e) ∨ (f.2 = e.2 ∧ c₀ e < c₀ f)) ∧
      (F.Nonempty → K.Nonempty) := by
  let Kof : Finset (α × β) → Finset (α × β) := fun R =>
    R.filter (fun f => ∀ g ∈ R, g.1 = f.1 → c₀ f ≤ c₀ g)
  let Valid : Finset (α × β) → Prop := fun R =>
    R ⊆ F ∧ ∀ e ∈ F, e ∉ R → ∃ f ∈ Kof R, f.2 = e.2 ∧ c₀ e < c₀ f
  let Cands := F.powerset.filter Valid
  have hFvalid : F ∈ Cands := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, Subset.rfl, fun _ _ h => (h ‹_›).elim⟩
  obtain ⟨R, hRC, hRmin⟩ := exists_min_image Cands Finset.card ⟨F, hFvalid⟩
  have hRvalid : Valid R := (mem_filter.mp hRC).2
  have hRF : R ⊆ F := hRvalid.1
  have hRE : R ⊆ E := hRF.trans hFE
  set K := Kof R
  have hKR : K ⊆ R := filter_subset _ R
  have hKF : K ⊆ F := hKR.trans hRF
  -- Injectivity on incident edges gives distinct left endpoints.
  have hK_L : ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 := by
    intro e₁ h₁ e₂ h₂ hne hL
    have h₁' := mem_filter.mp h₁
    have h₂' := mem_filter.mp h₂
    have hle1 : c₀ e₁ ≤ c₀ e₂ := h₁'.2 e₂ h₂'.1 hL.symm
    have hle2 : c₀ e₂ ≤ c₀ e₁ := h₂'.2 e₁ h₁'.1 hL
    exact hc₀ e₁ (hRE h₁'.1) e₂ (hRE h₂'.1) hne (Or.inl hL) (le_antisymm hle1 hle2)
  -- Coincident right endpoints would let us shrink R.
  have hK_R : ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.2 ≠ e₂.2 := by
    intro e₁ h₁ e₂ h₂ hne hR_eq
    have h1R : e₁ ∈ R := hKR h₁
    have h2R : e₂ ∈ R := hKR h₂
    have hne_c : c₀ e₁ ≠ c₀ e₂ := hc₀ e₁ (hRE h1R) e₂ (hRE h2R) hne (Or.inr hR_eq)
    -- WLOG c₀ e₁ < c₀ e₂ (do symmetric helper)
    have hkill : ∀ u v : α × β, u ∈ K → v ∈ K → u ≠ v → u.2 = v.2 → c₀ u < c₀ v → False := by
      intro u v huK hvK huv hRuv hlt
      have huR : u ∈ R := hKR huK
      set R' := R.erase u
      have hK_keep : ∀ f ∈ K, f ≠ u → f ∈ Kof R' := by
        intro f hfK hfne
        have hf' := mem_filter.mp hfK
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hfne, hf'.1⟩,
          fun g hg hg1 => hf'.2 g (mem_of_mem_erase hg) hg1⟩
      have hvK' : v ∈ Kof R' := hK_keep v hvK huv.symm
      have hR'valid : Valid R' := by
        refine ⟨(erase_subset u R).trans hRF, fun e heF heR' => ?_⟩
        by_cases heu : e = u
        · subst heu; exact ⟨v, hvK', hRuv.symm, hlt⟩
        · have heR : e ∉ R := fun h => heR' (mem_erase.mpr ⟨heu, h⟩)
          obtain ⟨f, hfK, hf2, hfc⟩ := hRvalid.2 e heF heR
          by_cases hfu : f = u
          · subst hfu; exact ⟨v, hvK', hRuv.symm.trans hf2, hfc.trans hlt⟩
          · exact ⟨f, hK_keep f hfK hfu, hf2, hfc⟩
      have hR'C : R' ∈ Cands := mem_filter.mpr ⟨mem_powerset.mpr hR'valid.1, hR'valid⟩
      have hle := hRmin R' hR'C
      have hcard_lt : R'.card < R.card := card_erase_lt_of_mem huR
      omega
    rcases lt_or_gt_of_ne hne_c with hlt | hgt
    · exact hkill e₁ e₂ h₁ h₂ hne hR_eq hlt
    · exact hkill e₂ e₁ h₂ h₁ hne.symm hR_eq.symm hgt
  refine ⟨K, hKF, fun e₁ h₁ e₂ h₂ hne => ⟨hK_L e₁ h₁ e₂ h₂ hne, hK_R e₁ h₁ e₂ h₂ hne⟩, ?_, ?_⟩
  · -- Every e ∈ F \ K is dominated by some f ∈ K
    intro e heF heK
    by_cases heR : e ∈ R
    · -- Pick f ∈ R with f.1 = e.1 minimizing c₀ f
      set Ra := R.filter (fun g => g.1 = e.1)
      have hRa_ne : Ra.Nonempty := ⟨e, mem_filter.mpr ⟨heR, rfl⟩⟩
      obtain ⟨f, hfRa, hfmin⟩ := exists_min_image Ra c₀ hRa_ne
      rw [mem_filter] at hfRa
      have hfK : f ∈ K := mem_filter.mpr ⟨hfRa.1, fun g hg hg1 => by
        exact hfmin g (mem_filter.mpr ⟨hg, hg1.trans hfRa.2⟩)⟩
      have hfe : f ≠ e := fun h => heK (h ▸ hfK)
      have hle : c₀ f ≤ c₀ e := hfmin e (mem_filter.mpr ⟨heR, rfl⟩)
      have hne_c : c₀ f ≠ c₀ e := hc₀ f (hRE hfRa.1) e (hRE heR) hfe (Or.inl hfRa.2)
      exact ⟨f, hfK, Or.inl ⟨hfRa.2, lt_of_le_of_ne hle hne_c⟩⟩
    · obtain ⟨f, hfK, hf2, hfc⟩ := hRvalid.2 e heF heR
      exact ⟨f, hfK, Or.inr ⟨hf2, hfc⟩⟩
  · -- F.Nonempty → K.Nonempty
    intro ⟨e₀, he₀⟩
    by_cases heR : e₀ ∈ R
    · set Ra := R.filter (fun g => g.1 = e₀.1)
      obtain ⟨f, hfRa, hfmin⟩ := exists_min_image Ra c₀ ⟨e₀, mem_filter.mpr ⟨heR, rfl⟩⟩
      rw [mem_filter] at hfRa
      exact ⟨f, mem_filter.mpr ⟨hfRa.1, fun g hg hg1 => hfmin g (mem_filter.mpr ⟨hg, hg1.trans hfRa.2⟩)⟩⟩
    · obtain ⟨f, hfK, _, _⟩ := hRvalid.2 e₀ he₀ heR
      exact ⟨f, hfK⟩

theorem local_galvin {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Inhabited γ] (E : Finset (α × β)) (c₀ : α × β → ℤ)
    (hc₀ : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c₀ e₁ ≠ c₀ e₂)
    (Lists : α × β → Finset γ)
    (hLists : ∀ e ∈ E, (E.filter (fun f => (f.1 = e.1 ∧ c₀ f < c₀ e) ∨
      (f.2 = e.2 ∧ c₀ e < c₀ f))).card + 1 ≤ (Lists e).card) :
    ∃ c : α × β → γ,
      (∀ e ∈ E, c e ∈ Lists e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) := by
  -- Bondy-Boppana-Siegel kernel induction on cardinality of E' ⊆ E
  let outN : Finset (α × β) → α × β → Finset (α × β) := fun E' e =>
    E'.filter (fun f => (f.1 = e.1 ∧ c₀ f < c₀ e) ∨ (f.2 = e.2 ∧ c₀ e < c₀ f))
  have hmain : ∀ n : ℕ, ∀ E' ⊆ E, E'.card ≤ n →
      ∀ Ls : α × β → Finset γ, (∀ e ∈ E', (outN E' e).card + 1 ≤ (Ls e).card) →
      ∃ c : α × β → γ,
        (∀ e ∈ E', c e ∈ Ls e) ∧
        (∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) := by
    intro n
    induction n with
    | zero =>
      intro E' _ hcard _ _
      have hemp : E' = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨fun _ => default, fun _ h => (hemp ▸ h |> notMem_empty _).elim,
        fun _ h => (hemp ▸ h |> notMem_empty _).elim⟩
    | succ n ih =>
      intro E' hE'E hcard Ls hLs
      by_cases hemp : E' = ∅
      · exact ⟨fun _ => default, fun _ h => (hemp ▸ h |> notMem_empty _).elim,
          fun _ h => (hemp ▸ h |> notMem_empty _).elim⟩
      · obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hemp
        have hpos : 0 < (Ls e₀).card := by have := hLs e₀ he₀; omega
        obtain ⟨col, hcol⟩ := card_pos.mp hpos
        set F := E'.filter (fun e => col ∈ Ls e)
        have hFne : F.Nonempty := ⟨e₀, mem_filter.mpr ⟨he₀, hcol⟩⟩
        obtain ⟨K, hKF, hKmatch, hKdom, hKne⟩ :=
          gale_shapley_kernel ((filter_subset (fun e => col ∈ Ls e) E').trans hE'E) hc₀
        have hKE' : K ⊆ E' := hKF.trans (filter_subset _ E')
        set E'' := E' \ K
        have hE''card : E''.card ≤ n := by
          have hs : E''.card = E'.card - K.card := by rw [card_sdiff, inter_eq_left.mpr hKE']
          have hKpos : 1 ≤ K.card := card_pos.mpr (hKne hFne)
          have hKle : K.card ≤ E'.card := card_le_card hKE'
          omega
        let Ls' : α × β → Finset γ := fun e => (Ls e).erase col
        have hLs' : ∀ e ∈ E'', (outN E'' e).card + 1 ≤ (Ls' e).card := by
          intro e he''
          rw [mem_sdiff] at he''
          have hbase := hLs e he''.1
          by_cases hcol_e : col ∈ Ls e
          · have heF : e ∈ F := mem_filter.mpr ⟨he''.1, hcol_e⟩
            obtain ⟨f, hfK, hfdom⟩ := hKdom e heF he''.2
            have hf_in : f ∈ outN E' e := mem_filter.mpr ⟨hKE' hfK, hfdom⟩
            have hsub_out : outN E'' e ⊆ (outN E' e).erase f := by
              intro g hg
              rw [mem_filter, mem_sdiff] at hg
              exact mem_erase.mpr ⟨fun h => hg.1.2 (h ▸ hfK), mem_filter.mpr ⟨hg.1.1, hg.2⟩⟩
            have hout_le : (outN E'' e).card ≤ (outN E' e).card - 1 :=
              (card_le_card hsub_out).trans_eq (card_erase_of_mem hf_in)
            have hout_pos : 1 ≤ (outN E' e).card := card_pos.mpr ⟨f, hf_in⟩
            have hLcard : (Ls' e).card = (Ls e).card - 1 := card_erase_of_mem hcol_e
            omega
          · have hsub_out : outN E'' e ⊆ outN E' e :=
              filter_subset_filter _ sdiff_subset
            have hout_le := card_le_card hsub_out
            have hLcard : (Ls' e).card = (Ls e).card := by dsimp only [Ls']; rw [erase_eq_of_notMem hcol_e]
            omega
        obtain ⟨c', hc'mem, hc'prop⟩ := ih E'' (sdiff_subset.trans hE'E) hE''card Ls' hLs'
        refine ⟨fun e => if e ∈ K then col else c' e, ?_, ?_⟩
        · intro e he'
          dsimp only
          by_cases heK : e ∈ K
          · rw [if_pos heK]; exact (mem_filter.mp (hKF heK)).2
          · rw [if_neg heK]
            exact mem_of_mem_erase (hc'mem e (mem_sdiff.mpr ⟨he', heK⟩))
        · intro e₁ he₁ e₂ he₂ hne hshare
          dsimp only
          by_cases h1K : e₁ ∈ K <;> by_cases h2K : e₂ ∈ K
          · exfalso
            have hm := hKmatch e₁ h1K e₂ h2K hne
            rcases hshare with h | h <;> [exact hm.1 h; exact hm.2 h]
          · simp only [h1K, h2K, ↓reduceIte]
            intro heq
            have hmem : c' e₂ ∈ (Ls e₂).erase col := hc'mem e₂ (mem_sdiff.mpr ⟨he₂, h2K⟩)
            exact (notMem_erase col (Ls e₂)) (heq ▸ hmem)
          · simp only [h1K, h2K, ↓reduceIte]
            intro heq
            have hmem : c' e₁ ∈ (Ls e₁).erase col := hc'mem e₁ (mem_sdiff.mpr ⟨he₁, h1K⟩)
            exact (notMem_erase col (Ls e₁)) (heq.symm ▸ hmem)
          · simp only [h1K, h2K, ↓reduceIte]
            exact hc'prop e₁ (mem_sdiff.mpr ⟨he₁, h1K⟩) e₂ (mem_sdiff.mpr ⟨he₂, h2K⟩) hne hshare
  apply hmain E.card E Subset.rfl le_rfl Lists
  exact hLists

end DoubleCollision

/- ## Pairings in a dense graph -/

namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]

def Sep (M : Finset (Finset α)) : Prop :=
  ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t

def Covers (M : Finset (Finset α)) (x : α) := ∃ s ∈ M, x ∈ s

def Pairs (V : Finset α) (G : Finset α → Prop) (M : Finset (Finset α)) : Prop :=
  (∀ s ∈ M, s ⊆ V ∧ s.card = 2 ∧ G s) ∧ Sep M

omit [DecidableEq α] in
lemma sep_subset {M N : Finset (Finset α)} (h : M ⊆ N) (hn : Sep N) :
    Sep M := fun _ hs _ ht => hn _ (h hs) _ (h ht)

lemma sep_insert {M : Finset (Finset α)} {s : Finset α} (hm : Sep M)
    (hd : ∀ x ∈ s, ¬ Covers M x) : Sep (insert s M) := by
  intro u hu v hv hne
  rcases mem_insert.mp hu with rfl | h <;> rcases mem_insert.mp hv with rfl | k
  · exact (hne rfl).elim
  · exact disjoint_left.mpr fun x hx hxv => hd x hx ⟨v,k,hxv⟩
  · exact disjoint_left.mpr fun x hx hxv => hd x hxv ⟨u,h,hx⟩
  exact hm _ h _ k hne

lemma add_pair {V : Finset α} {G : Finset α → Prop} {M : Finset (Finset α)}
    {x y : α} (h : Pairs V G M) (hx : x ∈ V) (hy : y ∈ V) (hn : x ≠ y)
    (hg : G {x,y}) (hxm : ¬ Covers M x) (hym : ¬ Covers M y) :
    Pairs V G (insert {x,y} M) ∧ (insert ({x,y} : Finset α) M).card = M.card + 1 := by
  refine ⟨⟨?_,sep_insert h.2 ?_⟩,card_insert_of_notMem ?_⟩
  · intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨insert_subset hx (singleton_subset_iff.mpr hy),by simp [hn],hg⟩
    exact h.1 _ hs
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact fun he => hxm ⟨_,he,mem_insert_self _ _⟩

lemma pair_other {s : Finset α} (hs : s.card = 2) {x : α} (hx : x ∈ s) :
    ∃ y, x ≠ y ∧ s = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hs
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨_,huv,rfl⟩
  exact ⟨_,huv.symm,pair_comm _ _⟩

lemma pair_eq {u v z : α} (h : ({u,z} : Finset α) = {v,z}) : u = v := by
  have hu : u ∈ ({v,z} : Finset α) := h ▸ mem_insert_self _ _
  have hv : v ∈ ({u,z} : Finset α) := h.symm ▸ mem_insert_self _ _
  simp only [mem_insert,mem_singleton] at hu hv
  grind

lemma pair_unique {M : Finset (Finset α)} (hm : Sep M) {u v z : α}
    (hu : ({u,z} : Finset α) ∈ M) (hv : ({v,z} : Finset α) ∈ M) : u = v := by
  apply pair_eq (z := z)
  by_contra h
  exact disjoint_left.mp (hm _ hu _ hv h) (show z ∈ ({u,z} : Finset α) by simp) (by simp)

lemma pair_forbidden {M : Finset (Finset α)} (hm : Sep M) (V : Finset α) (x : α) :
    (V.filter (fun y => ({x,y} : Finset α) ∈ M)).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  exact pair_unique hm (z := x) (pair_comm x y ▸ (mem_filter.mp hy).2)
    (pair_comm x z ▸ (mem_filter.mp hz).2)

/-- A maximal-size matching cannot leave two vertices of degree at least half
uncovered: their available partners yield an alternating path of length 3. -/
lemma dense_pairing (V : Finset α) (G : Finset α → Prop) (hev : V.card % 2 = 0)
    (hd : ∀ x ∈ V, 2 * (V.filter (fun y => ¬ G {x,y})).card + 2 < V.card) :
    ∃ M, Pairs V G M ∧ ∀ x ∈ V, Covers M x := by
  let good := V.powerset.powerset.filter (Pairs V G)
  obtain ⟨M,hM,hmax⟩ := exists_max_image good Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Pairs,Sep]⟩⟩
  have hm : Pairs V G M := (mem_filter.mp hM).2
  have hb (N) (hn : Pairs V G N) : N.card ≤ M.card :=
    hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (fun _ hs => mem_powerset.mpr (hn.1 _ hs).1),hn⟩)
  refine ⟨M,hm,?_⟩
  intro x hx
  by_contra hxm
  let W := M.biUnion id
  have hw : W ⊆ V := biUnion_subset.mpr fun _ hs => (hm.1 _ hs).1
  have hc : W.card = M.card * 2 :=
    (card_biUnion (s := M) (t := id) (fun _ hs _ ht => hm.2 _ hs _ ht)).trans
      (sum_const_nat (fun _ hs => (hm.1 _ hs).2.1))
  have hxw : x ∈ V \ W := mem_sdiff.mpr ⟨hx,fun h => hxm (mem_biUnion.mp h)⟩
  have hleft : ((V \ W).erase x).Nonempty := by
    have h := card_sdiff_add_card_eq_card hw
    have := card_pos.mpr (show (V \ W).Nonempty from ⟨_,hxw⟩)
    rw [← card_pos,card_erase_of_mem hxw]
    omega
  obtain ⟨y,hy⟩ := hleft
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  have hyv := (mem_sdiff.mp hy).1
  have hym : ¬ Covers M y := fun h => (mem_sdiff.mp hy).2 (mem_biUnion.mpr h)
  let A := (V.erase x).filter fun z => G {x,z}
  have hpick (z : A) : ∃ t, ({z.val,t} : Finset α) ∈ M := by
    obtain ⟨hz,hg⟩ := mem_filter.mp z.property
    obtain ⟨hzx,hzv⟩ := mem_erase.mp hz
    by_cases hz : Covers M z.val
    · obtain ⟨s,hs,hzs⟩ := hz
      obtain ⟨t,_,rfl⟩ := pair_other (hm.1 _ hs).2.1 hzs
      exact ⟨t,hs⟩
    obtain ⟨h',hc'⟩ := add_pair hm hx hzv hzx.symm hg hxm hz
    have := hb _ h'
    omega
  choose g hg using hpick
  have hginj : Function.Injective g := by
    intro z z' h
    exact Subtype.ext (pair_unique hm.2 (hg z) (h.symm ▸ hg z'))
  have hbad (z : A) : g z ∈ V.filter (fun t => ¬ G {y,t}) := by
    let t := g z
    let s : Finset α := {z.val,t}
    have hs : s ∈ M := hg z
    have hzs : z.val ∈ s := by simp [s]
    have hts : t ∈ s := by simp [s]
    have htv : t ∈ V := (hm.1 _ hs).1 hts
    have hzv : z.val ∈ V := (hm.1 _ hs).1 hzs
    have hzt : z.val ≠ t := by
      intro h
      have hc' := (hm.1 _ hs).2.1
      simp [s,h] at hc'
    have hxs : x ∉ s := fun h => hxm ⟨_,hs,h⟩
    have hys : y ∉ s := fun h => hym ⟨_,hs,h⟩
    have hclear (u) (hu : u ∈ s) : ¬ Covers (M.erase s) u := by
      rintro ⟨v,hv,huv⟩
      exact disjoint_left.mp (hm.2 _ (mem_of_mem_erase hv) _ hs (mem_erase.mp hv).1) huv hu
    have hrest : Pairs V G (M.erase s) :=
      ⟨fun _ h => hm.1 _ (mem_of_mem_erase h),sep_subset (erase_subset _ _) hm.2⟩
    obtain ⟨hN,hcN⟩ := add_pair hrest hx hzv (fun h => hxs (h.symm ▸ hzs))
      (mem_filter.mp z.property).2
      (fun ⟨_,h,hx'⟩ => hxm ⟨_,mem_of_mem_erase h,hx'⟩) (hclear _ hzs)
    refine mem_filter.mpr ⟨htv,?_⟩
    intro hygt
    have hyt : y ≠ t := fun h => hys (h.symm ▸ hts)
    have hyn : ¬ Covers (insert ({x,z.val} : Finset α) (M.erase s)) y := by
      rintro ⟨v,hv,hyv'⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact (mem_insert.mp hyv').elim hyx (fun h => hys ((mem_singleton.mp h).symm ▸ hzs))
      exact hym ⟨_,mem_of_mem_erase hv,hyv'⟩
    have htn : ¬ Covers (insert ({x,z.val} : Finset α) (M.erase s)) t := by
      rintro ⟨v,hv,htv'⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact (mem_insert.mp htv').elim (fun h => hxs (h ▸ hts))
          (fun h => hzt (mem_singleton.mp h).symm)
      exact hclear _ hts ⟨_,hv,htv'⟩
    obtain ⟨hN',hN'c⟩ := add_pair hN hyv htv hyt hygt hyn htn
    have := hb _ hN'
    have := card_erase_of_mem hs
    have := card_pos.mpr (show M.Nonempty from ⟨_,hs⟩)
    omega
  have hv : A.card ≤ (V.filter (fun t => ¬ G {y,t})).card := by
    rw [← card_attach (s := A),← card_image_of_injective _ hginj]
    exact card_le_card (image_subset_iff.mpr fun z _ => hbad z)
  have ha : V.card - 1 ≤ A.card + (V.filter (fun t => ¬ G {x,t})).card := by
    rw [← card_erase_of_mem hx]
    refine le_trans (card_filter_add_card_filter_not (s := V.erase x) (fun t => G {x,t})).symm.le
      (Nat.add_le_add le_rfl (card_le_card (filter_subset_filter _ (erase_subset _ _))))
  have := hd x hx
  have := hd y hyv
  omega

end
end DoubleCollision

/- ## Extending the special color classes by fresh outside pairs -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A coarse lower bound for a union keeping just the pairwise losses. -/
lemma union_lower (S : Finset ι) (f : ι → Finset α) (d : ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i ∩ f j).card ≤ d) :
    ∑ i ∈ S, (f i).card ≤ (S.biUnion f).card + d * S.card * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h' := ih (fun j hj k hk => h _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk))
    have hsub : f i ∩ S.biUnion f ⊆ S.biUnion (fun j => f i ∩ f j) := by
      intro x hx
      obtain ⟨hxi,hx⟩ := mem_inter.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hxi,hxj⟩⟩
    have hle : (f i ∩ S.biUnion f).card ≤ S.card * d := by
      refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
      simpa using sum_le_sum (s := S) (g := fun _ => d)
        (fun j hj => h i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (fun e => hi (e.symm ▸ hj)))
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi]
    have := card_union_add_card_inter (f i) (S.biUnion f)
    nlinarith

lemma large_few {V : Finset α} {S : Finset ι} {f : ι → Finset α}
    {k d e : ℕ} (hb : ∀ i ∈ S, f i ⊆ V)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i ∩ f j).card ≤ d)
    (hh : ∀ i ∈ S, V.card + e ≤ k * (f i).card)
    (hk : 0 < k ∧ d * k * k < e) : S.card < k := by
  by_contra! h
  obtain ⟨P,hp,hpc⟩ := exists_subset_card_eq h
  have hu := union_lower P f d (fun i hi j hj => hd i (hp hi) j (hp hj))
  have hsub : P.biUnion f ⊆ V := biUnion_subset.mpr fun _ hi => hb _ (hp hi)
  have hs := sum_le_sum (s := P) (f := fun _ => V.card + e)
    (g := fun i => k * (f i).card) (fun i hi => hh _ (hp hi))
  rw [sum_const_nat (m := V.card + e) (fun _ _ => rfl),← mul_sum,hpc] at hs
  have hp0 := hk.1
  have := Nat.le_of_mul_le_mul_left hs hp0
  rw [hpc] at hu
  have := card_le_card hsub
  omega

/-- When a large collection of footprints remains, a small one can be peeled
off. Low-incidence points occur only once. Each pair of groups shares at most
four of the other points. -/
lemma footprint_min {Y R : Finset α} {S : Finset ι} {f : ι → Finset α}
    (hm : 10000 ≤ Y.card)
    (hb : ∀ i ∈ S, f i ⊆ Y ∧ 2 * (f i).card ≤ Y.card)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i ∩ f j).card ≤ 4 ∧ f i ∩ f j ⊆ R)
    (hc : 2 * S.card + R.card / 8 + 500 ≤ Y.card)
    (hne : S.Nonempty) :
    ∃ i ∈ S, (f i).card + 2 * S.card + 10 ≤ Y.card := by
  by_cases h : 5 * S.card ≤ Y.card
  · obtain ⟨i,hi⟩ := hne
    exact ⟨_,hi,by have := (hb i hi).2; omega⟩
  let L := S.filter (fun i => 100 ≤ (f i \ R).card)
  have hl : L.card * 100 ≤ Y.card := by
    have hsep : (L : Set ι).PairwiseDisjoint (fun i => f i \ R) := by
      intro i hi j hj hn
      exact disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp hx).2 ((hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn).2
          (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩))
    have hu : L.biUnion (fun i => f i \ R) ⊆ Y :=
      biUnion_subset.mpr fun _ hi => sdiff_subset.trans (hb _ (mem_filter.mp hi).1).1
    have hh := card_le_card hu
    rw [card_biUnion hsep] at hh
    simpa using (sum_le_sum (s := L) (f := fun _ => 100)
      (g := fun i => (f i \ R).card) (fun _ hi => (mem_filter.mp hi).2)).trans hh
  by_contra! hn
  have hlt : (S \ L).card < 8 := by
    refine large_few (V := R) (d := 4) (e := 300) (f := fun i => f i ∩ R)
      (fun _ _ => inter_subset_right) ?_ ?_ (by decide)
    · intro i hi j hj hij
      apply le_trans _ (hd i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 hij).1
      exact card_le_card (inter_subset_inter inter_subset_left inter_subset_left)
    intro i hi
    obtain ⟨his,hil⟩ := mem_sdiff.mp hi
    have hsmall : (f i \ R).card < 100 :=
      lt_of_not_ge fun hbig => hil (mem_filter.mpr ⟨his,hbig⟩)
    have := card_sdiff_add_card_inter (f i) R
    have := hn i his
    omega
  have := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
  omega

/-- A dense graph covers the marked vertices provided one other vertex can
absorb the parity correction. -/
lemma dense_cover {V T : Finset α} (ht : T ⊆ V) (hs : ∃ x ∈ V, x ∉ T)
    (G : Finset α → Prop) {d : ℕ} (hd : ∀ x ∈ V, (V.filter (fun y => ¬ G {x,y})).card ≤ d)
    (hsize : 2 * d + 4 ≤ V.card) :
    ∃ M, Pairs V G M ∧ ∀ x ∈ T, Covers M x := by
  obtain ⟨z,hz,hzt⟩ := hs
  let W := if V.card % 2 = 0 then V else V.erase z
  have hw : W ⊆ V ∧ T ⊆ W ∧ W.card % 2 = 0 ∧ V.card ≤ W.card + 1 := by
    unfold W
    split
    · exact ⟨Subset.rfl,ht,by omega,by omega⟩
    have := card_erase_of_mem hz
    exact ⟨erase_subset _ _,fun x hx => mem_erase.mpr
      ⟨fun h => hzt (h ▸ hx),ht hx⟩,by omega,by omega⟩
  obtain ⟨M,hm,hcov⟩ := dense_pairing W G hw.2.2.1 (fun x hx => by
    have h : (W.filter (fun y => ¬ G {x,y})).card ≤ d :=
      (card_le_card (filter_subset_filter _ hw.1)).trans (hd x (hw.1 hx))
    omega)
  exact ⟨M,⟨fun _ h => ⟨(hm.1 _ h).1.trans hw.1,(hm.1 _ h).2⟩,hm.2⟩,
    fun _ h => hcov _ (hw.2.1 h)⟩

/-- Give each fresh group a disjoint matching covering all marked points.
The matching may use any point off that group's footprint. -/
theorem fresh_matchings {Y R T : Finset α} {S : Finset ι} {f : ι → Finset α}
    (G : Finset α → Prop) (hm : 10000 ≤ Y.card)
    (hb : ∀ i ∈ S, f i ⊆ Y ∧ 2 * (f i).card ≤ Y.card)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i ∩ f j).card ≤ 4 ∧ f i ∩ f j ⊆ R)
    (hc : 2 * S.card + R.card / 8 + 500 ≤ Y.card)
    (ht : ∀ i ∈ S, T ⊆ Y \ f i ∧ ∃ x ∈ Y \ f i, x ∉ T)
    (hg : ∀ x ∈ Y, (Y.filter (fun y => ¬ G {x,y})).card ≤ 3) :
    ∃ M : ι → Finset (Finset α),
      (∀ i ∈ S, Pairs (Y \ f i) G (M i) ∧ ∀ x ∈ T, Covers (M i) x) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i) (M j) := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hi'⟩ := footprint_min hm hb hd hc hs
      let P := S.erase i
      have hp : P ⊆ S := erase_subset _ _
      have hpc : P.card = S.card - 1 := card_erase_of_mem hi
      obtain ⟨M,hM,hsep⟩ := ih P (erase_ssubset hi)
        (fun _ h => hb _ (hp h)) (fun _ h _ k => hd _ (hp h) _ (hp k))
        (by omega) (fun _ h => ht _ (hp h))
      let G' (s : Finset α) := G s ∧ ∀ j ∈ P, s ∉ M j
      let V := Y \ f i
      have hdeg (x) (hx : x ∈ V) : (V.filter (fun y => ¬ G' {x,y})).card ≤ 3 + P.card := by
        let B (j) := V.filter (fun y => ({x,y} : Finset α) ∈ M j)
        have hcover : V.filter (fun y => ¬ G' {x,y}) ⊆
            Y.filter (fun y => ¬ G {x,y}) ∪ P.biUnion B := by
          intro y hy
          obtain ⟨hyv,hny⟩ := mem_filter.mp hy
          by_cases hxy : G {x,y}
          · by_contra h
            exact hny ⟨hxy,fun j hj hm' => h (mem_union_right _
              (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hyv,hm'⟩⟩))⟩
          exact mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hyv).1,hxy⟩)
        refine (card_le_card hcover).trans ((card_union_le _ _).trans
          (Nat.add_le_add (hg x (mem_sdiff.mp hx).1) (card_biUnion_le.trans ?_)))
        simpa using sum_le_sum (s := P) (g := fun _ => 1)
          (f := fun j => (B j).card) (fun j hj => pair_forbidden (hM j hj).1.2 V x)
      have hvc : V.card + (f i).card = Y.card := card_sdiff_add_card_eq_card (hb i hi).1
      obtain ⟨N,hN,hn⟩ := dense_cover (V := V) (d := 3 + P.card) (ht i hi).1 (ht i hi).2 G' (fun x hx => by convert hdeg x hx using 3) (by omega)
      refine ⟨fun j => if j = i then N else M j,?_,?_⟩
      · intro j hj
        by_cases h : j = i
        · subst j
          simp only [↓reduceIte]
          exact ⟨⟨fun _ h => ⟨(hN.1 _ h).1,(hN.1 _ h).2.1,(hN.1 _ h).2.2.1⟩,hN.2⟩,hn⟩
        simp only [if_neg h]
        exact hM j (mem_erase.mpr ⟨h,hj⟩)
      intro j hj k hk hjk
      have hdis (l) (hl : l ∈ S) (hne : l ≠ i) : Disjoint N (M l) :=
        disjoint_left.mpr fun _ h => (hN.1 _ h).2.2.2 _ (mem_erase.mpr ⟨hne,hl⟩)
      by_cases h : j = i
      · subst j
        simpa [hjk.symm] using hdis k hk hjk.symm
      by_cases k' : k = i
      · subst k
        simpa [h] using (hdis j hj h).symm
      simpa [h,k'] using hsep j (mem_erase.mpr ⟨h,hj⟩) k (mem_erase.mpr ⟨k',hk⟩) hjk
    rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨fun _ => ∅,by simp,by simp⟩

end
end DoubleCollision

/- ## Reserving the long block's color -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]

lemma reserve_marked {Y D A : Finset α} (G : Finset α → Prop)
    (hnone : ∀ x, ¬ G {x}) (hm : 10000 ≤ Y.card) (hd : D ⊆ Y) (ha : A ⊆ D)
    (ha' : (Y \ D).card ≤ 2 → A.Nonempty)
    (hg : ∀ x ∈ D, (Y.filter (fun y => ¬ G {x,y})).card ≤ 3) :
    ∃ I Z, Pairs Y G I ∧ Z ⊆ A ∧ Z.card ≤ 1 ∧
      (Z.Nonempty → (Y \ D).card ≤ 2) ∧ ∀ x ∈ D, x ∉ Z → Covers I x := by
  by_cases hsmall : D.card ≤ 12
  · have hleft : (Y \ D).Nonempty := by
      have := card_sdiff_add_card_eq_card hd
      rw [← card_pos]
      omega
    obtain ⟨z,hz⟩ := hleft
    let F (s : Finset α) := Disjoint s D ∨ G s
    have hbad (x) (hx : x ∈ Y) : (Y.filter (fun y => ¬ F {x,y})).card ≤ 12 := by
      by_cases h : x ∈ D
      · refine (card_le_card (t := Y.filter (fun y => ¬ G {x,y})) ?_).trans
          ((hg _ h).trans (by decide))
        exact fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1,fun h'' =>
          (mem_filter.mp h').2 (Or.inr h'')⟩
      refine (card_le_card (t := D) ?_).trans hsmall
      intro y hy
      by_contra hn
      exact (mem_filter.mp hy).2 (Or.inl (by simp [h,hn]))
    obtain ⟨M,hM,hcover⟩ := dense_cover hd ⟨z,(mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩ F
      (d := 12) (fun x hx => by convert hbad x hx using 3) (by omega)
    let I := M.filter G
    have hi : I ⊆ M := filter_subset _ _
    refine ⟨I,∅,⟨fun _ h => ⟨(hM.1 _ (hi h)).1,(hM.1 _ (hi h)).2.1,(mem_filter.mp h).2⟩,
      sep_subset hi hM.2⟩,empty_subset _,by simp,by simp,?_⟩
    intro x hx _
    obtain ⟨s,hs,hxs⟩ := hcover x hx
    have hgs : G s := ((hM.1 _ hs).2.2).resolve_left (fun h => disjoint_left.mp h hxs hx)
    exact ⟨s,mem_filter.mpr ⟨hs,hgs⟩,hxs⟩
  have pair (U : Finset α) (hu : U ⊆ D) (huc : 10 ≤ U.card) (hev : U.card % 2 = 0) :
      ∃ I, Pairs U G I ∧ ∀ x ∈ U, Covers I x := by
    apply dense_pairing U G hev
    intro x hx
    have hb : (U.filter (fun y => ¬ G {x,y})).card ≤ 3 :=
      (card_le_card (filter_subset_filter _ (hu.trans hd))).trans (hg _ (hu hx))
    omega
  by_cases hev : D.card % 2 = 0
  · obtain ⟨I,hi,hcov⟩ := pair D Subset.rfl (by omega) hev
    exact ⟨I,∅,⟨fun _ h => ⟨(hi.1 _ h).1.trans hd,(hi.1 _ h).2⟩,hi.2⟩,
      empty_subset _,by simp,by simp,fun x hx _ => hcov x hx⟩
  have hpick : ∃ x ∈ D, (Y \ D).card ≤ 2 → x ∈ A := by
    by_cases h : (Y \ D).card ≤ 2
    · obtain ⟨x,hx⟩ := ha' h
      exact ⟨x,ha hx,fun _ => hx⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    exact ⟨x,hx,fun h' => (h h').elim⟩
  obtain ⟨x,hx,hxa⟩ := hpick
  have hc := card_erase_of_mem hx
  obtain ⟨I,hi,hcov⟩ := pair _ (erase_subset x D) (by omega) (by omega)
  have hi' : Pairs Y G I :=
    ⟨fun _ h => ⟨(hi.1 _ h).1.trans ((erase_subset x D).trans hd),(hi.1 _ h).2⟩,hi.2⟩
  by_cases h : (Y \ D).card ≤ 2
  · exact ⟨I,{x},hi',singleton_subset_iff.mpr (hxa h),by simp,fun _ => h,
      fun _ hd' hn => hcov _ (mem_erase.mpr ⟨fun heq => hn (mem_singleton.mpr heq),hd'⟩)⟩
  have hy : ∃ y ∈ Y \ D, G {x,y} := by
    by_contra hn
    have hsub : insert x (Y \ D) ⊆ Y.filter (fun y => ¬ G {x,y}) := by
      intro y hy'
      rcases mem_insert.mp hy' with rfl | hy'
      · exact mem_filter.mpr ⟨hd hx,by simpa using hnone _⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp hy').1,fun h' => hn ⟨_,hy',h'⟩⟩
    have hxc : x ∉ Y \ D := fun hx' => (mem_sdiff.mp hx').2 hx
    have hh := (card_le_card hsub).trans (hg _ hx)
    rw [card_insert_of_notMem hxc] at hh
    omega
  obtain ⟨y,hy,hxy⟩ := hy
  obtain ⟨hy,hyn⟩ := mem_sdiff.mp hy
  have hn : x ≠ y := fun e => hyn (e ▸ hx)
  have hx' : ¬ Covers I x := by
    rintro ⟨s,hs,hxs⟩
    exact (mem_erase.mp ((hi.1 _ hs).1 hxs)).1 rfl
  have hy' : ¬ Covers I y := by
    rintro ⟨s,hs,hys⟩
    exact hyn (mem_of_mem_erase ((hi.1 _ hs).1 hys))
  obtain ⟨hi'',_⟩ := add_pair hi' (hd hx) hy hn hxy hx' hy'
  refine ⟨_,∅,hi'',empty_subset _,by simp,by simp,?_⟩
  intro v hv _
  by_cases h : v = x
  · subst v
    exact ⟨_,mem_insert_self _ _,by simp⟩
  obtain ⟨s,hs,hvs⟩ := hcov _ (mem_erase.mpr ⟨h,hv⟩)
  exact ⟨_,mem_insert_of_mem hs,hvs⟩

end
end DoubleCollision

/- ## Counting incompatible pairs of rows -/

namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]

def LinearBlocks (F : Finset (Finset α)) :=
  ∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).card ≤ 1

/-- Rows have two blocks apiece. Only high-incidence points can be shared
by blocks from distinct rows. -/
structure Rows (Q Y R T Z : Finset α) (J : α → Finset (Finset α)) : Prop where
  tsub : T ⊆ Y
  zsub : Z ⊆ T
  zcard : Z.card ≤ 1
  two : ∀ x ∈ Q, (J x).card = 2
  diff : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (J x) (J y)
  lin : LinearBlocks (Q.biUnion J)
  meet : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ s ∈ J x, ∀ t ∈ J y, s ∩ t ⊆ R
  separate : ∀ x ∈ Q, ∀ s ∈ J x, ∀ t ∈ J x, s ≠ t → Disjoint (s ∩ Y) t
  size : ∀ s ∈ Q.biUnion J, 2 ≤ (s ∩ Y).card
  avoid : ∀ s ∈ Q.biUnion J, s ∩ T ⊆ Z
  small : Z.Nonempty → ∀ s ∈ Q.biUnion J, (s ∩ Y).card ≤ 3

variable {Q Y R T Z : Finset α} {J : α → Finset (Finset α)}

lemma Rows.blocks (h : Rows Q Y R T Z J) {A : Finset α} (ha : A ⊆ Q) :
    (A.biUnion J).card = A.card * 2 := by
  rw [card_biUnion (show (A : Set α).PairwiseDisjoint J from
    fun _ hi _ hj => h.diff _ (ha hi) _ (ha hj))]
  exact sum_const_nat fun _ hi => h.two _ (ha hi)

lemma Rows.lower (h : Rows Q Y R T Z J) {A : Finset α} (ha : A ⊆ Q) :
    Rows A Y R T Z J := by
  have hs : A.biUnion J ⊆ Q.biUnion J :=
    biUnion_subset.mpr fun _ hi => subset_biUnion_of_mem J (ha hi)
  exact ⟨h.tsub,h.zsub,h.zcard,fun _ hx => h.two _ (ha hx),
    fun _ hx _ hy => h.diff _ (ha hx) _ (ha hy),
    fun _ hu _ hv => h.lin _ (hs hu) _ (hs hv),
    fun _ hx _ hy => h.meet _ (ha hx) _ (ha hy),
    fun _ hx => h.separate _ (ha hx),
    fun _ hu => h.size _ (hs hu),fun _ hu => h.avoid _ (hs hu),
    fun hz _ hu => h.small hz _ (hs hu)⟩

lemma Rows.common (h : Rows Q Y R T Z J) {s t : Finset α}
    (hs : s ∈ Q.biUnion J) (ht : t ∈ Q.biUnion J) (hne : s ≠ t) :
    (s ∩ Y) ∩ (t ∩ Y) ⊆ R := by
  obtain ⟨x,hx,hxs⟩ := mem_biUnion.mp hs
  obtain ⟨y,hy,hyt⟩ := mem_biUnion.mp ht
  intro z hz
  obtain ⟨hsz,htz⟩ := mem_inter.mp hz
  by_cases hn : x = y
  · subst y
    exact (disjoint_left.mp (h.separate _ hx _ hxs _ hyt hne) hsz (mem_inter.mp htz).1).elim
  exact h.meet _ hx _ hy hn _ hxs _ hyt
    (mem_inter.mpr ⟨(mem_inter.mp hsz).1,(mem_inter.mp htz).1⟩)

def weight (R s : Finset α) := (s ∩ R).card * (s ∩ R).card - (s ∩ R).card

lemma weight_sum {F : Finset (Finset α)} (hl : LinearBlocks F) (R : Finset α) :
    ∑ s ∈ F, weight R s ≤ R.card * R.card := by
  let p (s : Finset α) := (s ∩ R).offDiag
  have hd : (F : Set (Finset α)).PairwiseDisjoint p := by
    intro s hs t ht hn
    apply disjoint_left.mpr
    intro e he ht'
    obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp he
    obtain ⟨hu',hv',_⟩ := mem_offDiag.mp ht'
    exact hne (card_le_one.mp (hl _ hs _ ht hn) _
      (mem_inter.mpr ⟨(mem_inter.mp hu).1,(mem_inter.mp hu').1⟩) _
      (mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp hv').1⟩))
  have hu : F.biUnion p ⊆ R ×ˢ R := by
    intro e he
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hs
    exact mem_product.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩
  have := card_le_card hu
  rw [card_biUnion hd,card_product] at this
  simpa only [weight,p,offDiag_card] using this

lemma Rows.count (h : Rows Q Y R T Z J) : 2 * Q.card ≤ Y.card + R.card * R.card := by
  let F := Q.biUnion J
  have hd : (F : Set (Finset α)).PairwiseDisjoint (fun s => (s ∩ Y) \ R) := by
    intro s hs t ht hn
    exact disjoint_left.mpr fun x hx ht' =>
      (mem_sdiff.mp hx).2 (h.common hs ht hn (mem_inter.mpr
        ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp ht').1⟩))
  have hs : F.biUnion (fun s => (s ∩ Y) \ R) ⊆ Y :=
    biUnion_subset.mpr fun _ _ => sdiff_subset.trans inter_subset_right
  have hh := card_le_card hs
  rw [card_biUnion hd] at hh
  have hl (s) (hs : s ∈ F) : 1 ≤ ((s ∩ Y) \ R).card + weight R s := by
    have := h.size s hs
    have := card_sdiff_add_card_inter (s ∩ Y) R
    have := card_le_card (show (s ∩ Y) ∩ R ⊆ s ∩ R from
      inter_subset_inter inter_subset_left Subset.rfl)
    by_cases ht : 2 ≤ (s ∩ R).card
    · unfold weight
      have ht' := Nat.mul_le_mul_right (s ∩ R).card ht
      omega
    omega
  have hu := sum_le_sum hl
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),sum_add_distrib] at hu
  have hc : F.card = Q.card * 2 := h.blocks Subset.rfl
  have hw : ∑ s ∈ F, weight R s ≤ R.card * R.card := weight_sum h.lin R
  omega

/-- Two disjoint test sets give an injection from the blocks meeting both
of them into the pairs of points in their Cartesian product. -/
lemma count_two {F : Finset (Finset α)} {A B : Finset α} (hl : LinearBlocks F)
    (hd : Disjoint A B)
    (ha : ∀ s ∈ F, (s ∩ A).Nonempty) (hb : ∀ s ∈ F, (s ∩ B).Nonempty) :
    F.card ≤ A.card * B.card := by
  have hp (s : F) : ∃ e ∈ A ×ˢ B, e.1 ∈ s.val ∧ e.2 ∈ s.val := by
    obtain ⟨x,hx⟩ := ha s.val s.property
    obtain ⟨y,hy⟩ := hb s.val s.property
    exact ⟨(x,y),mem_product.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩,
      (mem_inter.mp hx).1,(mem_inter.mp hy).1⟩
  choose g hg hs ht using hp
  have hi : Function.Injective g := by
    intro s t h
    apply Subtype.ext
    by_contra hn
    have he := card_le_one.mp (hl _ s.property _ t.property hn) _
      (mem_inter.mpr ⟨hs s,h.symm ▸ hs t⟩) _ (mem_inter.mpr ⟨ht s,h.symm ▸ ht t⟩)
    exact disjoint_left.mp hd (mem_product.mp (hg s)).1 (he.symm ▸ (mem_product.mp (hg s)).2)
  have hsub : F.attach.image g ⊆ A ×ˢ B := image_subset_iff.mpr fun s _ => hg s
  simpa only [card_image_of_injective _ hi,card_attach,card_product] using card_le_card hsub

/-- If no two rows have compatible representatives, then each pair of
alternatives must carry both blocks of every other row across its two sides. -/
lemma Rows.incompat (h : Rows Q Y R T Z J)
    (hi : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ s ∈ J x, ∀ t ∈ J y, ¬ Disjoint s t)
    (hry : R ⊆ Y) :
    4 * Q.card ≤ 3 * R.card + 12 := by
  by_cases hq : 2 ≤ Q.card
  · have one (x) (hx : x ∈ Q) :
        2 * (Q.card - 1) ≤ ∑ s ∈ J x, weight R s := by
      obtain ⟨s,t,hst,he⟩ := card_eq_two.mp (h.two _ hx)
      have hs : s ∈ J x := by simp [he]
      have ht : t ∈ J x := by simp [he]
      have hd : Disjoint (s ∩ R) (t ∩ R) :=
        (h.separate _ hx _ hs _ ht hst).mono
          (inter_subset_inter Subset.rfl hry) inter_subset_left
      let U := Q.erase x
      have hu : U ⊆ Q := erase_subset _ _
      have hcross (u) (hux : u ∈ J x) (v) (hv : v ∈ U.biUnion J) :
          (v ∩ (u ∩ R)).Nonempty := by
        obtain ⟨y,hy,hyv⟩ := mem_biUnion.mp hv
        obtain ⟨hyx,hyq⟩ := mem_erase.mp hy
        obtain ⟨z,hzu,hzv⟩ := not_disjoint_iff.mp (hi x hx y hyq hyx.symm _ hux _ hyv)
        exact ⟨z,mem_inter.mpr ⟨hzv,mem_inter.mpr ⟨hzu,h.meet _ hx _ hyq hyx.symm _ hux _ hyv
          (mem_inter.mpr ⟨hzu,hzv⟩)⟩⟩⟩
      have hc := count_two (h.lower hu).lin hd (hcross _ hs) (hcross _ ht)
      rw [h.blocks hu,show U.card = Q.card - 1 from card_erase_of_mem hx] at hc
      have big (u) (hux : u ∈ J x) : 2 ≤ (u ∩ R).card := by
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by
          rw [show U = Q.erase x from rfl,card_erase_of_mem hx];omega)
        obtain ⟨a,b,hab,he'⟩ := card_eq_two.mp (h.two _ (hu hy))
        have hsub := subset_biUnion_of_mem J hy
        have hay : a ∈ J y := by simp [he']
        have hby : b ∈ J y := by simp [he']
        obtain ⟨i,hi⟩ := hcross _ hux a (hsub hay)
        obtain ⟨j,hj⟩ := hcross _ hux b (hsub hby)
        have hn : i ≠ j := by
          rintro rfl
          exact disjoint_left.mp (h.separate _ (hu hy) _ hay _ hby hab)
            (mem_inter.mpr ⟨(mem_inter.mp hi).1,hry (mem_inter.mp (mem_inter.mp hi).2).2⟩)
            (mem_inter.mp hj).1
        exact Nat.lt_of_not_ge fun hle => hn (card_le_one.mp hle _
          (mem_inter.mp hi).2 _ (mem_inter.mp hj).2)
      have h1 := big _ hs
      have h2 := big _ ht
      have hp : (s ∩ R).card * (t ∩ R).card ≤ weight R s + weight R t := by
        unfold weight
        have hs' := Nat.sub_add_cancel (show (s ∩ R).card ≤ (s ∩ R).card * (s ∩ R).card
          from Nat.le_mul_of_pos_right _ (by omega))
        have ht' := Nat.sub_add_cancel (show (t ∩ R).card ≤ (t ∩ R).card * (t ∩ R).card
          from Nat.le_mul_of_pos_right _ (by omega))
        have sq (a b : ℕ) : 2 * a * b ≤ a * a + b * b := by
          exact_mod_cast (show 2 * (a : ℤ) * b ≤ (a : ℤ) * a + (b : ℤ) * b by
            nlinarith [sq_nonneg ((a : ℤ) - b)])
        nlinarith [Nat.mul_le_mul_right (t ∩ R).card h1,
          Nat.mul_le_mul_left (s ∩ R).card h2,
          sq (s ∩ R).card (t ∩ R).card]
      rw [he,sum_pair hst]
      omega
    have hu := sum_le_sum one
    rw [sum_const_nat (m := 2 * (Q.card - 1)) (fun _ _ => rfl),← sum_biUnion
      (show (Q : Set α).PairwiseDisjoint J from fun _ hx _ hy => h.diff _ hx _ hy)] at hu
    have hh := hu.trans (weight_sum h.lin R)
    by_contra! hc
    have hq' : Q.card - 1 + 1 = Q.card := by omega
    nlinarith [Nat.mul_le_mul hc.le (show 3 * R.card + 8 ≤ 4 * (Q.card - 1) by omega)]
  omega

end
end DoubleCollision

/- ## Grouping compatible rows into fresh colors -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]
variable {Q Y R T Z : Finset α} {J : α → Finset (Finset α)}

def shadow (Y : Finset α) (g : Finset (Finset α)) := g.biUnion fun s => s ∩ Y

structure Fits (Y T : Finset α) (g : Finset (Finset α)) : Prop where
  small : g.card ≤ 2
  sep : Sep g
  size : 2 * (shadow Y g).card ≤ Y.card
  free : T ⊆ Y \ shadow Y g
  spare : ∃ y ∈ Y \ shadow Y g, y ∉ T

structure Packed (Q Y T : Finset α) (J : α → Finset (Finset α))
    (C : Finset (Finset (Finset α))) : Prop where
  good : ∀ g ∈ C, g ⊆ Q.biUnion J ∧ Fits Y T g
  sep : Sep C
  cover : ∀ x ∈ Q, ∃ g ∈ C, ∃ s ∈ g, s ∈ J x

def regular (Y T : Finset α) (J : α → Finset (Finset α)) (x : α) :=
  ∀ s ∈ J x, 4 * (s ∩ Y).card ≤ Y.card ∧ Disjoint s T

lemma Rows.few_bad (h : Rows Q Y R T Z J) (hm : 10000 ≤ Y.card)
    (hz : ((Q.biUnion J).filter (fun s => (s ∩ T).Nonempty)).card ≤ 2) :
    (Q.filter (fun x => ¬ regular Y T J x)).card ≤ 6 := by
  let F := Q.biUnion J
  let B := F.filter (fun s => Y.card < 4 * (s ∩ Y).card)
  have hbig : B.card < 5 := by
    refine large_few (V := Y) (d := 1) (e := 40) (f := fun s => s ∩ Y)
      (fun _ _ => inter_subset_right) ?_ ?_ (by decide)
    · intro s hs t ht hst
      exact (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
        (h.lin s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hst)
    intro s hs
    have := (mem_filter.mp hs).2
    omega
  let A := Q.filter fun x => ¬ regular Y T J x
  let D := F.filter fun s => (s ∩ T).Nonempty
  have hp (x : A) : ∃ s ∈ J x.val, s ∈ B ∪ D := by
    obtain ⟨hx,hr⟩ := mem_filter.mp x.property
    by_contra hn
    apply hr
    intro s hs
    have hf : s ∈ F := mem_biUnion.mpr ⟨_,hx,hs⟩
    constructor
    · exact le_of_not_gt fun hv => hn ⟨s,hs,mem_union_left _ (mem_filter.mpr ⟨hf,hv⟩)⟩
    exact disjoint_left.mpr fun z hzs hzt =>
      hn ⟨s,hs,mem_union_right _ (mem_filter.mpr ⟨hf,z,mem_inter.mpr ⟨hzs,hzt⟩⟩)⟩
  choose g hg hg' using hp
  have hi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (h.diff _ (mem_filter.mp x.property).1 _ (mem_filter.mp y.property).1 hn)
      (hg x) (he.symm ▸ hg y)
  have hsub : A.attach.image g ⊆ B ∪ D := image_subset_iff.mpr fun x _ => hg' x
  have hu := (card_le_card hsub).trans (card_union_le B D)
  rw [card_image_of_injective _ hi,card_attach] at hu
  change D.card ≤ 2 at hz
  change A.card ≤ 6
  omega

lemma Rows.one (h : Rows Q Y R T Z J) (hm : 10000 ≤ Y.card) {x : α} (hx : x ∈ Q) :
    ∃ s ∈ J x, Fits Y T {s} := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (h.two _ hx)
  have ha : a ∈ J x := by simp [he]
  have hb : b ∈ J x := by simp [he]
  have hf (s) (hs : s ∈ J x) : s ∈ Q.biUnion J := mem_biUnion.mpr ⟨_,hx,hs⟩
  have hd := h.separate _ hx _ ha _ hb hab
  have hu : (a ∩ Y) ∪ (b ∩ Y) ⊆ Y := union_subset inter_subset_right inter_subset_right
  have hsize := card_le_card hu
  rw [card_union_of_disjoint (hd.mono_right inter_subset_left)] at hsize
  have pick : ∃ s ∈ J x, Disjoint s T ∧ 2 * (s ∩ Y).card ≤ Y.card := by
    by_cases hz : Z.Nonempty
    · by_cases hda : Disjoint a T
      · exact ⟨_,ha,hda,by have := h.small hz _ (hf _ ha);omega⟩
      obtain ⟨i,hi,hT⟩ := not_disjoint_iff.mp hda
      refine ⟨_,hb,disjoint_left.mpr ?_,by have := h.small hz _ (hf _ hb);omega⟩
      intro j hj hjT
      have he' := card_le_one.mp h.zcard _ (h.avoid _ (hf _ ha) (mem_inter.mpr ⟨hi,hT⟩))
        _ (h.avoid _ (hf _ hb) (mem_inter.mpr ⟨hj,hjT⟩))
      exact disjoint_left.mp hd (mem_inter.mpr ⟨hi,h.tsub hT⟩) (he'.symm ▸ hj)
    have hall (s) (hs : s ∈ J x) : Disjoint s T :=
      disjoint_left.mpr fun i hi hT => hz ⟨i,h.avoid _ (hf _ hs) (mem_inter.mpr ⟨hi,hT⟩)⟩
    rcases le_total (a ∩ Y).card (b ∩ Y).card with hle | hle
    · exact ⟨_,ha,hall _ ha,by omega⟩
    exact ⟨_,hb,hall _ hb,by omega⟩
  obtain ⟨s,hs,hd',hsm⟩ := pick
  have hsh : shadow Y {s} = s ∩ Y := by simp [shadow]
  refine ⟨_,hs,⟨by simp,by simp [Sep],hsh.symm ▸ hsm,?_,?_⟩⟩
  · rw [hsh]
    exact fun i hi => mem_sdiff.mpr ⟨h.tsub hi,fun hm' =>
      disjoint_left.mp hd' (mem_inter.mp hm').1 hi⟩
  obtain ⟨t,hst,he'⟩ := pair_other (h.two _ hx) hs
  have ht : t ∈ J x := by simp [he']
  have hst' := h.separate _ hx _ hs _ ht hst
  have hn : ¬ t ∩ Y ⊆ Z := fun hl => by
    have := card_le_card hl
    have := h.size t (hf t ht)
    have := h.zcard
    omega
  obtain ⟨i,hi,hiz⟩ := not_subset.mp hn
  rw [hsh]
  exact ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).2,fun h' => disjoint_left.mp hst' h'
    (mem_inter.mp hi).1⟩,fun hT => hiz (h.avoid _ (hf _ ht)
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,hT⟩))⟩

lemma Rows.pair (h : Rows Q Y R T Z J) {x y : α} (hx : x ∈ Q) (hy : y ∈ Q)
    (hn : x ≠ y) (hx' : regular Y T J x) (hy' : regular Y T J y)
    {s t} (hs : s ∈ J x) (ht : t ∈ J y) (hd : Disjoint s t) :
    Fits Y T {s,t} := by
  have hsh : shadow Y {s,t} = (s ∩ Y) ∪ (t ∩ Y) := by simp [shadow,biUnion_insert]
  refine ⟨card_le_two,?_,?_,?_,?_⟩
  · apply sep_insert (by simp [Sep])
    intro z hz
    rintro ⟨u,hu,hu'⟩
    exact disjoint_left.mp hd hz (mem_singleton.mp hu ▸ hu')
  · rw [hsh]
    have := card_union_le (s ∩ Y) (t ∩ Y)
    have := (hx' _ hs).1
    have := (hy' _ ht).1
    omega
  · rw [hsh]
    intro z hz
    refine mem_sdiff.mpr ⟨h.tsub hz,?_⟩
    intro hi
    rcases mem_union.mp hi with hi | hi
    · exact disjoint_left.mp (hx' _ hs).2 (mem_inter.mp hi).1 hz
    exact disjoint_left.mp (hy' _ ht).2 (mem_inter.mp hi).1 hz
  obtain ⟨u,hsu,he⟩ := pair_other (h.two _ hx) hs
  have hu : u ∈ J x := by simp [he]
  have hua : u ∈ Q.biUnion J := mem_biUnion.mpr ⟨_,hx,hu⟩
  have hta : t ∈ Q.biUnion J := mem_biUnion.mpr ⟨_,hy,ht⟩
  have hut : u ≠ t := fun h' => disjoint_left.mp (h.diff _ hx _ hy hn) hu (h'.symm ▸ ht)
  have hn' : ¬ u ∩ Y ⊆ u ∩ t := fun ht' => by
    have := (card_le_card ht').trans (h.lin _ hua _ hta hut)
    have := h.size _ hua
    omega
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn'
  rw [hsh]
  refine ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).2,?_⟩,fun hT =>
    disjoint_left.mp (hx' _ hu).2 (mem_inter.mp hi).1 hT⟩
  intro hiu
  rcases mem_union.mp hiu with hsi | hti
  · exact disjoint_left.mp (h.separate _ hx _ hs _ hu hsu) hsi (mem_inter.mp hi).1
  exact hi' (mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp hti).1⟩)

/-- Peel off compatible pairs until no pair can be used. Outside the few
exceptional rows, what remains is pairwise incompatible. -/
lemma Rows.pack_aux (h : Rows Q Y R T Z J) (hm : 10000 ≤ Y.card) (hr : R ⊆ Y)
    (hz : ((Q.biUnion J).filter (fun s => (s ∩ T).Nonempty)).card ≤ 2) :
    ∃ C, Packed Q Y T J C ∧ 8 * C.card ≤ 4 * Q.card + 3 * R.card + 36 := by
  induction Q using strongInductionOn with
  | _ Q ih =>
    let V := Q.filter (regular Y T J)
    have hv : V ⊆ Q := filter_subset _ _
    by_cases hi : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ s ∈ J x, ∀ t ∈ J y, ¬ Disjoint s t
    · have hle := (h.lower hv).incompat hi hr
      have := h.few_bad hm hz
      have hsum : V.card + (Q.filter (fun x => ¬ regular Y T J x)).card = Q.card :=
        card_filter_add_card_filter_not _
      have hone (x : Q) : ∃ s ∈ J x.val, Fits Y T {s} := h.one hm x.property
      choose g hg hg' using hone
      let C := Q.attach.image (fun x => ({g x} : Finset (Finset α)))
      have hc : C.card ≤ Q.card := card_image_le.trans_eq card_attach
      refine ⟨C,⟨?_,?_,?_⟩,by omega⟩
      · intro d hd
        obtain ⟨x,_,rfl⟩ := mem_image.mp hd
        exact ⟨singleton_subset_iff.mpr (mem_biUnion.mpr ⟨_,x.property,hg x⟩),hg' x⟩
      · intro d hd e he hn
        obtain ⟨x,_,rfl⟩ := mem_image.mp hd
        obtain ⟨y,_,rfl⟩ := mem_image.mp he
        exact disjoint_singleton.mpr fun ht => hn (congrArg singleton ht)
      intro x hx
      let v : Q := ⟨x,hx⟩
      exact ⟨{g v},mem_image.mpr ⟨v,mem_attach _ _,rfl⟩,_,mem_singleton_self _,hg v⟩
    push Not at hi
    obtain ⟨x,hx,y,hy,hxy,s,hs,t,ht,hst⟩ := hi
    let U := (Q.erase x).erase y
    have hxq := hv hx
    have hyq := hv hy
    have hus : U ⊂ Q := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hxq)
    have hu : U.card + 2 = Q.card := by
      have := card_pos.mpr (show Q.Nonempty from ⟨_,hxq⟩)
      have hy' := mem_erase.mpr ⟨hxy.symm,hyq⟩
      have := card_pos.mpr (show (Q.erase x).Nonempty from ⟨_,hy'⟩)
      rw [card_erase_of_mem hxq] at this
      unfold U
      rw [card_erase_of_mem hy',card_erase_of_mem hxq]
      omega
    have hsub : U.biUnion J ⊆ Q.biUnion J :=
      biUnion_subset.mpr fun _ hi => subset_biUnion_of_mem J (hus.1 hi)
    obtain ⟨C,hC,hc⟩ := ih _ hus (h.lower hus.1)
      ((card_le_card (filter_subset_filter _ hsub)).trans hz)
    let g : Finset (Finset α) := {s,t}
    have hfit : Fits Y T g := h.pair hxq hyq hxy (mem_filter.mp hx).2 (mem_filter.mp hy).2 hs ht hst
    have hsg : g ⊆ Q.biUnion J := insert_subset (mem_biUnion.mpr ⟨_,hxq,hs⟩)
      (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨_,hyq,ht⟩))
    refine ⟨insert g C,⟨?_,?_,?_⟩,by have := card_insert_le g C;omega⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact ⟨hsg,hfit⟩
      exact ⟨(hC.good _ hd).1.trans hsub,(hC.good _ hd).2⟩
    · apply sep_insert hC.sep
      intro u hus'
      rintro ⟨d,hd,hu'⟩
      obtain ⟨z,hz',hzu⟩ := mem_biUnion.mp ((hC.good _ hd).1 hu')
      obtain ⟨hzy,hz'⟩ := mem_erase.mp hz'
      obtain ⟨hzx,hzq⟩ := mem_erase.mp hz'
      rcases mem_insert.mp hus' with rfl | hu''
      · exact disjoint_left.mp (h.diff _ hzq _ hxq hzx) hzu hs
      exact disjoint_left.mp (h.diff _ hzq _ hyq hzy) hzu ((mem_singleton.mp hu'').symm ▸ ht)
    intro z hz'
    by_cases hzx : z = x
    · subst z
      exact ⟨_,mem_insert_self _ _,s,mem_insert_self _ _,hs⟩
    by_cases hzy : z = y
    · subst z
      exact ⟨_,mem_insert_self _ _,t,by simp [g],ht⟩
    obtain ⟨d,hd,hu'⟩ := hC.cover _ (mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hz'⟩⟩)
    exact ⟨_,mem_insert_of_mem hd,hu'⟩

lemma Rows.pack (h : Rows Q Y R T Z J) (hm : 10000000000 ≤ Y.card) (hr : R ⊆ Y)
    (hz : ((Q.biUnion J).filter (fun s => (s ∩ T).Nonempty)).card ≤ 2)
    (hq : Q.card + R.card ≤ Y.card + 1) :
    ∃ C, Packed Q Y T J C ∧ 2 * C.card + R.card / 8 + 500 ≤ Y.card := by
  obtain ⟨C,hC,hc⟩ := h.pack_aux (by omega) hr hz
  refine ⟨C,hC,?_⟩
  by_cases hb : R.card ≤ 5000
  · have := Nat.mul_le_mul hb hb
    have := h.count
    omega
  omega

end
end DoubleCollision

/- ## Assigning overlapping outside colors to the designated rows -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]
variable {Q Y R T Z : Finset α} {J : α → Finset (Finset α)}

lemma shadow_inter (h : Rows Q Y R T Z J) {C : Finset (Finset (Finset α))}
    (hp : Packed Q Y T J C) {g t} (hg : g ∈ C) (ht : t ∈ C) (hne : g ≠ t) :
    (shadow Y g ∩ shadow Y t).card ≤ 4 ∧ shadow Y g ∩ shadow Y t ⊆ R := by
  obtain ⟨hg',hfg⟩ := hp.good _ hg
  obtain ⟨ht',hft⟩ := hp.good _ ht
  constructor
  · let D := g ×ˢ t
    let U (e : Finset α × Finset α) := e.1 ∩ e.2
    have hb : shadow Y g ∩ shadow Y t ⊆ D.biUnion U := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      obtain ⟨s,hs,hzs⟩ := mem_biUnion.mp hz
      obtain ⟨r,hr,hzr⟩ := mem_biUnion.mp hz'
      exact mem_biUnion.mpr ⟨(s,r),mem_product.mpr ⟨hs,hr⟩,
        mem_inter.mpr ⟨(mem_inter.mp hzs).1,(mem_inter.mp hzr).1⟩⟩
    have hle (e) (he : e ∈ D) : (U e).card ≤ 1 := by
      obtain ⟨hs,hr⟩ := mem_product.mp he
      exact h.lin _ (hg' hs) _ (ht' hr) (fun heq =>
        disjoint_left.mp (hp.sep _ hg _ ht hne) hs (heq.symm ▸ hr))
    have hc : D.card ≤ 4 := by
      unfold D
      rw [card_product]
      exact Nat.mul_le_mul hfg.small hft.small
    refine (card_le_card hb).trans (card_biUnion_le.trans ((sum_le_sum hle).trans ?_))
    simpa using hc
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  obtain ⟨s,hs,hzs⟩ := mem_biUnion.mp hz
  obtain ⟨r,hr,hzr⟩ := mem_biUnion.mp hz'
  exact h.common (hg' hs) (ht' hr)
    (fun heq => disjoint_left.mp (hp.sep _ hg _ ht hne) hs (heq.symm ▸ hr))
    (mem_inter.mpr ⟨hzs,hzr⟩)

structure Overlay (Q T : Finset α) (F : Finset (Finset α))
    (D : Finset (Finset (Finset α))) : Prop where
  sep : Sep D
  good : ∀ g ∈ D, g ⊆ F ∧ Sep g ∧ ∀ y ∈ T, Covers g y
  active : ∀ x ∈ Q, ∃ g ∈ D, Covers g x

def permit (T : Finset α) (F : Finset (Finset α)) (s : Finset α) :=
  s.card ≠ 2 ∨ Disjoint s T ∨ s ∈ F

theorem overlay {F : Finset (Finset α)} (h : Rows Q Y R T Z J) (hr : R ⊆ Y)
    (hm : 10000000000 ≤ Y.card)
    (hz : ((Q.biUnion J).filter (fun s => (s ∩ T).Nonempty)).card ≤ 2)
    (hq : Q.card + R.card ≤ Y.card + 1)
    (hs : ∀ x ∈ Q, ∀ s ∈ J x, x ∈ s ∧ s ∈ F)
    (hg : ∀ x ∈ Y, (Y.filter (fun y => ¬ permit T F {x,y})).card ≤ 3) :
    ∃ D, Overlay Q T F D ∧ 2 * D.card + 500 ≤ Y.card := by
  obtain ⟨C,hp,hc⟩ := h.pack hm hr hz hq
  have hb (g) (hg : g ∈ C) : shadow Y g ⊆ Y ∧ 2 * (shadow Y g).card ≤ Y.card :=
    ⟨biUnion_subset.mpr (fun _ _ => inter_subset_right),(hp.good _ hg).2.size⟩
  obtain ⟨M,hM,hmsep⟩ := fresh_matchings (permit T F) (by omega) hb
    (fun _ h1 _ h2 hn => shadow_inter h hp h1 h2 hn) hc
    (fun g h1 => ⟨(hp.good g h1).2.free,(hp.good g h1).2.spare⟩) hg
  let N (g) := (M g).filter (fun s => ¬ Disjoint s T)
  let d (g) := g ∪ N g
  have hsub (g) : N g ⊆ M g := filter_subset _ _
  have hass (g) (hgc : g ∈ C) (s) (hsg : s ∈ g) : Disjoint s T := by
    refine disjoint_left.mpr fun y hys hyt => ?_
    exact (mem_sdiff.mp ((hp.good _ hgc).2.free hyt)).2
      (mem_biUnion.mpr ⟨s,hsg,mem_inter.mpr ⟨hys,h.tsub hyt⟩⟩)
  have hcross (g) (hgc : g ∈ C) (s) (hsg : s ∈ g) (t) (ht : t ∈ N g) : Disjoint s t := by
    refine disjoint_left.mpr fun z hzs hzt => ?_
    have hzy := ((hM _ hgc).1.1 _ (hsub _ ht)).1 hzt
    exact (mem_sdiff.mp hzy).2 (mem_biUnion.mpr
      ⟨s,hsg,mem_inter.mpr ⟨hzs,(mem_sdiff.mp hzy).1⟩⟩)
  refine ⟨C.image d,⟨?_,?_,?_⟩,by have := card_image_le (s := C) (f := d);omega⟩
  · intro u hu v hv hn
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    have hne : g ≠ t := fun he => hn (congrArg d he)
    apply disjoint_left.mpr
    intro s hs hs'
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp hs' with hs' | hs'
    · exact disjoint_left.mp (hp.sep _ hg _ ht hne) hs hs'
    · exact (mem_filter.mp hs').2 (hass _ hg _ hs)
    · exact (mem_filter.mp hs).2 (hass _ ht _ hs')
    exact disjoint_left.mp (hmsep _ hg _ ht hne) (hsub _ hs) (hsub _ hs')
  · intro u hu
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
    refine ⟨?_,?_,?_⟩
    · intro s hs'
      rcases mem_union.mp hs' with hs' | hs'
      · obtain ⟨x,hx,hxs⟩ := mem_biUnion.mp ((hp.good _ hg).1 hs')
        exact (hs _ hx _ hxs).2
      have hm := ((hM _ hg).1.1 s (hsub _ hs')).2
      exact (hm.2.resolve_left (not_not.mpr hm.1)).resolve_left (mem_filter.mp hs').2
    · intro s hs' t ht hn
      rcases mem_union.mp hs' with hs' | hs' <;> rcases mem_union.mp ht with ht | ht
      · exact (hp.good _ hg).2.sep _ hs' _ ht hn
      · exact hcross _ hg _ hs' _ ht
      · exact (hcross _ hg _ ht _ hs').symm
      exact (hM _ hg).1.2 _ (hsub _ hs') _ (hsub _ ht) hn
    intro y hy
    obtain ⟨t,ht,hyt⟩ := (hM _ hg).2 _ hy
    exact ⟨t,mem_union_right _ (mem_filter.mpr ⟨ht,fun hdis => disjoint_left.mp hdis hyt hy⟩),hyt⟩
  intro x hx
  obtain ⟨g,hg,s,hsg,hxs⟩ := hp.cover _ hx
  exact ⟨_,mem_image_of_mem d hg,s,mem_union_left _ hsg,(hs _ hx _ hxs).1⟩

/-- Use one fresh color per class. Each class meets every target point,
and collectively the classes meet every designated row. -/
theorem overlay_colors {F : Finset (Finset α)} {D : Finset (Finset (Finset α))}
    {k q : ℕ} (hd : Overlay Q T F D) (hsize : q + D.card ≤ k)
    (c : F → Fin q) (hc : ∀ s t : F, s ≠ t → (s.val ∩ t.val).Nonempty → c s ≠ c t) :
    ∃ u : F → Fin k,
      (∀ s t : F, s ≠ t → (s.val ∩ t.val).Nonempty → u s ≠ u t) ∧
      ∀ x ∈ Q, ∀ y ∈ T, ∃ s t : F, x ∈ s.val ∧ y ∈ t.val ∧ u s = u t := by
  let v : D ≃ Fin D.card := Fintype.equivFinOfCardEq (by simp)
  let a (i : Fin q) : Fin k := ⟨i.val,by omega⟩
  let b (d : D) : Fin k := ⟨q + (v d).val,by omega⟩
  let hit (s : F) := ∃ d : D, s.val ∈ d.val
  let u (s : F) := if h : hit s then b h.choose else a (c s)
  have hu (s : F) (d : D) (h : s.val ∈ d.val) : u s = b d := by
    have hz : hit s := ⟨_,h⟩
    have eq : hz.choose = d := by
      apply Subtype.ext
      by_contra hn
      exact disjoint_left.mp (hd.sep _ hz.choose.property _ d.property hn) hz.choose_spec h
    exact (dif_pos hz).trans (congrArg b eq)
  refine ⟨u,?_,?_⟩
  · intro s t hn hst he
    by_cases hs : hit s <;> by_cases ht : hit t
    · rw [hu _ _ hs.choose_spec,hu _ _ ht.choose_spec] at he
      have hd' : hs.choose = ht.choose :=
        v.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
      obtain ⟨x,hx⟩ := hst
      exact disjoint_left.mp ((hd.good _ ht.choose.property).2.1 _ (hd' ▸ hs.choose_spec) _
        ht.choose_spec (fun ht' => hn (Subtype.ext ht'))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · have := congrArg Fin.val he
      simp only [u,dif_neg ht,dif_pos hs,a,b] at this
      omega
    · have := congrArg Fin.val he
      simp only [u,dif_neg hs,dif_pos ht,a,b] at this
      omega
    simp only [u,dif_neg hs,dif_neg ht] at he
    exact hc _ _ hn hst (Fin.ext (congrArg (fun u : Fin k => u.val) he))
  intro x hx y hy
  obtain ⟨d,hdd,s,hs,hxs⟩ := hd.active _ hx
  obtain ⟨t,ht,hyt⟩ := (hd.good _ hdd).2.2 _ hy
  let sf : F := ⟨s,(hd.good _ hdd).1 hs⟩
  let tf : F := ⟨t,(hd.good _ hdd).1 ht⟩
  exact ⟨sf,tf,hxs,hyt,(hu sf ⟨_,hdd⟩ hs).trans (hu tf ⟨_,hdd⟩ ht).symm⟩

end
end DoubleCollision

/- ## Geometry of the two kinds of points -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]

def star (F : Finset (Finset α)) (x : α) := F.filter fun s => x ∈ s

def holes (X : Finset α) (F : Finset (Finset α)) (y : α) :=
  X.filter fun x => ∃ s ∈ F, x ∈ s ∧ y ∈ s

def board (X Y : Finset α) (F : Finset (Finset α)) :=
  (X ×ˢ Y).filter fun e => e.1 ∉ holes X F e.2

/-- In an outside family every block uses at least two outside points,
and it uses at most one point on the long block. -/
structure Layout (X Y : Finset α) (F : Finset (Finset α)) : Prop where
  big : 10000000000 ≤ Y.card
  side : Y.card ≤ X.card
  sep : Disjoint X Y
  sub : ∀ s ∈ F, s ⊆ X ∪ Y
  lin : LinearBlocks F
  wide : ∀ s ∈ F, 2 ≤ (s ∩ Y).card
  narrow : ∀ s ∈ F, (s ∩ X).card ≤ 1
  row : ∀ x ∈ X, (star F x).card ≤ 2
  heavy : ∃ x ∈ X, (star F x).card = 2

def high (X Y : Finset α) (F : Finset (Finset α)) :=
  Y.filter fun y => 2 ≤ (holes X F y).card

def full (X Y : Finset α) (F : Finset (Finset α)) :=
  Y.filter fun y => (holes X F y).card = 0 ∧ (star F y).card = Y.card - 1

def marked (X Y : Finset α) (F : Finset (Finset α)) :=
  Y.filter fun y => ((holes X F y).card ≤ 2 ∧ (star F y).card = Y.card - 1) ∨
    ((holes X F y).card = 0 ∧ (star F y).card = Y.card - 2)

def near (X Y : Finset α) (F : Finset (Finset α)) (Z : Finset α) :=
  if (full X Y F ∪ Z).Nonempty then (Y \ high X Y F) ∪ Z else ∅

variable {X Y : Finset α} {F : Finset (Finset α)}

lemma star_sub (F : Finset (Finset α)) (x : α) : star F x ⊆ F := filter_subset _ _

lemma holes_mem {x y : α} {s : Finset α} (hs : s ∈ F)
    (hx : x ∈ X) (hxs : x ∈ s) (hys : y ∈ s) : x ∈ holes X F y :=
  mem_filter.mpr ⟨hx,s,hs,hxs,hys⟩

lemma other_size (h : Layout X Y F) {y : α} (hy : y ∈ Y) {s : Finset α} (hs : s ∈ star F y) :
    ((s ∩ Y).erase y).card + 1 = (s ∩ Y).card := by
  have := h.wide _ (star_sub _ _ hs)
  rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hs).2,hy⟩)]
  omega

lemma Layout.total (h : Layout X Y F) {y : α} (hy : y ∈ Y) :
    ∑ s ∈ star F y, ((s ∩ Y).erase y).card ≤ Y.card - 1 := by
  let u (s : Finset α) := (s ∩ Y).erase y
  have hd : (star F y : Set (Finset α)).PairwiseDisjoint u := by
    intro s hs t ht hn
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    exact hne (card_le_one.mp (h.lin _ (star_sub _ _ hs) _ (star_sub _ _ ht) hn) _
      (mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_of_mem_erase hz')).1⟩)
      _ (mem_inter.mpr ⟨(mem_filter.mp hs).2,(mem_filter.mp ht).2⟩))
  have hu : (star F y).biUnion u ⊆ Y.erase y :=
    biUnion_subset.mpr fun _ _ => erase_subset_erase _ inter_subset_right
  have := card_le_card hu
  rw [card_biUnion hd,card_erase_of_mem hy] at this
  exact this

lemma Layout.degree (h : Layout X Y F) {y : α} (hy : y ∈ Y) :
    (star F y).card ≤ Y.card - 1 ∧
    (∀ s ∈ star F y, (star F y).card + (s ∩ Y).card ≤ Y.card + 1) := by
  let u (s : Finset α) := ((s ∩ Y).erase y).card
  have hu (s) (hs : s ∈ star F y) : 1 ≤ u s := by
    have := h.wide _ (star_sub _ _ hs)
    have := other_size h hy hs
    unfold u
    omega
  constructor
  · have := (sum_le_sum hu).trans (h.total hy)
    simpa using this
  intro s hs
  have hh := sum_le_sum (s := (star F y).erase s) (f := fun _ => 1)
    (g := u) (fun _ ht => hu _ (mem_of_mem_erase ht))
  rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem hs] at hh
  have hs' : u s + ∑ t ∈ (star F y).erase s, u t ≤ Y.card - 1 :=
    (add_sum_erase _ u hs).le.trans (h.total hy)
  have := other_size h hy hs
  have := h.big
  unfold u at hh hs'
  omega

lemma Layout.mixed (h : Layout X Y F) {y : α} (hy : y ∈ Y) :
    ((star F y).filter (fun s => ¬ Disjoint s X)).card ≤ (holes X F y).card := by
  let S := (star F y).filter fun s => ¬ Disjoint s X
  have hp (s : S) : ∃ x, x ∈ s.val ∧ x ∈ X :=
    not_disjoint_iff.mp (mem_filter.mp s.property).2
  choose f hf hfx using hp
  have hstar (s : S) : s.val ∈ star F y := (mem_filter.mp s.property).1
  have hfy (s : S) : y ∈ s.val := (mem_filter.mp (hstar s)).2
  have hfF (s : S) : s.val ∈ F := star_sub _ _ (hstar s)
  have hi : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    by_contra hn
    have hxy := card_le_one.mp (h.lin _ (hfF s) _ (hfF t) hn)
      _ (mem_inter.mpr ⟨hf s,he.symm ▸ hf t⟩) _ (mem_inter.mpr ⟨hfy s,hfy t⟩)
    exact disjoint_left.mp h.sep (hfx s) (hxy.symm ▸ hy)
  have hs : S.attach.image f ⊆ holes X F y :=
    image_subset_iff.mpr fun s _ => holes_mem (hfF s) (hfx s) (hf s) (hfy s)
  change S.card ≤ _
  simpa only [card_image_of_injective _ hi,card_attach] using card_le_card hs

/-- A missing pure pair is charged either to a mixed crossing, or to
the extra outside points of a block of rank greater than two. -/
lemma Layout.missing (h : Layout X Y F) {y : α} (hy : y ∈ Y) :
    (Y.filter (fun z => ({y,z} : Finset α) ∉ F)).card + 2 * (star F y).card ≤
      2 * Y.card + (holes X F y).card - 1 := by
  let S := star F y
  let A := S.filter fun s => 3 ≤ (s ∩ Y).card
  let B := S.filter fun s => ¬ Disjoint s X
  let C := S.filter fun s => (s ∩ Y).card = 2 ∧ Disjoint s X
  have hlarge : S.card + A.card ≤ Y.card - 1 := by
    have hl (s) (hs : s ∈ S) :
        1 + (if 3 ≤ (s ∩ Y).card then 1 else 0) ≤ ((s ∩ Y).erase y).card := by
      have := h.wide _ (star_sub _ _ hs)
      have := other_size h hy hs
      split <;> omega
    have hh := (sum_le_sum hl).trans (h.total hy)
    rw [sum_add_distrib,← sum_filter] at hh
    simpa [A] using hh
  have hb : B.card ≤ (holes X F y).card := h.mixed hy
  have hs : S ⊆ A ∪ B ∪ C := by
    intro s hss
    have hwide := h.wide _ (star_sub _ _ hss)
    by_cases ha : 3 ≤ (s ∩ Y).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hss,ha⟩))
    by_cases hd : Disjoint s X
    · exact mem_union_right _ (mem_filter.mpr ⟨hss,by omega,hd⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hss,hd⟩))
  have hC (s : C) : ∃ z ∈ Y, s.val = {y,z} := by
    obtain ⟨hs,hs2,hd⟩ := mem_filter.mp s.property
    have hsub : s.val ⊆ Y := by
      intro z hz
      exact (mem_union.mp (h.sub _ (star_sub _ _ hs) hz)).resolve_left
        (fun h' => disjoint_left.mp hd hz h')
    rw [inter_eq_left.mpr hsub] at hs2
    obtain ⟨z,_,hz⟩ := pair_other hs2 (mem_filter.mp hs).2
    exact ⟨z,hsub (by rw [hz];simp),hz⟩
  choose f hf hf' using hC
  have hi : Function.Injective f := by
    intro s t he
    exact Subtype.ext ((hf' s).trans (by rw [he,← hf' t]))
  have hgood : C.attach.image f ⊆ Y.filter (fun z => ({y,z} : Finset α) ∈ F) := by
    apply image_subset_iff.mpr
    intro s _
    exact mem_filter.mpr ⟨hf s,(hf' s) ▸ star_sub _ _ (mem_filter.mp s.property).1⟩
  have hcle := card_le_card hgood
  rw [card_image_of_injective _ hi,card_attach] at hcle
  have := card_filter_add_card_filter_not (s := Y) (fun z => ({y,z} : Finset α) ∈ F)
  have := card_union_le A B
  have := (card_le_card hs).trans (card_union_le _ _)
  change _ + 2 * S.card ≤ _
  omega

lemma Layout.mark (h : Layout X Y F) {y : α} (hy : y ∈ marked X Y F) :
    (Y.filter (fun z => ({y,z} : Finset α) ∉ F)).card ≤ 3 := by
  obtain ⟨hy,hc⟩ := mem_filter.mp hy
  have := h.missing hy
  have := h.big
  omega

lemma Layout.pure (h : Layout X Y F) {y : α} (hy : y ∈ full X Y F)
    {z : α} (hz : z ∈ Y) (hne : y ≠ z) : ({y,z} : Finset α) ∈ F := by
  obtain ⟨hy,h0,hc⟩ := mem_filter.mp hy
  have hh := h.missing hy
  have := h.big
  have hs : (Y.filter (fun v => ({y,v} : Finset α) ∉ F)).card ≤ 1 := by omega
  have hn : ({y,y} : Finset α) ∉ F := by
    intro hyy
    have hle := (h.wide _ hyy).trans (card_le_card inter_subset_left)
    simp at hle
  by_contra hn'
  exact hne (card_le_one.mp hs _ (mem_filter.mpr ⟨hy,hn⟩) _ (mem_filter.mpr ⟨hz,hn'⟩))

end
end DoubleCollision

/- ## A reserve matching and the critical outside points -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]
variable {X Y Z : Finset α} {F I : Finset (Finset α)}

lemma Layout.sep_row (h : Layout X Y F) {x : α} (hx : x ∈ X) {s t}
    (hs : s ∈ star F x) (ht : t ∈ star F x) (hn : s ≠ t) : Disjoint (s ∩ Y) t := by
  refine disjoint_left.mpr fun y hy hyt => ?_
  have hxy := card_le_one.mp (h.lin _ (star_sub _ _ hs) _ (star_sub _ _ ht) hn)
    _ (mem_inter.mpr ⟨(mem_filter.mp hs).2,(mem_filter.mp ht).2⟩)
    _ (mem_inter.mpr ⟨(mem_inter.mp hy).1,hyt⟩)
  exact disjoint_left.mp h.sep (hxy ▸ hx) (mem_inter.mp hy).2

lemma Layout.exception (h : Layout X Y F) (hd : (Y \ marked X Y F).card ≤ 2) :
    ((marked X Y F).filter (fun y => 0 < (holes X F y).card)).Nonempty := by
  obtain ⟨x,hx,hdeg⟩ := h.heavy
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp hdeg
  have hs : s ∈ star F x := by simp [he]
  have ht : t ∈ star F x := by simp [he]
  by_contra hn
  have hsub (u) (hu : u ∈ star F x) : u ∩ Y ⊆ Y \ marked X Y F := by
    intro y hy
    obtain ⟨hyu,hy⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨hy,fun hy' => hn ⟨y,mem_filter.mpr ⟨hy',card_pos.mpr ?_⟩⟩⟩
    exact ⟨x,holes_mem (star_sub _ _ hu) hx (mem_filter.mp hu).2 hyu⟩
  have hc := (card_le_card (union_subset (hsub _ hs) (hsub _ ht))).trans hd
  rw [card_union_of_disjoint ((h.sep_row hx hs ht hst).mono_right inter_subset_left)] at hc
  have := h.wide _ (star_sub _ _ hs)
  have := h.wide _ (star_sub _ _ ht)
  omega

structure Saved (X Y : Finset α) (F I : Finset (Finset α)) (Z : Finset α) : Prop where
  pairs : Pairs Y (fun s => s ∈ F) I
  special : Z ⊆ (marked X Y F).filter (fun y => 0 < (holes X F y).card)
  zcard : Z.card ≤ 1
  small : Z.Nonempty → (Y \ marked X Y F).card ≤ 2
  cov : ∀ x ∈ marked X Y F, x ∉ Z → Covers I x

lemma Layout.reserve (h : Layout X Y F) : ∃ I Z, Saved X Y F I Z := by
  have hn (x : α) : ({x} : Finset α) ∉ F := by
    intro hx
    have := (h.wide _ hx).trans (card_le_card inter_subset_left)
    simp at this
  obtain ⟨I,Z,hI,hZ,hc,hs,hcov⟩ := reserve_marked (fun s => s ∈ F) hn
    (by have := h.big;omega) (show marked X Y F ⊆ Y from filter_subset _ _)
    (filter_subset (fun y => 0 < (holes X F y).card) _) h.exception (fun _ hm => by convert h.mark hm using 3)
  exact ⟨I,Z,hI,hZ,hc,hs,hcov⟩

lemma Saved.zinfo (a : Saved X Y F I Z) {z : α} (hz : z ∈ Z) :
    z ∈ Y ∧ 0 < (holes X F z).card ∧ (holes X F z).card ≤ 2 ∧ (star F z).card = Y.card - 1 := by
  obtain ⟨hm,hp⟩ := mem_filter.mp (a.special hz)
  obtain ⟨hy,hs⟩ := mem_filter.mp hm
  exact ⟨hy,hp,by omega⟩

lemma Saved.tsub (a : Saved X Y F I Z) : full X Y F ∪ Z ⊆ Y :=
  union_subset (filter_subset _ _) (fun _ h => (a.zinfo h).1)

lemma Saved.tmark (a : Saved X Y F I Z) : full X Y F ∪ Z ⊆ marked X Y F := by
  intro y hy
  rcases mem_union.mp hy with h | h
  · obtain ⟨hy,h0,hf⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hy,Or.inl ⟨by omega,hf⟩⟩
  exact (mem_filter.mp (a.special h)).1

lemma Saved.bound (a : Saved X Y F I Z) (h : Layout X Y F) (hz : Z.Nonempty)
    {s} (hs : s ∈ F) : (s ∩ Y).card ≤ 3 := by
  by_contra! hl
  have hsub : s ∩ Y ⊆ Y \ marked X Y F := by
    intro y hy
    obtain ⟨hys,hy⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨hy,?_⟩
    intro hm
    have := (h.degree hy).2 _ (mem_filter.mpr ⟨hs,hys⟩)
    have := (mem_filter.mp hm).2
    have := h.big
    omega
  have := (card_le_card hsub).trans (a.small hz)
  omega

lemma Saved.deg_le (a : Saved X Y F I Z) (h : Layout X Y F) {y} (hy : y ∈ Y) :
    (star (F \ I) y).card ≤ (star F y).card ∧ (star F y).card ≤ Y.card - 1 ∧
    (y ∈ marked X Y F → y ∉ Z → (star (F \ I) y).card < (star F y).card) := by
  have hsub : star (F \ I) y ⊆ star F y := filter_subset_filter _ sdiff_subset
  refine ⟨card_le_card hsub,(h.degree hy).1,?_⟩
  intro hm hn
  obtain ⟨s,hs,hys⟩ := a.cov _ hm hn
  exact card_lt_card ⟨hsub,fun hb => (mem_sdiff.mp
    (mem_filter.mp (hb (mem_filter.mpr ⟨(a.pairs.1 _ hs).2.2,hys⟩))).1).2 hs⟩

lemma Saved.available (a : Saved X Y F I Z) (h : Layout X Y F) (x) (hx : x ∈ Y) :
    (Y.filter (fun y => ¬ permit (full X Y F ∪ Z) (F \ I) {x,y})).card ≤ 3 := by
  let T := full X Y F ∪ Z
  let U := Y.filter fun y => x ≠ y ∧ ¬ Disjoint ({x,y} : Finset α) T ∧
    ({x,y} : Finset α) ∉ F
  have hu : U.card ≤ 2 := by
    by_cases hxt : x ∈ T
    · have hsub : insert x U ⊆ Y.filter (fun y => ({x,y} : Finset α) ∉ F) := by
        intro y hy
        rcases mem_insert.mp hy with hxy | hy
        · subst y
          refine mem_filter.mpr ⟨hx,fun h' => ?_⟩
          have := (h.wide _ h').trans (card_le_card inter_subset_left)
          simp at this
        exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2.2⟩
      have hne : x ∉ U := fun hu' => (mem_filter.mp hu').2.1 rfl
      have hh := (card_le_card hsub).trans (h.mark (a.tmark hxt))
      rw [card_insert_of_notMem hne] at hh
      omega
    have hsub : U ⊆ Z := by
      intro y hy
      obtain ⟨_,hne,hd,hf⟩ := mem_filter.mp hy
      have hyt : y ∈ T := by
        by_contra h
        exact hd (by simp [hxt,h])
      rcases mem_union.mp hyt with hy' | hy'
      · exact (hf (pair_comm y x ▸ h.pure hy' hx hne.symm)).elim
      exact hy'
    exact ((card_le_card hsub).trans a.zcard).trans (by decide)
  let W := Y.filter (fun y => ({x,y} : Finset α) ∈ I)
  have hw : W.card ≤ 1 := pair_forbidden a.pairs.2 _ _
  refine (card_le_card (t := U ∪ W) ?_).trans ((card_union_le U W).trans (by omega))
  intro y hy
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  by_cases hi : ({x,y} : Finset α) ∈ I
  · exact mem_union_right _ (mem_filter.mpr ⟨hy,hi⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨hy,?_,fun hd => hn (Or.inr (Or.inl hd)),
    fun hf => hn (Or.inr (Or.inr (mem_sdiff.mpr ⟨hf,hi⟩)))⟩)
  intro he
  subst y
  exact hn (Or.inl (by simp))

end
end DoubleCollision

/- ## The initial matching over all nearly complete columns -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]
variable {X Y Z : Finset α} {F I : Finset (Finset α)}

lemma Layout.row_degree (h : Layout X Y F) {x} (hx : x ∈ X) :
    deg (board X Y F) Prod.fst x ≤ Y.card ∧
    (0 < (star F x).card → deg (board X Y F) Prod.fst x + 2 ≤ Y.card) := by
  let L := (board X Y F).filter (fun e => e.1 = x)
  have hi : Set.InjOn Prod.snd (L : Set (α × α)) := by
    intro e he f hf h'
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h'
  have hc : (L.image Prod.snd).card = deg (board X Y F) Prod.fst x :=
    card_image_of_injOn hi
  have hsub : L.image Prod.snd ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1).2
  refine ⟨hc.symm.le.trans (card_le_card hsub),?_⟩
  intro hpos
  obtain ⟨s,hs⟩ := card_pos.mp hpos
  obtain ⟨hs,hxs⟩ := mem_filter.mp hs
  have hd : Disjoint (L.image Prod.snd) (s ∩ Y) := by
    refine disjoint_left.mpr fun y hy hys => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    obtain ⟨he,hx'⟩ := mem_filter.mp he
    exact (mem_filter.mp he).2 (hx'.symm ▸ holes_mem hs hx hxs (mem_inter.mp hys).1)
  have hle := card_le_card (union_subset hsub (show s ∩ Y ⊆ Y from inter_subset_right))
  rw [card_union_of_disjoint hd,hc] at hle
  have := h.wide _ hs
  omega

lemma column_degree (X : Finset α) (F : Finset (Finset α)) {y} (hy : y ∈ Y) :
    deg (board X Y F) Prod.snd y + (holes X F y).card = X.card := by
  let L := (board X Y F).filter (fun e => e.2 = y)
  have hi : Set.InjOn Prod.fst (L : Set (α × α)) := by
    intro e he f hf h'
    exact Prod.ext h' ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  have hc : (L.image Prod.fst).card = deg (board X Y F) Prod.snd y :=
    card_image_of_injOn hi
  have he : L.image Prod.fst = X \ holes X F y := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨he,hye⟩ := mem_filter.mp he
      obtain ⟨he,hn⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨(mem_product.mp he).1,hye ▸ hn⟩
    intro hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hn⟩,rfl⟩,rfl⟩
  rw [← hc,he]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

lemma Saved.all_row (a : Saved X Y F I Z) (h : Layout X Y F) (hz : Z.Nonempty)
    {x} (hx : x ∈ X) : ∃ y ∈ Y, x ∉ holes X F y := by
  by_contra! hn
  have hsub : Y ⊆ (star F x).biUnion fun s => s ∩ Y := by
    intro y hy
    obtain ⟨s,hs,hxs,hys⟩ := (mem_filter.mp (hn y hy)).2
    exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,hxs⟩,mem_inter.mpr ⟨hys,hy⟩⟩
  have hc := ((card_le_card hsub).trans card_biUnion_le).trans
    (sum_le_sum (g := fun _ => 3) (fun s hs => a.bound h hz (star_sub _ _ hs)))
  rw [sum_const_nat (m := 3) (fun _ _ => rfl)] at hc
  have := h.row _ hx
  have := h.big
  omega

lemma Saved.near_info (a : Saved X Y F I Z) {y} (hy : y ∈ near X Y F Z) :
    (full X Y F ∪ Z).Nonempty ∧ y ∈ Y ∧ (holes X F y).card ≤ 2 ∧
      (y ∉ Z → (holes X F y).card ≤ 1) := by
  unfold near at hy
  split at hy
  · rename_i h
    refine ⟨h,?_⟩
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      have hh : (holes X F y).card < 2 :=
        lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨hy,hh⟩)
      exact ⟨hy,by omega,fun _ => by omega⟩
    exact ⟨(a.zinfo hy).1,(a.zinfo hy).2.2.1,fun hn => (hn hy).elim⟩
  exact (notMem_empty _ hy).elim

lemma Saved.hall (a : Saved X Y F I Z) (h : Layout X Y F) :
    let P := near X Y F Z
    ∃ g : P → α, Function.Injective g ∧ ∀ y : P, g y ∈ X \ holes X F y.val := by
  intro P
  let A (y : P) := X \ holes X F y.val
  rw [← all_card_le_biUnion_card_iff_existsInjective' A]
  intro S
  let V := S.image Subtype.val
  have hvc : V.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hv : V ⊆ Y := by
    intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact (a.near_info v.property).2.1
  have hrow (y : P) (hy : y ∈ S) :
      X.card ≤ (S.biUnion A).card + (holes X F y.val).card := by
    have hc : (A y).card + (holes X F y.val).card = X.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have := card_le_card (subset_biUnion_of_mem A hy)
    omega
  by_cases hs : S.Nonempty
  · obtain ⟨y,hy⟩ := hs
    have hb := hrow _ hy
    obtain ⟨ht,_,hle,_⟩ := a.near_info y.property
    by_cases hsmall : S.card + 2 ≤ X.card
    · omega
    have hvc' := card_le_card hv
    have := h.side
    have := h.big
    by_cases hx : X.card ≤ S.card
    · have heq : V = Y := eq_of_subset_of_card_le hv (by omega)
      have hall : ∀ x ∈ X, ∃ z ∈ Y, x ∉ holes X F z := by
        intro x hx'
        obtain ⟨z,hz⟩ := ht
        rcases mem_union.mp hz with hz | hz
        · obtain ⟨hz,hzero,_⟩ := mem_filter.mp hz
          exact ⟨_,hz,by rw [card_eq_zero.mp hzero];simp⟩
        exact a.all_row h ⟨z,hz⟩ hx'
      have hsub : X ⊆ S.biUnion A := by
        intro x hx'
        obtain ⟨z,hz,hn⟩ := hall x hx'
        obtain ⟨w,hw,rfl⟩ := mem_image.mp (show z ∈ V from heq.symm ▸ hz)
        exact mem_biUnion.mpr ⟨w,hw,mem_sdiff.mpr ⟨hx',hn⟩⟩
      exact le_trans (by omega) (card_le_card hsub)
    have hn : ¬ V ⊆ Z := fun hsub => by
      have := (card_le_card hsub).trans a.zcard
      omega
    obtain ⟨z,hz,hzn⟩ := not_subset.mp hn
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
    have := (a.near_info v.property).2.2.2 hzn
    have := hrow _ hv'
    omega
  simp [not_nonempty_iff_eq_empty.mp hs]

structure Start (X Y : Finset α) (F : Finset (Finset α)) (Z : Finset α)
    (M : Finset (α × α)) : Prop where
  sub : M ⊆ board X Y F
  matchM : Matching M Prod.fst Prod.snd
  pay : M.Nonempty → (full X Y F ∪ Z).Nonempty
  col : ∀ y ∈ near X Y F Z, y ∈ M.image Prod.snd
  size : (M.image Prod.fst).card + (high X Y F).card ≤ Y.card + 1

lemma Saved.start (a : Saved X Y F I Z) (h : Layout X Y F) :
    ∃ M, Start X Y F Z M := by
  let P := near X Y F Z
  obtain ⟨g,hg,hgx⟩ := a.hall h
  let e (y : P) := (g y,y.val)
  let M := P.attach.image e
  have hin (y : P) : e y ∈ M := mem_image_of_mem _ (mem_attach P y)
  refine ⟨M,⟨?_,?_,?_,?_,?_⟩⟩
  · intro u hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,hn⟩ := mem_sdiff.mp (hgx y)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,(a.near_info y.property).2.1⟩,hn⟩
  · intro u hu v hv hn
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact ⟨fun he => hn (congrArg e (hg he)),fun he => hn (congrArg e (Subtype.ext he))⟩
  · rintro ⟨u,hu⟩
    obtain ⟨y,_,_⟩ := mem_image.mp hu
    exact (a.near_info y.property).1
  · intro y hy
    exact mem_image.mpr ⟨_,hin ⟨y,hy⟩,rfl⟩
  have hp : P ⊆ (Y \ high X Y F) ∪ Z := by
    unfold P near
    split
    · exact Subset.rfl
    exact empty_subset _
  have hle : (M.image Prod.fst).card ≤ P.card :=
    card_image_le.trans (card_image_le.trans_eq card_attach)
  have := (card_le_card hp).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card (show high X Y F ⊆ Y from filter_subset _ _)
  have := a.zcard
  omega

end
end DoubleCollision

/- ## The outside coloring with the required overlaps -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]
variable {X Y Z : Finset α} {F I : Finset (Finset α)} {M : Finset (α × α)}

def heavyRows (F : Finset (Finset α)) (M : Finset (α × α)) :=
  (M.image Prod.fst).filter fun x => (star F x).card = 2

lemma Start.active (m : Start X Y F Z M) : heavyRows F M ⊆ X := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  exact (mem_product.mp (mem_filter.mp (m.sub he)).1).1

lemma Saved.avoid (_a : Saved X Y F I Z) {x} (hx : x ∈ X) {s} (hs : s ∈ star F x) :
    s ∩ (full X Y F ∪ Z) ⊆ Z := by
  intro y hy
  obtain ⟨hys,hy⟩ := mem_inter.mp hy
  rcases mem_union.mp hy with hy | hy
  · have hpos := card_pos.mpr (show (holes X F y).Nonempty from
      ⟨_,holes_mem (star_sub _ _ hs) hx (mem_filter.mp hs).2 hys⟩)
    have := (mem_filter.mp hy).2.1
    omega
  exact hy

lemma Saved.tiles (a : Saved X Y F I Z) (h : Layout X Y F) (m : Start X Y F Z M) :
    Rows (heavyRows F M) Y (high X Y F) (full X Y F ∪ Z) Z (star F) := by
  let Q := heavyRows F M
  have hsub : Q.biUnion (star F) ⊆ F := biUnion_subset.mpr fun x _ => star_sub F x
  refine ⟨a.tsub,subset_union_right,a.zcard,fun _ hx => (mem_filter.mp hx).2,
    ?_,fun _ hs _ ht => h.lin _ (hsub hs) _ (hsub ht),?_,?_,
    fun _ hs => h.wide _ (hsub hs),?_,fun hz _ hs => a.bound h hz (hsub hs)⟩
  · intro x hx y hy hn
    refine disjoint_left.mpr fun s hs hsy => hn ?_
    exact card_le_one.mp (h.narrow _ (star_sub _ _ hs)) _
      (mem_inter.mpr ⟨(mem_filter.mp hs).2,m.active hx⟩) _
      (mem_inter.mpr ⟨(mem_filter.mp hsy).2,m.active hy⟩)
  · intro x hx y hy hn s hs t ht z hz
    obtain ⟨hzs,hzt⟩ := mem_inter.mp hz
    obtain ⟨hs,hxs⟩ := mem_filter.mp hs
    obtain ⟨ht,hyt⟩ := mem_filter.mp ht
    have hx' := m.active hx
    have hy' := m.active hy
    have hzY : z ∈ Y := by
      rcases mem_union.mp (h.sub _ hs hzs) with hxz | hz'
      · have h1 := card_le_one.mp (h.narrow _ hs) _
          (mem_inter.mpr ⟨hxs,hx'⟩) _ (mem_inter.mpr ⟨hzs,hxz⟩)
        have h2 := card_le_one.mp (h.narrow _ ht) _
          (mem_inter.mpr ⟨hyt,hy'⟩) _ (mem_inter.mpr ⟨hzt,hxz⟩)
        exact (hn (h1.trans h2.symm)).elim
      exact hz'
    refine mem_filter.mpr ⟨hzY,Nat.lt_of_not_ge fun hle => hn ?_⟩
    exact card_le_one.mp hle _ (holes_mem hs hx' hxs hzs) _ (holes_mem ht hy' hyt hzt)
  · intro x hx s hs t ht
    exact h.sep_row (m.active hx) hs ht
  intro s hs
  obtain ⟨x,hx,hxs⟩ := mem_biUnion.mp hs
  exact a.avoid (m.active hx) hxs

lemma Saved.touches (a : Saved X Y F I Z) (h : Layout X Y F) (m : Start X Y F Z M) :
    (((heavyRows F M).biUnion (star F)).filter
      (fun s => (s ∩ (full X Y F ∪ Z)).Nonempty)).card ≤ 2 := by
  let S := ((heavyRows F M).biUnion (star F)).filter
    (fun s => (s ∩ (full X Y F ∪ Z)).Nonempty)
  change S.card ≤ 2
  by_cases hn : S.Nonempty
  · have hz (s) (hs : s ∈ S) : (s ∩ Z).Nonempty := by
      obtain ⟨hs,hs'⟩ := mem_filter.mp hs
      obtain ⟨x,hx,hxs⟩ := mem_biUnion.mp hs
      obtain ⟨z,hz⟩ := hs'
      exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,a.avoid (m.active hx) hxs hz⟩⟩
    obtain ⟨s,hs⟩ := hn
    obtain ⟨z,hz'⟩ := hz s hs
    have hzZ := (mem_inter.mp hz').2
    have hsub : S ⊆ (star F z).filter (fun t => ¬ Disjoint t X) := by
      intro t ht
      obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp (mem_filter.mp ht).1
      obtain ⟨u,hu⟩ := hz t ht
      have hzu := card_le_one.mp a.zcard _ hzZ _ (mem_inter.mp hu).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨star_sub _ _ hxt,hzu.symm ▸ (mem_inter.mp hu).1⟩,
        fun hd => disjoint_left.mp hd (mem_filter.mp hxt).2 (m.active hx)⟩
    exact (card_le_card hsub).trans ((h.mixed (a.zinfo hzZ).1).trans (a.zinfo hzZ).2.2.1)
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem Saved.colors (a : Saved X Y F I Z) (h : Layout X Y F) (m : Start X Y F Z M)
    {k q : ℕ} (hk : X.card + Y.card = k + 1) (hq : q = 3 * Y.card / 2)
    (c : F → Fin q) (hc : ∀ s t : F, s ≠ t → (s.val ∩ t.val).Nonempty → c s ≠ c t) :
    ∃ u : ↥(F \ I) → Fin k,
      (∀ s t : ↥(F \ I), s ≠ t → (s.val ∩ t.val).Nonempty → u s ≠ u t) ∧
      ∀ x ∈ heavyRows F M, ∀ y ∈ full X Y F ∪ Z,
        ∃ s t : ↥(F \ I), x ∈ s.val ∧ y ∈ t.val ∧ u s = u t := by
  have he (x) (hx : x ∈ heavyRows F M) (s) (hs : s ∈ star F x) :
      x ∈ s ∧ s ∈ F \ I := by
    obtain ⟨hs,hxs⟩ := mem_filter.mp hs
    exact ⟨hxs,mem_sdiff.mpr ⟨hs,fun hi => disjoint_left.mp h.sep (m.active hx)
      ((a.pairs.1 _ hi).1 hxs)⟩⟩
  have hsize : (heavyRows F M).card + (high X Y F).card ≤ Y.card + 1 :=
    (Nat.add_le_add_right (card_filter_le _ _) _).trans m.size
  obtain ⟨D,hd,hc'⟩ := overlay (a.tiles h m) (filter_subset _ _) h.big (a.touches h m)
    hsize he (a.available h)
  let liftF (s : ↥(F \ I)) : F := ⟨s.val,(mem_sdiff.mp s.property).1⟩
  refine overlay_colors hd (by have := h.side;omega) (fun s => c (liftF s)) ?_
  intro s t hn hst
  exact hc _ _ (fun heq => hn (Subtype.ext (congrArg (fun u : F => u.val) heq))) hst

end
end DoubleCollision

/- ## Local list bounds and the initial rank -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]
variable {X Y Z : Finset α} {F I : Finset (Finset α)} {M : Finset (α × α)}

lemma Saved.margin (a : Saved X Y F I Z) (h : Layout X Y F) {y} (hy : y ∈ Y) :
    (star (F \ I) y).card + 2 ≤ Y.card + (holes X F y).card ∧
    (y ∉ full X Y F ∪ Z →
      (star (F \ I) y).card + 3 ≤ Y.card + (holes X F y).card) ∧
    (2 ≤ (holes X F y).card → y ∉ Z →
      (star (F \ I) y).card + 4 ≤ Y.card + (holes X F y).card) := by
  obtain ⟨hsub,hdeg,hdrop⟩ := a.deg_le h hy
  have := h.big
  have hp : y ∈ Z → 0 < (holes X F y).card := fun hz => (a.zinfo hz).2.1
  have hmark : (((holes X F y).card ≤ 2 ∧ (star F y).card = Y.card - 1) ∨
      ((holes X F y).card = 0 ∧ (star F y).card = Y.card - 2)) →
      (y ∉ Z → (star (F \ I) y).card < (star F y).card) :=
    fun hm => hdrop (mem_filter.mpr ⟨hy,hm⟩)
  constructor
  · by_cases hz : y ∈ Z
    · have := hp hz;omega
    have hh := fun hm => hmark hm hz
    omega
  constructor
  · intro ht
    have hn : y ∉ Z := fun hz => ht (mem_union_right _ hz)
    have hh := fun hm => hmark hm hn
    have hn' : ¬ ((holes X F y).card = 0 ∧ (star F y).card = Y.card - 1) :=
      fun hl => ht (mem_union_left _ (mem_filter.mpr ⟨hy,hl⟩))
    omega
  intro _ hn
  have hh := fun hm => hmark hm hn
  omega

lemma Saved.covered (a : Saved X Y F I Z) (m : Start X Y F Z M)
    {y} (hy : y ∈ full X Y F ∪ Z) : y ∈ M.image Prod.snd := by
  apply m.col
  unfold near
  rw [if_pos (show (full X Y F ∪ Z).Nonempty from ⟨_,hy⟩)]
  have hy' := a.tsub hy
  rcases mem_union.mp hy with hy | hy
  · refine mem_union_left _ (mem_sdiff.mpr ⟨hy',fun hh => ?_⟩)
    have := (mem_filter.mp hh).2
    have := (mem_filter.mp hy).2.1
    omega
  exact mem_union_right _ hy

lemma Saved.cost (a : Saved X Y F I Z) (h : Layout X Y F) (m : Start X Y F Z M)
    {x y : α} {b : ℕ} (hx : x ∈ X) (hy : y ∈ Y)
    (hbase : X.card + Y.card ≤ b + (star F x).card + (star (F \ I) y).card + 1)
    (hgain : x ∈ heavyRows F M → y ∈ full X Y F ∪ Z →
      X.card + Y.card ≤ b + (star F x).card + (star (F \ I) y).card) :
    let E := board X Y F
    deg E Prod.fst x ≤ b ∧ deg E Prod.snd y ≤ b + 1 ∧
    (x ∈ M.image Prod.fst → deg E Prod.snd y ≤ b) ∧
    (y ∉ M.image Prod.snd → deg E Prod.snd y ≤ b ∧
      (x ∈ M.image Prod.fst → deg E Prod.snd y < b)) := by
  intro E
  obtain ⟨hleft,hright⟩ := h.row_degree hx
  have hxdeg := h.row x hx
  have hcol : deg E Prod.snd y + (holes X F y).card = X.card := column_degree X F hy
  obtain ⟨hsub,hdeg,_⟩ := a.deg_le h hy
  obtain ⟨h1,h2,h3⟩ := a.margin h hy
  have := h.side
  have := h.big
  refine ⟨?_,by omega,?_,?_⟩
  · change deg (board X Y F) Prod.fst x ≤ b
    omega
  · intro hr
    by_cases ht : y ∈ full X Y F ∪ Z
    · by_cases he : (star F x).card = 2
      · have := hgain (mem_filter.mpr ⟨hr,he⟩) ht
        omega
      omega
    have := h2 ht
    omega
  intro hc
  have hn : y ∉ full X Y F ∪ Z := fun ht => hc (a.covered m ht)
  have := h2 hn
  refine ⟨by omega,?_⟩
  intro hr
  obtain ⟨e,he,_⟩ := mem_image.mp hr
  have hhigh : 2 ≤ (holes X F y).card := by
    by_contra hn'
    apply hc
    apply m.col
    unfold near
    rw [if_pos (m.pay ⟨_,he⟩)]
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,fun hh => hn' (mem_filter.mp hh).2⟩)
  have := h3 hhigh (fun hz => hn (mem_union_right _ hz))
  omega

theorem Saved.rank (a : Saved X Y F I Z) (h : Layout X Y F) (m : Start X Y F Z M)
    (B : α × α → ℕ)
    (hbase : ∀ e ∈ board X Y F,
      X.card + Y.card ≤ B e + (star F e.1).card + (star (F \ I) e.2).card + 1)
    (hgain : ∀ e ∈ board X Y F, e.1 ∈ heavyRows F M → e.2 ∈ full X Y F ∪ Z →
      X.card + Y.card ≤ B e + (star F e.1).card + (star (F \ I) e.2).card) :
    Rank (board X Y F) Prod.fst Prod.snd B := by
  let E := board X Y F
  let L (e : α × α) :=
    max (deg (E \ M) Prod.fst e.1) (deg (E \ M) Prod.snd e.2)
  have hr := rank_of_local (E \ M) Prod.fst Prod.snd L (fun _ _ => le_rfl)
  refine rank_extend m.matchM hr ?_ ?_
  · intro e he
    have he' := m.sub he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp he').1
    exact (a.cost h m hx hy (hbase _ he') (hgain _ he')).2.2.1 (mem_image_of_mem _ he)
  intro e he
  have he' := (mem_sdiff.mp he).1
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp he').1
  obtain ⟨hl,hr,hcol,hn⟩ := a.cost h m hx hy (hbase _ he') (hgain _ he')
  have hl' := deg_mono (show E \ M ⊆ E from sdiff_subset) Prod.fst e.1
  have hr' := deg_mono (show E \ M ⊆ E from sdiff_subset) Prod.snd e.2
  unfold L E at *
  by_cases hy' : e.2 ∈ M.image Prod.snd
  · have := deg_drop m.sub hy'
    split
    · rename_i hx'
      have := deg_drop m.sub hx'
      have := hcol hx'
      omega
    omega
  obtain ⟨hn1,hn2⟩ := hn hy'
  split
  · rename_i hx'
    have := deg_drop m.sub hx'
    have := hn2 hx'
    omega
  omega

end
end DoubleCollision

/- ## Coloring the remaining crossing pairs -/
namespace DoubleCollision
open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]
variable {X Y Z : Finset α} {F I : Finset (Finset α)} {M : Finset (α × α)}

theorem assign_pairs {k : ℕ} [NeZero k] (a : Saved X Y F I Z)
    (h : Layout X Y F) (m : Start X Y F Z M) (hk : X.card + Y.card = k + 1)
    (u : ↥(F \ I) → Fin k)
    (ho : ∀ x ∈ heavyRows F M, ∀ y ∈ full X Y F ∪ Z,
        ∃ s t : ↥(F \ I), x ∈ s.val ∧ y ∈ t.val ∧ u s = u t) :
    ∃ c : α × α → Fin k,
      (∀ e ∈ board X Y F, ∀ s : ↥(F \ I), u s = c e → e.1 ∉ s.val ∧ e.2 ∉ s.val) ∧
      (∀ e ∈ board X Y F, ∀ f ∈ board X Y F,
        e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f) := by
  let J := F \ I
  let used (x : α) := (J.attach.filter (fun s => x ∈ s.val)).image u
  have hbound (x : α) : (used x).card ≤ (star J x).card := by
    refine card_image_le.trans ?_
    rw [filter_attach (fun s => x ∈ s),card_map,card_attach]
    exact le_rfl
  let L (e : α × α) := univ \ (used e.1 ∪ used e.2)
  have hm (s : J) (x) (hx : x ∈ s.val) : u s ∈ used x :=
    mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_attach J s,hx⟩,rfl⟩
  have hsum (e) : k + (used e.1 ∩ used e.2).card ≤ (L e).card +
      (star F e.1).card + (star (F \ I) e.2).card := by
    have ha : k ≤ (L e).card + (used e.1 ∪ used e.2).card := by
      simpa [L] using (card_le_card_sdiff_add_card (s := (univ : Finset (Fin k)))
        (t := used e.1 ∪ used e.2))
    have := card_union_add_card_inter (used e.1) (used e.2)
    have hb : (used e.1).card ≤ (star F e.1).card :=
      (hbound _).trans (card_le_card (filter_subset_filter _ sdiff_subset))
    have hc : (used e.2).card ≤ (star (F \ I) e.2).card := hbound _
    omega
  have hgain (e) (_he : e ∈ board X Y F) (hx : e.1 ∈ heavyRows F M) (hy : e.2 ∈ full X Y F ∪ Z) :
      X.card + Y.card ≤ (L e).card + (star F e.1).card + (star (F \ I) e.2).card := by
    obtain ⟨s,t,hs,ht,heq⟩ := ho e.1 hx e.2 hy
    have hi : (used e.1 ∩ used e.2).Nonempty :=
      ⟨u s,mem_inter.mpr ⟨hm s _ hs,heq.symm ▸ hm t _ ht⟩⟩
    have := card_pos.mpr hi
    have := hsum e
    omega
  obtain ⟨r,hr,hd⟩ := a.rank h m (fun e => (L e).card)
    (fun e _ => by have := hsum e;omega) hgain
  obtain ⟨c,hc,hprop⟩ := local_galvin (board X Y F) r hr L hd
  refine ⟨c,?_,hprop⟩
  intro e he s hs
  have hfree := (mem_sdiff.mp (hc e he)).2
  have hin (x) (hx : x ∈ s.val) : c e ∈ used x := hs ▸ hm s x hx
  exact ⟨fun hv => hfree (mem_union_left _ (hin _ hv)),
    fun hv => hfree (mem_union_right _ (hin _ hv))⟩

end

/-- At a full column no outside block can also use a row point. -/
lemma no_cross {n : ℕ} {K : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hlin : ∀ a ∈ K, ∀ c ∈ K, a ≠ c → (a ∩ c).card ≤ 1)
    {s : Finset (Fin n)} (hs : s ∈ (K.erase b).filter (fun a => 2 ≤ (a ∩ (univ \ b)).card))
    {x y : Fin n} (hx : x ∈ b) (hy : y ∈ univ \ b)
    (hxy : ({x,y} : Finset (Fin n)) ∈ K) (hxs : x ∈ s) (hys : y ∈ s) : False := by
  have hneq : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hx)
  have hne : s ≠ {x,y} := by
    intro h
    have hle : (s ∩ (univ \ b)).card ≤ 1 := by
      refine (card_le_card (t := {y}) ?_).trans (by simp)
      intro z hz
      obtain ⟨hzs,hzu⟩ := mem_inter.mp hz
      rw [h] at hzs
      rcases mem_insert.mp hzs with rfl | hzy
      · exact ((mem_sdiff.mp hzu).2 hx).elim
      exact hzy
    exact (by have := (mem_filter.mp hs).2; omega)
  exact hneq (card_le_one.mp (hlin _ (mem_of_mem_erase (mem_filter.mp hs).1) _ hxy hne)
    _ (mem_inter.mpr ⟨hxs,by simp⟩) _ (mem_inter.mpr ⟨hys,by simp⟩))


end DoubleCollision

/- ## Applying the two-collision argument -/

open Finset DoubleCollision
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 25000000000] with n hn
  intro K hsize hcov hcol hex S hSK _ _
  obtain ⟨b,hb,hlarge,hgap,hdb,hband,_⟩ := hex
  have hlin : ∀ a ∈ K, ∀ d ∈ K, a ≠ d → (a ∩ d).card ≤ 1 :=
    fun _ ha _ hd hne => OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.inter_card_le_one
      K hcov ha hd hne
  apply E19LargeNR1.color_core_of_full (by omega) hSK
  let U := univ \ b
  let F := (K.erase b).filter (fun s => 2 ≤ (s ∩ U).card)
  let E := (b ×ˢ U).filter (fun e => ({e.1,e.2} : Finset (Fin n)) ∈ K)
  have hu : U.card = n - b.card := by
    rw [show U = univ \ b from rfl,card_sdiff_of_subset (subset_univ b)]
    simp
  have hsum : b.card + U.card = n - 1 + 1 := by
    have hle : b.card ≤ n := by simpa using card_le_univ b
    omega
  have hU : 2 ≤ U.card := by omega
  have hub : U.card ≤ b.card := by omega
  have hU' : (univ \ b).card = n - b.card := hu
  let _ : NeZero (n - 1) := ⟨by omega⟩
  have hFK : F ⊆ K := (filter_subset _ _).trans (erase_subset _ _)
  have hl : Layout b U F := by
    refine ⟨by omega,hub,disjoint_sdiff,?_,
      fun _ hs _ ht => hlin _ (hFK hs) _ (hFK ht),
      fun _ hs => (mem_filter.mp hs).2,?_,hdb,?_⟩
    · intro s _ x _
      by_cases hx : x ∈ b
      · exact mem_union_left _ hx
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    · exact fun _ hs => hlin _ (hFK hs) b hb (mem_erase.mp (mem_filter.mp hs).1).1
    obtain ⟨x,hx,hx'⟩ := hcol _ hb hlarge
    exact ⟨x,hx,le_antisymm (hdb x hx) hx'⟩
  obtain ⟨I,Z,a⟩ := hl.reserve
  obtain ⟨N,m⟩ := a.start hl
  obtain ⟨cF,hcF⟩ := E19LargeNChangLawler.color_LU_chang_lawler (db := 1)
    (q := 3 * U.card / 2) K b hb hlin hdb hU (by omega) (by omega)
  obtain ⟨cU,hcU,ho⟩ := a.colors hl m hsum rfl cF hcF
  obtain ⟨c,havoid,hcolor⟩ := assign_pairs a hl m hsum cU ho
  have hIF : I ⊆ F := fun _ hs => (a.pairs.1 _ hs).2.2
  have hIb (s) (hs : s ∈ I) : Disjoint s b := hl.sep.symm.mono_left (a.pairs.1 _ hs).1
  have hdis := a.pairs.2
  have hsub : E ⊆ board b U F := by
    intro e he
    obtain ⟨hp,hp'⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨hp,fun hn => ?_⟩
    obtain ⟨s,hs,hxs,hys⟩ := (mem_filter.mp hn).2
    exact no_cross hlin hs hx hy hp' hxs hys
  let M (i : Fin (n - 1)) := E.filter (fun e => c e = i)
  have hrest : E \ univ.biUnion M = ∅ := by
    rw [sdiff_eq_empty_iff_subset]
    intro e he
    exact mem_biUnion.mpr ⟨c e,mem_univ _,mem_filter.mpr ⟨he,rfl⟩⟩
  refine E19LargeNDeWerra.assemble_b_coloring K b hb hsize hlin I hIF hIb hdis cU hcU
    (by omega) M (fun _ => filter_subset _ _) ?_ ?_ ?_ ?_ ?_
  · intro i e he f hf hne
    obtain ⟨he,hce⟩ := mem_filter.mp he
    obtain ⟨hf,hcf⟩ := mem_filter.mp hf
    have hno (hs : e.1 = f.1 ∨ e.2 = f.2) := hcolor e (hsub he) f (hsub hf) hne hs (hce.trans hcf.symm)
    exact ⟨fun h => hno (.inl h),fun h => hno (.inr h)⟩
  · intro i e he
    obtain ⟨he,hce⟩ := mem_filter.mp he
    constructor
    · intro h
      obtain ⟨s,hs,hx⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      exact (havoid e (hsub he) v ((mem_filter.mp hv).2.trans hce.symm)).1 (mem_inter.mp hx).1
    · intro h
      obtain ⟨s,hs,hy⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      exact (havoid e (hsub he) v ((mem_filter.mp hv).2.trans hce.symm)).2 (mem_inter.mp hy).1
  · intro i j hne
    exact disjoint_left.mpr fun e hi hj =>
      hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro x
    change ((E \ univ.biUnion M).filter (fun e => e.1 = x)).card ≤ _
    rw [hrest,filter_empty,card_empty]
    exact Nat.zero_le _
  · intro y
    change ((E \ univ.biUnion M).filter (fun e => e.2 = y)).card ≤ _
    rw [hrest,filter_empty,card_empty]
    exact Nat.zero_le _
