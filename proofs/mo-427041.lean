import OMAStatements.S_mo_427041
/- References:
Roman Pol, There is no universal totally disconnected space, 1973, https://doi.org/10.4064/fm-79-3-265-267
Alexander S. Kechris, Classical Descriptive Set Theory, 1995, https://doi.org/10.1007/978-1-4612-4190-4
-/

-- Problem: Is there a universal totally disconnected Polish space?
-- Upstream: formal-conjectures statements/mo-427041.lean:0 (declaration OMA.S_mo_427041.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Filter Topology TopologicalSpace

namespace OMA.MO427041

private abbrev Code := ℕ × ℕ × ℕ → ℕ

private noncomputable def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem tendsto_radius : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def localLabel {X : Type} (B : ℕ → Set X) (n i j : ℕ) :
    Set (Code × X) :=
  {p | p.1 (n, i, j) = 1 ∧ p.2 ∈ B i}

private theorem localLabel_open {X : Type} [TopologicalSpace X]
    {B : ℕ → Set X} (hB : ∀ i, IsOpen (B i)) (n i j : ℕ) :
    IsOpen (localLabel B n i j) := by
  have hcoord : Continuous (fun p : Code × X => p.1 (n, i, j)) :=
    (continuous_apply (n, i, j)).comp continuous_fst
  exact ((isOpen_discrete ({1} : Set ℕ)).preimage hcoord).inter
    ((hB i).preimage continuous_snd)

private def evaluationDomain {X Y : Type} [MetricSpace Y]
    (B : ℕ → Set X) (d : ℕ → Y) : Set (Code × X) :=
  {p | (∀ n, ∃ i j, p ∈ localLabel B n i j) ∧
    ∀ n i j m k l, p ∈ localLabel B n i j → p ∈ localLabel B m k l →
      dist (d j) (d l) ≤ radius n + radius m}

private theorem evaluationDomain_gdelta {X Y : Type} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MetricSpace Y] {B : ℕ → Set X}
    (hB : ∀ i, IsOpen (B i)) (d : ℕ → Y) :
    IsGδ (evaluationDomain B d) := by
  let bad (a b : ℕ × ℕ × ℕ) : Set (Code × X) :=
    if dist (d a.2.2) (d b.2.2) ≤ radius a.1 + radius b.1 then ∅
    else localLabel B a.1 a.2.1 a.2.2 ∩ localLabel B b.1 b.2.1 b.2.2
  have hbad (a b) : IsOpen (bad a b) := by
    unfold bad
    split
    · exact isOpen_empty
    · exact (localLabel_open hB _ _ _).inter (localLabel_open hB _ _ _)
  have heq : evaluationDomain B d =
      (⋂ n, ⋃ i, ⋃ j, localLabel B n i j) ∩ (⋃ a, ⋃ b, bad a b)ᶜ := by
    ext p
    simp only [evaluationDomain, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_iUnion, mem_compl_iff, not_exists]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h a b hp
      by_cases hle : dist (d a.2.2) (d b.2.2) ≤ radius a.1 + radius b.1
      · simp [bad, hle] at hp
      · simp only [bad, if_neg hle, mem_inter_iff] at hp
        exact hle (h _ _ _ _ _ _ hp.1 hp.2)
    · intro h n i j m k l hp hq
      by_contra hle
      apply h (n, i, j) (m, k, l)
      show p ∈ if dist (d j) (d l) ≤ radius n + radius m then ∅
        else localLabel B n i j ∩ localLabel B m k l
      rw [if_neg hle]
      exact ⟨hp, hq⟩
  rw [heq]
  have hclosed : IsClosed (⋃ a, ⋃ b, bad a b)ᶜ :=
    (isOpen_iUnion fun a => isOpen_iUnion fun b => hbad a b).isClosed_compl
  have hg : IsGδ ((⋃ a, ⋃ b, bad a b)ᶜ) := hclosed.isGδ
  exact (IsGδ.iInter fun n =>
    (isOpen_iUnion fun i => isOpen_iUnion fun j => localLabel_open hB n i j).isGδ).inter hg

private theorem evaluation_exists {X Y : Type} [MetricSpace Y] [CompleteSpace Y]
    {B : ℕ → Set X} {d : ℕ → Y} (p : evaluationDomain B d) :
    ∃ y, ∀ n i j, p.val ∈ localLabel B n i j → dist y (d j) ≤ radius n := by
  choose i j hj using p.property.1
  let u := d ∘ j
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hhalf : ∀ᶠ n in atTop, radius n < ε / 2 :=
      tendsto_radius.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hhalf
    refine ⟨N, fun m hm n hn => ?_⟩
    have hle := p.property.2 m (i m) (j m) n (i n) (j n) (hj m) (hj n)
    change dist (u m) (u n) ≤ radius m + radius n at hle
    linarith [hN m hm, hN n hn]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨y, fun n i' j' hlabel => ?_⟩
  have hle : ∀ m, dist (u m) (d j') ≤ radius m + radius n :=
    fun m => p.property.2 m (i m) (j m) n i' j' (hj m) hlabel
  have hcontinuous : Continuous (fun z : Y => dist z (d j')) :=
    continuous_id.dist continuous_const
  have hdist := (hcontinuous.tendsto y).comp hy
  have hsum := tendsto_radius.add_const (radius n)
  simpa only [zero_add] using le_of_tendsto_of_tendsto' hdist hsum hle

private noncomputable def evaluate {X Y : Type} [MetricSpace Y] [CompleteSpace Y]
    {B : ℕ → Set X} {d : ℕ → Y} (p : evaluationDomain B d) : Y :=
  (evaluation_exists p).choose

private theorem evaluate_dist {X Y : Type} [MetricSpace Y] [CompleteSpace Y]
    {B : ℕ → Set X} {d : ℕ → Y} (p : evaluationDomain B d)
    {n i j : ℕ} (h : p.val ∈ localLabel B n i j) :
    dist (evaluate p) (d j) ≤ radius n :=
  (evaluation_exists p).choose_spec n i j h

private theorem evaluate_eq {X Y : Type} [MetricSpace Y] [CompleteSpace Y]
    {B : ℕ → Set X} {d : ℕ → Y} (p : evaluationDomain B d) (y : Y)
    (hy : ∀ n i j, p.val ∈ localLabel B n i j → dist y (d j) ≤ radius n) :
    evaluate p = y := by
  apply dist_le_zero.mp
  have hle (n : ℕ) : dist (evaluate p) y ≤ radius n + radius n := by
    obtain ⟨i, j, hj⟩ := p.property.1 n
    have ht := dist_triangle_right (evaluate p) y (d j)
    linarith [evaluate_dist p hj, hy n i j hj]
  simpa only [zero_add] using
    le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_radius.add tendsto_radius) hle

private theorem evaluate_continuous {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    [CompleteSpace Y] {B : ℕ → Set X} (hB : ∀ i, IsOpen (B i)) (d : ℕ → Y) :
    Continuous (evaluate (B := B) (d := d)) := by
  rw [continuous_def]
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (evaluate p) hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨i, j, hj⟩ := p.property.1 n
  apply Filter.mem_of_superset ((localLabel_open hB n i j).preimage
    continuous_subtype_val |>.mem_nhds hj)
  intro q hq
  apply hball
  change dist (evaluate q) (evaluate p) < ε
  have hle := dist_triangle_right (evaluate q) (evaluate p) (d j)
  change radius n < ε / 2 at hn
  linarith [evaluate_dist q hq, evaluate_dist p hj]

private theorem has_universal_evaluation (X Y : Type) [TopologicalSpace X]
    [SecondCountableTopology X] [PseudoMetrizableSpace X] [MetricSpace Y]
    [CompleteSpace Y] [SeparableSpace Y] [Nonempty Y] :
    ∃ (D : Set (Code × X)) (e : D → Y), IsGδ D ∧ Continuous e ∧
      ∀ (S : Set X) (f : S → Y), Continuous f →
        ∃ c : Code, ∀ x : S, ∃ h : (c, x.val) ∈ D, e ⟨(c, x.val), h⟩ = f x := by
  classical
  obtain ⟨b, hbc, _, hb⟩ := exists_countable_basis X
  obtain ⟨B, hB⟩ := (hbc.insert (univ : Set X)).exists_eq_range
    (by exact ⟨univ, mem_insert _ _⟩)
  obtain ⟨d, hd⟩ := exists_dense_seq Y
  have hopen (i : ℕ) : IsOpen (B i) := by
    have hi : B i ∈ insert univ b := hB.symm ▸ mem_range_self i
    exact (mem_insert_iff.mp hi).elim (fun he => he ▸ isOpen_univ) hb.isOpen
  refine ⟨evaluationDomain B d, evaluate, evaluationDomain_gdelta hopen d,
    evaluate_continuous hopen d, ?_⟩
  intro S f hf
  let valid (n i j : ℕ) := ∀ x : S, x.val ∈ B i → dist (f x) (d j) ≤ radius n
  let c : Code := fun a => if valid a.1 a.2.1 a.2.2 then 1 else 0
  have hc (x : S) (n i j : ℕ) :
      (c, x.val) ∈ localLabel B n i j ↔ valid n i j ∧ x.val ∈ B i := by
    simp [localLabel, c]
  refine ⟨c, fun x => ?_⟩
  have hcover (n : ℕ) : ∃ i j, (c, x.val) ∈ localLabel B n i j := by
    obtain ⟨j, hj⟩ := hd.exists_dist_lt (f x) (radius_pos n)
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp
      (Metric.isOpen_ball.preimage hf : IsOpen (f ⁻¹' Metric.ball (d j) (radius n)))
    have hxV : x.val ∈ V := by
      change x ∈ Subtype.val ⁻¹' V
      rw [hVeq]
      exact hj
    obtain ⟨W, hWb, hxW, hWV⟩ := hb.mem_nhds_iff.mp (hVopen.mem_nhds hxV)
    have hW : W ∈ range B := hB ▸ mem_insert_of_mem _ hWb
    obtain ⟨i, rfl⟩ := hW
    refine ⟨i, j, (hc x n i j).mpr ⟨?_, hxW⟩⟩
    intro z hz
    have hzV : z ∈ Subtype.val ⁻¹' V := hWV hz
    rw [hVeq] at hzV
    exact le_of_lt hzV
  have hap (n i j : ℕ) (h : (c, x.val) ∈ localLabel B n i j) :
      dist (f x) (d j) ≤ radius n :=
    ((hc x n i j).mp h).1 x ((hc x n i j).mp h).2
  have hx : (c, x.val) ∈ evaluationDomain B d := by
    refine ⟨hcover, fun n i j m k l hj hl => ?_⟩
    exact (dist_triangle_left _ _ (f x)).trans (add_le_add (hap n i j hj) (hap m k l hl))
  exact ⟨hx, evaluate_eq ⟨(c, x.val), hx⟩ (f x) hap⟩

private theorem diagonal_selector (P : Type) [TopologicalSpace P] [PolishSpace P]
    (A : Set (P × ↑unitInterval)) (hA : IsGδ A)
    (hmiss : ∀ p, ∃ t, (p, t) ∉ A) :
    ∃ S : Set (P × ↑unitInterval), IsGδ S ∧
      (∀ p, ∃! t, (p, t) ∈ S) ∧ Disjoint S A := by
  classical
  rcases isGδ_iff_eq_iInter_nat.mp hA with ⟨O, hO, hAO⟩
  let C (n : ℕ) := (O n)ᶜ
  have hC (n : ℕ) : IsClosed (C n) := (hO n).isClosed_compl
  let H (n : ℕ) := Prod.fst '' C n
  have hH (n : ℕ) : IsClosed (H n) := isClosedMap_fst_of_compactSpace _ (hC n)
  let first (n : ℕ) := H n \ ⋃ m : Fin n, H m.val
  have hfirst_compl (n : ℕ) : IsGδ ((Prod.fst : P × ↑unitInterval → P) ⁻¹' (first n)ᶜ) := by
    have hc : IsClosed (⋃ m : Fin n, H m.val) :=
      isClosed_iUnion_of_finite (fun m => hH m.val)
    have heq : (first n)ᶜ = (H n)ᶜ ∪ ⋃ m : Fin n, H m.val := by
      simp [first, compl_sdiff, union_comm]
    rw [heq]
    exact IsGδ.preimage continuous_fst ((hH n).isOpen_compl.isGδ.union hc.isGδ)
  let earlier (n k : ℕ) : Set (P × ↑unitInterval) :=
    Prod.fst '' {z : (P × ↑unitInterval) × ↑unitInterval |
      (z.1.1, z.2) ∈ C n ∧ (z.2.val : ℝ) + 1 / (k + 1 : ℝ) ≤ z.1.2.val}
  have hearlier (n k : ℕ) : IsClosed (earlier n k) := by
    have hc : Continuous (fun z : (P × ↑unitInterval) × ↑unitInterval => (z.1.1, z.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have hs : Continuous (fun z : (P × ↑unitInterval) × ↑unitInterval => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have ht : Continuous (fun z : (P × ↑unitInterval) × ↑unitInterval => z.1.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    exact isClosedMap_fst_of_compactSpace _ ((hC n).preimage hc |>.inter
      (isClosed_le (hs.add continuous_const) ht))
  have hearlier_iff (n : ℕ) (p : P) (t : ↑unitInterval) :
      (p, t) ∈ (⋃ k, earlier n k) ↔ ∃ s : ↑unitInterval, (p, s) ∈ C n ∧ s < t := by
    constructor
    · intro h
      obtain ⟨k, ⟨⟨⟨p', t'⟩, s⟩, hst, heq⟩⟩ := mem_iUnion.mp h
      change (p', t') = (p, t) at heq
      cases heq
      refine ⟨s, hst.1, ?_⟩
      change s.val < t.val
      have hle := hst.2
      have hpos : 0 < (1 / (k + 1 : ℝ)) := by positivity
      linarith
    · rintro ⟨s, hs, hst⟩
      change s.val < t.val at hst
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hst)
      exact mem_iUnion.mpr ⟨k, ⟨((p, t), s), ⟨hs, by dsimp; linarith⟩, rfl⟩⟩
  let S : Set (P × ↑unitInterval) :=
    ⋂ n, (Prod.fst ⁻¹' (first n)ᶜ) ∪ (C n ∩ (⋃ k, earlier n k)ᶜ)
  have hS : IsGδ S := by
    apply IsGδ.iInter
    intro n
    refine (hfirst_compl n).union ((hC n).isGδ.inter ?_)
    rw [compl_iUnion]
    exact IsGδ.iInter fun k => (hearlier n k).isOpen_compl.isGδ
  have hS_iff (p : P) (t : ↑unitInterval) :
      (p,t) ∈ S ↔ ∀ n, p ∈ first n →
        (p,t) ∈ C n ∧ ∀ s : ↑unitInterval, (p,s) ∈ C n → t ≤ s := by
    simp only [S, mem_iInter, mem_union, mem_preimage, mem_compl_iff,
      mem_inter_iff, hearlier_iff, not_exists, not_and, not_lt]
    exact forall_congr' fun _ => by tauto
  have hfirst (p : P) : ∃! n, p ∈ first n := by
    obtain ⟨t, ht⟩ := hmiss p
    rw [hAO] at ht
    simp only [mem_iInter, not_forall] at ht
    obtain ⟨n, hn⟩ := ht
    have hex : ∃ n, p ∈ H n := ⟨n, (mem_image _ _ _).mpr ⟨(p,t), hn, rfl⟩⟩
    have hfirst' : ∀ n, p ∈ first n ↔ p ∈ H n ∧ ∀ m < n, p ∉ H m := by
      intro n
      simp only [first, Set.mem_sdiff, mem_iUnion, not_exists]
      exact and_congr_right fun _ =>
        ⟨fun h m hm => h ⟨m, hm⟩, fun h m => h m.val m.isLt⟩
    refine ⟨Nat.find hex, (hfirst' _).mpr ⟨Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩,
      fun m hm => ?_⟩
    obtain ⟨hHm, hmin⟩ := (hfirst' m).mp hm
    exact le_antisymm (le_of_not_gt (fun h => hmin _ h (Nat.find_spec hex)))
      (Nat.find_min' hex hHm)
  refine ⟨S, hS, ?_, ?_⟩
  · intro p
    obtain ⟨n, hn, hnunique⟩ := hfirst p
    have hnonempty : {s : ↑unitInterval | (p,s) ∈ C n}.Nonempty := by
      obtain ⟨⟨q, t⟩, hqt, he⟩ := hn.1
      change q = p at he
      cases he
      exact ⟨t, hqt⟩
    have hclosed : IsClosed {s : ↑unitInterval | (p,s) ∈ C n} :=
      (hC n).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨t, ht, htmin⟩ := hclosed.isCompact.exists_isLeast hnonempty
    refine ⟨t, (hS_iff p t).mpr (fun k hk => ?_), fun s hs => ?_⟩
    · obtain rfl := hnunique k hk
      exact ⟨ht, fun _ h => htmin h⟩
    · obtain ⟨hsC, hsmin⟩ := (hS_iff p s).mp hs n hn
      exact le_antisymm (hsmin t ht) (htmin hsC)
  · apply disjoint_left.mpr
    rintro ⟨p,t⟩ ht ha
    obtain ⟨n, hn, _⟩ := hfirst p
    have hcontr := ((hS_iff p t).mp ht n hn).1
    exact hcontr (mem_iInter.mp (hAO ▸ ha) n)

private theorem polishSpace_of_gdelta {X : Type} [TopologicalSpace X] [PolishSpace X]
    {S : Set X} (hS : IsGδ S) : PolishSpace S := by
  obtain ⟨O, hO, hSO⟩ := hS.eq_iInter_nat
  let (n : ℕ) : PolishSpace (O n) := (hO n).polishSpace
  let Y := X × (∀ n : ℕ, O n)
  let : PolishSpace Y := PolishSpace.mk
  have hmem (x : S) (n : ℕ) : x.val ∈ O n := mem_iInter.mp (hSO ▸ x.property) n
  let g : S → Y := fun x => (x.val, fun n => ⟨x.val, hmem x n⟩)
  have hg : Continuous g :=
    continuous_subtype_val.prodMk (continuous_pi fun n =>
      continuous_subtype_val.subtype_mk (fun x => hmem x n))
  have he : IsEmbedding g :=
    IsEmbedding.of_comp hg continuous_fst IsEmbedding.subtypeVal
  have hr : range g = ⋂ n, {a : Y | a.1 = (a.2 n).val} := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iInter.mpr fun _ => rfl
    · intro ha
      have h (n : ℕ) : a.1 = (a.2 n).val := mem_iInter.mp ha n
      have haS : a.1 ∈ S := by
        rw [hSO]
        exact mem_iInter.mpr fun n => (h n).symm ▸ (a.2 n).property
      exact ⟨⟨a.1, haS⟩, Prod.ext rfl (funext fun n => Subtype.ext (h n))⟩
  have hclosed : IsClosed (range g) := by
    rw [hr]
    exact isClosed_iInter fun n => isClosed_eq continuous_fst
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))
  exact IsClosedEmbedding.polishSpace ⟨he, hclosed⟩

private theorem isGdelta_subtype_image {X : Type} [TopologicalSpace X]
    {D : Set X} (hD : IsGδ D) {A : Set D} (hA : IsGδ A) :
    IsGδ (Subtype.val '' A) := by
  obtain ⟨V, hV, hAV⟩ := isGδ_iff_eq_iInter_nat.mp hA
  have hlift (n : ℕ) : ∃ W : Set X, IsOpen W ∧ Subtype.val ⁻¹' W = V n :=
    isOpen_induced_iff.mp (hV n)
  choose W hW hWV using hlift
  have heq : Subtype.val '' A = D ∩ ⋂ n, W n := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, mem_iInter.mpr fun n => ?_⟩
      have hz' : z ∈ V n := mem_iInter.mp (hAV ▸ hz) n
      exact show z ∈ Subtype.val ⁻¹' W n from hWV n ▸ hz'
    · rintro ⟨hxD, hxW⟩
      refine ⟨⟨x, hxD⟩, ?_, rfl⟩
      rw [hAV]
      refine mem_iInter.mpr fun n => ?_
      rw [← hWV n]
      exact mem_iInter.mp hxW n
  rw [heq]
  exact hD.inter (IsGδ.iInter fun n => (hW n).isGδ)

private abbrev Parameters := Code × Code

private theorem diagonal_domains (Y : Type) [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y]
    (hsep : OMA.S_mo_427041.TotallyDisconnected Y) :
    ∃ A : Set (Parameters × ↑unitInterval), IsGδ A ∧
      (∀ p, ∃ t, (p,t) ∉ A) ∧
      ∀ (S : Set (Parameters × ↑unitInterval)) (f : S → Y), IsEmbedding f →
        ∃ p, ∀ t (ht : (p,t) ∈ S), (p,t) ∈ A := by
  classical
  let X := Parameters × ↑unitInterval
  let := upgradeIsCompletelyMetrizable Y
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨Df, F, hDf, hF, hFcode⟩ := has_universal_evaluation X Y
  obtain ⟨Dg, G, hDg, hG, hGcode⟩ := has_universal_evaluation Y X
  let inputF : Parameters × X → Code × X := fun a => (a.1.1, a.2)
  have hinputF : Continuous inputF :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  let E := inputF ⁻¹' Df
  have hE : IsGδ E := hDf.preimage hinputF
  let evalF : E → Y := fun a => F ⟨inputF a.val, a.property⟩
  have hevalF : Continuous evalF :=
    hF.comp ((hinputF.comp continuous_subtype_val).subtype_mk _)
  let inputG : E → Code × Y := fun a => (a.val.1.2, evalF a)
  have hinputG : Continuous inputG :=
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk hevalF
  let L := inputG ⁻¹' Dg
  have hL : IsGδ L := hDg.preimage hinputG
  let evalG : L → X := fun a => G ⟨inputG a.val, a.property⟩
  have hevalG : Continuous evalG :=
    hG.comp ((hinputG.comp continuous_subtype_val).subtype_mk _)
  let M : Set L := {a | evalG a = a.val.val.2}
  have hM : IsGδ M :=
    (isClosed_eq hevalG (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val))).isGδ
  let D : Set (Parameters × X) := {a |
    ∃ h : a ∈ E, ∃ k : (⟨a,h⟩ : E) ∈ L, evalG ⟨⟨a,h⟩,k⟩ = a.2}
  have hD : IsGδ D := by
    have heq : D = Subtype.val '' (Subtype.val '' M) := by
      ext a
      constructor
      · rintro ⟨h, k, he⟩
        exact ⟨⟨a,h⟩, ⟨⟨⟨a,h⟩,k⟩, he, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨c.val.property, c.property, hc⟩
    rw [heq]
    exact isGdelta_subtype_image hE (isGdelta_subtype_image hL hM)
  let diagonal : X → Parameters × X := fun a => (a.1, a)
  have hdiagonal : Continuous diagonal := continuous_fst.prodMk continuous_id
  let A : Set X := diagonal ⁻¹' D
  refine ⟨A, hD.preimage hdiagonal, ?_, ?_⟩
  · intro p
    by_contra! hall
    have hdom (t : ↑unitInterval) :
        ∃ (h : (p,(p,t)) ∈ E) (k : (⟨(p,(p,t)),h⟩ : E) ∈ L),
          evalG ⟨⟨(p,(p,t)),h⟩,k⟩ = (p,t) :=
      hall t
    let a (t : ↑unitInterval) : E := ⟨(p,(p,t)), (hdom t).choose⟩
    have ha : Continuous a :=
      (hdiagonal.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    let e := evalF ∘ a
    have he : Continuous e := hevalF.comp ha
    have hinj : Function.Injective e := by
      intro s t hst
      have hL (r : ↑unitInterval) : a r ∈ L := (hdom r).choose_spec.choose
      have hEq (r : ↑unitInterval) : evalG ⟨a r,hL r⟩ = (p,r) :=
        (hdom r).choose_spec.choose_spec
      have hg : (⟨inputG (a s), hL s⟩ : Dg) = ⟨inputG (a t), hL t⟩ :=
        Subtype.ext (Prod.ext rfl hst)
      exact congrArg Prod.snd ((hEq s).symm.trans ((congrArg G hg).trans (hEq t)))
    obtain ⟨s, t, hst⟩ := exists_pair_ne (↑unitInterval)
    obtain ⟨V, hV, hs, ht⟩ := hsep (e s) (e t) (fun h => hst (hinj h))
    exact ht (((isPreconnected_range he).subset_isClopen hV
      ⟨e s, mem_range_self s, hs⟩) (mem_range_self t))
  · intro S f hf
    let g : range f → X := fun y => (hf.toHomeomorph.symm y).val
    have hg : Continuous g := continuous_subtype_val.comp hf.toHomeomorph.symm.continuous
    obtain ⟨cf, hcf⟩ := hFcode S f hf.continuous
    obtain ⟨cg, hcg⟩ := hGcode (range f) g hg
    refine ⟨(cf,cg), fun t ht => ?_⟩
    let x : S := ⟨((cf,cg),t), ht⟩
    obtain ⟨hfx, hFx⟩ := hcf x
    let y : range f := ⟨f x, mem_range_self x⟩
    obtain ⟨hgy, hGy⟩ := hcg y
    have h0 : diagonal x.val ∈ E := hfx
    let a : E := ⟨diagonal x.val, h0⟩
    have harg : inputG a = (cg, y.val) := Prod.ext rfl hFx
    have h1 : a ∈ L := by
      change inputG a ∈ Dg
      rw [harg]
      exact hgy
    have hsub : (⟨inputG a, h1⟩ : Dg) = ⟨(cg,y.val),hgy⟩ := Subtype.ext harg
    refine ⟨h0, h1, (congrArg G hsub).trans (hGy.trans ?_)⟩
    change (hf.toHomeomorph.symm (hf.toHomeomorph x)).val = x.val
    rw [Homeomorph.symm_apply_apply]

private theorem params_separate (p q : Parameters) (hne : p ≠ q) :
    ∃ (f : Parameters → ℕ), Continuous f ∧ f p ≠ f q := by
  by_cases h : p.1 = q.1
  · have h₂ : p.2 ≠ q.2 := fun h' => hne (Prod.ext h h')
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h₂
    exact ⟨fun a => a.2 i, (continuous_apply i).comp continuous_snd, hi⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨fun a => a.1 i, (continuous_apply i).comp continuous_fst, hi⟩

end OMA.MO427041

open OMA.MO427041 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427041.main) := by
  rintro ⟨U,tU,hU,hsep,huniv⟩
  let : TopologicalSpace U := tU
  let : PolishSpace U := hU
  have hn : OMA.S_mo_427041.TotallyDisconnected ℕ := by
    intro x y hxy
    exact ⟨{x}, isClopen_discrete _, rfl, fun hy => hxy (Eq.symm hy)⟩
  obtain ⟨f, _⟩ := huniv ℕ inferInstance hn
  let : Nonempty U := ⟨f 0⟩
  obtain ⟨A, hA, hmiss, hcovers⟩ := diagonal_domains U hsep
  obtain ⟨S, hS, hone, hdisj⟩ := diagonal_selector Parameters A hA hmiss
  have hSp : PolishSpace S := by
    let : PolishSpace (Parameters × ↑unitInterval) := PolishSpace.mk
    exact polishSpace_of_gdelta hS
  have hSs : OMA.S_mo_427041.TotallyDisconnected S := by
    intro x y hxy
    have hp : x.val.1 ≠ y.val.1 := by
      intro h
      obtain ⟨t, _, ht⟩ := hone x.val.1
      have hx := ht x.val.2 x.property
      have hy := ht y.val.2 (h.symm ▸ y.property)
      exact hxy (Subtype.ext (Prod.ext h (hx.trans hy.symm)))
    obtain ⟨g, hg, hne⟩ := params_separate x.val.1 y.val.1 hp
    let k : S → ℕ := fun z => g z.val.1
    have hk : Continuous k := hg.comp (continuous_fst.comp continuous_subtype_val)
    exact ⟨k ⁻¹' {k x}, (isClopen_discrete _).preimage hk, rfl, fun hy => hne (Eq.symm hy)⟩
  obtain ⟨j, hj⟩ := huniv S hSp hSs
  obtain ⟨p, hp⟩ := hcovers S j hj
  obtain ⟨t, ht, _⟩ := hone p
  exact disjoint_left.mp hdisj ht (hp t ht)
