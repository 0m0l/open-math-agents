import OMAStatements.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

/-!
# A discrete certificate for a linear realization in four dimensions

Cancelling common barycentric mass converts any collision into a collision
between points with disjoint supports. This removes the diagonal without
losing compactness. The set of bad vertex placements is then closed by
projection, so a good placement, if one exists, can be chosen rational.

The search for a triangulation is separate from the search for coordinates.
The negative search also covers invalid input, ensuring totality.
-/

namespace OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R2

open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

private abbrev Placement (w : TriangulationCode) := Fin w.1 → Fin 4 → ℝ

private def evaluate (w : TriangulationCode) (p : Placement w) (x : Realization w) : Fin 4 → ℝ :=
  ∑ i, x.val i • p i

private def separated (w : TriangulationCode) (p : Placement w) : Prop :=
  ∀ x y : Realization w, (∀ i, x.val i = 0 ∨ y.val i = 0) →
    evaluate w p x ≠ evaluate w p y

private lemma compact_realization (w : TriangulationCode) : CompactSpace (Realization w) := by
  let face (s : List ℕ) : Set (Fin w.1 → ℝ) :=
    {x | ∀ i, x i ≠ 0 → i.val ∈ s}
  have closed (s : List ℕ) : IsClosed (face s) := by
    have e : face s = ⋂ i : Fin w.1, {x : Fin w.1 → ℝ | x i = 0 ∨ i.val ∈ s} := by
      ext x
      simp [face, imp_iff_not_or]
    rw [e]
    refine isClosed_iInter fun i => ?_
    by_cases h : i.val ∈ s
    · simp [h]
    · simpa only [h, or_false] using isClosed_eq (continuous_apply i)
        (continuous_const (y := (0 : ℝ)) (X := Fin w.1 → ℝ))
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : Fin w.1 → ℝ)) (b := 1)).of_isClosed_subset
  · have e : {x : Fin w.1 → ℝ | ∃ s ∈ w.2, ∀ i, x i ≠ 0 → i.val ∈ s} =
        ⋃ s ∈ w.2.toFinset, face s := by
      ext x
      simp [face]
    exact (isClosed_Ici (a := (0 : Fin w.1 → ℝ))).inter
      ((isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
        continuous_const).inter (by
          have hc := isClosed_biUnion_finset (s := w.2.toFinset) (fun s _ => closed s)
          rw [← e] at hc
          exact hc))
  · rintro x ⟨h, he, -⟩
    exact ⟨h, fun i => (Finset.single_le_sum (f := x) (fun j _ => h j)
      (Finset.mem_univ i)).trans_eq he⟩

private lemma trim (w : TriangulationCode) (x : Realization w) (m : Fin w.1 → ℝ)
    (hm : ∀ i, m i ≤ x.val i) (hn : ∀ i, 0 ≤ m i)
    (s : ℝ) (hs : 0 < s) (he : ∑ i, (x.val i - m i) = s) :
    ∃ u : Realization w, (∀ i, u.val i = s⁻¹ * (x.val i - m i)) ∧
      ∀ p : Placement w, evaluate w p u =
        s⁻¹ • (evaluate w p x - ∑ i, m i • p i) := by
  obtain ⟨t, ht, hxt⟩ := x.property.2.2
  refine ⟨⟨fun i => s⁻¹ * (x.val i - m i), fun i =>
    mul_nonneg (inv_nonneg.mpr hs.le) (sub_nonneg.mpr (hm i)), ?_, t, ht, ?_⟩,
    fun i => rfl, ?_⟩
  · rw [← Finset.mul_sum, he, inv_mul_cancel₀ hs.ne']
  · intro i hi
    apply hxt
    intro hi0
    have hmi := le_antisymm ((hm i).trans_eq hi0) (hn i)
    exact hi (by simp [hi0, hmi])
  · intro p
    simp only [evaluate, ← Finset.sum_sub_distrib, Finset.smul_sum, sub_smul, mul_smul]

private lemma separated_iff (w : TriangulationCode) (p : Placement w) :
    separated w p ↔ Function.Injective (evaluate w p) := by
  constructor
  · intro h x y hxy
    let m := fun i => min (x.val i) (y.val i)
    have hx : ∀ i, m i ≤ x.val i := fun i => min_le_left _ _
    have hy : ∀ i, m i ≤ y.val i := fun i => min_le_right _ _
    have hn : ∀ i, 0 ≤ m i := fun i => le_min (x.property.1 i) (y.property.1 i)
    let s := ∑ i, (x.val i - m i)
    have he : ∑ i, (y.val i - m i) = s := by
      simp only [s, Finset.sum_sub_distrib, x.property.2.1, y.property.2.1]
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hx i)
    rcases hs.eq_or_lt with h0 | hp
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sub_nonneg.mpr (hx i))).mp h0.symm
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sub_nonneg.mpr (hy i))).mp (he.trans h0.symm)
      exact Subtype.ext (funext fun i =>
        (sub_eq_zero.mp (h1 i (Finset.mem_univ i))).trans
          (sub_eq_zero.mp (h2 i (Finset.mem_univ i))).symm)
    obtain ⟨u, hu, eu⟩ := trim w x m hx hn s hp rfl
    obtain ⟨v, hv, ev⟩ := trim w y m hy hn s hp he
    exfalso
    apply h u v
    · intro i
      rw [hu, hv]
      rcases le_total (x.val i) (y.val i) with hl | hl
      · left
        simp [m, min_eq_left hl]
      · right
        simp [m, min_eq_right hl]
    · rw [eu, ev, hxy]
  · intro hinj x y hdis he
    obtain rfl := hinj he
    have hz : ∀ i, x.val i = 0 := fun i => (hdis i).elim id id
    have hone := x.property.2.1
    simp [hz] at hone

private lemma open_separated (w : TriangulationCode) : IsOpen {p | separated w p} := by
  let _ := compact_realization w
  let bad : Set (Placement w × Realization w × Realization w) :=
    {z | (∀ i, z.2.1.val i = 0 ∨ z.2.2.val i = 0) ∧
      evaluate w z.1 z.2.1 = evaluate w z.1 z.2.2}
  have dis : IsClosed {z : Placement w × Realization w × Realization w |
      ∀ i, z.2.1.val i = 0 ∨ z.2.2.val i = 0} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    exact (isClosed_eq ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd.fst)) continuous_const).union
      (isClosed_eq ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd.snd)) continuous_const)
  have ce : Continuous (fun z : Placement w × Realization w => evaluate w z.1 z.2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
        ((continuous_apply i).comp continuous_fst)
  have closed : IsClosed bad :=
    dis.inter (isClosed_eq (ce.comp (continuous_fst.prodMk continuous_snd.fst))
      (ce.comp (continuous_fst.prodMk continuous_snd.snd)))
  have e : {p | separated w p} = (Prod.fst '' bad)ᶜ := by
    ext p
    constructor
    · rintro h ⟨⟨q, x, y⟩, ⟨hd, he⟩, rfl⟩
      exact h x y hd he
    · intro h x y hd he
      exact h ⟨(p, x, y), ⟨hd, he⟩, rfl⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace bad closed).isOpen_compl

private lemma rational_iff (w : TriangulationCode) :
    (∃ p : Fin w.1 → Fin 4 → ℚ, separated w (fun i j => (p i j : ℝ))) ↔
      ∃ p : Placement w, Function.Injective (evaluate w p) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, (separated_iff w _).mp hp⟩
  · rintro ⟨p, hp⟩
    have hd : DenseRange (fun q : Fin w.1 → Fin 4 → ℚ => fun i j => (q i j : ℝ)) :=
      DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))
    exact hd.exists_mem_open (open_separated w) ⟨p, (separated_iff w p).mpr hp⟩

/-- Simultaneous search through a computably coded witness space. -/
private lemma exists_re {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α × β → Bool} (hf : Computable f) :
    REPred (fun x => ∃ y, f (x, y) = true) := by
  let decode := fun n => (Encodable.decode (α := β) n).getD default
  have hd : Computable decode :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const default)).to_comp
  let g : Bool → Option Unit := fun b => bif b then some () else none
  have hg : Computable g :=
    (Primrec.id.cond (Primrec.const (some ())) (Primrec.const none)).to_comp
  have h : Computable₂ (fun (x : α) (n : ℕ) => g (f (x, decode n))) :=
    hg.comp (hf.comp (Computable.fst.pair (hd.comp Computable.snd)))
  apply (Partrec.rfindOpt h).dom_re.of_eq
  intro x
  rw [Nat.rfindOpt_dom]
  have hg' (b : Bool) : (∃ u, u ∈ g b) ↔ b = true := by cases b <;> simp [g]
  simp only [hg']
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨decode n, hn⟩
  · rintro ⟨y, hy⟩
    exact ⟨Encodable.encode y, by simpa [decode, Encodable.encodek] using hy⟩

/-- The topological comparison, allowing a change of triangulation. -/
def H1 : Prop :=
  ∀ c, IsClosedThreeManifoldCode c → (EmbedsSmoothly c ↔
    ∃ w, IsClosedThreeManifoldCode w ∧ Nonempty (Realization c ≃ₜ Realization w) ∧
      ∃ p : Fin w.1 → Fin 4 → ℝ,
        Function.Injective (fun x : Realization w => ∑ i, x.val i • p i))

/-- Enumeration of pairs of homeomorphic closed three-manifolds. -/
def H2 : Prop :=
  ∃ a : TriangulationCode × TriangulationCode × ℕ → Bool, Computable a ∧
    ∀ c w, (∃ k, a (c, w, k) = true) ↔
      IsClosedThreeManifoldCode c ∧ IsClosedThreeManifoldCode w ∧
        Nonempty (Realization c ≃ₜ Realization w)

/-- A fixed finite complex, rational vertices and disjoint supports only. -/
def H3 : Prop :=
  ∃ b : TriangulationCode × ℕ → Bool, Computable b ∧
    ∀ w, (∃ k, b (w, k) = true) ↔
      ∃ p : Fin w.1 → Fin 4 → ℚ, ∀ x y : Realization w,
        (∀ i, x.val i = 0 ∨ y.val i = 0) →
          (∑ i, x.val i • (fun j => (p i j : ℝ))) ≠
          (∑ i, y.val i • (fun j => (p i j : ℝ)))

/-- Enumeration of negative instances together with invalid codes. -/
def H4 : Prop :=
  REPred (fun c => ¬ (IsClosedThreeManifoldCode c ∧ EmbedsSmoothly c))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.main := by
  rintro h1 ⟨a, ha, sa⟩ ⟨b, hb, sb⟩ h4
  refine ⟨fun c => IsClosedThreeManifoldCode c ∧ EmbedsSmoothly c,
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨?_, h4⟩,
    fun c hc => and_iff_right hc⟩
  let test : TriangulationCode × TriangulationCode × ℕ × ℕ → Bool :=
    fun z => a (z.1, z.2.1, z.2.2.1) && b (z.2.1, z.2.2.2)
  have ht : Computable test :=
    Primrec.and.to_comp.comp
      (ha.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
        (Computable.fst.comp (Computable.snd.comp Computable.snd)))))
      (hb.comp ((Computable.fst.comp Computable.snd).pair
        (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  apply (exists_re ht).of_eq
  intro c
  constructor
  · rintro ⟨⟨w, i, j⟩, h⟩
    obtain ⟨hi, hj⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨hc, hw, e⟩ := (sa c w).mp ⟨i, hi⟩
    exact ⟨hc, (h1 c hc).mpr ⟨w, hw, e, (rational_iff w).mp ((sb w).mp ⟨j, hj⟩)⟩⟩
  · rintro ⟨hc, h⟩
    obtain ⟨w, hw, e, hp⟩ := (h1 c hc).mp h
    obtain ⟨i, hi⟩ := (sa c w).mpr ⟨hc, hw, e⟩
    obtain ⟨j, hj⟩ := (sb w).mpr ((rational_iff w).mpr hp)
    exact ⟨(w, i, j), by simp [test, hi, hj]⟩

end OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R2
