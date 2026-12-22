import OMAStatements.S_opg_which_homology_3_spheres_bound_homology_4_balls

/-!
# Searching for fillings with bounded vertex count

A bound on the number of vertices gives no bound on the length of a code.
In particular, faces and vertices can be repeated arbitrarily often.
We enumerate sublists twice and prove that this preserves every possible
realized space exactly, so the atlas, its boundary and singular homology
can all be reused. We also establish compactness directly for these spaces.

Only the first input concerns a bound on the size of a filling. The two
tests are on specified finite complexes. The geometric test does not ask
for homology and the homology test does not ask for a manifold.
-/

namespace OMA.R_opg_which_homology_3_spheres_bound_homology_4_balls_R1

open OMA.S_opg_which_homology_3_spheres_bound_homology_4_balls
open Manifold
open scoped ContDiff Manifold

/-- A recursive bound in terms of the boundary vertex count alone.
The list of faces of the filling is unrestricted. -/
def H1 : Prop :=
  ∃ b : ℕ → ℕ, Computable b ∧
    (∀ c, IsHomologySphereCode ℤ c → BoundsHomologyBall ℤ (realizedSpace c) →
      ∃ w : TriangulationCode, w.1 ≤ b c.1 ∧ HasHomology ℤ (realizedSpace w) {0} ∧
        ∃ atlas : ChartedSpace (EuclideanHalfSpace 4) (realizedSpace w),
          letI := atlas
          IsManifold (𝓡∂ 4) ∞ (realizedSpace w) ∧
          Nonempty (↥((𝓡∂ 4).boundary (realizedSpace w)) ≃ₜ realizedSpace c)) ∧
    (∀ c, IsHomologySphereCode ℚ c → BoundsHomologyBall ℚ (realizedSpace c) →
      ∃ w : TriangulationCode, w.1 ≤ b c.1 ∧ HasHomology ℚ (realizedSpace w) {0} ∧
        ∃ atlas : ChartedSpace (EuclideanHalfSpace 4) (realizedSpace w),
          letI := atlas
          IsManifold (𝓡∂ 4) ∞ (realizedSpace w) ∧
          Nonempty (↥((𝓡∂ 4).boundary (realizedSpace w)) ≃ₜ realizedSpace c))

/-- Recognition of a specified four-dimensional manifold with prescribed boundary.
The second input is promised to be a closed three-manifold. -/
def H2 : Prop :=
  ∃ geom : TriangulationCode × TriangulationCode → Bool, Computable geom ∧
    ∀ w c, (IsHomologySphereCode ℤ c ∨ IsHomologySphereCode ℚ c) →
      (geom (w, c) = true ↔
        ∃ atlas : ChartedSpace (EuclideanHalfSpace 4) (realizedSpace w),
          letI := atlas
          IsManifold (𝓡∂ 4) ∞ (realizedSpace w) ∧
          Nonempty (↥((𝓡∂ 4).boundary (realizedSpace w)) ≃ₜ realizedSpace c))

/-- Effective point-homology tests for finite polyhedra. -/
def H3 : Prop :=
  ∃ ac : Bool × TriangulationCode → Bool, Computable ac ∧
    (∀ w, ac (false, w) = true ↔ HasHomology ℤ (realizedSpace w) {0}) ∧
    (∀ w, ac (true, w) = true ↔ HasHomology ℚ (realizedSpace w) {0})

lemma sublists_computable {α : Type} [Primcodable α] :
    Primrec (List.sublists' (α := α)) := by
  have step : Primrec (fun z : α × List (List α) => z.2 ++ z.2.map (List.cons z.1)) :=
    Primrec.list_append.comp Primrec.snd
      (Primrec.list_map Primrec.snd
        (show Primrec₂ (fun z : α × List (List α) => List.cons z.1) from
          Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have aux : Primrec₂ (fun (_ : List α) (z : α × List (List α)) =>
      z.2 ++ z.2.map (List.cons z.1)) := step.comp Primrec.snd
  refine (Primrec.list_foldr Primrec.id (Primrec.const [[]]) aux).of_eq ?_
  intro l
  induction l with
  | nil => exact List.sublists'_nil.symm
  | cons a l ih =>
    simp only [List.sublists'_cons]
    exact congrArg (fun v : List (List α) => v ++ v.map (List.cons a)) ih

/-- Every table of simplices has a representative with precisely the same
barycentric realization. Only membership of in-range vertices matters. -/
lemma representative (n : ℕ) (l : List (List ℕ)) :
    ∃ t ∈ (List.range n).sublists'.sublists',
      realizedSpace (n, t) = realizedSpace (n, l) := by
  classical
  let normal := fun s : List ℕ => (List.range n).filter (fun i => decide (i ∈ s))
  let t := (List.range n).sublists'.filter (fun s => decide (s ∈ l.map normal))
  refine ⟨t, List.mem_sublists'.mpr List.filter_sublist, ?_⟩
  have mem (s : List ℕ) (i : Fin n) : i.val ∈ normal s ↔ i.val ∈ s := by
    simp [normal, i.isLt]
  apply congrArg (fun P : (Fin n → ℝ) → Prop => TopCat.of {x // P x})
    (a₁ := fun x => (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      ∃ s ∈ t, ∀ i, x i ≠ 0 → i.val ∈ s)
    (a₂ := fun x => (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      ∃ s ∈ l, ∀ i, x i ≠ 0 → i.val ∈ s)
  funext x
  apply propext
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.mem_filter.mp hs).2)
    exact ⟨u, hu, fun i hi => (mem u i).mp (hx i hi)⟩
  · rintro ⟨u, hu, hx⟩
    refine ⟨normal u, List.mem_filter.mpr ⟨List.mem_sublists'.mpr List.filter_sublist,
      decide_eq_true (List.mem_map.mpr ⟨u, hu, rfl⟩)⟩, fun i hi => (mem u i).mpr (hx i hi)⟩

lemma compact_realization (w : TriangulationCode) : CompactSpace (Realization w) := by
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

/-- A total computable test can be searched along a computably varying
finite list even when the test itself need not be primitive recursive. -/
lemma search {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {l : α → List β} {p : α × β → Bool} (hl : Computable l) (hp : Computable p) :
    ∃ f : α → Bool, Computable f ∧ ∀ a, f a = true ↔ ∃ y ∈ l a, p (a, y) = true := by
  let scan := fun (a : α) (n : ℕ) =>
    Nat.rec (motive := fun _ => Bool) false (fun i v => v || p (a, (l a).getD i default)) n
  have step : Computable₂ (fun (a : α) (z : ℕ × Bool) =>
      z.2 || p (a, (l a).getD z.1 default)) :=
    Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hp.comp (Computable.fst.pair ((Primrec.list_getD default).to_comp.comp
        (hl.comp Computable.fst) (Computable.fst.comp Computable.snd))))
  refine ⟨fun a => scan a (l a).length,
    Computable.nat_rec (Primrec.list_length.to_comp.comp hl) (Computable.const false) step, ?_⟩
  intro a
  have spec (n : ℕ) : scan a n = true ↔ ∃ i < n, p (a, (l a).getD i default) = true := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      change (scan a n || p (a, (l a).getD n default)) = true ↔ _
      rw [Bool.or_eq_true, ih]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨n, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact Or.inl ⟨i, hlt, h⟩
        · exact Or.inr h
  rw [spec]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨(l a).getD i default, by simp [List.getD, hi], h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨i, hi, by simpa [List.getD, hi] using h⟩

/-- A primitive recursive catalogue which is exhaustive up to equality
of the realized topological spaces. -/
lemma catalogue :
    ∃ L : ℕ → List TriangulationCode, Primrec L ∧
      ∀ b w, w.1 ≤ b → ∃ v ∈ L b, realizedSpace v = realizedSpace w := by
  let row (n : ℕ) := (List.range n).sublists'.sublists'.map (Prod.mk n)
  have hrow : Primrec row := by
    have h : Primrec₂ (fun (n : ℕ) (t : List (List ℕ)) => (n, t)) := Primrec.id
    exact Primrec.list_map
      (sublists_computable.comp (sublists_computable.comp Primrec.list_range)) h
  have step : Primrec₂ (fun (_ : ℕ) (n : ℕ) => row n) := hrow.comp Primrec.snd
  refine ⟨fun b => (List.range (b + 1)).flatMap row,
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ) step, ?_⟩
  rintro b ⟨n, l⟩ (hn : n ≤ b)
  obtain ⟨t, ht, he⟩ := representative n l
  exact ⟨(n, t), List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn),
    List.mem_map.mpr ⟨t, ht, rfl⟩⟩, he⟩

lemma correct (R : Type) [CommRing R] (c : TriangulationCode) (b : ℕ)
    (L : List TriangulationCode)
    (hex : ∀ w : TriangulationCode, w.1 ≤ b →
      ∃ v ∈ L, realizedSpace v = realizedSpace w)
    (hbound : BoundsHomologyBall R (realizedSpace c) →
      ∃ w : TriangulationCode, w.1 ≤ b ∧ HasHomology R (realizedSpace w) {0} ∧
        ∃ atlas : ChartedSpace (EuclideanHalfSpace 4) (realizedSpace w),
          letI := atlas
          IsManifold (𝓡∂ 4) ∞ (realizedSpace w) ∧
          Nonempty (↥((𝓡∂ 4).boundary (realizedSpace w)) ≃ₜ realizedSpace c)) :
    (∃ v ∈ L, HasHomology R (realizedSpace v) {0} ∧
        ∃ atlas : ChartedSpace (EuclideanHalfSpace 4) (realizedSpace v),
          letI := atlas
          IsManifold (𝓡∂ 4) ∞ (realizedSpace v) ∧
          Nonempty (↥((𝓡∂ 4).boundary (realizedSpace v)) ≃ₜ realizedSpace c)) ↔
      BoundsHomologyBall R (realizedSpace c) := by
  constructor
  · rintro ⟨v, -, hhom, atlas, hm, he⟩
    refine ⟨realizedSpace v, atlas, ?_, ?_, compact_realization v, hm, hhom, he⟩
    · change T2Space (Realization v)
      infer_instance
    · change SecondCountableTopology (Realization v)
      infer_instance
  · intro h
    obtain ⟨w, hw, hfill⟩ := hbound h
    obtain ⟨v, hv, he⟩ := hex w hw
    refine ⟨v, hv, ?_⟩
    let good := fun W : TopCat => HasHomology R W {0} ∧
      ∃ atlas : ChartedSpace (EuclideanHalfSpace 4) W,
        letI := atlas
        IsManifold (𝓡∂ 4) ∞ W ∧ Nonempty (↥((𝓡∂ 4).boundary W) ≃ₜ realizedSpace c)
    exact (congrArg good he).mpr hfill

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_which_homology_3_spheres_bound_homology_4_balls.main := by
  rintro ⟨b, hb, bz, bq⟩ ⟨geom, hg, hgeom⟩ ⟨ac, ha, az, aq⟩
  obtain ⟨L, hL, hex⟩ := catalogue
  have hl : Computable (fun x : Bool × TriangulationCode => L (b x.2.1)) :=
    hL.to_comp.comp (hb.comp (Computable.fst.comp Computable.snd))
  have hp : Computable (fun x : (Bool × TriangulationCode) × TriangulationCode =>
      ac (x.1.1, x.2) && geom (x.2, x.1.2)) :=
    Primrec.and.to_comp.comp
      (ha.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (hg.comp (Computable.snd.pair (Computable.snd.comp Computable.fst)))
  obtain ⟨f, hf, spec⟩ := search hl hp
  refine ⟨fun x => f x = true, ComputablePred.computable_iff.mpr ⟨f, hf, rfl⟩, ?_, ?_⟩
  · intro c hc
    change f (false, c) = true ↔ _
    rw [spec, ← correct ℤ c (b c.1) _ (hex _) (bz c hc)]
    simp only [Bool.and_eq_true, az, fun w => hgeom w c (Or.inl hc)]
  · intro c hc
    change f (true, c) = true ↔ _
    rw [spec, ← correct ℚ c (b c.1) _ (hex _) (bq c hc)]
    simp only [Bool.and_eq_true, aq, fun w => hgeom w c (Or.inr hc)]

end OMA.R_opg_which_homology_3_spheres_bound_homology_4_balls_R1
