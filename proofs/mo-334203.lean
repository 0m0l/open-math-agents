import OMAStatements.S_mo_334203
namespace Mathoverflow334203
open MeasureTheory ProbabilityTheory

abbrev Vertex : Type := ℤ × ℤ

abbrev Edge : Type := Vertex × Bool

abbrev Configuration : Type := Edge → Bool

def step (vertical : Bool) : Vertex := if vertical then (0, 1) else (1, 0)

def shift (z : Vertex) (ω : Configuration) : Configuration :=
  fun e ↦ ω (e.1 + z, e.2)

def IsErgodicLaw (μ : Measure Configuration) : Prop :=
  (∀ z : Vertex, MeasurePreserving (shift z) μ μ) ∧
    ∀ A : Set Configuration, MeasurableSet A →
      (∀ z : Vertex, shift z ⁻¹' A = A) → μ A = 0 ∨ μ A = 1

noncomputable def bondLaw (p : Set.Icc (0 : ℝ) 1) : Measure Configuration :=
  Measure.infinitePi (fun _ : Edge ↦ bernoulliMeasure true false p)

noncomputable def anisoBondLaw (ph pv : Set.Icc (0 : ℝ) 1) : Measure Configuration :=
  Measure.infinitePi (fun e : Edge ↦ bernoulliMeasure true false (if e.2 then pv else ph))

noncomputable def productBondLaw (r : Edge → Set.Icc (0 : ℝ) 1) : Measure Configuration :=
  Measure.infinitePi (fun e : Edge ↦ bernoulliMeasure true false (r e))

def unitFlip (p : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - (p : ℝ), ⟨sub_nonneg.2 p.2.2, sub_le_self 1 p.2.1⟩⟩

def openAdj (ω : Configuration) (x y : Vertex) : Prop :=
  ∃ e : Edge, ω e = true ∧
    ((x = e.1 ∧ y = e.1 + step e.2) ∨ (y = e.1 ∧ x = e.1 + step e.2))

def openAdjIn (S : Set Vertex) (ω : Configuration) (x y : Vertex) : Prop :=
  x ∈ S ∧ y ∈ S ∧ openAdj ω x y

def openCluster (ω : Configuration) (v : Vertex) : Set Vertex :=
  {w : Vertex | Relation.ReflTransGen (openAdj ω) v w}

def survives (deleted openEdges : Configuration) (x y : Vertex) : Prop :=
  ∃ e : Edge, openEdges e = true ∧ deleted e = false ∧
    ((x = e.1 ∧ y = e.1 + step e.2) ∨ (y = e.1 ∧ x = e.1 + step e.2))

def survivingCluster (deleted openEdges : Configuration) (v : Vertex) : Set Vertex :=
  {w : Vertex | Relation.ReflTransGen (survives deleted openEdges) v w}

def boxSet (n : ℕ) : Set Vertex :=
  {v : Vertex | v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n}

def boxBoundary (n : ℕ) : Set Vertex :=
  {v : Vertex | max v.1.natAbs v.2.natAbs = n}

def rectSet (a b c d : ℤ) : Set Vertex :=
  {v : Vertex | a ≤ v.1 ∧ v.1 ≤ b ∧ c ≤ v.2 ∧ v.2 ≤ d}

def HorizCrossRect (ω : Configuration) (a b c d : ℤ) : Prop :=
  ∃ x y : Vertex, x ∈ rectSet a b c d ∧ y ∈ rectSet a b c d ∧ x.1 = a ∧ y.1 = b ∧
    Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω) x y

def VertCrossRect (ω : Configuration) (a b c d : ℤ) : Prop :=
  ∃ x y : Vertex, x ∈ rectSet a b c d ∧ y ∈ rectSet a b c d ∧ x.2 = c ∧ y.2 = d ∧
    Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω) x y

def HorizCross (ω : Configuration) (L W : ℕ) : Prop :=
  HorizCrossRect ω 0 (L : ℤ) 0 (W : ℤ)

def VertCross (ω : Configuration) (L W : ℕ) : Prop :=
  VertCrossRect ω 0 (L : ℤ) 0 (W : ℤ)

def dualEdge (e : Edge) : Edge :=
  if e.2 then ((e.1.1, e.1.2 + 1), false) else ((e.1.1 + 1, e.1.2), true)

def dualConfig (ω : Configuration) : Configuration :=
  fun e ↦ !(ω (dualEdge e))

def diamondExt (n : ℕ) : Set Vertex :=
  {v : Vertex | n ≤ v.1.natAbs + v.2.natAbs}

def diamondSide (n : ℕ) (s : Fin 4) : Set Vertex :=
  {v : Vertex | v.1.natAbs + v.2.natAbs = n ∧
    (s.1 = 0 ∧ 0 ≤ v.1 ∧ 0 ≤ v.2 ∨
     s.1 = 1 ∧ v.1 ≤ 0 ∧ 0 ≤ v.2 ∨
     s.1 = 2 ∧ v.1 ≤ 0 ∧ v.2 ≤ 0 ∨
     s.1 = 3 ∧ 0 ≤ v.1 ∧ v.2 ≤ 0)}

def dualL1Norm2 (v : Vertex) : ℕ :=
  (2 * v.1 + 1).natAbs + (2 * v.2 + 1).natAbs

def dualDiamondExtAdj (n : ℕ) (ω : Configuration) (x y : Vertex) : Prop :=
  2 * n ≤ dualL1Norm2 x ∧ 2 * n ≤ dualL1Norm2 y ∧
    (2 * n < dualL1Norm2 x ∨ 2 * n < dualL1Norm2 y) ∧ openAdj (dualConfig ω) x y

def dualDiamondSide (n : ℕ) (s : Fin 4) : Set Vertex :=
  {v : Vertex | dualL1Norm2 v = 2 * n ∧
    (s.1 = 0 ∧ 0 ≤ v.1 ∧ 0 ≤ v.2 ∨
     s.1 = 1 ∧ v.1 < 0 ∧ 0 ≤ v.2 ∨
     s.1 = 2 ∧ v.1 < 0 ∧ v.2 < 0 ∨
     s.1 = 3 ∧ 0 ≤ v.1 ∧ v.2 < 0)}

def IsIncreasingEvent (A : Set Configuration) : Prop :=
  ∀ ω₁ ω₂ : Configuration, (∀ e : Edge, ω₁ e = true → ω₂ e = true) → ω₁ ∈ A → ω₂ ∈ A

def isHighwayVertex (M W : ℕ) (v : Vertex) : Bool :=
  if v.1.emod (M : ℤ) < (W : ℤ) ∨ v.2.emod (M : ℤ) < (W : ℤ) then true else false

def isHighwayEdge (M W : ℕ) (e : Edge) : Bool :=
  isHighwayVertex M W e.1 && isHighwayVertex M W (e.1 + step e.2)

def highwayDeletion (M W : ℕ) : Configuration :=
  fun e ↦ !(isHighwayEdge M W e)

noncomputable def highwayRetentionDensity (M W : ℕ) : ℝ :=
  (2 * (M : ℝ) * (W : ℝ) - (M : ℝ) - (W : ℝ) ^ 2 + (W : ℝ)) / (M : ℝ) ^ 2

def fermatNumber (a : ℕ) : ℕ :=
  2 ^ (2 ^ a) + 1

def EdgeIncident (e : Edge) (v : Vertex) : Prop :=
  v = e.1 ∨ v = e.1 + step e.2

def EdgesShareVertex (e f : Edge) : Prop :=
  ∃ v : Vertex, EdgeIncident e v ∧ EdgeIncident f v

def DependsOn (F : Finset Edge) (A : Set Configuration) : Prop :=
  MeasurableSet A ∧
    ∀ ω₁ ω₂ : Configuration, (∀ e ∈ F, ω₁ e = ω₂ e) → (ω₁ ∈ A ↔ ω₂ ∈ A)

private def s1_inc (e : Edge) (v : Vertex) : Bool :=
  if v = e.1 ∨ v = e.1 + step e.2 then true else false

private theorem s1_iif (e : Edge) (v : Vertex) :
    s1_inc e v = true ↔ v = e.1 ∨ v = e.1 + step e.2 := by simp [s1_inc]

private theorem s1_ene (e : Edge) : e.1 ≠ e.1 + step e.2 := by
  rcases e with ⟨⟨_, _⟩, _ | _⟩ <;> simp [step]

private def s1_inv (e : Edge) : Edge :=
  if e.2 then ((e.1.1 - 1, e.1.2), false) else ((e.1.1, e.1.2 - 1), true)

private theorem s1_dinv :
    Function.LeftInverse s1_inv dualEdge ∧ Function.RightInverse s1_inv dualEdge :=
  ⟨by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp [s1_inv, dualEdge],
   by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp [s1_inv, dualEdge]⟩

private def s1_plaq (v : Vertex) : Finset Edge :=
  {((v.1 - 1, v.2 - 1), false), ((v.1 - 1, v.2), false),
   ((v.1 - 1, v.2 - 1), true), ((v.1, v.2 - 1), true)}

private theorem s1_mpl (v : Vertex) (d : Edge) :
    d ∈ s1_plaq v ↔ s1_inc (dualEdge d) v = true := by
  rcases v with ⟨_, _⟩; rcases d with ⟨⟨_, _⟩, _ | _⟩ <;> simp [s1_plaq, dualEdge, s1_inc, step] <;>
    omega

private theorem s1_sdm {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have := Finset.card_sdiff_add_card_inter A B; have h := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h; omega

private theorem s1_fsd {α : Type*} [DecidableEq α] (A B : Finset α) (p : α → Prop)
    [DecidablePred p] : (symmDiff A B).filter p = symmDiff (A.filter p) (B.filter p) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto

private theorem s1_isd {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) :
    insert a s = symmDiff {a} s := by
  ext x; by_cases h : x = a <;> simp [Finset.mem_symmDiff, h, ha]

private theorem s1_ssd {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    A \ B = symmDiff B A := by
  ext x; by_cases hx : x ∈ B <;> simp [Finset.mem_symmDiff, hx, show x ∈ B → x ∈ A from @h x]

private theorem s1_sm {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ a ∈ s, f a % 2 = g a % 2) : (∑ a ∈ s, f a) % 2 = (∑ a ∈ s, g a) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, ← Finset.sum_nat_mod]

private def s1_cyc (C : Finset Edge) : Prop := ∀ v : Vertex, (C.filter (s1_inc · v)).card % 2 = 0

private theorem s1_cyc_sd {A B : Finset Edge} (hA : s1_cyc A) (hB : s1_cyc B) :
    s1_cyc (symmDiff A B) := fun v ↦ by rw [s1_fsd, s1_sdm]; have := hA v; have := hB v; omega

private def s1_bdry (S : Finset Vertex) : Finset Edge := (S.biUnion s1_plaq).filter fun d ↦
  ¬ ((dualEdge d).1 ∈ S ↔ (dualEdge d).1 + step (dualEdge d).2 ∈ S)

private theorem s1_mbd (S : Finset Vertex) (d : Edge) :
    d ∈ s1_bdry S ↔ ¬ ((dualEdge d).1 ∈ S ↔ (dualEdge d).1 + step (dualEdge d).2 ∈ S) := by
  simp only [s1_bdry, Finset.mem_filter, Finset.mem_biUnion, s1_mpl, s1_iif]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨if h1 : (dualEdge d).1 ∈ S then ⟨_, h1, Or.inl rfl⟩
    else ⟨_, by tauto, Or.inr rfl⟩, h⟩⟩

private theorem s1_bins {v : Vertex} {S : Finset Vertex} (hv : v ∉ S) :
    s1_bdry (insert v S) = symmDiff (s1_plaq v) (s1_bdry S) := by
  ext d; simp only [Finset.mem_symmDiff, s1_mbd, s1_mpl, s1_iif, Finset.mem_insert]
  have := s1_ene (dualEdge d); by_cases ha : v = (dualEdge d).1
  · subst ha; tauto
  · by_cases hb : v = (dualEdge d).1 + step (dualEdge d).2
    · subst hb; tauto
    · tauto

private theorem s1_cbd (S : Finset Vertex) : s1_cyc (s1_bdry S) := by
  induction S using Finset.induction_on with
  | empty => intro; simp [s1_bdry]
  | @insert v S hv ih =>
    rw [s1_bins hv]; refine s1_cyc_sd (fun ⟨_, _⟩ ↦ ?_) ih
    rcases v with ⟨_, _⟩; rw [Finset.card_filter]; unfold s1_plaq
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    simp only [s1_inc, step, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero,
      Prod.mk.injEq, ite_eq_left_iff, imp_false, not_not]; split_ifs <;> omega

private def s1_pair (C D : Finset Edge) : ℕ := (D.filter (dualEdge · ∈ C)).card % 2

private theorem s1_psR (C D₁ D₂ : Finset Edge) :
    s1_pair C (symmDiff D₁ D₂) = (s1_pair C D₁ + s1_pair C D₂) % 2 := by
  simp only [s1_pair, s1_fsd, s1_sdm, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem s1_psL (C₁ C₂ D : Finset Edge) :
    s1_pair (symmDiff C₁ C₂) D = (s1_pair C₁ D + s1_pair C₂ D) % 2 := by
  rw [s1_pair, show D.filter (dualEdge · ∈ symmDiff C₁ C₂) =
      symmDiff (D.filter (dualEdge · ∈ C₁)) (D.filter (dualEdge · ∈ C₂)) by
    ext; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto, s1_sdm]
  simp only [s1_pair, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem s1_pz {C D : Finset Edge} (h : ∀ d ∈ D, dualEdge d ∉ C) : s1_pair C D = 0 := by
  simp [s1_pair, Finset.filter_false_of_mem h]

private def s1_ray (D : Finset Edge) (v : Vertex) : Finset Edge :=
  D.filter fun d ↦ d.2 = true ∧ d.1.2 = v.2 - 1 ∧ d.1.1 < v.1

private theorem s1_rh (D : Finset Edge) (x y : ℤ) : (s1_ray D (x + 1, y)).card =
    (s1_ray D (x, y)).card + if ((x, y - 1), true) ∈ D then 1 else 0 := by
  rw [s1_ray, s1_ray, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_ite_eq' D ((x, y - 1), true) fun _ ↦ 1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨⟨_, _⟩, q⟩ _ ↦ ?_
  cases q <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, true_and,
    false_and, and_false]
  · rfl
  · split_ifs <;> omega

private theorem s1_rv {D : Finset Edge} (hD : s1_cyc D) (x y : ℤ) : ((s1_ray D (x, y)).card +
    (s1_ray D (x, y + 1)).card + if ((x - 1, y), false) ∈ D then 1 else 0) % 2 = 0 := by
  let U := (D.biUnion fun d ↦ ({d.1, d.1 + step d.2} : Finset Vertex)).filter
    fun u ↦ u.2 = y ∧ u.1 < x
  have hl : (∑ u ∈ U, (D.filter (s1_inc · u)).card) % 2 = 0 := by
    rw [s1_sm U _ (fun _ ↦ 0) fun u _ ↦ hD u]; simp
  simp_rw [Finset.card_filter] at hl; rw [Finset.sum_comm] at hl
  let g (d : Edge) : ℕ := (if d.2 = true ∧ d.1.2 = y - 1 ∧ d.1.1 < x then 1 else 0) +
    (if d.2 = true ∧ d.1.2 = y ∧ d.1.1 < x then 1 else 0) +
    if d = ((x - 1, y), false) then 1 else 0
  rw [s1_sm D _ g fun d hd ↦ by
    rw [← Finset.card_filter, show U.filter (s1_inc d ·) =
        ({d.1, d.1 + step d.2} : Finset Vertex).filter fun u ↦ u.2 = y ∧ u.1 < x by
      ext u; simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton, s1_iif]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨⟨d, hd, h2⟩, h1⟩, h2⟩⟩,
      Finset.card_filter, Finset.sum_pair (s1_ene d)]
    rcases d with ⟨⟨_, _⟩, _ | _⟩ <;> simp only [g, step, Bool.false_eq_true, ↓reduceIte,
      Prod.mk_add_mk, add_zero, false_and, true_and, Prod.mk.injEq, and_true, reduceCtorEq,
      and_false] <;> split_ifs <;> omega,
    show ∑ d ∈ D, g d = (s1_ray D (x, y)).card + (s1_ray D (x, y + 1)).card +
        if ((x - 1, y), false) ∈ D then 1 else 0 by
      simp only [g, Finset.sum_add_distrib, Finset.sum_ite_eq' D ((x - 1, y), false) fun _ ↦ 1,
        ← Finset.card_filter]; simp only [s1_ray, add_sub_cancel_right]] at hl
  exact hl

private theorem s1_ins {D : Finset Edge} (hD : s1_cyc D) :
    ∃ S : Finset Vertex, (∀ v, v ∈ S ↔ (s1_ray D v).card % 2 = 1) ∧ D = s1_bdry S := by
  let B : ℕ := D.sup (fun d ↦ max d.1.1.natAbs d.1.2.natAbs) + 1
  have hB : ∀ d ∈ D, d.1.1.natAbs < B ∧ d.1.2.natAbs < B := fun d hd ↦ by
    have := Finset.le_sup (f := fun d : Edge ↦ max d.1.1.natAbs d.1.2.natAbs) hd; omega
  have hry : ∀ x y : ℤ, B ≤ (y - 1).natAbs ∨ x ≤ -B → s1_ray D (x, y) = ∅ := fun _ _ _ ↦
    Finset.filter_false_of_mem fun d hd ⟨_, _, _⟩ ↦ by have := hB d hd; omega
  have hrf : ∀ y : ℤ, (s1_ray D (B + 1, y)).card % 2 = 0 := fun y ↦ by
    by_cases hy : y < -B
    · simp [hry _ y (Or.inl (by omega))]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = -B + k := ⟨(y + B).toNat, by omega⟩
      induction k with
      | zero => simp [hry _ (-B) (Or.inl (by omega))]
      | succ k ih =>
        have hs := s1_rv hD (B + 1) (-B + k)
        rw [add_sub_cancel_right, if_neg fun hm ↦ by
          have : (B : ℤ).natAbs < B := (hB _ hm).1; omega] at hs
        rw [show -(B : ℤ) + ((k + 1 : ℕ) : ℤ) = -B + k + 1 by omega]; omega
  let S := (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) (B + 1)).filter
    fun v ↦ (s1_ray D v).card % 2 = 1
  have hmS : ∀ v, v ∈ S ↔ (s1_ray D v).card % 2 = 1 := fun ⟨x, y⟩ ↦
    ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun ho ↦ Finset.mem_filter.2 ⟨by
      simp only [Finset.mem_product, Finset.mem_Icc]; by_contra
      rcases show (B ≤ (y - 1).natAbs ∨ x ≤ -B) ∨ B < x by omega with h1 | h2
      · simp [hry x y h1] at ho
      · rw [show s1_ray D (x, y) = s1_ray D (B + 1, y) by
          ext d; simp only [s1_ray, Finset.mem_filter]
          exact and_congr_right fun hd ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
            have := (hB d hd).1; omega, hrf y] at ho; omega, ho⟩⟩
  refine ⟨S, hmS, Finset.ext fun ⟨⟨i, j⟩, q⟩ ↦ ?_⟩; cases q
  · have hv := s1_rv hD (i + 1) j; rw [add_sub_cancel_right] at hv
    simp only [s1_mbd, dualEdge, step, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero,
      hmS]; by_cases hm : ((i, j), false) ∈ D <;>
      simp only [hm, ↓reduceIte, true_iff, false_iff, not_not] at hv ⊢ <;> omega
  · have hh := s1_rh D i (j + 1); rw [add_sub_cancel_right] at hh
    simp only [s1_mbd, dualEdge, step, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero,
      hmS]; by_cases hm : ((i, j), true) ∈ D <;>
      simp only [hm, ↓reduceIte, true_iff, false_iff, not_not] at hh ⊢ <;> omega

private theorem s1_mst0 {C D : Finset Edge} (hC : s1_cyc C) (hD : s1_cyc D) : s1_pair C D = 0 := by
  suffices ∀ S, s1_pair C (s1_bdry S) = 0 from let ⟨S, _, h⟩ := s1_ins hD; h ▸ this S
  intro S; induction S using Finset.induction_on with
  | empty => simp [s1_bdry, s1_pair]
  | @insert v S hv ih =>
    rw [s1_bins hv, s1_psR, show s1_pair C (s1_plaq v) = 0 by
      rw [s1_pair, ← Finset.card_image_of_injective _ s1_dinv.1.injective,
        show ((s1_plaq v).filter (dualEdge · ∈ C)).image dualEdge = C.filter (s1_inc · v) by
          ext e; simp only [Finset.mem_image, Finset.mem_filter, s1_mpl]
          exact ⟨fun ⟨_, ⟨h1, h2⟩, he⟩ ↦ he ▸ ⟨h2, h1⟩,
            fun ⟨he, hi⟩ ↦ ⟨s1_inv e, by rw [s1_dinv.2]; exact ⟨hi, he⟩, s1_dinv.2 e⟩⟩]
      exact hC v, ih]

private def s1_chn (C : Finset Edge) (x y : Vertex) : Prop :=
  ∀ v, (C.filter (s1_inc · v)).card % 2 = ((if v = x then 1 else 0) + if v = y then 1 else 0) % 2

private theorem s1_csf (C : Finset Edge) (x : Vertex) : s1_chn C x x ↔ s1_cyc C :=
  ⟨fun h v ↦ by have := h v; split_ifs at this <;> omega,
   fun h v ↦ by have := h v; split_ifs <;> omega⟩

private theorem s1_csy {C : Finset Edge} {x y : Vertex} (h : s1_chn C x y) : s1_chn C y x :=
  fun v ↦ by rw [h v, add_comm]

private theorem s1_ctr {C₁ C₂ : Finset Edge} {x y z : Vertex}
    (h₁ : s1_chn C₁ x y) (h₂ : s1_chn C₂ y z) : s1_chn (symmDiff C₁ C₂) x z :=
  fun v ↦ by rw [s1_fsd, s1_sdm]; have := h₁ v; have := h₂ v; split_ifs at * <;> omega

private theorem s1_cch {C₁ C₂ : Finset Edge} {x y : Vertex}
    (h₁ : s1_chn C₁ x y) (h₂ : s1_chn C₂ x y) : s1_cyc (symmDiff C₁ C₂) :=
  (s1_csf _ x).1 (s1_ctr h₁ (s1_csy h₂))

private theorem s1_c1 (e : Edge) : s1_chn {e} e.1 (e.1 + step e.2) := fun v ↦ by
  rw [Finset.filter_singleton]; have := s1_ene e
  by_cases h1 : v = e.1 <;> by_cases h2 : v = e.1 + step e.2 <;> simp_all [s1_inc]

private theorem s1_crt {R : Vertex → Vertex → Prop} {P : Edge → Prop}
    (hR : ∀ u v, R u v → ∃ e, P e ∧
      ((u = e.1 ∧ v = e.1 + step e.2) ∨ (v = e.1 ∧ u = e.1 + step e.2)))
    {x y : Vertex} (hxy : Relation.ReflTransGen R x y) : ∃ C, s1_chn C x y ∧ ∀ e ∈ C, P e := by
  induction hxy with
  | refl => exact ⟨∅, (s1_csf ∅ x).2 fun _ ↦ by simp, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨C₁, hC₁, hP₁⟩ := ih; obtain ⟨e, he, hend⟩ := hR b c hbc
    exact ⟨symmDiff C₁ {e}, s1_ctr hC₁ (hend.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ s1_c1 e)
      fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ s1_csy (s1_c1 e)), fun f hf ↦ (Finset.mem_symmDiff.1 hf).elim
      (fun h ↦ hP₁ f h.1) fun h ↦ Finset.mem_singleton.1 h.1 ▸ he⟩

private noncomputable def s1_seg (b : Bool) (z u₁ u₂ : ℤ) : Finset Edge :=
  (Finset.Ico (min u₁ u₂) (max u₁ u₂)).image fun t ↦ (if b then (z, t) else (t, z), b)

private noncomputable abbrev s1_hS (x₁ x₂ y : ℤ) : Finset Edge := s1_seg false y x₁ x₂

private noncomputable abbrev s1_vS (x y₁ y₂ : ℤ) : Finset Edge := s1_seg true x y₁ y₂

private theorem s1_mh (x₁ x₂ y : ℤ) (e : Edge) :
    e ∈ s1_hS x₁ x₂ y ↔ e.2 = false ∧ e.1.2 = y ∧ min x₁ x₂ ≤ e.1.1 ∧ e.1.1 < max x₁ x₂ := by
  rcases e with ⟨⟨a, _⟩, _ | _⟩
  · simp only [s1_hS, s1_seg, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_Ico,
      Prod.mk.injEq, and_true, true_and]
    exact ⟨fun ⟨_, h, ha, hb⟩ ↦ ⟨hb.symm, ha ▸ h⟩, fun ⟨hb, h⟩ ↦ ⟨a, h, rfl, hb.symm⟩⟩
  · simp [s1_hS, s1_seg]

private theorem s1_mv (x y₁ y₂ : ℤ) (e : Edge) :
    e ∈ s1_vS x y₁ y₂ ↔ e.2 = true ∧ e.1.1 = x ∧ min y₁ y₂ ≤ e.1.2 ∧ e.1.2 < max y₁ y₂ := by
  rcases e with ⟨⟨_, b⟩, _ | _⟩
  · simp [s1_vS, s1_seg]
  · simp only [s1_vS, s1_seg, ↓reduceIte, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq,
      and_true, true_and]
    exact ⟨fun ⟨_, h, ha, hb⟩ ↦ ⟨ha.symm, hb ▸ h⟩, fun ⟨ha, h⟩ ↦ ⟨b, h, ha.symm, rfl⟩⟩

private theorem s1_csg (b : Bool) (z u₁ u₂ : ℤ) : s1_chn (s1_seg b z u₁ u₂)
    (if b then (z, u₁) else (u₁, z)) (if b then (z, u₂) else (u₂, z)) := by
  have hle : ∀ a : ℤ, ∀ k : ℕ, s1_chn (s1_seg b z a (a + k))
      (if b then (z, a) else (a, z)) (if b then (z, a + k) else (a + k, z)) := fun a k ↦ by
    induction k with
    | zero =>
      rw [show s1_seg b z a (a + (0 : ℕ)) = ∅ by simp [s1_seg]]
      simpa using (s1_csf ∅ (if b then (z, a) else (a, z))).2 fun _ ↦ by simp
    | succ k ih =>
      let e : Edge := (if b then (z, a + k) else (a + k, z), b)
      have hn : e ∉ s1_seg b z a (a + k) := by cases b <;> simp [e, s1_mh, s1_mv]
      rw [show s1_seg b z a (a + ((k + 1 : ℕ) : ℤ)) = insert e (s1_seg b z a (a + k)) by
        rw [s1_seg, show Finset.Ico (min a (a + ((k + 1 : ℕ) : ℤ)))
            (max a (a + ((k + 1 : ℕ) : ℤ))) =
            insert (a + k) (Finset.Ico (min a (a + k)) (max a (a + k))) by
          ext; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.image_insert]; rfl,
        s1_isd hn, symmDiff_comm]
      exact s1_ctr ih (by
        rw [Nat.cast_succ, ← add_assoc]; cases b <;> simpa [e, step] using s1_c1 e)
  by_cases h : u₁ ≤ u₂
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, u₂ = u₁ + k := ⟨(u₂ - u₁).toNat, by omega⟩; exact hle u₁ k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, u₁ = u₂ + k := ⟨(u₁ - u₂).toNat, by omega⟩
    rw [s1_seg, min_comm, max_comm]; exact s1_csy (hle u₂ k)

private theorem s1_pss (b : Bool) (z u₁ u₂ w v₁ v₂ : ℤ) :
    s1_pair (s1_seg b z u₁ u₂) (s1_seg b w v₁ v₂) = 0 :=
  s1_pz (by rintro ⟨⟨_, _⟩, _ | _⟩ hd <;> cases b <;> simp [s1_mh, s1_mv, dualEdge] at hd ⊢)

private theorem s1_phv (x₁ x₂ y i j₁ j₂ : ℤ) : s1_pair (s1_hS x₁ x₂ y) (s1_vS i j₁ j₂) =
    if min x₁ x₂ ≤ i ∧ i < max x₁ x₂ ∧ min j₁ j₂ ≤ y - 1 ∧ y - 1 < max j₁ j₂ then 1 else 0 := by
  split_ifs with h
  · rw [s1_pair, show _ = {((i, y - 1), true)} from Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨by simp [s1_mv, h.2.2], by simp [dualEdge, s1_mh, h]⟩,
        fun ⟨⟨_, _⟩, q⟩ hm ↦ by
          cases q <;> simp only [Finset.mem_filter, s1_mv, s1_mh, dualEdge, Bool.false_eq_true,
            ↓reduceIte, Prod.mk.injEq, and_true, true_and, false_and] at hm ⊢; omega⟩]; simp
  · exact s1_pz fun ⟨⟨_, _⟩, q⟩ hd hc ↦ h (by
      cases q <;> simp only [s1_mv, s1_mh, dualEdge, Bool.false_eq_true, ↓reduceIte, true_and,
        false_and] at hd hc; omega)

private theorem s1_pvh (x y₁ y₂ i₁ i₂ j : ℤ) : s1_pair (s1_vS x y₁ y₂) (s1_hS i₁ i₂ j) =
    if min i₁ i₂ ≤ x - 1 ∧ x - 1 < max i₁ i₂ ∧ min y₁ y₂ ≤ j ∧ j < max y₁ y₂ then 1 else 0 := by
  split_ifs with h
  · rw [s1_pair, show _ = {((x - 1, j), false)} from Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨by simp [s1_mh, h], by simp [dualEdge, s1_mv, h.2.2]⟩,
        fun ⟨⟨_, _⟩, q⟩ hm ↦ by
          cases q <;> simp only [Finset.mem_filter, s1_mv, s1_mh, dualEdge, Bool.false_eq_true,
            ↓reduceIte, Prod.mk.injEq, and_true, true_and, false_and, reduceCtorEq] at hm ⊢; omega⟩]
    simp
  · exact s1_pz fun ⟨⟨_, _⟩, q⟩ hd hc ↦ h (by
      cases q <;> simp only [s1_mv, s1_mh, dualEdge, Bool.false_eq_true, ↓reduceIte, true_and,
        false_and, reduceCtorEq] at hd hc; omega)

private theorem s1_och {S : Set Vertex} {ω : Configuration} {x y : Vertex}
    (h : Relation.ReflTransGen (openAdjIn S ω) x y) :
    ∃ C, s1_chn C x y ∧ ∀ e ∈ C, ω e = true ∧ e.1 ∈ S ∧ e.1 + step e.2 ∈ S :=
  s1_crt (fun _ _ ⟨hu, hv, e, he, h⟩ ↦ ⟨e, ⟨he, h.elim (fun ⟨a, b⟩ ↦ ⟨a ▸ hu, b ▸ hv⟩)
    fun ⟨a, b⟩ ↦ ⟨a ▸ hv, b ▸ hu⟩⟩, h⟩) h

private theorem s1_tel (P : ℕ → Prop) [DecidablePred P] (L : ℕ) :
    (∑ k ∈ Finset.range L, if ¬ (P k ↔ P (k + 1)) then 1 else 0) % 2 =
      if ¬ (P 0 ↔ P L) then 1 else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    by_cases h0 : P 0 <;> by_cases h1 : P L <;> by_cases h2 : P (L + 1) <;> simp [h0, h1, h2]

private theorem s1_dvc (ω : Configuration) (L W : ℕ) (hnh : ¬ HorizCross ω L W) :
    VertCrossRect (dualConfig ω) 0 ((L : ℤ) - 1) (-1) (W : ℤ) := by
  classical
  let S := rectSet 0 (L : ℤ) 0 (W : ℤ); let Sd := rectSet 0 ((L : ℤ) - 1) (-1) (W : ℤ)
  have mb : ∀ {a b c d : ℤ} {v : Vertex}, v ∈ Finset.Icc a b ×ˢ Finset.Icc c d ↔
      v ∈ rectSet a b c d := fun {_ _ _ _} ⟨_, _⟩ ↦ by
    simp only [rectSet, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred]; tauto
  let R := (Finset.Icc 0 (L : ℤ) ×ˢ Finset.Icc 0 (W : ℤ)).filter
    fun v ↦ ∃ x ∈ S, x.1 = 0 ∧ Relation.ReflTransGen (openAdjIn S ω) x v
  have hL0 : ∀ j : ℤ, 0 ≤ j → j ≤ W → ((0 : ℤ), j) ∈ R := fun j h1 h2 ↦
    have hs : ((0 : ℤ), j) ∈ S := ⟨le_rfl, L.cast_nonneg, h1, h2⟩
    Finset.mem_filter.2 ⟨mb.2 hs, _, hs, rfl, .refl⟩
  have hR0 : ∀ j : ℤ, ((L : ℤ), j) ∉ R := fun _ hm ↦
    let ⟨hb, x, hx, h0, hp⟩ := Finset.mem_filter.1 hm; hnh ⟨x, _, hx, mb.1 hb, h0, rfl, hp⟩
  let ok (d : Edge) := d.1 ∈ Sd ∧ d.1 + step d.2 ∈ Sd ∧ (d.2 = true ∨ 0 ≤ d.1.2 ∧ d.1.2 < W)
  let D := (s1_bdry R).filter ok
  by_contra hnv
  let K := (Finset.Icc 0 ((L : ℤ) - 1) ×ˢ Finset.Icc (-1) (W : ℤ)).filter fun v ↦
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ L - 1 ∧ Relation.ReflTransGen (openAdjIn Sd (dualConfig ω)) (i, -1) v
  have hKc : ∀ d ∈ D, d.1 ∈ K ↔ d.1 + step d.2 ∈ K := fun d hd ↦ by
    obtain ⟨hd0, h1, h2, hok⟩ := Finset.mem_filter.1 hd
    have ho : dualConfig ω d = true := by
      cases hω : ω (dualEdge d)
      · simp [dualConfig, hω]
      · have hp : (dualEdge d).1 ∈ S ∧ (dualEdge d).1 + step (dualEdge d).2 ∈ S := by
          rcases d with ⟨⟨_, _⟩, _ | _⟩ <;> simp only [Sd, S, rectSet, Set.mem_ofPred, dualEdge,
            step, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero, false_or, true_or]
            at h1 h2 hok ⊢ <;> omega
        refine ((s1_mbd R d).1 hd0 ?_).elim
        simp only [R, Finset.mem_filter, mb.2 hp.1, mb.2 hp.2, true_and]
        exact ⟨fun ⟨x, hx, a, q⟩ ↦ ⟨x, hx, a, q.tail ⟨hp.1, hp.2, _, hω, Or.inl ⟨rfl, rfl⟩⟩⟩,
          fun ⟨x, hx, a, q⟩ ↦ ⟨x, hx, a, q.tail ⟨hp.2, hp.1, _, hω, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
    simp only [K, Finset.mem_filter, mb.2 h1, mb.2 h2, true_and]
    exact ⟨fun ⟨i, a, b, q⟩ ↦ ⟨i, a, b, q.tail ⟨h1, h2, d, ho, Or.inl ⟨rfl, rfl⟩⟩⟩,
      fun ⟨i, a, b, q⟩ ↦ ⟨i, a, b, q.tail ⟨h2, h1, d, ho, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
  have hev : (∑ v ∈ K, (D.filter (s1_inc · v)).card) % 2 = 0 := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm, s1_sm D _ (fun _ ↦ 0)]; · simp
    intro d hd; rw [← Finset.card_filter]; by_cases h1 : d.1 ∈ K
    · rw [show K.filter (s1_inc d ·) = {d.1, d.1 + step d.2} by
        ext v; simp only [Finset.mem_filter, s1_iif, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (· ▸ h1) (· ▸ (hKc d hd).1 h1), h⟩⟩,
        Finset.card_pair (s1_ene d)]
    · simp [Finset.filter_false_of_mem fun v hv hi ↦
        ((s1_iif d v).1 hi).elim (fun h ↦ h1 (h ▸ hv)) fun h ↦ h1 ((hKc d hd).2 (h ▸ hv))]
  rw [← Finset.sum_filter_add_sum_filter_not K (fun v ↦ v.2 = -1)] at hev
  have hint : (∑ v ∈ K.filter (fun v ↦ ¬ v.2 = -1), (D.filter (s1_inc · v)).card) % 2 = 0 := by
    rw [s1_sm _ _ (fun _ ↦ 0)]; · simp
    rintro ⟨i, j⟩ hv; obtain ⟨hvk, hjn⟩ := Finset.mem_filter.1 hv
    obtain ⟨hvb, i₀, hi0, hiL, hp⟩ := Finset.mem_filter.1 hvk; have hs := mb.1 hvb
    have : j ≠ W := fun h ↦ hnv ⟨(i₀, -1), (i, j), ⟨hi0, hiL, le_rfl, by omega⟩, hs, rfl, h, hp⟩
    simp only [rectSet, Set.mem_ofPred] at hs hjn
    rw [show D.filter (s1_inc · (i, j)) = (s1_bdry R).filter (s1_inc · (i, j)) by
      ext d; simp only [D, Finset.mem_filter]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hd0, hi⟩ ↦ ⟨⟨hd0, ?_⟩, hi⟩⟩
      have df := (s1_mbd R d).1 hd0
      dsimp only [ok, Sd]; rcases d with ⟨⟨a, _⟩, _ | _⟩ <;>
        simp only [s1_iif, rectSet, Set.mem_ofPred, step,
        Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero, Prod.mk.injEq, false_or, true_or,
        and_true] at hi ⊢
      · simp only [dualEdge, step, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero] at df
        by_cases hL : a + 1 = L
        · exact (df (by simp [hL, hR0])).elim
        · by_cases h0 : a + 1 = 0
          · rw [h0] at df; exact (df ⟨fun _ ↦ hL0 _ (by omega) (by omega),
              fun _ ↦ hL0 _ (by omega) (by omega)⟩).elim
          · omega
      · omega]; exact s1_cbd R (i, j)
  have hbot : (∑ v ∈ K.filter (fun v ↦ v.2 = -1), (D.filter (s1_inc · v)).card) % 2 = 1 := by
    rw [show K.filter (fun v ↦ v.2 = -1) = (Finset.range L).image fun k : ℕ ↦ ((k : ℤ), (-1 : ℤ)) by
      ext ⟨i, j⟩; simp only [K, Finset.mem_filter, mb, Sd, rectSet, Set.mem_ofPred,
        Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hs, _⟩, hj⟩ ↦ ⟨i.toNat, by omega, by omega, hj.symm⟩, fun ⟨k, _, hi, hj⟩ ↦
        hi ▸ hj ▸ ⟨⟨⟨by omega, by omega, le_rfl, by omega⟩, k, by omega, by omega, .refl⟩, rfl⟩⟩,
      Finset.sum_image fun _ _ _ _ h ↦ by simpa using h,
      show (∑ k ∈ Finset.range L, (D.filter (s1_inc · ((k : ℤ), -1))).card) =
          ∑ k ∈ Finset.range L,
            if ¬ ((((k : ℤ), (0 : ℤ)) ∈ R) ↔ ((((k + 1 : ℕ) : ℤ), 0) ∈ R)) then 1 else 0 from
        Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        have sb : ∀ d ∈ D, s1_inc d ((k : ℤ), -1) = true → d = (((k : ℤ), -1), true) := by
          rintro ⟨⟨_, _⟩, _ | _⟩ hd hi <;> have ho := (Finset.mem_filter.1 hd).2 <;>
            simp only [ok, Sd, rectSet, Set.mem_ofPred, s1_iif, step, Bool.false_eq_true,
              ↓reduceIte, Prod.mk_add_mk, add_zero, Prod.mk.injEq, false_or, true_or,
              and_true] at ho hi ⊢ <;> omega
        have me : (((k : ℤ), -1), true) ∈ D ↔
            ¬ ((((k : ℤ), (0 : ℤ)) ∈ R) ↔ ((((k + 1 : ℕ) : ℤ), 0) ∈ R)) := by
          simp only [D, Finset.mem_filter, s1_mbd, dualEdge, step, Bool.false_eq_true, ↓reduceIte,
            neg_add_cancel, Prod.mk_add_mk, add_zero, ok, Sd, rectSet, Set.mem_ofPred, true_or,
            Nat.cast_add, Nat.cast_one, and_iff_left_iff_imp]
          intro; exact ⟨⟨by omega, by omega, le_rfl, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩, trivial⟩
        by_cases hm : (((k : ℤ), -1), true) ∈ D
        · rw [Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hm, by simp [s1_inc]⟩,
            fun d h ↦ sb d (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2⟩,
            Finset.card_singleton, if_pos (me.1 hm)]
        · rw [Finset.filter_false_of_mem fun d hd hi ↦ hm (sb d hd hi ▸ hd), Finset.card_empty,
            if_neg (mt me.2 hm)],
      s1_tel (fun k : ℕ ↦ (((k : ℤ), (0 : ℤ)) ∈ R)) L,
      if_pos fun h ↦ hR0 0 (h.1 (hL0 0 le_rfl W.cast_nonneg))]
  omega

private theorem horizCross_iff_not_dual_vertCross (ω : Configuration) {L : ℕ} (hL : 1 ≤ L) (W : ℕ) :
    HorizCross ω L W ↔ ¬ VertCrossRect (dualConfig ω) 0 ((L : ℤ) - 1) (-1) (W : ℤ) := by
  let _ := hL
  refine ⟨fun ⟨xh, yh, hxh, hyh, hxa, hyb, hph⟩ ⟨xd, yd, hxd, hyd, hxc, hyd', hpd⟩ ↦ ?_,
    fun hnv ↦ by_contra fun hnh ↦ hnv (s1_dvc ω L W hnh)⟩
  obtain ⟨Ch, hCh, hChP⟩ := s1_och hph; obtain ⟨Cv, hCv, hCvP⟩ := s1_och hpd
  simp only [rectSet, Set.mem_ofPred] at hxh hyh hxd hyd
  rw [show xh = (0, xh.2) from Prod.ext hxa rfl,
    show yh = ((L : ℤ), yh.2) from Prod.ext hyb rfl] at hCh
  rw [show xd = (xd.1, -1) from Prod.ext rfl hxc,
    show yd = (yd.1, (W : ℤ)) from Prod.ext rfl hyd'] at hCv
  let Ce := symmDiff (s1_vS 0 xh.2 (-3)) (symmDiff (s1_hS 0 L (-3)) (s1_vS L (-3) yh.2))
  let D1 := s1_vS xd.1 (-1) (-4); let D2 := s1_hS xd.1 (L + 2) (-4)
  let D3 := s1_vS (L + 2) (-4) W; let D4 := s1_hS (L + 2) yd.1 W
  let De := symmDiff D1 (symmDiff D2 (symmDiff D3 D4))
  have hp := s1_mst0 (s1_cch (C₂ := Ce) hCh (s1_ctr (s1_csg true _ _ _)
      (s1_ctr (s1_csg false _ _ _) (s1_csg true _ _ _))))
    (s1_cch (C₂ := De) hCv (s1_ctr (s1_csg true _ _ _) (s1_ctr (s1_csg false _ _ _)
      (s1_ctr (s1_csg true _ _ _) (s1_csg false _ _ _)))))
  have h0 : s1_pair Ch Cv = 0 := s1_pz fun d hd hc ↦ by
    have h1 := (hChP _ hc).1; have h2 := (hCvP d hd).1; simp [dualConfig, h1] at h2
  have hei : s1_pair Ce Cv = 0 := s1_pz fun f hf hc ↦ by
    obtain ⟨_, h1, h2⟩ := hCvP f hf
    have hm : dualEdge f ∈ s1_vS 0 xh.2 (-3) ∨ dualEdge f ∈ s1_hS 0 L (-3) ∨
        dualEdge f ∈ s1_vS L (-3) yh.2 := by simp only [Ce, Finset.mem_symmDiff] at hc; tauto
    rcases f with ⟨⟨_, _⟩, _ | _⟩ <;> simp only [rectSet, Set.mem_ofPred, dualEdge, step,
      Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero, s1_mv, s1_mh, reduceCtorEq,
      false_and, true_and, false_or, or_false] at h1 h2 hm <;> omega
  have hie : s1_pair Ch De = 0 := s1_pz fun f hf hc ↦ by
    obtain ⟨_, h1, h2⟩ := hChP _ hc
    have hm : f ∈ D1 ∨ f ∈ D2 ∨ f ∈ D3 ∨ f ∈ D4 := by
      simp only [De, Finset.mem_symmDiff] at hf; tauto
    rcases f with ⟨⟨_, _⟩, _ | _⟩ <;> simp only [D1, D2, D3, D4, rectSet, Set.mem_ofPred, dualEdge,
      step, Bool.false_eq_true, ↓reduceIte, s1_mv, s1_mh, reduceCtorEq, Prod.mk_add_mk, add_zero,
      false_and, true_and, false_or, or_false] at h1 h2 hm <;> omega
  have hee : s1_pair Ce De = 1 := by
    simp only [Ce, De, D1, D2, D3, D4, s1_psL, s1_psR, s1_pss]
    rw [s1_pvh, if_neg (by omega), s1_pvh, if_neg (by omega), s1_phv, if_pos (by omega),
      s1_phv, if_neg (by omega), s1_pvh, if_neg (by omega), s1_pvh, if_neg (by omega)]
  rw [s1_psL, s1_psR, h0, hie, s1_psR, hei, hee] at hp; omega

private theorem horizCrossRect_vertCrossRect_meet {ω₁ ω₂ : Configuration} {a b c d : ℤ}
    (hab : a ≤ b) (hcd : c ≤ d) {xh yh xv yv : Vertex}
    (hxh : xh ∈ rectSet a b c d) (hyh : yh ∈ rectSet a b c d) (hxha : xh.1 = a) (hyhb : yh.1 = b)
    (hph : Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω₁) xh yh)
    (hxv : xv ∈ rectSet a b c d) (hyv : yv ∈ rectSet a b c d) (hxvc : xv.2 = c) (hyvd : yv.2 = d)
    (hpv : Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω₂) xv yv) :
    ∃ z ∈ rectSet a b c d,
      Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω₁) xh z ∧
      Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω₂) xv z := by
  classical
  by_contra hno; let R := rectSet a b c d; let L := (b - a + 2).toNat; let W := (d - c).toNat
  let tr (v : Vertex) : Vertex := (v.1 - a + 1, v.2 - c)
  have ts : ∀ v q, tr (v + step q) = tr v + step q := fun ⟨_, _⟩ q ↦ by
    cases q <;> simp only [tr, step, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk,
      Prod.mk.injEq] <;> omega
  let P (u : Vertex) := u = (0, xh.2 - c) ∨ u = ((L : ℤ), yh.2 - c) ∨
    ∃ v ∈ R, tr v = u ∧ Relation.ReflTransGen (openAdjIn R ω₁) xh v
  let ω : Configuration := fun e ↦ if P e.1 ∧ P (e.1 + step e.2) then true else false
  let Sp := rectSet 0 (L : ℤ) 0 (W : ℤ); let Sd := rectSet 0 ((L : ℤ) - 1) (-1) (W : ℤ)
  have tR : ∀ {v}, v ∈ R → tr v ∈ Sp ∧ tr v ∈ Sd := fun h ↦ by
    simp only [R, Sp, Sd, tr, rectSet, Set.mem_ofPred, L, W] at h ⊢; omega
  have mH : ∀ {v}, Relation.ReflTransGen (openAdjIn R ω₁) xh v →
      Relation.ReflTransGen (openAdjIn Sp ω) (tr xh) (tr v) := fun hp ↦ by
    induction hp with
    | refl => exact .refl
    | @tail u w xu uw ih =>
      have wP : P (tr w) := Or.inr (Or.inr ⟨w, uw.2.1, rfl, xu.tail uw⟩)
      obtain ⟨hu, hw, e, _, h⟩ := uw; have uP : P (tr u) := Or.inr (Or.inr ⟨u, hu, rfl, xu⟩)
      refine ih.tail ⟨(tR hu).1, (tR hw).1, (tr e.1, e.2), ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ts] at *
      · exact ⟨if_pos ⟨uP, wP⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨if_pos ⟨wP, uP⟩, Or.inr ⟨rfl, rfl⟩⟩
  have dO : ∀ f : Edge, ∀ {v}, v ∈ R → Relation.ReflTransGen (openAdjIn R ω₂) xv v →
      f.1 + step f.2 = tr v → dualConfig ω f = true := fun f v hv hr hf ↦ by
    have df : (dualEdge f).1 = f.1 + step f.2 := by
      rcases f with ⟨⟨_, _⟩, _ | _⟩ <;> simp [dualEdge, step]
    simp only [dualConfig, ω, df, hf, Bool.not_eq_true', ite_eq_right_iff]
    rintro ⟨h | h | ⟨w, _, tw, rw'⟩, _⟩
    · simp only [R, tr, rectSet, Set.mem_ofPred, Prod.mk.injEq] at hv h; omega
    · simp only [R, tr, rectSet, Set.mem_ofPred, Prod.mk.injEq, L] at hv h; omega
    · obtain rfl : w = v := by simp only [tr, Prod.mk.injEq] at tw; ext <;> omega
      exact (hno ⟨w, hv, rw', hr⟩).elim
  have mV : ∀ {v}, Relation.ReflTransGen (openAdjIn R ω₂) xv v →
      Relation.ReflTransGen (openAdjIn Sd (dualConfig ω)) (tr xv) (tr v) := fun hp ↦ by
    induction hp with
    | refl => exact .refl
    | @tail u w xu uw ih =>
      have xw := xu.tail uw; obtain ⟨hu, hw, e, _, h⟩ := uw
      refine ih.tail ⟨(tR hu).2, (tR hw).2, (tr e.1, e.2), ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨dO _ hw xw (ts _ _).symm, Or.inl ⟨rfl, ts _ _⟩⟩
      · exact ⟨dO _ hu xu (ts _ _).symm, Or.inr ⟨rfl, ts _ _⟩⟩
  have h0 : ((0 : ℤ), xh.2 - c) ∈ Sp := by
    simp only [Sp, rectSet, Set.mem_ofPred, L, W] at hxh ⊢; omega
  have hL : ((L : ℤ), yh.2 - c) ∈ Sp := by
    simp only [Sp, rectSet, Set.mem_ofPred, L, W] at hyh ⊢; omega
  have hb : (xv.1 - a + 1, (-1 : ℤ)) ∈ Sd := by
    simp only [Sd, rectSet, Set.mem_ofPred, L, W] at hxv ⊢; omega
  have e1 : ((0 : ℤ), xh.2 - c) + step false = tr xh := by ext <;> simp [tr, step, hxha]
  have e2 : tr yh + step false = ((L : ℤ), yh.2 - c) := by ext <;> simp [tr, step, L]; omega
  have e0 : (xv.1 - a + 1, (-1 : ℤ)) + step true = tr xv := by ext <;> simp [tr, step, hxvc]
  exact (horizCross_iff_not_dual_vertCross ω (by omega) W).1
    ⟨_, _, h0, hL, rfl, rfl, ((Relation.ReflTransGen.single ⟨h0, (tR hxh).1, (_, false),
      if_pos ⟨Or.inl rfl, e1.symm ▸ Or.inr (Or.inr ⟨xh, hxh, rfl, .refl⟩)⟩,
      Or.inl ⟨rfl, e1.symm⟩⟩).trans (mH hph)).tail ⟨(tR hyh).1, hL, (_, false),
      if_pos ⟨Or.inr (Or.inr ⟨yh, hyh, rfl, hph⟩), e2.symm ▸ Or.inr (Or.inl rfl)⟩,
      Or.inl ⟨rfl, e2.symm⟩⟩⟩
    ⟨_, _, hb, (tR hyv).2, rfl, by simp only [tr, W]; omega, (Relation.ReflTransGen.single
      ⟨hb, (tR hxv).2, (_, true), dO _ hxv .refl e0, Or.inl ⟨rfl, e0.symm⟩⟩).trans (mV hpv)⟩

private theorem diamond_exterior_primal_dual_disjoint (ω : Configuration) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((∃ u ∈ diamondSide n 0, ∃ w ∈ diamondSide n 2,
          Relation.ReflTransGen (openAdjIn (diamondExt n) ω) u w) ∧
       (∃ u ∈ dualDiamondSide n 1, ∃ w ∈ dualDiamondSide n 3,
          Relation.ReflTransGen (dualDiamondExtAdj n ω) u w)) := by
  rintro ⟨⟨u, hu, w, hw, hpr⟩, ⟨ud, hud, wd, hwd, hdu⟩⟩; obtain ⟨Ce, hCe, hCeP⟩ := s1_och hpr
  obtain ⟨De, hDe, hDeP⟩ := s1_crt (P := fun d ↦ dualConfig ω d = true ∧
      (dualEdge d).1 ∈ diamondExt n ∧ (dualEdge d).1 + step (dualEdge d).2 ∈ diamondExt n)
    (fun _ _ ⟨hx, hy, hlt, d, hd, hend⟩ ↦ ⟨d, ⟨hd, by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d with ⟨⟨_, _⟩, _ | _⟩ <;>
        simp only [dualL1Norm2, dualEdge, step, diamondExt, Set.mem_ofPred, Bool.false_eq_true,
          ↓reduceIte, Prod.mk_add_mk, add_zero] at hx hy hlt ⊢ <;> omega⟩, hend⟩) hdu
  have : 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1 + u.2 = n := by
    simp only [diamondSide, Fin.val_zero, Set.mem_ofPred] at hu; omega
  have : w.1 ≤ 0 ∧ w.2 ≤ 0 ∧ -w.1 - w.2 = n := by
    change w.1.natAbs + w.2.natAbs = n ∧ (2 = 0 ∧ _ ∨ 2 = 1 ∧ _ ∨ 2 = 2 ∧ _ ∨ 2 = 3 ∧ _) at hw
    omega
  have : ud.1 < 0 ∧ 0 ≤ ud.2 ∧ ud.2 - ud.1 = n := by
    simp only [dualDiamondSide, dualL1Norm2, Fin.val_one, Set.mem_ofPred] at hud; omega
  have : 0 ≤ wd.1 ∧ wd.2 < 0 ∧ wd.1 - wd.2 = n := by
    change dualL1Norm2 wd = 2 * n ∧ (3 = 0 ∧ _ ∨ 3 = 1 ∧ _ ∨ 3 = 2 ∧ _ ∨ 3 = 3 ∧ _) at hwd
    dsimp only [dualL1Norm2] at hwd; omega
  clear hu hw hud hwd
  let C1 := s1_hS u.1 0 u.2; let C2 := s1_vS 0 u.2 w.2; let C3 := s1_hS 0 w.1 w.2
  let Ci := symmDiff C1 (symmDiff C2 C3)
  let D1 := s1_hS ud.1 (-1) ud.2; let D2 := s1_vS (-1) ud.2 (-1); let D3 := s1_hS (-1) 0 (-1)
  let D4 := s1_vS 0 (-1) wd.2; let D5 := s1_hS 0 wd.1 wd.2
  let Di := symmDiff D1 (symmDiff D2 (symmDiff D3 (symmDiff D4 D5)))
  have hp := s1_mst0 (s1_cch (C₂ := Ci) hCe (s1_ctr (s1_csg false _ _ _)
      (s1_ctr (s1_csg true _ _ _) (s1_csg false _ _ _))))
    (s1_cch (C₂ := Di) hDe (s1_ctr (s1_csg false _ _ _) (s1_ctr (s1_csg true _ _ _)
      (s1_ctr (s1_csg false _ _ _) (s1_ctr (s1_csg true _ _ _) (s1_csg false _ _ _))))))
  have hee : s1_pair Ce De = 0 := s1_pz fun d hd hc ↦ by
    have h1 := (hCeP _ hc).1; have h2 := (hDeP d hd).1; simp [dualConfig, h1] at h2
  have hie : s1_pair Ci De = 0 := s1_pz fun d hd hc ↦ by
    have hb := (hDeP d hd).2; have hm : dualEdge d ∈ C1 ∨ dualEdge d ∈ C2 ∨ dualEdge d ∈ C3 := by
      simp only [Ci, Finset.mem_symmDiff] at hc; tauto
    generalize dualEdge d = e at hm hb
    rcases e with ⟨⟨_, _⟩, _ | _⟩ <;> simp only [C1, C2, C3, s1_mh, s1_mv, diamondExt,
      Set.mem_ofPred, step, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.mk_add_mk, add_zero,
      true_and, false_and, false_or, or_false] at hm hb <;> omega
  have hei : s1_pair Ce Di = 0 := s1_pz fun d hd hc ↦ by
    have hb := (hCeP _ hc).2; have hm : d ∈ D1 ∨ d ∈ D2 ∨ d ∈ D3 ∨ d ∈ D4 ∨ d ∈ D5 := by
      simp only [Di, Finset.mem_symmDiff] at hd; tauto
    rcases d with ⟨⟨_, _⟩, _ | _⟩ <;> simp only [D1, D2, D3, D4, D5, s1_mh, s1_mv, dualEdge,
      diamondExt, Set.mem_ofPred, step, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      Prod.mk_add_mk, add_zero, true_and, false_and, false_or, or_false] at hm hb <;> omega
  have hii : s1_pair Ci Di = 1 := by
    have hz : s1_pair C1 D2 = 0 ∧ s1_pair C1 D4 = 0 ∧ s1_pair C2 D1 = 0 ∧ s1_pair C2 D5 = 0 ∧
        s1_pair C3 D4 = 0 := by
      simp only [C1, C2, C3, D1, D2, D4, D5, s1_phv, s1_pvh]
      exact ⟨if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)⟩
    have h1 : (s1_pair C3 D2 + s1_pair C2 D3) % 2 = 1 := by
      simp only [C2, C3, D2, D3, s1_pvh, s1_phv]; split_ifs <;> omega
    simp only [Ci, Di, s1_psL, s1_psR, hz]
    simp only [C1, C2, C3, D1, D2, D3, D4, D5, s1_pss, add_zero, zero_add, Nat.zero_mod,
      Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    simpa only [C2, C3, D2, D3] using h1
  rw [s1_psL, s1_psR, hee, hei, s1_psR, hie, hii] at hp; omega

private theorem s1_grd {α : Type*} (cf : α → Finset α) (D : ℕ)
    (hsym : ∀ a b, b ∈ cf a → a ∈ cf b) (hcd : ∀ a, (cf a).card ≤ D) (S : Finset α) :
    ∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → b ∉ cf a) ∧ S.card ≤ (D + 1) * I.card := by
  classical
  suffices h : ∀ n (T : Finset α), T.card = n →
      ∃ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → b ∉ cf a) ∧ T.card ≤ (D + 1) * I.card from h _ S rfl
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT; by_cases hne : T.Nonempty
    · obtain ⟨a, ha⟩ := hne; let N := insert a (cf a)
      obtain ⟨I', hs', hi', hc'⟩ := ih _ (hT ▸ Finset.card_lt_card
        ⟨Finset.sdiff_subset, fun hs ↦ by have := hs ha; simp [N] at this⟩) (T \ N) rfl
      refine ⟨insert a I', Finset.insert_subset_iff.2 ⟨ha, hs'.trans Finset.sdiff_subset⟩,
        fun x hx y hy hxy ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx' <;>
          rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact fun c ↦ (Finset.mem_sdiff.1 (hs' hy')).2 (Finset.mem_insert_of_mem c)
        · exact fun c ↦ (Finset.mem_sdiff.1 (hs' hx')).2 (Finset.mem_insert_of_mem (hsym x y c))
        · exact hi' x hx' y hy' hxy
      · rw [Finset.card_insert_of_notMem fun h ↦ by have := hs' h; simp [N] at this]
        have := (Finset.card_insert_le a (cf a)).trans (Nat.succ_le_succ (hcd a))
        have := (Finset.card_le_card (show T ⊆ T \ N ∪ N by
          simp [Finset.sdiff_union_self_eq_union])).trans (Finset.card_union_le _ _)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; exact ⟨∅, le_rfl, by simp, by simp⟩

private def s1_dir (a : Fin 4) : Vertex :=
  if a.1 = 0 then (1, 0) else if a.1 = 1 then (-1, 0) else if a.1 = 2 then (0, 1) else (0, -1)

private def s1_dE (v : Vertex) (a : Fin 4) : Edge :=
  if a.1 = 0 then (v, false) else if a.1 = 1 then ((v.1 - 1, v.2), false)
  else if a.1 = 2 then (v, true) else ((v.1, v.2 - 1), true)

private theorem s1_dEc (v : Vertex) (a : Fin 4) : s1_chn {s1_dE v a} v (v + s1_dir a) := by
  rcases v with ⟨x, y⟩; rcases a with ⟨_ | _ | _ | _ | _, _⟩
  · simpa [s1_dE, s1_dir, step] using s1_c1 ((x, y), false)
  · have h := s1_csy (s1_c1 ((x - 1, y), false))
    simp only [step, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, sub_add_cancel, add_zero] at h
    simpa [s1_dE, s1_dir, sub_eq_add_neg] using h
  · simpa [s1_dE, s1_dir, step] using s1_c1 ((x, y), true)
  · have h := s1_csy (s1_c1 ((x, y - 1), true))
    simp only [step, ↓reduceIte, Prod.mk_add_mk, add_zero, sub_add_cancel] at h
    simpa [s1_dE, s1_dir, sub_eq_add_neg] using h
  · omega

private def s1_wN : Vertex → List (Fin 4) → Vertex
  | v, [] => v
  | v, a :: as => s1_wN (v + s1_dir a) as

private def s1_wE : Vertex → List (Fin 4) → Finset Edge
  | _, [] => ∅
  | v, a :: as => insert (s1_dE v a) (s1_wE (v + s1_dir a) as)

private theorem s1_wRot {v : Vertex} {l₁ l₂ : List (Fin 4)} (h : s1_wN v (l₁ ++ l₂) = v) :
    s1_wN (s1_wN v l₁) (l₂ ++ l₁) = s1_wN v l₁ ∧
      s1_wE (s1_wN v l₁) (l₂ ++ l₁) = s1_wE v (l₁ ++ l₂) := by
  have na : ∀ u a b, s1_wN u (a ++ b) = s1_wN (s1_wN u a) b := fun u a b ↦ by
    induction a generalizing u with | nil => rfl | cons c _ ih => exact ih (u + s1_dir c)
  have ea : ∀ u a b, s1_wE u (a ++ b) = s1_wE u a ∪ s1_wE (s1_wN u a) b := fun u a b ↦ by
    induction a generalizing u with
    | nil => simp [s1_wE, s1_wN]
    | cons c _ ih => simp [s1_wE, s1_wN, ih, Finset.insert_union]
  rw [na] at h; exact ⟨by rw [na, h], by rw [ea, ea, h, Finset.union_comm]⟩

private theorem s1_wSp (v : Vertex) (l : List (Fin 4)) {d : Edge} (hd : d ∈ s1_wE v l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ s1_wN v l₁ = d.1 := by
  induction l generalizing v with
  | nil => simp [s1_wE] at hd
  | cons a as ih =>
    rcases Finset.mem_insert.1 hd with rfl | htl
    · rcases v with ⟨_, _⟩; rcases a with ⟨_ | _ | _ | _ | _, hk⟩
      · exact ⟨[], ⟨0, hk⟩ :: as, rfl, rfl⟩
      · exact ⟨[⟨1, hk⟩], as, rfl, by simp [s1_wN, s1_dir, s1_dE, sub_eq_add_neg]⟩
      · exact ⟨[], ⟨2, hk⟩ :: as, rfl, rfl⟩
      · exact ⟨[⟨3, hk⟩], as, rfl, by simp [s1_wN, s1_dir, s1_dE, sub_eq_add_neg]⟩
      · omega
    · obtain ⟨l₁, l₂, rfl, he⟩ := ih _ htl; exact ⟨a :: l₁, l₂, rfl, he⟩

private theorem s1_trl {R : Finset Edge} {v v₀ : Vertex} (hR : s1_chn R v v₀) :
    ∃ l, s1_wN v l = v₀ ∧ s1_wE v l ⊆ R ∧ (s1_wE v l).card = l.length ∧
      s1_chn (s1_wE v l) v v₀ := by
  suffices h : ∀ n (T : Finset Edge) u, T.card = n → s1_chn T u v₀ → ∃ l, s1_wN u l = v₀ ∧
      s1_wE u l ⊆ T ∧ (s1_wE u l).card = l.length ∧ s1_chn (s1_wE u l) u v₀ from h _ R v rfl hR
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T u hT hch; by_cases huv : u = v₀
    · subst huv; exact ⟨[], rfl, Finset.empty_subset _, rfl, (s1_csf ∅ u).2 fun _ ↦ by simp⟩
    · have ho : (T.filter (s1_inc · u)).card % 2 = 1 := by simpa [huv] using hch u
      obtain ⟨e, hef⟩ := Finset.card_pos.1 (show 0 < (T.filter (s1_inc · u)).card by omega)
      obtain ⟨heT, hei⟩ := Finset.mem_filter.1 hef
      obtain ⟨a, rfl⟩ : ∃ a : Fin 4, s1_dE u a = e := by
        rcases e with ⟨⟨_, _⟩, _ | _⟩ <;> rcases (s1_iif _ u).1 hei with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp [s1_dE, step]⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, by simp [s1_dE, step]⟩
      obtain ⟨as, he, hs, hc, hca⟩ := ih _ (hT ▸ Finset.card_lt_card
        ⟨Finset.sdiff_subset, fun hs ↦ by have := hs heT; simp at this⟩) _ (u + s1_dir a) rfl
        (s1_ssd (Finset.singleton_subset_iff.2 heT) ▸ s1_ctr (s1_csy (s1_dEc u a)) hch)
      have hn : s1_dE u a ∉ s1_wE (u + s1_dir a) as :=
        fun hm ↦ (Finset.mem_sdiff.1 (hs hm)).2 (Finset.mem_singleton_self _)
      exact ⟨a :: as, he, Finset.insert_subset_iff.2 ⟨heT, hs.trans Finset.sdiff_subset⟩,
        by simp [s1_wE, Finset.card_insert_of_notMem hn, hc],
        by rw [s1_wE, s1_isd hn]; exact s1_ctr (s1_dEc u a) hca⟩

private theorem s1_otr {D : Finset Edge} (hD : s1_cyc D) (hodd : (s1_ray D (0, 0)).card % 2 = 1) :
    ∃ v₀ l, s1_wN v₀ l = v₀ ∧ s1_wE v₀ l ⊆ D ∧ (s1_wE v₀ l).card = l.length ∧
      s1_cyc (s1_wE v₀ l) ∧ (s1_ray (s1_wE v₀ l) (0, 0)).card % 2 = 1 := by
  suffices h : ∀ n (E : Finset Edge), E.card = n → s1_cyc E → (s1_ray E (0, 0)).card % 2 = 1 →
      ∃ v₀ l, s1_wN v₀ l = v₀ ∧ s1_wE v₀ l ⊆ E ∧ (s1_wE v₀ l).card = l.length ∧
        s1_cyc (s1_wE v₀ l) ∧ (s1_ray (s1_wE v₀ l) (0, 0)).card % 2 = 1 from h _ D rfl hD hodd
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E hE hEc hEo
    obtain ⟨d₀, hdr⟩ := Finset.card_pos.1 (show 0 < (s1_ray E (0, 0)).card by omega)
    let v₀ := d₀.1; let a₀ : Fin 4 := if d₀.2 then 2 else 0
    have ha₀ : s1_dE v₀ a₀ = d₀ := by rcases d₀ with ⟨_, _ | _⟩ <;> rfl
    have hd₀ : s1_dE v₀ a₀ ∈ E := ha₀.symm ▸ (Finset.mem_filter.1 hdr).1
    obtain ⟨as, he, hs, hc, hca⟩ := s1_trl
      (s1_ssd (Finset.singleton_subset_iff.2 hd₀) ▸ s1_ctr (s1_csy (s1_dEc v₀ a₀))
        ((s1_csf E v₀).2 hEc))
    have hn : s1_dE v₀ a₀ ∉ s1_wE (v₀ + s1_dir a₀) as :=
      fun hm ↦ (Finset.mem_sdiff.1 (hs hm)).2 (Finset.mem_singleton_self _)
    let C := s1_wE v₀ (a₀ :: as)
    have hCs : C ⊆ E := Finset.insert_subset_iff.2 ⟨hd₀, hs.trans Finset.sdiff_subset⟩
    have hCc : C.card = (a₀ :: as).length := by simp [C, s1_wE, Finset.card_insert_of_notMem hn, hc]
    have hCy : s1_cyc C := (s1_csf C v₀).1 (by
      change s1_chn (insert _ _) _ _; rw [s1_isd hn]; exact s1_ctr (s1_dEc v₀ a₀) hca)
    by_cases hCo : (s1_ray C (0, 0)).card % 2 = 1
    · exact ⟨v₀, a₀ :: as, he, hCs, hCc, hCy, hCo⟩
    · have hsd := s1_ssd hCs
      obtain ⟨u, l', h1, h2, h3, h4, h5⟩ := ih _
        (by have := Finset.card_sdiff_add_card_eq_card hCs; simp only [List.length_cons] at hCc
            omega) _ rfl (hsd ▸ s1_cyc_sd hCy hEc) (by
          rw [show s1_ray (E \ C) (0, 0) = symmDiff (s1_ray C (0, 0)) (s1_ray E (0, 0)) from
            hsd ▸ s1_fsd C E _, s1_sdm]; omega)
      exact ⟨u, l', h1, h2.trans Finset.sdiff_subset, h3, h4, h5⟩

private def s1_cW (m : ℕ) (c : Fin m × (Fin m → Fin 4)) : Finset Edge :=
  s1_wE ((c.1.1 : ℤ), -1) (List.ofFn c.2)

private theorem s1_cnt (ω : Configuration) (hfin : (openCluster ω 0).Finite) :
    ∃ k, ∃ c : Fin (k + 2) × (Fin (k + 2) → Fin 4),
      (s1_cW (k + 2) c).card = k + 2 ∧ ∀ d ∈ s1_cW (k + 2) c, ω (dualEdge d) = false := by
  let K := hfin.toFinset; have h0K : (0 : Vertex) ∈ K := hfin.mem_toFinset.2 .refl
  have h0o : (s1_ray (s1_bdry K) (0, 0)).card % 2 = 1 := by
    let M : ℕ := K.sup (·.1.natAbs) + 1
    have hK : ∀ v ∈ K, v.1.natAbs < M := fun _ hv ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := (·.1.natAbs)) hv)
    have hi : ∀ t : ℕ, (s1_ray (s1_bdry K) (-(M : ℤ) + t, 0)).card % 2 =
        if (-(M : ℤ) + t, (0 : ℤ)) ∈ K then 1 else 0 := fun t ↦ by
      induction t with
      | zero =>
        have he : s1_ray (s1_bdry K) (-(M : ℤ) + (0 : ℕ), 0) = ∅ :=
          Finset.filter_false_of_mem fun ⟨⟨_, _⟩, q⟩ hd ⟨h1, _, h3⟩ ↦ by
            cases q; · cases h1
            have df := (s1_mbd K _).1 hd; simp only [dualEdge, step, Bool.false_eq_true, ↓reduceIte,
              Prod.mk_add_mk, add_zero] at h3 df
            exact df ⟨fun h ↦ by have := hK _ h; omega, fun h ↦ by have := hK _ h; omega⟩
        rw [he, if_neg fun h ↦ by have := hK _ h; omega]; simp
      | succ t ih =>
        rw [show -(M : ℤ) + ((t + 1 : ℕ) : ℤ) = -M + t + 1 by omega, s1_rh]
        have := s1_mbd K ((-(M : ℤ) + t, -1), true)
        simp only [zero_sub, dualEdge, step, Bool.false_eq_true, ↓reduceIte, neg_add_cancel,
          Prod.mk_add_mk, add_zero] at this ⊢
        by_cases hm : ((-(M : ℤ) + t, -1), true) ∈ s1_bdry K <;>
          simp only [hm, ↓reduceIte, true_iff, false_iff, not_not] at this ⊢ <;>
          split_ifs at ih ⊢ <;> (try tauto) <;> omega
    change (0, 0) ∈ K at h0K; simpa [h0K] using hi M
  obtain ⟨v₀, l, hend, hsub, hCc, hCy, hodd⟩ := s1_otr (s1_cbd K) h0o
  set C := s1_wE v₀ l; set m := l.length
  obtain ⟨dL, hdL⟩ := Finset.card_pos.1 (show 0 < (s1_ray C (0, 0)).card by omega)
  obtain ⟨hdLC, _, _, hdLx⟩ := Finset.mem_filter.1 hdL; obtain ⟨SC, hmSC, _⟩ := s1_ins hCy
  let B : ℕ := SC.sup (·.1.natAbs) + 1
  obtain ⟨dR, hdRC, hdRy, hdRx⟩ : ∃ dR ∈ C, dR.1.2 = -1 ∧ 0 ≤ dR.1.1 := by
    by_contra hno
    have h1 := (hmSC (B, 0)).2 (by
      rwa [show s1_ray C (B, 0) = s1_ray C (0, 0) by
        ext d; simp only [s1_ray, Finset.mem_filter, zero_sub]
        exact ⟨fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, by by_contra; exact hno ⟨d, a, c, by omega⟩⟩,
          fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, by omega⟩⟩])
    have : (B : ℤ).natAbs ≤ SC.sup (·.1.natAbs) := Finset.le_sup (f := (·.1.natAbs)) h1; omega
  have hm2 : 2 ≤ m := hCc ▸ Finset.one_lt_card.2 ⟨dL, hdLC, dR, hdRC,
    fun h ↦ by rw [h] at hdLx; omega⟩
  obtain ⟨l₁, l₂, rfl, hl₁⟩ := s1_wSp v₀ l hdLC
  obtain ⟨hend1, hedg1⟩ := s1_wRot hend; rw [hl₁] at hend1 hedg1
  obtain ⟨p₁, p₂, hp, hp₁⟩ := s1_wSp dL.1 (l₂ ++ l₁) (by rwa [hedg1])
  have hdx : ∀ u p, (s1_wN u p).1 - u.1 ≤ p.length := fun u p ↦ by
    induction p generalizing u with
    | nil => simp [s1_wN]
    | cons a as ih =>
      have := ih (u + s1_dir a); rcases u with ⟨_, _⟩; rcases a with ⟨_ | _ | _ | _ | _, _⟩ <;>
        simp only [s1_wN, s1_dir, Nat.reduceEqDiff, ↓reduceIte, Prod.mk_add_mk, List.length_cons,
          Nat.cast_add, Nat.cast_one] at this ⊢ <;> omega
  have hpl := congr_arg List.length hp; simp only [List.length_append] at hpl
  have hx := hp₁ ▸ hdx dL.1 p₁; have : dL.1.1 < 0 := hdLx
  obtain ⟨q, hq⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
  let ix : Fin (q + 2) := ⟨dR.1.1.toNat, by simp only [m, List.length_append] at hq; omega⟩
  obtain ⟨_, hedgr⟩ := s1_wRot (hp ▸ hend1)
  rw [hp₁, show dR.1 = ((ix.1 : ℤ), -1) from Prod.ext (by simp only [ix]; omega) hdRy,
    ← hp, hedg1] at hedgr
  have hlr : (p₂ ++ p₁).length = q + 2 := by simp only [List.length_append, m] at hq ⊢; omega
  let c : Fin (q + 2) × (Fin (q + 2) → Fin 4) := (ix, fun j ↦ (p₂ ++ p₁).get (j.cast hlr.symm))
  have hce : s1_cW (q + 2) c = C := by
    rw [s1_cW, show List.ofFn c.2 = p₂ ++ p₁ from
      List.ext_get (by simp [hlr]) fun _ _ _ ↦ by
        simp only [List.get_eq_getElem, List.getElem_ofFn, c, Fin.val_cast], hedgr]
  refine ⟨q, c, by rw [hce, hCc, hq], fun d hd ↦ ?_⟩; rw [hce] at hd
  cases hω : ω (dualEdge d) with
  | false => rfl
  | true =>
    refine ((s1_mbd K d).1 (hsub hd) ?_).elim
    simp only [K, Set.Finite.mem_toFinset, openCluster, Set.mem_ofPred]
    exact ⟨fun p ↦ p.tail ⟨_, hω, Or.inl ⟨rfl, rfl⟩⟩, fun p ↦ p.tail ⟨_, hω, Or.inr ⟨rfl, rfl⟩⟩⟩

private theorem s1_prl {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → ι → Bool) (hm : ∀ i, MeasurableSet {ω | g ω i = true}) (cf : ι → Finset ι) (D r : ℕ)
    (hsym : ∀ a b, b ∈ cf a → a ∈ cf b) (hcd : ∀ a, (cf a).card ≤ D)
    (hi : ∀ I : Finset ι, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → b ∉ cf a) →
      P.real {ω | ∀ i ∈ I, g ω i = false} ≤ ((1 / 3 : ℝ) ^ (3 * r * (D + 1))) ^ I.card)
    {G : Set Ω} (α : ℕ → Type) [∀ m, Fintype (α m)] (hfc : ∀ m, Fintype.card (α m) ≤ m * 8 ^ m)
    (S : ∀ m, α m → Finset ι) (ok : ∀ m, α m → Prop) (hS : ∀ m x, ok m x → m ≤ r * (S m x).card)
    (hcov : ∀ ω, ω ∉ G → ∃ k x, ok (k + 2) x ∧ ∀ i ∈ S (k + 2) x, g ω i = false) : 0 < P G := by
  classical
  let ev (m : ℕ) (x : α m) : Set Ω := if ok m x then {ω | ∀ i ∈ S m x, g ω i = false} else ∅
  let bad := ⋃ k : ℕ, ⋃ x : α (k + 2), ev (k + 2) x
  have hbm : MeasurableSet bad := .iUnion fun k ↦ .iUnion fun x ↦ by
    dsimp only [ev]; split_ifs
    · rw [show {ω | ∀ i ∈ S (k + 2) x, g ω i = false} =
        ⋂ i ∈ S (k + 2) x, {ω | g ω i = true}ᶜ by ext; simp]
      exact Finset.measurableSet_biInter _ fun i _ ↦ (hm i).compl
    · exact .empty
  have htl : ∑' k : ℕ, ENNReal.ofReal ((4 / 9 : ℝ) ^ (k + 2)) < 1 := by
    have hs : HasSum (fun k : ℕ ↦ (4 / 9 : ℝ) ^ (k + 2)) ((4 / 9) ^ 2 * (1 - 4 / 9)⁻¹) :=
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).congr_fun
        fun _ ↦ by rw [pow_add, mul_comm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable, hs.tsum_eq,
      ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
  have hl : ∀ m x, P (ev m x) ≤ ENNReal.ofReal ((1 / 27 : ℝ) ^ m) := fun m x ↦ by
    dsimp only [ev]; split_ifs with ho
    · obtain ⟨I, hIs, hIi, hIc⟩ := s1_grd cf D hsym hcd (S m x)
      have hmo : P {ω | ∀ i ∈ S m x, g ω i = false} ≤ P {ω | ∀ i ∈ I, g ω i = false} :=
        measure_mono fun _ h i mi ↦ h i (hIs mi)
      refine hmo.trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ((hi I hIi).trans ?_); rw [← pow_mul]
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (calc
        3 * m ≤ 3 * (r * (S m x).card) := Nat.mul_le_mul_left 3 (hS m x ho)
        _ ≤ 3 * (r * ((D + 1) * I.card)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left r hIc)
        _ = 3 * r * (D + 1) * I.card := by ring)).trans_eq (by rw [pow_mul]; norm_num)
    · simp
  have hlt : P bad < 1 := (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum fun k ↦ by
    set m := k + 2; refine (measure_iUnion_fintype_le P (ev m)).trans
      ((Finset.sum_le_card_nsmul Finset.univ _ _ fun x _ ↦ hl m x).trans ?_)
    rw [Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hfc m)) bot_le).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_; push_cast
    have : (m : ℝ) ≤ (3 / 2) ^ m := by
      dsimp only [m]; induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; have : (0 : ℝ) ≤ k := k.cast_nonneg; push_cast at ih ⊢; linarith
    calc (m : ℝ) * 8 ^ m * (1 / 27) ^ m ≤ (3 / 2) ^ m * 8 ^ m * (1 / 27) ^ m := by gcongr
      _ = (4 / 9) ^ m := by rw [← mul_pow, ← mul_pow]; norm_num).trans_lt htl)
  refine (show 0 < P badᶜ by rw [prob_compl_eq_one_sub hbm]; exact tsub_pos_of_lt hlt).trans_le
    (measure_mono fun ω hω ↦ by_contra fun hn ↦ ?_)
  obtain ⟨k, x, ho, hx⟩ := hcov ω hn
  exact hω (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨x, by simp only [ev, if_pos ho]; exact hx⟩⟩)

private theorem bounded_dependence_bond_peierls {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (good : Ω → Configuration)
    (hmeas : ∀ e : Edge, MeasurableSet {ω : Ω | good ω e = true})
    (conflict : Edge → Finset Edge) (D : ℕ)
    (hsym : ∀ e f : Edge, f ∈ conflict e → e ∈ conflict f)
    (hcard : ∀ e : Edge, (conflict e).card ≤ D)
    (hindep : ∀ I : Finset Edge, (∀ e ∈ I, ∀ f ∈ I, e ≠ f → f ∉ conflict e) →
      P.real {ω : Ω | ∀ e ∈ I, good ω e = false} ≤
        ((1 / 3 : ℝ) ^ (3 * (D + 1))) ^ I.card) :
    0 < P {ω : Ω | (openCluster (good ω) 0).Infinite} :=
  s1_prl P good hmeas conflict D 1 hsym hcard (by simpa using hindep)
    (fun m ↦ Fin m × (Fin m → Fin 4))
    (fun m ↦ by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
                exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by omega) m))
    (fun m c ↦ (s1_cW m c).image dualEdge) (fun m c ↦ (s1_cW m c).card = m)
    (fun _ _ h ↦ by simp [Finset.card_image_of_injective _ s1_dinv.1.injective, h]) fun ω hω ↦ by
      obtain ⟨k, c, hc, hb⟩ := s1_cnt (good ω) (Set.not_infinite.1 hω)
      exact ⟨k, c, hc, Finset.forall_mem_image.2 hb⟩

private theorem anisoBondLaw_eq_bondLaw (p : Set.Icc (0 : ℝ) 1) :
    anisoBondLaw p p = bondLaw p := by
  simp only [anisoBondLaw, bondLaw, ite_self]

private abbrev s2_I := Set.Icc (0 : ℝ) 1

private abbrev s2_C := Configuration

private abbrev s2_V := Vertex

private abbrev s2_E := Edge

private abbrev s2_M := MeasurableSet (α := s2_C)

private abbrev s2_rt (R : s2_V → s2_V → Prop) := Relation.ReflTransGen R

private noncomputable abbrev s2_pL := productBondLaw

private noncomputable abbrev s2_aL := anisoBondLaw

private def s2_nf (R : s2_V → s2_V → Prop) (u : s2_V) : Prop := {w | s2_rt R u w}.Infinite

private instance s2_pP (r : s2_E → s2_I) : IsProbabilityMeasure (s2_pL r) := by
  unfold s2_pL productBondLaw; infer_instance

private instance s2_pA (ph pv : s2_I) : IsProbabilityMeasure (s2_aL ph pv) := s2_pP _

private instance s2_pB (p : s2_I) : IsProbabilityMeasure (bondLaw p) := s2_pP _

private theorem s2_rm {μ : Measure s2_C} [IsFiniteMeasure μ] {X Y : Set s2_C} (h : X ⊆ Y) : μ.real X
  ≤ μ.real Y := measureReal_mono h (measure_ne_top μ Y)

private theorem s2_ru {μ : Measure s2_C} [IsFiniteMeasure μ] {X Y Z : Set s2_C} (h : X ⊆ Y ∪ Z) :
  μ.real X ≤ μ.real Y + μ.real Z := (s2_rm h).trans (measureReal_union_le Y Z)

private theorem s2_rc {μ : Measure s2_C} [IsProbabilityMeasure μ] {S : Set s2_C} (hS : s2_M S) :
  μ.real Sᶜ = 1 - μ.real S := by
  have h := congr_arg ENNReal.toReal ((measure_add_measure_compl (μ := μ) hS).trans measure_univ)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  simp only [Measure.real]; linarith

private theorem s2_pr {f : s2_C → s2_C} {μ : Measure s2_C} (h : MeasurePreserving f μ μ) {S : Set
  s2_C} (hS : s2_M S) : μ.real (f ⁻¹' S) = μ.real S := congr_arg ENNReal.toReal (h.measure_preimage
  hS.nullMeasurableSet)

private theorem s2_bn (p : s2_I) (b : Bool) : bernoulliMeasure true false p {b} = ENNReal.ofReal (if
  b then (p : ℝ) else 1 - (p : ℝ)) := by
  have hs : ∀ (q : NNReal) (x : ENNReal), q • x = (q : ENNReal) * x := fun _ _ ↦ rfl
  simp only [bernoulliMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ .of_discrete, hs]
  cases b <;> simp only [Set.mem_singleton_iff, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, mul_one,
    mul_zero, add_zero, zero_add, ↓reduceIte, ENNReal.ofReal, unitInterval.toNNReal,
    unitInterval.symm]
  exacts [congr_arg _ (NNReal.eq (by simp [p.2.2]; rfl)),
    congr_arg _ (NNReal.eq (Real.coe_toNNReal _ p.2.1).symm)]

private def s2_rx (φ : s2_E ≃ s2_E) (fl : Bool) (ω : s2_C) : s2_C :=
  fun e ↦ if fl then !(ω (φ e)) else ω (φ e)

private theorem s2_mr (φ : s2_E ≃ s2_E) (fl : Bool) : Measurable (s2_rx φ fl) :=
  measurable_pi_iff.2 fun e ↦ by
    cases fl; exacts [measurable_pi_apply _,
      (measurable_of_finite Bool.not).comp (measurable_pi_apply (φ e))]

private theorem s2_mx (r : s2_E → s2_I) (φ : s2_E ≃ s2_E) (fl : Bool) : (s2_pL r).map (s2_rx φ fl) =
  s2_pL (fun e ↦ if fl then unitFlip (r (φ e)) else r (φ e)) := by
  classical
  refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
  rw [Measure.map_apply (s2_mr φ fl) (.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  let t' : s2_E → Set Bool := fun f ↦ (fun b : Bool ↦ if fl then !b else b) ⁻¹' t (φ.symm f)
  rw [show s2_rx φ fl ⁻¹' (s : Set s2_E).pi t = ((s.map φ.toEmbedding : Finset s2_E) : Set s2_E).pi
    t' by
    ext; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      Equiv.toEmbedding_apply, s2_rx, t']; exact ⟨fun h _ ⟨e, m, q⟩ ↦ q ▸ by simpa using h e m,
      fun h e m ↦ by simpa using h (φ e) ⟨e, m, rfl⟩⟩,
    s2_pL, productBondLaw, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete, Finset.prod_map]
  refine Finset.prod_congr rfl fun e _ ↦ ?_; cases fl; · simp [t']
  have hs : unitInterval.symm (unitFlip (r (φ e))) = r (φ e) := by
    ext; simp [unitFlip, unitInterval.symm]
  simp [t', bernoulliMeasure, Measure.dirac_apply' _ .of_discrete, Set.indicator_apply,
    show unitInterval.symm (r (φ e)) = unitFlip (r (φ e)) from rfl, hs, add_comm]

private def s2_dq : s2_E ≃ s2_E :=
  ⟨dualEdge, fun e ↦ if e.2 then ((e.1.1 - 1, e.1.2), false) else ((e.1.1, e.1.2 - 1), true),
    by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp [dualEdge], by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp [dualEdge]⟩

private theorem anisoBondLaw_map_dualConfig (ph pv : Set.Icc (0 : ℝ) 1) :
    (anisoBondLaw ph pv).map dualConfig = anisoBondLaw (unitFlip pv) (unitFlip ph) := by
  refine (s2_mx (fun e ↦ if e.2 then pv else ph) s2_dq true).trans ?_
  unfold s2_pL productBondLaw anisoBondLaw; congr 1; ext ⟨⟨_, _⟩, _ | _⟩ <;> rfl

private def s2_se (z : s2_V) : s2_E ≃ s2_E :=
  ⟨fun e ↦ (e.1 + z, e.2), fun e ↦ (e.1 - z, e.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

private def s2_hE : s2_E ≃ s2_E := ⟨fun e ↦ (if e.2 then (-e.1.1, e.1.2) else (-e.1.1 - 1, e.1.2),
  e.2), fun e ↦ (if e.2 then (-e.1.1, e.1.2) else (-e.1.1 - 1, e.1.2), e.2),
   by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp, by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp⟩

private def s2_vE : s2_E ≃ s2_E := ⟨fun e ↦ (if e.2 then (e.1.1, -e.1.2 - 1) else (e.1.1, -e.1.2),
  e.2), fun e ↦ (if e.2 then (e.1.1, -e.1.2 - 1) else (e.1.1, -e.1.2), e.2),
   by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp, by rintro ⟨⟨_, _⟩, _ | _⟩ <;> simp⟩

private theorem s2_pf (ph pv : s2_I) (φ : s2_E ≃ s2_E) (h : ∀ e, (φ e).2 = e.2) : MeasurePreserving
  (s2_rx φ false) (s2_aL ph pv) (s2_aL ph pv) := ⟨s2_mr φ false, (s2_mx (fun e ↦ if e.2 then pv else
  ph) φ false).trans
    (by simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl)⟩

private theorem s2_pS (ph pv : s2_I) (z : s2_V) : MeasurePreserving (shift z) (s2_aL ph pv) (s2_aL
  ph pv) := s2_pf ph pv (s2_se z) fun _ ↦ rfl

private theorem s2_mC (P : Prop) : s2_M (Set.ofPred fun _ : s2_C ↦ P) := .const P

private theorem s2_mX {α : Type*} [Countable α] {P : α → s2_C → Prop} (h : ∀ a, s2_M {ω | P a ω}) :
  s2_M {ω | ∃ a, P a ω} := by
  simpa only [Set.ofPred_exists] using .iUnion h

private theorem s2_mL {α : Type*} [Countable α] {P : α → s2_C → Prop} (h : ∀ a, s2_M {ω | P a ω}) :
  s2_M {ω | ∀ a, P a ω} := by
  simpa only [Set.ofPred_forall] using .iInter h

private theorem s2_mt {R : s2_C → s2_V → s2_V → Prop} (hR : ∀ x y, s2_M {ω | R ω x y}) (u w : s2_V)
  : s2_M {ω | s2_rt (R ω) u w} := by
  let f : ℕ → s2_V → s2_C → Prop := Nat.rec (fun a _ ↦ a = w) fun _ g a ω ↦ ∃ b, R ω a b ∧ g b ω
  have hm : ∀ k a, s2_M {ω | f k a ω} := Nat.rec (fun _ ↦ s2_mC _)
    fun _ ih a ↦ s2_mX fun b ↦ (hR a b).inter (ih b)
  convert s2_mX (hm · u) using 1; ext ω; simp only [Set.mem_ofPred]; exact
    ⟨fun h ↦ by induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, rfl⟩ | @head _ b ab _ ih => exact let ⟨k, g⟩ := ih; ⟨k + 1, b, ab, g⟩,
     fun ⟨k, g⟩ ↦ Nat.rec (motive := fun k ↦ ∀ a, f k a ω → s2_rt (R ω) a w)
      (fun _ h ↦ h ▸ .refl) (fun _ ih _ ⟨_, a, b⟩ ↦ .head a (ih _ b)) k u g⟩

private def s2_l1 (v : s2_V) : ℕ := v.1.natAbs + v.2.natAbs

private noncomputable def s2_bV (R : ℕ) : Finset s2_V :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

private theorem s2_mB {R : ℕ} {v : s2_V} : v ∈ s2_bV R ↔ v ∈ boxSet R := by
  simp only [s2_bV, Finset.mem_product, Finset.mem_Icc, boxSet, Set.mem_ofPred]; omega

private theorem s2_fB (R : ℕ) : (boxSet R).Finite := (s2_bV R).finite_toSet.subset fun _ ↦ s2_mB.2

private theorem s2_fl (N : ℕ) : {v : s2_V | s2_l1 v ≤ N}.Finite :=
  (s2_fB N).subset fun _ h ↦ by simp only [boxSet, Set.mem_ofPred, s2_l1] at *; omega

private theorem s2_mI {R : s2_C → s2_V → s2_V → Prop} (hR : ∀ x y, s2_M {ω | R ω x y}) (u : s2_V) :
  s2_M {ω | s2_nf (R ω) u} := by
  have hi : ∀ S : Set s2_V, S.Infinite ↔ ∀ N, ∃ w, N < s2_l1 w ∧ w ∈ S := fun _ ↦
    ⟨fun h N ↦ by by_contra g; exact h ((s2_fl N).subset fun w m ↦ not_lt.1 fun l ↦ g ⟨w, l, m⟩),
     fun h f ↦ let ⟨_, a, b⟩ := h (f.toFinset.sup s2_l1)
       a.not_ge (Finset.le_sup (f := s2_l1) (f.mem_toFinset.2 b))⟩
  simp only [s2_nf, hi]; exact s2_mL fun _ ↦ s2_mX fun w ↦ (s2_mC _).inter (s2_mt hR u w)

private theorem s2_mA (x y : s2_V) : s2_M {ω | openAdj ω x y} :=
  s2_mX fun e ↦ (measurableSet_eq_fun (measurable_pi_apply e) measurable_const).inter (s2_mC _)

private theorem s2_mi (S : Set s2_V) (x y : s2_V) : s2_M {ω | openAdjIn S ω x y} :=
  (s2_mC _).inter ((s2_mC _).inter (s2_mA x y))

private theorem s2_rp {R₁ R₂ : s2_V → s2_V → Prop} (f : s2_V → s2_V) (hf : ∀ x y, R₁ x y → R₂ (f x)
  (f y)) {u w : s2_V} (h : s2_rt R₁ u w) : s2_rt R₂ (f u) (f w) := by
  induction h with | refl => exact .refl | tail _ xy ih => exact ih.tail (hf _ _ xy)

private theorem s2_mn {R₁ R₂ : s2_V → s2_V → Prop} (h : ∀ x y, R₁ x y → R₂ x y) {u w : s2_V} (hr :
  s2_rt R₁ u w) : s2_rt R₂ u w := s2_rp id h hr

private theorem s2_sy {R : s2_V → s2_V → Prop} (hs : ∀ ⦃x y⦄, R x y → R y x) {u w : s2_V} (h : s2_rt
  R u w) : s2_rt R w u := by
  induction h with | refl => exact .refl | tail _ ab ih => exact .head (hs ab) ih

private theorem s2_aS {ω : s2_C} {x y : s2_V} : openAdj ω x y → openAdj ω y x :=
  fun ⟨e, h, g⟩ ↦ ⟨e, h, g.symm⟩

private theorem s2_eR {R₁ R₂ : s2_V → s2_V → Prop} (e : s2_V ≃ s2_V) (h : ∀ x y, R₁ x y ↔ R₂ (e x)
  (e y)) (u w : s2_V) : s2_rt R₁ u w ↔ s2_rt R₂ (e u) (e w) := ⟨s2_rp e fun a b ↦ (h a b).1, fun g ↦
  by
    simpa using s2_rp e.symm (fun _ _ k ↦ (h _ _).2 (by simpa using k)) g⟩

private theorem s2_eI {R₁ R₂ : s2_V → s2_V → Prop} (e : s2_V ≃ s2_V) (h : ∀ x y, R₁ x y ↔ R₂ (e x)
  (e y)) (u : s2_V) : s2_nf R₁ u ↔ s2_nf R₂ (e u) := by
  rw [s2_nf, ← Set.infinite_image_iff e.injective.injOn]; refine Eq.to_iff (congr_arg _ ?_)
  ext w; simp only [Set.mem_image, Set.mem_ofPred, s2_eR e h]
  exact ⟨fun ⟨_, z, q⟩ ↦ q ▸ z, fun g ↦ ⟨e.symm w, by simpa using g, e.apply_symm_apply w⟩⟩

private theorem s2_as (z : s2_V) (ω : s2_C) (x y : s2_V) : openAdj (shift z ω) x y ↔ openAdj ω (x +
  z) (y + z) := by
  have hi : ∀ (z : s2_V) (ω : s2_C) {x y}, openAdj (shift z ω) x y → openAdj ω (x + z) (y + z) := by
    rintro z ω _ _ ⟨⟨v, b⟩, h, ⟨p, q⟩ | ⟨q, p⟩⟩
    exacts [⟨(v + z, b), h, .inl ⟨by rw [p], by rw [q]; dsimp; abel⟩⟩,
      ⟨(v + z, b), h, .inr ⟨by rw [q], by rw [p]; dsimp; abel⟩⟩]
  refine ⟨hi z ω, fun h ↦ ?_⟩
  have h' : openAdj (shift (-z) (shift z ω)) (x + z) (y + z) :=
    (show shift (-z) (shift z ω) = ω by ext; simp [shift]).symm ▸ h
  simpa using hi (-z) (shift z ω) h'

private theorem s2_av (φ : s2_E ≃ s2_E) (hφ : Function.Involutive φ) (g : s2_V → s2_V) (hg :
  Function.Involutive g) (he : ∀ a b c, let e := φ ((a, b), c)
  (g (a, b) = e.1 ∧ g ((a, b) + step c)
  = e.1 + step e.2) ∨ (g ((a, b) + step c) = e.1 ∧ g (a, b) = e.1 + step e.2)) (ω : s2_C) (x y :
  s2_V) : openAdj (s2_rx φ false ω) (g x) (g y) ↔ openAdj ω x y := by
  have hi : ∀ (ω : s2_C) {x y}, openAdj ω x y → openAdj (s2_rx φ false ω) (g x) (g y) := by
    rintro ω _ _ ⟨⟨⟨a, b⟩, c⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨φ _, (congr_arg ω (hφ _)).trans h, he a b c⟩,
      ⟨φ _, (congr_arg ω (hφ _)).trans h, (he a b c).symm⟩]
  refine ⟨fun h ↦ ?_, hi ω⟩; have h2 := hi _ h
  rwa [show s2_rx φ false (s2_rx φ false ω) = ω from funext fun e ↦ congr_arg ω (hφ e),
    hg, hg] at h2

private theorem s2_aH (ω : s2_C) (x y : s2_V) : openAdj (s2_rx s2_hE false ω) (-x.1, x.2) (-y.1,
  y.2) ↔ openAdj ω x y :=
  s2_av s2_hE s2_hE.left_inv (fun v ↦ (-v.1, v.2)) (fun ⟨_, _⟩ ↦ by simp) (by
    rintro _ _ (_ | _); exacts [.inr ⟨Prod.ext (by simp [step, s2_hE]; omega) (by simp [step,
      s2_hE]),
      by ext <;> simp [step, s2_hE]⟩, .inl ⟨rfl, by ext <;> simp [step, s2_hE]⟩]) ω x y

private theorem s2_aV (ω : s2_C) (x y : s2_V) : openAdj (s2_rx s2_vE false ω) (x.1, -x.2) (y.1,
  -y.2) ↔ openAdj ω x y :=
  s2_av s2_vE s2_vE.left_inv (fun v ↦ (v.1, -v.2)) (fun ⟨_, _⟩ ↦ by simp) (by
    rintro _ _ (_ | _); exacts [.inl ⟨rfl, by ext <;> simp [step, s2_vE]⟩,
      .inr ⟨Prod.ext (by simp [step, s2_vE]) (by simp [step, s2_vE]; omega), by ext <;> simp [step,
        s2_vE]⟩]) ω x y

private def s2_cy (F : Finset s2_E) (σ : F → Bool) : Set s2_C := {ω | ∀ e : F, ω e.1 = σ e}

private theorem s2_cp (F : Finset s2_E) (σ : F → Bool) : s2_cy F σ = (F : Set s2_E).pi fun e ↦ if h
  : e ∈ F then {σ ⟨e, h⟩} else .univ := by
  ext; simp only [s2_cy, Set.mem_ofPred, Set.mem_pi, Finset.mem_coe, Subtype.forall]
  exact ⟨fun h e m ↦ by simp [m, h e m], fun h e m ↦ by simpa [m] using h e m⟩

private theorem s2_lC (r : s2_E → s2_I) (F : Finset s2_E) (σ : F → Bool) : s2_pL r (s2_cy F σ) = ∏ e
  : F, ENNReal.ofReal (if σ e then (r e.1 : ℝ) else 1 - (r e.1 : ℝ)) := by
  rw [s2_cp, s2_pL, productBondLaw, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete,
    ← Finset.prod_attach F]; exact Finset.prod_congr rfl fun e _ ↦ by simp [e.2, s2_bn]

private def s2_ps (F : Finset s2_E) (σ : F → Bool) (ω : s2_C) : s2_C :=
  fun e ↦ if h : e ∈ F then σ ⟨e, h⟩ else ω e

private theorem s2_ms (F : Finset s2_E) (σ : F → Bool) : Measurable (s2_ps F σ) :=
  measurable_pi_iff.2 fun e ↦ by
    by_cases h : e ∈ F <;> simp only [s2_ps, h, ↓reduceDIte]
    exacts [measurable_const, measurable_pi_apply e]

private theorem s2_pc (r : s2_E → s2_I) (F : Finset s2_E) (σ τ : F → Bool) {X : Set s2_C} (hX : s2_M
  X) : s2_pL r (s2_ps F σ ⁻¹' X ∩ s2_cy F τ) = s2_pL r (s2_cy F τ) * s2_pL r (s2_ps F σ ⁻¹' X) := by
  classical
  have hm := s2_ms F σ; let μ := s2_pL r
  let cs := {S : Set s2_C | ∃ (G : Finset s2_E) (t : s2_E → Set Bool), S = (G : Set s2_E).pi t}
  have hg : (inferInstance : MeasurableSpace s2_C) = .generateFrom cs :=
    le_antisymm (iSup_le fun e ↦ MeasurableSpace.comap_le_iff_le_map.2 fun s _ ↦
      .basic _ ⟨{e}, fun _ ↦ s, by ext; simp⟩) (MeasurableSpace.generateFrom_le fun _ ⟨G, _, h⟩ ↦
        h ▸ .pi G.countable_toSet fun _ _ ↦ .of_discrete)
  have hpi : IsPiSystem cs := by
    rintro _ ⟨G₁, t₁, rfl⟩ _ ⟨G₂, t₂, rfl⟩ _
    refine ⟨G₁ ∪ G₂, fun e ↦ (if e ∈ G₁ then t₁ e else .univ) ∩ (if e ∈ G₂ then t₂ e else .univ),
      Set.ext fun _ ↦ ?_⟩; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_union]; exact ⟨fun ⟨a, b⟩ e _ ↦ ⟨by by_cases h : e ∈ G₁ <;> simp [h, @a e],
      by by_cases h : e ∈ G₂ <;> simp [h, @b e]⟩, fun h ↦ ⟨fun e m ↦ by simpa [m] using
        (h e (.inl m)).1, fun e m ↦ by simpa [m] using (h e (.inr m)).2⟩⟩
  let ν₁ := (μ.restrict (s2_cy F τ)).map (s2_ps F σ); let ν₂ := μ (s2_cy F τ) • μ.map (s2_ps F σ)
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
  suffices h : ν₁ = ν₂ by
    simpa [ν₁, ν₂, Measure.map_apply hm hX, Measure.restrict_apply (hm hX)] using congr_arg (· X) h
  refine ext_of_generate_finite cs hg hpi ?_
    (by simp [ν₁, ν₂, Measure.map_apply hm .univ, Measure.restrict_apply .univ])
  rintro _ ⟨G, t, rfl⟩
  have hG : s2_M ((G : Set s2_E).pi t) := .pi G.countable_toSet fun _ _ ↦ .of_discrete
  simp only [ν₁, ν₂, Measure.map_apply hm hG, Measure.restrict_apply (hm hG), Measure.smul_apply,
    smul_eq_mul]
  by_cases ok : ∀ e : F, e.1 ∈ G → σ e ∈ t e.1
  · let u : s2_E → Set Bool := fun e ↦ if h : e ∈ F then {τ ⟨e, h⟩} else t e
    rw [show s2_ps F σ ⁻¹' (G : Set s2_E).pi t = ((G \ F : Finset s2_E) : Set s2_E).pi t by
      ext; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_sdiff, s2_ps]
      refine ⟨fun h e m ↦ by simpa [m.2] using h e m.1, fun h e m ↦ ?_⟩
      by_cases g : e ∈ F <;> simp only [g, ↓reduceDIte]; exacts [ok ⟨e, g⟩ m, h e ⟨m, g⟩],
      show ((G \ F : Finset s2_E) : Set s2_E).pi t ∩ s2_cy F τ =
        ((F ∪ G \ F : Finset s2_E) : Set s2_E).pi u by
      ext; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
        Finset.mem_sdiff, s2_cy, Set.mem_ofPred, Subtype.forall, u]
      exact ⟨fun ⟨a, b⟩ e h ↦ h.elim (fun g ↦ by simp [g, b e g]) (fun g ↦ by simp [g.2, a e g]),
        fun h ↦ ⟨fun e g ↦ by simpa [g.2] using h e (.inr g),
          fun e g ↦ by simpa [g] using h e (.inl g)⟩⟩, s2_cp]
    simp only [μ, productBondLaw, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete,
      Finset.prod_union Finset.disjoint_sdiff]
    exact congr_arg₂ _ (Finset.prod_congr rfl fun e g ↦ by simp [u, g])
      (Finset.prod_congr rfl fun e g ↦ by simp [u, (Finset.mem_sdiff.1 g).2])
  · push Not at ok; rcases ok with ⟨⟨e, eF⟩, eG, hn⟩
    simp [show s2_ps F σ ⁻¹' (G : Set s2_E).pi t = ∅ from Set.eq_empty_iff_forall_notMem.2
      fun _ h ↦ hn (by simpa [s2_ps, eF] using h e eG)]

private theorem s2_dc (r : s2_E → s2_I) (F : Finset s2_E) {X : Set s2_C} (hX : s2_M X) : s2_pL r X =
  ∑ σ : F → Bool, s2_pL r (s2_cy F σ) * s2_pL r (s2_ps F σ ⁻¹' X) := by
  conv_lhs => rw [show X = ⋃ σ : F → Bool, (s2_ps F σ ⁻¹' X ∩ s2_cy F σ) by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h ↦ ⟨fun e ↦ ω e.1, by convert h; ext; simp [s2_ps], fun _ ↦ rfl⟩, ?_⟩
    rintro ⟨σ, a, b⟩; convert a using 1; ext e; by_cases g : e ∈ F <;> simp [s2_ps, g, @b ⟨e, _⟩]]
  rw [measure_iUnion (fun _ _ h ↦ Set.disjoint_left.2 fun _ a b ↦ h (funext fun e ↦ (a.2
    e).symm.trans (b.2 e))) fun σ ↦ (s2_ms F σ hX).inter ((s2_cp F σ) ▸ .pi F.countable_toSet fun _
    _ ↦ .of_discrete), tsum_fintype]
  exact Finset.sum_congr rfl fun σ _ ↦ s2_pc r F σ σ hX

private theorem s2_ax (μ : Measure s2_C) [IsFiniteMeasure μ] {A : Set s2_C} (hA : s2_M A) {ε : ℝ}
  (hε : 0 < ε) : ∃ (F : Finset s2_E) (C : Set s2_C), DependsOn F C ∧ μ.real (symmDiff A C) < ε := by
  let G : Set s2_C → Prop := fun S ↦ s2_M S ∧
    ∀ {δ : ℝ}, 0 < δ → ∃ F C, DependsOn F C ∧ μ.real (symmDiff S C) < δ
  have hd : ∀ {F S}, DependsOn F S → G S := fun h ↦ ⟨h.1, fun d ↦ ⟨_, _, h, by simpa⟩⟩
  have hu : ∀ {X Y}, G X → G Y → G (X ∪ Y) := fun {X Y} hX hY ↦ ⟨hX.1.union hY.1, fun d ↦ by
    obtain ⟨F₁, C₁, c₁, l₁⟩ := hX.2 (half_pos d); obtain ⟨F₂, C₂, c₂, l₂⟩ := hY.2 (half_pos d)
    exact ⟨F₁ ∪ F₂, C₁ ∪ C₂, ⟨c₁.1.union c₂.1, fun _ _ h ↦ or_congr (c₁.2 _ _ fun e g ↦ h e
      (Finset.mem_union_left _ g)) (c₂.2 _ _ fun e g ↦ h e (Finset.mem_union_right _ g))⟩, by
      linarith [s2_ru (μ := μ) (X := symmDiff (X ∪ Y) (C₁ ∪ C₂)) (Y := symmDiff X C₁) (Z :=
        symmDiff Y C₂) fun _ ↦ by
        simp only [Set.mem_symmDiff, Set.mem_union]; tauto]⟩⟩
  let m : MeasurableSpace s2_C :=
    { MeasurableSet' := G
      measurableSet_empty := hd (F := ∅) ⟨.empty, fun _ _ _ ↦ Iff.rfl⟩
      measurableSet_compl := fun S hS ↦ ⟨hS.1.compl, fun d ↦ by
        obtain ⟨F, C, c, l⟩ := hS.2 d
        refine ⟨F, Cᶜ, ⟨c.1.compl, fun _ _ h ↦ not_congr (c.2 _ _ h)⟩, ?_⟩
        convert l using 2; ext; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto⟩
      measurableSet_iUnion := fun f hf ↦ ⟨.iUnion fun n ↦ (hf n).1, fun d ↦ by
        let B : ℕ → Set s2_C := Nat.rec ∅ fun n s ↦ s ∪ f n
        have hB : ∀ N, G (B N) := Nat.rec (hd (F := ∅) ⟨.empty, fun _ _ _ ↦ Iff.rfl⟩)
          fun n ih ↦ hu ih (hf n)
        have hU : (⋃ N, B N) = ⋃ n, f n := Set.ext fun _ ↦ by
          simp only [Set.mem_iUnion]; refine ⟨fun ⟨N, h⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ⟨n + 1, .inr h⟩⟩
          induction N with | zero => cases h | succ _ ih => exact h.elim ih (⟨_, ·⟩)
        have ht : Filter.Tendsto (fun N ↦ μ.real (B N)) .atTop (nhds (μ.real (⋃ n, f n))) :=
          (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (hU ▸ tendsto_measure_iUnion_atTop
          (monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left))
        obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self _ (half_pos d)))).exists
        obtain ⟨F, C, c, l⟩ := (hB N).2 (half_pos d); have hs : B N ⊆ ⋃ n, f n :=
          hU ▸ Set.subset_iUnion B N
        have hsd : μ.real (symmDiff (⋃ n, f n) (B N)) = μ.real (⋃ n, f n) - μ.real (B N) := by
          rw [show symmDiff (⋃ n, f n) (B N) = (⋃ n, f n) \ B N from Set.ext fun _ ↦
            ⟨fun h ↦ h.elim id fun g ↦ absurd (hs g.1) g.2, .inl⟩, Measure.real,
            measure_sdiff hs (hB N).1.nullMeasurableSet (measure_ne_top μ _),
            ENNReal.toReal_sub_of_le (measure_mono hs) (measure_ne_top μ _)]; rfl
        exact ⟨F, C, c, by linarith [s2_ru (μ := μ) (symmDiff_triangle (⋃ n, f n) (B N) C)]⟩⟩ }
  exact ((show MeasurableSpace.pi ≤ m from iSup_le fun e ↦ MeasurableSpace.comap_le_iff_le_map.2
    fun _ s ↦ hd (F := {e}) ⟨measurable_pi_apply e s, fun _ _ h ↦ by simp [h e (by simp)]⟩)
    A hA).2 hε

private theorem s2_rs (μ : Measure s2_C) [IsFiniteMeasure μ] (X Y : Set s2_C) :
    |μ.real X - μ.real Y| ≤ μ.real (symmDiff X Y) := by
  classical
  have h : ∀ U V, μ.real U - μ.real V ≤ μ.real (symmDiff U V) := fun U V ↦ by
    linarith [s2_ru (μ := μ) (X := U) (Y := V) (Z := symmDiff U V) fun ω u ↦
      if v : ω ∈ V then .inl v else .inr (.inl ⟨u, v⟩)]
  exact abs_sub_le_iff.2 ⟨h X Y, symmDiff_comm Y X ▸ h Y X⟩

private theorem anisoBondLaw_isErgodicLaw (ph pv : Set.Icc (0 : ℝ) 1) :
    IsErgodicLaw (anisoBondLaw ph pv) := by
  let r : s2_E → s2_I := fun e ↦ if e.2 then pv else ph; let μ := s2_aL ph pv
  refine ⟨s2_pS ph pv, fun A hA hinv ↦ ?_⟩
  have hsq : μ.real A = μ.real A * μ.real A := eq_of_abs_sub_le_all fun ε hε ↦ by
    obtain ⟨F, C, hC, hd⟩ := s2_ax μ hA (show 0 < ε / 5 by linarith)
    let M := F.sup fun e ↦ e.1.1.natAbs; let z : s2_V := ((2 * M + 1 : ℕ), 0)
    have hdj : Disjoint F (F.map (s2_se z).toEmbedding) := Finset.disjoint_left.2 fun e eF eG ↦ by
      rcases Finset.mem_map.1 eG with ⟨f, fF, q⟩
      have := Finset.le_sup (f := fun e : s2_E ↦ e.1.1.natAbs) eF
      have := Finset.le_sup (f := fun e : s2_E ↦ e.1.1.natAbs) fF
      have : f.1.1 + (2 * (M : ℤ) + 1) = e.1.1 := by
        simpa [s2_se, z] using congr_arg (fun a : s2_E ↦ a.1.1) q
      omega
    have mp := s2_pS ph pv z
    have hCz : DependsOn (F.map (s2_se z).toEmbedding) (shift z ⁻¹' C) :=
      ⟨mp.1 hC.1, fun _ _ h ↦ hC.2 _ _ fun e g ↦ h _ (Finset.mem_map.2 ⟨e, g, rfl⟩)⟩
    have hi : s2_pL r (C ∩ shift z ⁻¹' C) = s2_pL r C * s2_pL r (shift z ⁻¹' C) := by
      rw [s2_dc r F (hC.1.inter hCz.1), s2_dc r F hC.1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Set.preimage_inter, show s2_ps F σ ⁻¹' (shift z ⁻¹' C) = shift z ⁻¹' C from Set.ext
        fun _ ↦ hCz.2 _ _ fun e g ↦ by simp [s2_ps, Finset.disjoint_right.1 hdj g]]
      have eq : ∀ ω, ω ∈ s2_ps F σ ⁻¹' C ↔ s2_ps F σ (fun _ ↦ false) ∈ C := fun _ ↦
        hC.2 _ _ fun e m ↦ by simp [s2_ps, m]
      by_cases g : s2_ps F σ (fun _ ↦ false) ∈ C
      · simp [show s2_ps F σ ⁻¹' C = .univ from Set.eq_univ_of_forall fun ω ↦ (eq ω).2 g]
      · simp [show s2_ps F σ ⁻¹' C = ∅ from Set.eq_empty_iff_forall_notMem.2 fun ω h ↦ g ((eq ω).1
        h)]
    have hind : μ.real (C ∩ shift z ⁻¹' C) = μ.real C * μ.real C := by
      change (s2_pL r _).toReal = _; rw [hi, ENNReal.toReal_mul]; exact congr_arg _ (s2_pr mp hC.1)
    have h1 := (s2_rs μ A (C ∩ shift z ⁻¹' C)).trans
      (s2_ru (Y := symmDiff A C) (Z := shift z ⁻¹' symmDiff A C) fun ω ↦ by
      have g : ω ∈ shift z ⁻¹' A ↔ ω ∈ A := by rw [hinv z]
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage] at g ⊢
      tauto)
    have h2 : |μ.real C * μ.real C - μ.real A * μ.real A| ≤ 2 * (ε / 5) := by
      rw [show μ.real C * μ.real C - μ.real A * μ.real A =
        (μ.real C - μ.real A) * (μ.real C + μ.real A) by ring, abs_mul, abs_sub_comm,
        abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
      nlinarith [s2_rs μ A C, @measureReal_le_one _ _ μ _ C, @measureReal_le_one _ _ μ _ A,
        abs_nonneg (μ.real A - μ.real C)]
    rw [← hind] at h2; rw [s2_pr mp (hA.symmDiff hC.1)] at h1
    linarith [abs_sub_le (μ.real A) (μ.real (C ∩ shift z ⁻¹' C)) (μ.real A * μ.real A)]
  have hof := ENNReal.ofReal_toReal (measure_ne_top μ A)
  exact (mul_eq_zero.1 (show μ.real A * (μ.real A - 1) = 0 by linarith)).imp
    (fun h ↦ by rw [← hof, show (μ A).toReal = 0 from h, ENNReal.ofReal_zero])
    fun h ↦ by rw [← hof, show (μ A).toReal = 1 from sub_eq_zero.1 h, ENNReal.ofReal_one]

private def s2_fw {n : ℕ} (q : Fin n → s2_I) (σ : Fin n → Bool) : ℝ :=
  ∏ i, if σ i then (q i : ℝ) else 1 - (q i : ℝ)

private def s2_fm {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ σ τ, (∀ i, σ i = true → τ i = true) → f σ ≤ f τ

private theorem s2_sc {n : ℕ} (q : Fin (n + 1) → s2_I) (h : (Fin (n + 1) → Bool) → ℝ) : (∑ σ, s2_fw
  q σ * h σ) = (q 0 : ℝ) * (∑ τ, s2_fw (q ∘ Fin.succ) τ * h (Fin.cons true τ)) + (1 - (q 0 : ℝ)) *
  (∑ τ, s2_fw (q ∘ Fin.succ) τ * h (Fin.cons false τ)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun σ ↦ (σ 0, Fin.tail σ), fun ⟨_, _⟩ ↦ by simp, fun _ ↦ by simp⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk, Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦
    by simp [s2_fw, Fin.prod_univ_succ, mul_assoc]

private theorem s2_fk : ∀ (n : ℕ) (q : Fin n → s2_I) {f g : (Fin n → Bool) → ℝ}, s2_fm f → s2_fm g →
  (∑ σ, s2_fw q σ * f σ) * (∑ σ, s2_fw q σ * g σ) ≤ ∑ σ, s2_fw q σ * (f σ * g σ)
  | 0, _, _, _, _, _ => by simp [s2_fw]
  | n + 1, q, f, g, hf, hg => by
    have hc : ∀ (b : Bool) {σ τ : Fin n → Bool}, (∀ i, σ i = true → τ i = true) → ∀ j, Fin.cons (α
      := fun _ ↦ Bool) b σ j = true → Fin.cons (α := fun _ ↦ Bool) b τ j = true := fun _ _ _ h ↦
      Fin.cases id fun i ↦ h i
    have hft : ∀ {u}, s2_fm u → (∑ τ, s2_fw (q ∘ Fin.succ) τ * u (Fin.cons false τ)) ≤ ∑ τ, s2_fw (q
      ∘ Fin.succ) τ * u (Fin.cons true τ) := fun hu ↦ Finset.sum_le_sum fun τ _ ↦
      mul_le_mul_of_nonneg_left (hu _ _ <| Fin.cases (by simp) fun _ ↦ id)
        (Finset.prod_nonneg fun i _ ↦ by cases τ i; exacts [sub_nonneg.2 (q _).2.2, (q _).2.1])
    have it := s2_fk n (q ∘ Fin.succ) (f := fun τ ↦ f (Fin.cons true τ))
      (g := fun τ ↦ g (Fin.cons true τ)) (fun _ _ h ↦ hf _ _ (hc _ h)) (fun _ _ h ↦ hg _ _ (hc _ h))
    have ic := s2_fk n (q ∘ Fin.succ) (f := fun τ ↦ f (Fin.cons false τ)) (g := fun τ ↦ g (Fin.cons
      false τ)) (fun _ _ h ↦ hf _ _ (hc _ h)) (fun _ _ h ↦ hg _ _ (hc _ h))
    rw [s2_sc q f, s2_sc q g, s2_sc q fun σ ↦ f σ * g σ]
    have p0 : 0 ≤ (q 0 : ℝ) := (q 0).2.1; have p1 : 0 ≤ 1 - (q 0 : ℝ) := sub_nonneg.2 (q 0).2.2
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg p0 p1) (sub_nonneg.2 (hft hf))) (sub_nonneg.2
      (hft hg))]

private theorem s2_rd (r : s2_E → s2_I) (F : Finset s2_E) {X : Set s2_C} (hX : s2_M X) : (s2_pL
  r).real X = ∑ σ : F → Bool, (s2_pL r).real (s2_cy F σ) * (s2_pL r).real (s2_ps F σ ⁻¹' X) := by
  simp [Measure.real, s2_dc r F hX, ENNReal.toReal_sum fun _ _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul]

private theorem productBondLaw_fkg (r : Edge → Set.Icc (0 : ℝ) 1) {A B : Set Configuration}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAi : IsIncreasingEvent A) (hBi : IsIncreasingEvent B) :
    productBondLaw r A * productBondLaw r B ≤ productBondLaw r (A ∩ B) := by
  classical
  let μ := s2_pL r
  suffices hr : μ.real A * μ.real B ≤ μ.real (A ∩ B) by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top μ B),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (A ∩ B)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; exact ENNReal.ofReal_le_ofReal hr
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨F, C, hC, hAC⟩ := s2_ax μ hA hε
  let eF := F.equivFin.symm; let eC : (Fin F.card → Bool) ≃ (F → Bool) := eF.arrowCongr (.refl _)
  let q : Fin F.card → s2_I := fun i ↦ r (eF i).1
  have hw : ∀ σ, μ.real (s2_cy F (eC σ)) = s2_fw q σ := fun σ ↦ by
    have nn : ∀ e : F, 0 ≤ if eC σ e then (r e.1 : ℝ) else 1 - (r e.1 : ℝ) := fun e ↦ by
      cases eC σ e; exacts [sub_nonneg.2 (r e.1).2.2, (r e.1).2.1]
    rw [Measure.real, s2_lC, ← ENNReal.ofReal_prod_of_nonneg fun e _ ↦ nn e,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ nn e), s2_fw, ← eF.prod_comp]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [eC, q]
  have hm : ∀ {S}, IsIncreasingEvent S → s2_fm fun σ ↦ μ.real (s2_ps F (eC σ) ⁻¹' S) :=
    fun hS _ _ h ↦ s2_rm fun _ hω ↦ hS _ _ (fun e he ↦ by
      by_cases g : e ∈ F
      · simp only [s2_ps, g, ↓reduceDIte, eC, Equiv.arrowCongr_apply] at he ⊢
        exact h (eF.symm ⟨e, g⟩) he
      · simpa [s2_ps, g] using he) hω
  have hf : μ.real A * μ.real B ≤ ∑ σ, μ.real (s2_cy F σ) * (μ.real (s2_ps F σ ⁻¹' A) * μ.real
    (s2_ps F σ ⁻¹' B)) := by
    simp only [μ, s2_rd r F hA, s2_rd r F hB, ← eC.sum_comp]
    simpa only [← hw] using s2_fk F.card q (hm hAi) (hm hBi)
  refine hf.trans ((Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (c := μ.real (s2_ps F σ
    ⁻¹' (A ∩ B)) + μ.real (s2_ps F σ ⁻¹' symmDiff A C)) ?_ measureReal_nonneg).trans ?_)
  · by_cases g : s2_ps F σ (fun _ ↦ false) ∈ C
    · refine (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans
        (s2_ru fun ω b ↦ if a : s2_ps F σ ω ∈ A then .inl ⟨a, b⟩
          else .inr (.inr ⟨(hC.2 _ _ fun e m ↦ by simp [s2_ps, m]).1 g, a⟩))
    · refine (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
        ((s2_rm fun _ a ↦ .inl ⟨a, fun c ↦ g ((hC.2 _ _ fun e m ↦ by simp [s2_ps, m]).1 c)⟩).trans
          (le_add_of_nonneg_left measureReal_nonneg))
  · simp only [μ, mul_add, Finset.sum_add_distrib, ← s2_rd r F (hA.inter hB),
      ← s2_rd r F (hA.symmDiff hC.1)]; linarith

private noncomputable def s2_pt (F : Finset s2_E) (pat ω : s2_C) : s2_C :=
  fun e ↦ if e ∈ F then pat e else ω e

private theorem s2_fe {ph pv : s2_I} (p0 : 0 < (ph : ℝ)) (p1 : (ph : ℝ) < 1) (q0 : 0 < (pv : ℝ)) (q1
  : (pv : ℝ) < 1) (F : Finset s2_E) (pat : s2_C) {S T : Set s2_C} (hS : s2_M S) (hp : 0 < s2_aL ph
  pv S) (hs : s2_pt F pat '' S ⊆ T) : 0 < s2_aL ph pv T := by
  let r : s2_E → s2_I := fun e ↦ if e.2 then pv else ph
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s2_dc r F hS ▸ hp.ne')
  let τ : F → Bool := fun e ↦ pat e.1; have hτ : s2_pL r (s2_cy F τ) ≠ 0 := by
    rw [s2_lC, Finset.prod_ne_zero_iff]; intro e _; refine (ENNReal.ofReal_pos.2 ?_).ne'
    cases τ e <;> cases g : e.1.2 <;> simp only [r, g, ↓reduceIte, Bool.false_eq_true, sub_pos]
      <;> linarith
  refine pos_iff_ne_zero.2 fun hT ↦ mul_ne_zero hτ (right_ne_zero_of_mul hσ) ?_
  rw [← s2_pc r F σ τ hS]; exact measure_mono_null (fun ω ⟨a, b⟩ ↦ hs ⟨s2_ps F σ ω, a,
    funext fun e ↦ by by_cases g : e ∈ F <;> simp [s2_pt, s2_ps, g, @b ⟨e, _⟩, τ]⟩) hT

private def s2_ga (x y : s2_V) : Prop := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1

private theorem s2_gA {ω : s2_C} {x y : s2_V} (h : openAdj ω x y) : s2_ga x y := by
  rcases h with ⟨⟨⟨_, _⟩, _ | _⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [s2_ga, step, ↓reduceIte, Bool.false_eq_true, Prod.fst_add, Prod.snd_add] <;> omega

private theorem s2_gE {x y : s2_V} (h : s2_ga x y) : ∃ e : s2_E, (x = e.1 ∧ y = e.1 + step e.2) ∨ (y
  = e.1 ∧ x = e.1 + step e.2) := by
  simp only [s2_ga] at h; by_cases hx : (x.1 - y.1).natAbs = 1
  · exact if g : x.1 ≤ y.1 then ⟨(x, false), .inl ⟨rfl, by ext <;> simp [step] <;> omega⟩⟩
      else ⟨(y, false), .inr ⟨rfl, by ext <;> simp [step] <;> omega⟩⟩
  · exact if g : x.2 ≤ y.2 then ⟨(x, true), .inl ⟨rfl, by ext <;> simp [step] <;> omega⟩⟩
      else ⟨(y, true), .inr ⟨rfl, by ext <;> simp [step] <;> omega⟩⟩

private theorem s2_z1 {x y : s2_V} (h : s2_ga x y) :
    s2_l1 y ≤ s2_l1 x + 1 ∧ s2_l1 x ≤ s2_l1 y + 1 := by simp only [s2_ga, s2_l1] at *; omega

private noncomputable def s2_dE (R : ℕ) : Finset s2_E :=
  (s2_bV R ×ˢ Finset.univ).filter fun e ↦ s2_l1 e.1 ≤ R ∧ s2_l1 (e.1 + step e.2) ≤ R

private theorem s2_md {R : ℕ} {e : s2_E} : e ∈ s2_dE R ↔ s2_l1 e.1 ≤ R ∧ s2_l1 (e.1 + step e.2) ≤ R
  := by
  simp only [s2_dE, Finset.mem_filter, Finset.mem_product, s2_mB, Finset.mem_univ, and_true,
    and_iff_right_iff_imp]; rintro ⟨h, _⟩; simp only [boxSet, Set.mem_ofPred, s2_l1] at *; omega

private theorem s2_ls {L : s2_V → ℕ} {R : ℕ} {ω : s2_C} {u : s2_V} (hL : ∀ {x y}, openAdj ω x y → L
  x ≤ R → R < L y → L x = R) (hf : {z | L z ≤ R}.Finite) (hu : L u ≤ R) (hi : (openCluster ω
  u).Infinite) : ∃ x, L x = R ∧ s2_rt (openAdj ω) u x ∧ s2_nf (fun a b ↦ (R < L a ∨ R < L b) ∧
  openAdj ω a b) x := by
  let X := fun a b ↦ (R < L a ∨ R < L b) ∧ openAdj ω a b
  have hp : ∀ {w}, s2_rt (openAdj ω) u w → R < L w → ∃ x, L x = R ∧ s2_rt (openAdj ω) u x ∧ s2_rt X
    x w := fun h hw ↦ by
    induction h with
    | refl => omega
    | @tail a _ ua ab ih => exact if ha : L a ≤ R
        then ⟨a, hL ab ha hw, ua, .single ⟨.inr hw, ab⟩⟩
        else let ⟨x, e, ux, xa⟩ := ih (not_le.1 ha); ⟨x, e, ux, xa.tail ⟨.inr hw, ab⟩⟩
  by_contra h; push Not at h
  have fs : {x | L x = R ∧ s2_rt (openAdj ω) u x}.Finite := hf.subset fun _ g ↦ g.1.le
  refine (hi.sdiff hf) ((fs.biUnion fun x g ↦ Set.not_infinite.1 (h x g.1 g.2)).subset fun _ g ↦ ?_)
  obtain ⟨x, a, b, c⟩ := hp g.1 (not_le.1 g.2); exact Set.mem_biUnion ⟨a, b⟩ c

private def s2_dX (R : ℕ) (ω : s2_C) (x y : s2_V) : Prop :=
  (R < s2_l1 x ∨ R < s2_l1 y) ∧ openAdj ω x y

private theorem s2_lD {R : ℕ} {ω : s2_C} {u : s2_V} (hu : s2_l1 u ≤ R) (hi : (openCluster ω
  u).Infinite) : ∃ x, s2_l1 x = R ∧ s2_rt (openAdj ω) u x ∧ s2_nf (s2_dX R ω) x :=
  s2_ls (fun ab _ _ ↦ by have := (s2_z1 (s2_gA ab)).1; omega) (s2_fl R) hu hi

private def s2_iw (v : s2_V) : s2_V :=
  if 0 < v.1 then (v.1 - 1, v.2) else if v.1 < 0 then (v.1 + 1, v.2)
  else if 0 < v.2 then (0, v.2 - 1) else if v.2 < 0 then (0, v.2 + 1) else 0

private theorem s2_iS {v : s2_V} (hv : 0 < s2_l1 v) : s2_l1 (s2_iw v) = s2_l1 v - 1 ∧ s2_ga v (s2_iw
  v) := by
  unfold s2_iw; split_ifs <;> simp only [s2_l1, s2_ga] at hv ⊢ <;> omega

private theorem s2_e0 {v : s2_V} (h : s2_l1 v = 0) : v = 0 := by
  ext <;> simp only [s2_l1, Prod.fst_zero, Prod.snd_zero] at h ⊢ <;> omega

private theorem s2_iL (k : ℕ) (v : s2_V) : s2_l1 (s2_iw^[k] v) = s2_l1 v - k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; by_cases h : 0 < s2_l1 v; · rw [(s2_iS h).1]; omega
    · rw [s2_e0 (Nat.eq_zero_of_not_pos h)]; simp [s2_iw, s2_l1]

private theorem s2_r0 {R : ℕ} {ω : s2_C} (ha : ∀ e ∈ s2_dE R, ω e = true) : ∀ k u, s2_l1 u = k → k ≤
  R → s2_rt (openAdj ω) u 0
  | 0, _, hk, _ => s2_e0 hk ▸ .refl
  | k + 1, u, hk, hR => by
    obtain ⟨hl, hg⟩ := s2_iS (v := u) (by omega); obtain ⟨e, he⟩ := s2_gE hg
    refine .head ⟨e, ha e ?_, he⟩ (s2_r0 ha k (s2_iw u) (by omega) (by omega))
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [s2_md, ← b, ← a] <;> omega

private def s2_2I : Set s2_C :=
  {ω | ∃ u v, (openCluster ω u).Infinite ∧ (openCluster ω v).Infinite ∧ ¬ s2_rt (openAdj ω) u v}

private def s2_3I : Set s2_C := {ω | ∃ u : Fin 3 → s2_V, (∀ i, (openCluster ω (u i)).Infinite) ∧ ∀ i
  j, i ≠ j → ¬ s2_rt (openAdj ω) (u i) (u j)}

private theorem s2_m2 : s2_M s2_2I := s2_mX fun u ↦ s2_mX fun v ↦
  (s2_mI s2_mA u).inter <| (s2_mI s2_mA v).inter (s2_mt s2_mA u v).compl

private theorem s2_np {α : Type*} [Countable α] {R : s2_C → s2_V → s2_V → Prop} (hR : ∀ x y, s2_M {ω
  | R ω x y}) (f : α → s2_V) : s2_M {ω | ∀ i j, i ≠ j → ¬ s2_rt (R ω) (f i) (f j)} := s2_mL fun i ↦
  s2_mL fun j ↦ by
    simp only [imp_iff_not_or]; exact (s2_mC (i ≠ j)).compl.union (s2_mt hR (f i) (f j)).compl

private theorem s2_m3 : s2_M s2_3I :=
  s2_mX fun u ↦ (s2_mL fun i ↦ s2_mI s2_mA (u i)).inter (s2_np s2_mA u)

private theorem s2_nS (z : s2_V) (ω : s2_C) (u : s2_V) : (openCluster (shift z ω) u).Infinite ↔
  (openCluster ω (u + z)).Infinite := s2_eI (.addRight z) (s2_as z ω) u

private theorem s2_sA {ph pv : s2_I} (p0 : 0 < (ph : ℝ)) (p1 : (ph : ℝ) < 1) (q0 : 0 < (pv : ℝ)) (q1
  : (pv : ℝ) < 1) (h2 : s2_aL ph pv s2_2I ≠ 0) : 0 < s2_aL ph pv s2_3I := by
  classical
  by_contra h3; let μ := s2_aL ph pv
  have h21 : μ s2_2I = 1 := ((anisoBondLaw_isErgodicLaw ph pv).2 s2_2I s2_m2 fun z ↦ Set.ext
    fun ω ↦ by
      simp only [Set.mem_preimage, s2_2I, Set.mem_ofPred, s2_nS, s2_eR (.addRight z) (s2_as z ω)]
      exact ⟨fun ⟨u, v, h⟩ ↦ ⟨u + z, v + z, h⟩,
        fun ⟨u, v, h⟩ ↦ ⟨u - z, v - z, by simpa using h⟩⟩).resolve_left h2
  let S : ℕ → Set s2_C := fun R ↦ {ω | ∃ u v, s2_l1 u ≤ R ∧ s2_l1 v ≤ R ∧
    (openCluster ω u).Infinite ∧ (openCluster ω v).Infinite ∧ ¬ s2_rt (openAdj ω) u v} \ s2_3I
  have ⟨R, hRp⟩ : ∃ R, 0 < μ (S R) := by
    by_contra ha; push Not at ha
    have h0 : μ (s2_2I \ s2_3I) = 0 := measure_mono_null (t := ⋃ R, S R) (fun _ ⟨⟨u, v, h⟩, n⟩ ↦
      Set.mem_iUnion.2 ⟨max (s2_l1 u) (s2_l1 v), ⟨u, v, le_max_left _ _, le_max_right _ _, h⟩, n⟩)
      (measure_iUnion_null_iff.2 fun R ↦ nonpos_iff_eq_zero.1 (ha R))
    exact one_ne_zero <| h21.symm.trans <| measure_mono_null (fun ω h ↦
      if g : ω ∈ s2_3I then .inr g else .inl ⟨h, g⟩)
      (measure_union_null h0 (nonpos_iff_eq_zero.1 (not_lt.1 h3)))
  refine (s2_fe p0 p1 q0 q1 (s2_dE R) (fun _ ↦ true) ((s2_mX fun u ↦ s2_mX fun v ↦ (s2_mC _).inter
    <| (s2_mC _).inter <| (s2_mI s2_mA u).inter <| (s2_mI s2_mA v).inter (s2_mt s2_mA u
    v).compl).diff s2_m3) hRp ?_).ne' ((prob_compl_eq_zero_iff s2_m2).2 h21)
  rintro _ ⟨ω, ⟨⟨u, v, uR, vR, uI, vI, nuv⟩, n3⟩, rfl⟩ ⟨a, b, aI, bI, nab⟩
  let ω' := s2_pt (s2_dE R) (fun _ ↦ true) ω
  have c0 : ∀ z, s2_l1 z ≤ R → s2_rt (openAdj ω') z 0 :=
    fun z h ↦ s2_r0 (fun e g ↦ by simp [ω', s2_pt, g]) _ z rfl h
  have a0 : ∀ w, (openCluster ω' w).Infinite → s2_rt (openAdj ω') w 0 := fun w wI ↦ by
    by_contra nw; have wI' : (openCluster ω w).Infinite := wI.mono fun _ h ↦ by induction h with
      | refl => exact .refl
      | @tail x _ wx xy ih =>
        have := Nat.lt_of_not_ge fun g ↦ nw (wx.trans (c0 x g)); rcases xy with ⟨e, he, g⟩
        have nm : e ∉ s2_dE R := fun m ↦ by
          rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [s2_md] at m <;> omega
        exact ih.tail ⟨e, by simpa [ω', s2_pt, nm] using he, g⟩
    have nc : ∀ {z}, s2_l1 z ≤ R → ¬ s2_rt (openAdj ω) z w := fun zR h ↦ nw ((s2_sy
      (fun _ _ ↦ s2_aS) (s2_mn (fun _ _ ⟨e, he, g⟩ ↦
        ⟨e, by by_cases m : e ∈ s2_dE R <;> simp [ω', s2_pt, m, he], g⟩) h)).trans (c0 _ zR))
    have sy : ∀ {p q}, s2_rt (openAdj ω) p q → s2_rt (openAdj ω) q p := s2_sy fun _ _ ↦ s2_aS
    exact n3 ⟨![u, v, w], fun i ↦ by fin_cases i <;> assumption, fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [mt sy nuv, nc uR, nc vR, mt sy (nc uR),
        mt sy (nc vR)]⟩
  exact nab ((a0 a aI).trans (s2_sy (fun _ _ ↦ s2_aS) (a0 b bI)))

private def s2_dl (t : s2_V) (ω : s2_C) := openAdjIn ({t}ᶜ) ω

private theorem s2_dS {t : s2_V} {ω : s2_C} {u w : s2_V} : s2_rt (s2_dl t ω) u w → s2_rt (s2_dl t ω)
  w u := s2_sy fun _ _ ⟨a, b, c⟩ ↦ ⟨b, a, s2_aS c⟩

private def s2_ac (u v : s2_V) : Prop := ∃ k, s2_iw^[k] v = u

private theorem s2_aE {u v : s2_V} (h : s2_ac u v) : s2_l1 u ≤ s2_l1 v ∧ s2_iw^[s2_l1 v - s2_l1 u] v
  = u := by
  rcases h with ⟨k, rfl⟩; refine ⟨by rw [s2_iL]; omega, ?_⟩
  by_cases h0 : 0 < s2_l1 (s2_iw^[k] v); · rw [s2_iL] at h0 ⊢; congr 1; omega
  · have h1 := Nat.eq_zero_of_not_pos h0; have : s2_l1 v ≤ k := by rw [s2_iL] at h1; omega
    exact (s2_e0 (by rw [s2_iL]; omega)).trans (s2_e0 h1).symm

private theorem s2_tr {R : ℕ} (hR : 2 ≤ R) {x : Fin 3 → s2_V} (hx : ∀ i, s2_l1 (x i) = R) (hne : ∀ i
  j, i ≠ j → x i ≠ x j) : ∃ (pat : s2_C) (t : s2_V) (a : Fin 3 → s2_V), s2_l1 t < R ∧ (∀ u v,
  openAdj pat u v → s2_l1 u ≤ R ∧ (s2_l1 u = R → ∃ i, u = x i)) ∧ (∀ i, openAdj pat t (a i) ∧ s2_rt
  (s2_dl t pat) (a i) (x i)) ∧ ∀ i j, i ≠ j → ¬ s2_rt (s2_dl t pat) (x i) (x j) := by
  classical
  let ok : s2_V → Prop := fun v ↦ 0 < s2_l1 v ∧ (s2_l1 v < R ∨ ∃ i, v = x i)
  let rl : s2_V → s2_V → Prop := fun u v ↦ (ok u ∧ v = s2_iw u) ∨ (ok v ∧ u = s2_iw v)
  let pat : s2_C := fun e ↦ if rl e.1 (e.1 + step e.2) then true else false
  have ha : ∀ u v, openAdj pat u v ↔ rl u v := fun u v ↦ ⟨fun ⟨e, he, h⟩ ↦ by
      have r : rl e.1 (e.1 + step e.2) := by by_contra n; simp [pat, n] at he
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [r, r.symm],
     fun r ↦ let ⟨e, he⟩ := s2_gE (r.elim (fun ⟨a, b⟩ ↦ b ▸ (s2_iS a.1).2) fun ⟨a, b⟩ ↦ by
        have := (s2_iS a.1).2; rw [b]; simp only [s2_ga] at *; omega)
      ⟨e, if_pos (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [r, r.symm]), he⟩⟩
  have okL : ∀ {v}, ok v → s2_l1 v ≤ R := by rintro _ ⟨_, h | ⟨i, rfl⟩⟩ <;> [omega; exact (hx i).le]
  have okX : ∀ i, ok (x i) := fun i ↦ ⟨by rw [hx i]; omega, .inr ⟨i, rfl⟩⟩
  have hbd : ∀ u v, openAdj pat u v → s2_l1 u ≤ R ∧ (s2_l1 u = R → ∃ i, u = x i) := fun u v h ↦ by
    rcases (ha u v).1 h with ⟨g, _⟩ | ⟨g, rfl⟩
    · exact ⟨okL g, fun _ ↦ g.2.resolve_left (by omega)⟩
    · have := (s2_iS g.1).1; have := okL g; exact ⟨by omega, fun _ ↦ by omega⟩
  have a0 : ∀ v, s2_ac 0 v := fun v ↦ ⟨s2_l1 v, s2_e0 (by simp [s2_iL])⟩
  obtain ⟨t, htC, htm⟩ := Finset.exists_max_image
    ((s2_bV R).filter fun z ↦ ∃ i j, i ≠ j ∧ s2_ac z (x i) ∧ s2_ac z (x j)) s2_l1
    ⟨0, Finset.mem_filter.2 ⟨s2_mB.2 (by simp [boxSet]), 0, 1, by simp, a0 _, a0 _⟩⟩
  obtain ⟨i₀, i₁, h01, ti₀, ti₁⟩ := (Finset.mem_filter.1 htC).2
  have htR : s2_l1 t < R := Nat.lt_of_le_of_ne ((s2_aE ti₀).1.trans (hx i₀).le) fun e ↦ by
    have e0 := (s2_aE ti₀).2; have e1 := (s2_aE ti₁).2
    rw [hx i₀, e, Nat.sub_self] at e0; rw [hx i₁, e, Nat.sub_self] at e1
    exact hne _ _ h01 (e0.trans e1.symm)
  have wk : ∀ m y, (s2_l1 y < R ∨ ok y) → (∀ j ≤ m, s2_iw^[j] y ≠ t) →
      s2_rt (s2_dl t pat) y (s2_iw^[m] y) := fun m ↦ by induction m with
    | zero => exact fun _ _ _ ↦ .refl
    | succ m ih =>
      intro y ho nt; by_cases y0 : 0 < s2_l1 y
      · have oy : ok y := ho.elim (⟨y0, .inl ·⟩) id
        have := (s2_iS y0).1; have := okL oy
        exact .head ⟨nt 0 (Nat.zero_le _), nt 1 (by omega), (ha _ _).2 (.inl ⟨oy, rfl⟩)⟩
          (ih (s2_iw y) (.inl (by omega)) fun j hj ↦ by
            simpa [Function.iterate_succ_apply] using nt (j + 1) (Nat.succ_le_succ hj))
      · rw [s2_e0 (Nat.eq_zero_of_not_pos y0),
          s2_e0 (v := s2_iw^[m + 1] 0) (by rw [s2_iL]; simp [s2_l1])]
  have mkC : ∀ i, s2_ac t (x i) → ∃ c, s2_l1 c = s2_l1 t + 1 ∧ s2_iw c = t ∧ s2_ac c (x i) ∧ openAdj
    pat t c ∧ s2_rt (s2_dl t pat) c (x i) := fun i hti ↦ by
    let k := R - s2_l1 t - 1; let c := s2_iw^[k] (x i)
    have lc : s2_l1 c = s2_l1 t + 1 := by simp only [c, s2_iL, hx i]; omega
    have ct : s2_iw c = t := by
      simpa [c, hx i, show R - s2_l1 t = k + 1 by omega, Function.iterate_succ_apply']
        using (s2_aE hti).2
    exact ⟨c, lc, ct, ⟨k, rfl⟩, (ha t c).2 (.inr ⟨⟨by omega, if h : s2_l1 c < R then .inl h
      else .inr ⟨i, by simp [c, show k = 0 by omega]⟩⟩, ct.symm⟩),
      s2_dS (wk k (x i) (.inr (okX i)) fun j hj g ↦ by
        have := congr_arg s2_l1 g; rw [s2_iL, hx i] at this; omega)⟩
  have hbr : ∀ i, ∃ b, openAdj pat t b ∧ s2_rt (s2_dl t pat) b (x i) := fun i ↦ by
    by_cases hti : s2_ac t (x i); · obtain ⟨c, _, _, _, a, b⟩ := mkC i hti; exact ⟨c, a, b⟩
    have t0 : 0 < s2_l1 t := Nat.pos_of_ne_zero fun z ↦ hti (s2_e0 z ▸ a0 _)
    have tl := (s2_iS t0).1
    have p1 : s2_rt (s2_dl t pat) (s2_iw t) 0 :=
      s2_e0 (v := s2_iw^[s2_l1 t - 1] (s2_iw t)) (by rw [s2_iL, tl, Nat.sub_self]) ▸
        wk (s2_l1 t - 1) (s2_iw t) (.inl (by omega)) fun j _ g ↦ by
          have := congr_arg s2_l1 g; rw [s2_iL] at this; omega
    have p2 : s2_rt (s2_dl t pat) (x i) 0 :=
      s2_e0 (v := s2_iw^[R] (x i)) (by rw [s2_iL, hx i, Nat.sub_self]) ▸
        wk R (x i) (.inr (okX i)) fun j _ g ↦ hti ⟨j, g⟩
    exact ⟨s2_iw t, (ha _ _).2 (.inl ⟨⟨t0, .inl htR⟩, rfl⟩), p1.trans (s2_dS p2)⟩
  refine ⟨pat, t, fun i ↦ (hbr i).choose, htR, hbd, fun i ↦ (hbr i).choose_spec, fun i j hij h ↦ ?_⟩
  have sep : ∀ {p q}, p ≠ q → s2_ac t (x p) → ¬ s2_rt (s2_dl t pat) (x p) (x q) :=
    fun {p _} pq tp hpq ↦ by
      obtain ⟨c, lc, ct, ac, _, _⟩ := mkC _ tp
      have cq : ∀ {w}, s2_rt (s2_dl t pat) (x p) w → s2_ac c w := fun hr ↦ by induction hr with
        | refl => exact ac
        | @tail _ _ _ uv ih =>
          rcases ih with ⟨k, rfl⟩; rcases (ha _ _).1 uv.2.2 with ⟨_, rfl⟩ | ⟨_, g⟩
          · cases k with | zero => exact absurd ct uv.2.1 | succ k => exact ⟨k, by simp⟩
          · exact ⟨k + 1, by rw [Function.iterate_succ_apply, ← g]⟩
      have := htm c (Finset.mem_filter.2 ⟨s2_mB.2 (by
        have := (s2_aE ac).1.trans (hx _).le; simp only [boxSet, Set.mem_ofPred, s2_l1] at *
        omega), _, _, pq, ac, cq hpq⟩); omega
  by_cases ti : s2_ac t (x i); · exact sep hij ti h
  by_cases tj : s2_ac t (x j); · exact sep hij.symm tj (s2_dS h)
  have : i = i₀ ∨ i = i₁ ∨ j = i₀ ∨ j = i₁ := by simp only [Fin.ext_iff] at h01 hij ⊢; omega
  rcases this with rfl | rfl | rfl | rfl; exacts [ti ti₀, ti ti₁, tj ti₀, tj ti₁]

private def s2_tf (ω : s2_C) (t : s2_V) : Prop := ∃ a : Fin 3 → s2_V, (∀ i, openAdj ω t (a i) ∧
  s2_nf (s2_dl t ω) (a i)) ∧ ∀ i j, i ≠ j → ¬ s2_rt (s2_dl t ω) (a i) (a j)

private theorem s2_mT (t : s2_V) : s2_M {ω | s2_tf ω t} := s2_mX fun a ↦
  (s2_mL fun i ↦ (s2_mA t (a i)).inter (s2_mI (s2_mi _) (a i))).inter (s2_np (s2_mi _) a)

private theorem s2_tS (t : s2_V) (ω : s2_C) : s2_tf (shift t ω) 0 ↔ s2_tf ω t := by
  have hd : ∀ x y, s2_dl 0 (shift t ω) x y ↔ s2_dl t ω (x + t) (y + t) := fun _ _ ↦ by
    simp [s2_dl, openAdjIn, s2_as]
  have ha : ∀ z, openAdj (shift t ω) 0 z ↔ openAdj ω t (z + t) :=
    fun z ↦ by simpa using s2_as t ω 0 z
  exact ⟨fun ⟨a, h, n⟩ ↦ ⟨fun i ↦ a i + t, fun i ↦ ⟨(ha _).1 (h i).1, (s2_eI (.addRight t) hd _).1
    (h i).2⟩, fun i j g ↦ mt (s2_eR (.addRight t) hd (a i) (a j)).2 (n i j g)⟩,
    fun ⟨a, h, n⟩ ↦ ⟨fun i ↦ a i - t, fun i ↦ ⟨(ha _).2 (by simpa using (h i).1),
      (s2_eI (.addRight t) hd _).2 (by simpa using (h i).2)⟩,
      fun i j g ↦ by rw [s2_eR (.addRight t) hd]; simpa using n i j g⟩⟩

private theorem s2_sB {ph pv : s2_I} (p0 : 0 < (ph : ℝ)) (p1 : (ph : ℝ) < 1) (q0 : 0 < (pv : ℝ)) (q1
  : (pv : ℝ) < 1) (h3 : 0 < s2_aL ph pv s2_3I) : 0 < s2_aL ph pv {ω | s2_tf ω 0} := by
  let Ev : ℕ → (Fin 3 → s2_V) → Set s2_C := fun R x ↦ {ω | 2 ≤ R ∧ (∀ i, s2_l1 (x i) = R) ∧ (∀ i,
    s2_nf (s2_dX R ω) (x i)) ∧ ∀ i j, i ≠ j → ¬ s2_rt (s2_dX R ω) (x i) (x j)}
  have ⟨R, x, hp⟩ : ∃ R x, 0 < s2_aL ph pv (Ev R x) := by
    by_contra ha; push Not at ha
    refine h3.ne' (measure_mono_null (t := ⋃ (R) (x), Ev R x) (fun ω ⟨u, uI, nu⟩ ↦ ?_)
      (measure_iUnion_null_iff.2 fun R ↦ measure_iUnion_null_iff.2 fun x ↦ nonpos_iff_eq_zero.1 (ha
      R x)))
    let R := max 2 (Finset.univ.sup fun i ↦ s2_l1 (u i))
    choose x hx using fun i ↦ s2_lD (R := R) ((Finset.le_sup (f := fun i ↦ s2_l1 (u i))
      (Finset.mem_univ i)).trans (le_max_right _ _)) (uI i)
    exact Set.mem_iUnion.2 ⟨R, Set.mem_iUnion.2 ⟨x, le_max_left _ _, fun i ↦ (hx i).1, fun i ↦ (hx
      i).2.2, fun i j h g ↦ nu i j h (((hx i).2.1.trans (s2_mn (fun _ _ k ↦ k.2) g) ).trans (s2_sy
      (fun _ _ ↦ s2_aS) (hx j).2.1))⟩⟩
  have dM : ∀ a b, s2_M {ω | s2_dX R ω a b} := fun a b ↦ (s2_mC _).inter (s2_mA a b)
  obtain ⟨_, hR, hxR, _, hn₀⟩ := nonempty_of_measure_ne_zero hp.ne'
  obtain ⟨pat, t, a, htR, hbd, hbr, hdn⟩ := s2_tr hR hxR fun i j h g ↦ hn₀ i j h (g ▸ .refl)
  have hpin : ∀ {ω u v}, openAdj pat u v → openAdj (s2_pt (s2_dE R) pat ω) u v := by
    rintro ω u v ⟨e, he, g⟩
    have hu := (hbd u v ⟨e, he, g⟩).1; have hv := (hbd v u ⟨e, he, g.symm⟩).1
    exact ⟨e, by simp [s2_pt, show e ∈ s2_dE R by
      rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact s2_md.2 ⟨‹_›, ‹_›⟩, he], g⟩
  have htp : 0 < s2_aL ph pv {ω | s2_tf ω t} := s2_fe p0 p1 q0 q1 (s2_dE R) pat ((s2_mC _).inter <|
    (s2_mC _).inter <| (s2_mL fun i ↦ s2_mI dM (x i)).inter (s2_np dM x)) hp <| by
    rintro _ ⟨ω, ⟨_, _, hI, hxn⟩, rfl⟩; let ω' := s2_pt (s2_dE R) pat ω
    have to' : ∀ {p q}, s2_rt (s2_dl t pat) p q → s2_rt (s2_dl t ω') p q :=
      s2_mn fun _ _ ⟨u, v, w⟩ ↦ ⟨u, v, hpin w⟩
    refine ⟨a, fun i ↦ ⟨hpin (hbr i).1, (hI i).mono fun _ w ↦ (to' (hbr i).2).trans
      (s2_mn (fun p q ⟨pq, e, he, g⟩ ↦ by
        have nm : e ∉ s2_dE R := fun m ↦ by
          rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [s2_md] at m <;> omega
        have ⟨h1, h2⟩ := s2_z1 (s2_gA ⟨e, he, g⟩)
        exact ⟨fun k ↦ by rw [k] at pq h1; omega, fun k ↦ by rw [k] at pq h2; omega,
          e, by simp [ω', s2_pt, nm, he], g⟩) w)⟩, fun i j hij h ↦ ?_⟩
    have cl : ∀ {z}, s2_rt (s2_dl t ω') (x i) z → s2_rt (s2_dl t pat) (x i) z ∨
        R ≤ s2_l1 z ∧ s2_rt (s2_dX R ω) (x i) z := fun hr ↦ by induction hr with
      | refl => exact .inl .refl
      | @tail u v _ uv ih =>
        rcases uv with ⟨ut, vt, e, he, g⟩; by_cases m : e ∈ s2_dE R
        · have pe : openAdj pat u v := ⟨e, by simpa [ω', s2_pt, m] using he, g⟩
          refine ih.elim (fun xu ↦ .inl (xu.tail ⟨ut, vt, pe⟩)) fun ⟨uR, xu⟩ ↦ ?_
          obtain ⟨k, rfl⟩ := (hbd u v pe).2 ((hbd u v pe).1.antisymm uR)
          exact (eq_or_ne i k).elim (fun q ↦ .inl (q ▸ .single ⟨ut, vt, pe⟩))
            (absurd xu <| hxn i k ·)
        · have oe : ω e = true := by simpa [ω', s2_pt, m] using he
          have dx : s2_dX R ω u v :=
            ⟨by rw [s2_md] at m; rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, e, oe, g⟩
          have dl := dx.1; have ⟨_, _⟩ := s2_z1 (s2_gA ⟨e, oe, g⟩)
          refine ih.elim (fun xu ↦ ?_) fun ⟨_, xu⟩ ↦ .inr ⟨by omega, xu.tail dx⟩
          cases xu with
          | refl => exact .inr ⟨by have := hxR i; omega, .single dx⟩
          | @tail u' _ xu' ls =>
            have := (hbd u u' (s2_aS ls.2.2)).1
            obtain ⟨k, rfl⟩ := (hbd u u' (s2_aS ls.2.2)).2 (by have := hxR i; omega)
            exact (eq_or_ne i k).elim (fun q ↦ .inr ⟨by omega, q ▸ .single dx⟩)
              (absurd (xu'.tail ls) <| hdn i k ·)
    exact (cl ((s2_dS (to' (hbr i).2)).trans (h.trans (to' (hbr j).2)))).elim
      (hdn i j hij) fun g ↦ hxn i j hij g.2
  rwa [← (s2_pS ph pv t).measure_preimage (s2_mT 0).nullMeasurableSet,
    show shift t ⁻¹' {ω | s2_tf ω 0} = {ω | s2_tf ω t} from Set.ext (s2_tS t)]

private def s2_rF (S : Finset s2_V) (adj : s2_V → s2_V → Prop) :=
  s2_rt fun x y ↦ x ∈ S ∧ y ∈ S ∧ adj x y

private def s2_tF (V B : Finset s2_V) (adj : s2_V → s2_V → Prop) (t : s2_V) : Prop := ∃ a : Fin 3 →
  s2_V, (∀ i, a i ∈ V.erase t ∧ adj t (a i) ∧ ∃ x ∈ B, s2_rF (V.erase t) adj (a i) x) ∧ ∀ i j, i ≠ j
  → ¬ s2_rF (V.erase t) adj (a i) (a j)

private theorem s2_tb {adj : s2_V → s2_V → Prop} (hs : ∀ ⦃x y⦄, adj x y → adj y x) : ∀ n (V B T :
  Finset s2_V), T.card = n → B ⊆ V → T ⊆ V → Disjoint T B → (∀ t ∈ T, s2_tF V B adj t) → T.Nonempty
  → T.card + 2 ≤ B.card := by
  classical
  refine fun n ↦ Nat.strong_induction_on n fun n ih V B T hc BV TV TB hT ⟨t, tT⟩ ↦ ?_
  obtain ⟨a, ha, hna⟩ := hT t tT; let W := V.erase t
  have rs : ∀ {S u v}, s2_rF S adj u v → s2_rF S adj v u := s2_sy fun _ _ ⟨u, v, w⟩ ↦ ⟨v, u, hs w⟩
  let cp : s2_V → Finset s2_V := fun u ↦ W.filter (s2_rF W adj u); let cps := W.image cp
  have BW : B ⊆ W := fun x hx ↦
    Finset.mem_erase.2 ⟨fun g ↦ Finset.disjoint_left.1 TB tT (g ▸ hx), BV hx⟩
  have pt : ∀ S ⊆ W, (∑ C ∈ cps, (S ∩ C).card) = S.card := fun S SW ↦ by
    rw [← Finset.card_biUnion fun C₁ h1 C₂ h2 ne ↦ by
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨_, _, rfl⟩
      refine (Finset.disjoint_left.2 fun _ z1 z2 ↦ ne ?_).mono
        Finset.inter_subset_right Finset.inter_subset_right
      have e := (Finset.mem_filter.1 z1).2.trans (rs (Finset.mem_filter.1 z2).2)
      ext; simp only [cp, Finset.mem_filter]
      exact ⟨fun ⟨w, h⟩ ↦ ⟨w, (rs e).trans h⟩, fun ⟨w, h⟩ ↦ ⟨w, e.trans h⟩⟩]
    exact congr_arg Finset.card (Finset.ext fun x ↦ ⟨fun h ↦ (Finset.mem_inter.1
      (Finset.mem_biUnion.1 h).choose_spec.2).1, fun h ↦ Finset.mem_biUnion.2 ⟨cp x,
      Finset.mem_image_of_mem cp (SW h), Finset.mem_inter.2 ⟨h, Finset.mem_filter.2 ⟨SW h,
      .refl⟩⟩⟩⟩)
  have sub : ∀ C ∈ cps, (T ∩ C).Nonempty → (T ∩ C).card + 1 ≤ (B ∩ C).card := fun C hC ne ↦ by
    rcases Finset.mem_image.1 hC with ⟨w₀, _, rfl⟩; have CW : cp w₀ ⊆ W := Finset.filter_subset _ _
    have tC : t ∉ cp w₀ := fun h ↦ (Finset.mem_erase.1 (CW h)).1 rfl
    have cl : ∀ u ∈ cp w₀, ∀ v ∈ W, adj u v → v ∈ cp w₀ := fun u hu v hv uv ↦
      Finset.mem_filter.2 ⟨hv, (Finset.mem_filter.1 hu).2.tail ⟨CW hu, hv, uv⟩⟩
    let V' := insert t (cp w₀); let B' := insert t (B ∩ cp w₀)
    have res := ih (T ∩ cp w₀).card (hc ▸ Finset.card_lt_card ⟨Finset.inter_subset_left, fun g ↦ tC
      (Finset.mem_inter.1 (g tT)).2⟩) V' B' _ rfl (Finset.insert_subset_insert t
      Finset.inter_subset_right) (fun _ h ↦ Finset.mem_insert_of_mem (Finset.mem_inter.1 h).2)
      (Finset.disjoint_left.2 fun _ z g ↦ (Finset.mem_insert.1 g).elim (fun e ↦ tC (e ▸
      (Finset.mem_inter.1 z).2)) fun g ↦ Finset.disjoint_left.1 TB (Finset.mem_inter.1 z).1
      (Finset.mem_inter.1 g).1) (fun s hs' ↦ by
        have ⟨sT, sC⟩ := Finset.mem_inter.1 hs'; obtain ⟨b, hb, hnb⟩ := hT s sT
        have hm : ∀ {z}, z ∈ V.erase s → adj s z → z ∈ V'.erase s := fun {z} hz sz ↦
          Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hz).1, if e : z = t then e ▸ by simp [V']
            else Finset.mem_insert_of_mem
              (cl s sC z (Finset.mem_erase.2 ⟨e, Finset.mem_of_mem_erase hz⟩) sz)⟩
        have hit : ∀ {z}, z ∈ V'.erase s → (∃ x ∈ B, s2_rF (V.erase s) adj z x) → ∃ x ∈ B', s2_rF
          (V'.erase s) adj z x := by
          rintro z hz ⟨x, xB, zx⟩; induction zx using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨x, (Finset.mem_insert.1 (Finset.mem_of_mem_erase hz)).elim
              (· ▸ by simp [B']) (Finset.mem_insert_of_mem <| Finset.mem_inter.2 ⟨xB, ·⟩), .refl⟩
          | @head u v uv _ ih' =>
            rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase hz) with rfl | uC
            · exact ⟨u, by simp [B'], .refl⟩
            by_cases vt : v = t
            · exact ⟨v, vt ▸ by simp [B'], .single ⟨hz, Finset.mem_erase.2
                ⟨fun g ↦ tC (vt ▸ g ▸ sC), vt ▸ by simp [V']⟩, uv.2.2⟩⟩
            have v' : v ∈ V'.erase s := Finset.mem_erase.2 ⟨(Finset.mem_erase.1 uv.2.1).1,
              Finset.mem_insert_of_mem (cl u uC v (Finset.mem_erase.2 ⟨vt, Finset.mem_of_mem_erase
              uv.2.1⟩) uv.2.2)⟩
            obtain ⟨y, hy, vy⟩ := ih' v'; exact ⟨y, hy, .head ⟨hz, v', uv.2.2⟩ vy⟩
        have Vs : V'.erase s ⊆ V.erase s := Finset.erase_subset_erase s fun _ g ↦
          (Finset.mem_insert.1 g).elim (· ▸ TV tT) (Finset.mem_of_mem_erase <| CW ·)
        exact ⟨b, fun i ↦ ⟨hm (hb i).1 (hb i).2.1, (hb i).2.1, hit (hm (hb i).1 (hb i).2.1)
          (hb i).2.2⟩, fun i j g h ↦ hnb i j g (s2_mn (fun _ _ ⟨x, y, z⟩ ↦ ⟨Vs x, Vs y, z⟩) h)⟩)
      ne
    rw [Finset.card_insert_of_notMem fun h ↦ tC (Finset.mem_inter.1 h).2] at res; omega
  let S₃ := Finset.univ.image fun i ↦ cp (a i)
  have S₃s : S₃ ⊆ cps := Finset.image_subset_iff.2 fun i _ ↦ Finset.mem_image_of_mem _ (ha i).1
  have h3c : S₃.card = 3 := (Finset.card_image_of_injective _ fun i j e ↦ by
    by_contra g; have : a j ∈ cp (a j) := Finset.mem_filter.2 ⟨(ha j).1, .refl⟩
    rw [← e] at this; exact hna i j g (Finset.mem_filter.1 this).2).trans (by simp)
  have h1 : (∑ C ∈ S₃, (T ∩ C).card) + 3 ≤ ∑ C ∈ S₃, (B ∩ C).card := by
    simpa [Finset.sum_add_distrib, h3c] using Finset.sum_le_sum (s := S₃) fun C h ↦
      if ne : (T ∩ C).Nonempty then sub C (S₃s h) ne else by
        rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩; obtain ⟨x, xB, ax⟩ := (ha i).2.2
        simp only [Finset.not_nonempty_iff_eq_empty.1 ne, Finset.card_empty, zero_add]
        exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨xB, Finset.mem_filter.2 ⟨BW xB, ax⟩⟩⟩
  have h2 : ∑ C ∈ cps \ S₃, (T ∩ C).card ≤ ∑ C ∈ cps \ S₃, (B ∩ C).card :=
    Finset.sum_le_sum fun C h ↦ if ne : (T ∩ C).Nonempty
      then (sub C (Finset.mem_sdiff.1 h).1 ne).trans' (Nat.le_succ _)
      else by simp [Finset.not_nonempty_iff_eq_empty.1 ne]
  have hTe : (∑ C ∈ cps, (T ∩ C).card) = (T.erase t).card := (Finset.sum_congr rfl fun C h ↦ by
    rcases Finset.mem_image.1 h with ⟨_, _, rfl⟩; congr 1; ext
    simp only [Finset.mem_inter, Finset.mem_erase, cp, Finset.mem_filter]
    exact ⟨fun ⟨x, y, z⟩ ↦ ⟨⟨(Finset.mem_erase.1 y).1, x⟩, y, z⟩,
      fun ⟨⟨_, x⟩, y, z⟩ ↦ ⟨x, y, z⟩⟩).trans (pt _ (Finset.erase_subset_erase t TV))
  have := Finset.card_erase_add_one tT; have := pt B BW
  have := Finset.sum_sdiff (f := fun C ↦ (B ∩ C).card) S₃s
  have := Finset.sum_sdiff (f := fun C ↦ (T ∩ C).card) S₃s; omega

private theorem anisoBondLaw_unique_infinite_cluster {ph pv : Set.Icc (0 : ℝ) 1}
    (hph0 : 0 < (ph : ℝ)) (hph1 : (ph : ℝ) < 1)
    (hpv0 : 0 < (pv : ℝ)) (hpv1 : (pv : ℝ) < 1) :
    ∀ᵐ ω ∂(anisoBondLaw ph pv), ∀ u v : Vertex,
      (openCluster ω u).Infinite → (openCluster ω v).Infinite →
      Relation.ReflTransGen (openAdj ω) u v := by
  classical
  rw [ae_iff, show {ω : s2_C | ¬ ∀ u v, (openCluster ω u).Infinite →
    (openCluster ω v).Infinite → s2_rt (openAdj ω) u v} = s2_2I by ext; simp [s2_2I]]
  by_contra h2; let μ := s2_aL ph pv; have cr : 0 < μ.real {ω | s2_tf ω 0} := ENNReal.toReal_pos
    (s2_sB hph0 hph1 hpv0 hpv1 (s2_sA hph0 hph1 hpv0 hpv1 h2)).ne' (measure_ne_top _ _)
  let c := μ.real {ω | s2_tf ω 0}; let M := ⌈4 / c⌉₊ + 2; let S := s2_bV (M - 1)
  have hBT : ∀ ω, (S.filter (s2_tf ω)).card ≤ 8 * M + 4 := fun ω ↦ by
    let B := (s2_bV M).filter fun v ↦ max v.1.natAbs v.2.natAbs = M
    have hBc : B.card ≤ 8 * M + 4 := by
      let I := Finset.Icc (-(M : ℤ)) M; let E : Finset ℤ := {-(M : ℤ), (M : ℤ)}
      have hI : I.card = 2 * M + 1 := by simp [I]; omega
      have hE : E.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have hs : B ⊆ E ×ˢ I ∪ I ×ˢ E := fun _ h ↦ by
        simp only [B, s2_bV, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, max_eq_iff, I, E] at h ⊢; omega
      linarith [(Finset.card_le_card hs).trans (Finset.card_union_le _ _),
        show (E ×ˢ I).card + (I ×ˢ E).card ≤ 2 * (2 * M + 1) + (2 * M + 1) * 2 by
          simp only [Finset.card_product, hI]; gcongr]
    by_cases ne : (S.filter (s2_tf ω)).Nonempty; swap
    · simp [Finset.not_nonempty_iff_eq_empty.1 ne]
    refine (Nat.le_add_right _ 2).trans ((s2_tb (adj := openAdj ω) (fun _ _ ↦ s2_aS) _ (s2_bV M)
      B _ rfl (Finset.filter_subset _ _) (fun _ h ↦ s2_mB.2 (by
        have := s2_mB.1 (Finset.mem_filter.1 h).1; simp only [boxSet, Set.mem_ofPred] at *; omega))
      (Finset.disjoint_left.2 fun _ a b ↦ by
        have := s2_mB.1 (Finset.mem_filter.1 a).1; have := (Finset.mem_filter.1 b).2
        simp only [boxSet, Set.mem_ofPred] at *; omega) (fun t ht ↦ ?_) ne).trans hBc)
    have tM := s2_mB.1 (Finset.mem_filter.1 ht).1; obtain ⟨a, ha, hn⟩ := (Finset.mem_filter.1 ht).2
    have hm : ∀ {z}, openAdj ω t z → z ∈ (s2_bV M).erase t := fun h ↦ by
      have g := s2_gA h; exact Finset.mem_erase.2 ⟨fun e ↦ by subst e; simp [s2_ga] at g,
        s2_mB.2 (by simp only [boxSet, Set.mem_ofPred, s2_ga] at tM g ⊢; omega)⟩
    refine ⟨a, fun i ↦ ⟨hm (ha i).1, (ha i).1, ?_⟩, fun i j g h ↦ hn i j g
      (s2_mn (fun _ _ ⟨x, y, z⟩ ↦ ⟨(Finset.mem_erase.1 x).1, (Finset.mem_erase.1 y).1, z⟩) h)⟩
    obtain ⟨w, zw, wM⟩ := ((ha i).2.sdiff (s2_fB M)).nonempty
    exact (show ∀ {u}, s2_rt (s2_dl t ω) u w → u ∈ boxSet M → ∃ x ∈ B, s2_rF ((s2_bV M).erase t)
      (openAdj ω) u x from fun h ↦ by
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact (absurd · wM)
      | @head u v uv _ ih =>
        intro uM; by_cases hu : max u.1.natAbs u.2.natAbs = M
        · exact ⟨u, Finset.mem_filter.2 ⟨s2_mB.2 uM, hu⟩, .refl⟩
        have vM : v ∈ boxSet M := by
          have g := s2_gA uv.2.2; simp only [boxSet, Set.mem_ofPred, s2_ga, max_def] at uM hu g ⊢
          split_ifs at hu <;> omega
        obtain ⟨x, hx, vx⟩ := ih vM; exact ⟨x, hx, .head ⟨Finset.mem_erase.2 ⟨uv.1, s2_mB.2 uM⟩,
          Finset.mem_erase.2 ⟨uv.2.1, s2_mB.2 vM⟩, uv.2.2⟩ vx⟩)
      zw (s2_mB.1 (Finset.mem_of_mem_erase (hm (ha i).1)))
  let A : s2_V → Set s2_C := fun t ↦ {ω | s2_tf ω t}
  have hl : (S.card : ENNReal) * μ (A 0) ≤ ((8 * M + 4 : ℕ) : ENNReal) := calc
    _ = ∑ t ∈ S, μ (A t) := by simp [show ∀ t, μ (A t) = μ (A 0) from fun t ↦ by
      rw [← (s2_pS ph pv t).measure_preimage (s2_mT 0).nullMeasurableSet]
      exact congr_arg _ (Set.ext fun ω ↦ (s2_tS t ω).symm)]
    _ = ∫⁻ ω, ∑ t ∈ S, (A t).indicator 1 ω ∂μ :=
      (Finset.sum_congr rfl fun t _ ↦ (lintegral_indicator_one (s2_mT t)).symm).trans
        (lintegral_finsetSum S fun t _ ↦ measurable_const.indicator (s2_mT t)).symm
    _ ≤ _ := (lintegral_mono (g := fun _ ↦ ((8 * M + 4 : ℕ) : ENNReal)) fun ω ↦ by
      rw [show (∑ t ∈ S, (A t).indicator (1 : s2_C → ENNReal) ω) =
        ((S.filter (s2_tf ω)).card : ENNReal) by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun t _ ↦ by by_cases g : s2_tf ω t <;> simp [A, g]]
      exact Nat.cast_le.2 (hBT ω)).trans (by simp)
  have hSc : (S.card : ℝ) = (2 * (M : ℝ) - 1) ^ 2 := by
    have hI : (Finset.Icc (-((M - 1 : ℕ) : ℤ)) (M - 1 : ℕ)).card = 2 * M - 1 := by simp; omega
    simp only [S, s2_bV, Finset.card_product, hI, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2 * M by
      omega), Nat.cast_ofNat, Nat.cast_one, sq]
  have hr := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hl
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hSc] at hr
  have hb : (2 * (M : ℝ) - 1) ^ 2 * c ≤ 8 * M + 4 := by simpa [c, Measure.real, A] using hr
  have hMr : (M : ℝ) = (⌈4 / c⌉₊ : ℝ) + 2 := by simp [M]
  have : 4 ≤ ((M : ℝ) - 2) * c := (div_le_iff₀ cr).1 (by linarith [Nat.le_ceil (4 / c)])
  have hge : (2 : ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) ⌈4 / c⌉₊]
  nlinarith [mul_nonneg (sub_nonneg.2 hge) cr.le]

private theorem s2_fN (r : s2_E → s2_I) : ∀ {k} (A : Fin k → Set s2_C), (∀ s, s2_M (A s)) → (∀ s,
  IsIncreasingEvent (A s)) → (∏ s, s2_pL r (A s)) ≤ s2_pL r (⋂ s, A s)
  | 0, _, _, _ => by simp
  | _ + 1, A, hm, hi => by
    rw [Fin.prod_univ_succ, show (⋂ s, A s) = A 0 ∩ ⋂ i : Fin _, A i.succ by ext; simp
      [Fin.forall_fin_succ]]
    exact (mul_le_mul_right (s2_fN r _ (fun _ ↦ hm _) fun _ ↦ hi _) _).trans (productBondLaw_fkg r
      (hm 0) (.iInter fun _ ↦ hm _) (hi 0) fun _ _ h g ↦ Set.mem_iInter.2 fun i ↦ hi _ _ _ h
      (Set.mem_iInter.1 g i))

private noncomputable def s2_iE (n : ℕ) : Finset s2_E :=
  (s2_bV n ×ˢ Finset.univ).filter fun e ↦ s2_l1 e.1 < n ∨ s2_l1 (e.1 + step e.2) < n

private theorem s2_nE {n : ℕ} (hn : 1 ≤ n) {e : s2_E} : e ∉ s2_iE n ↔ e.1 ∈ diamondExt n ∧ e.1 +
  step e.2 ∈ diamondExt n := by
  have : e ∈ s2_iE n ↔ s2_l1 e.1 < n ∨ s2_l1 (e.1 + step e.2) < n := by
    simp only [s2_iE, Finset.mem_filter, Finset.mem_product, s2_mB, Finset.mem_univ, and_true,
      and_iff_right_iff_imp]; rcases e with ⟨⟨_, _⟩, _ | _⟩ <;> intro h <;>
      simp only [boxSet, Set.mem_ofPred, s2_l1, step, ↓reduceIte, Bool.false_eq_true,
        Prod.fst_add, Prod.snd_add] at * <;> omega
  rw [this, not_or, not_lt, not_lt]; rfl

private theorem s2_dN {n : ℕ} (hn : 1 ≤ n) (f : s2_E) : dualEdge f ∉ s2_iE n ↔ 2 * n ≤ dualL1Norm2
  f.1 ∧ 2 * n ≤ dualL1Norm2 (f.1 + step f.2) ∧ (2 * n < dualL1Norm2 f.1 ∨ 2 * n < dualL1Norm2 (f.1 +
  step f.2)) := by
  rw [s2_nE hn]; rcases f with ⟨⟨_, _⟩, _ | _⟩ <;> simp only [dualEdge, diamondExt, Set.mem_ofPred,
    dualL1Norm2, step, ↓reduceIte, Bool.false_eq_true, Prod.fst_add, Prod.snd_add] <;> omega

private def s2_sv (S : Fin 4 → Set s2_V) (R : s2_C → s2_V → s2_V → Prop) (s : Fin 4) : Set s2_C :=
  {ω | ∃ u ∈ S s, s2_nf (R ω) u}

private theorem s2_sq (ph pv : s2_I) (S : Fin 4 → Set s2_V) (R : s2_C → s2_V → s2_V → Prop) (hR : ∀
  x y, s2_M {ω | R ω x y}) (gH gV : s2_V → s2_V) (iH : Function.Involutive gH) (iV :
  Function.Involutive gV) (aH : ∀ ω x y, R (s2_rx s2_hE false ω) (gH x) (gH y) ↔ R ω x y) (aV : ∀ ω
  x y, R (s2_rx s2_vE false ω) (gV x) (gV y) ↔ R ω x y) (s1 : ∀ v, gH v ∈ S 1 ↔ v ∈ S 0) (s3 : ∀ v,
  gV v ∈ S 3 ↔ v ∈ S 0) (s2 : ∀ v, gV v ∈ S 2 ↔ v ∈ S 1) (s : Fin 4) : s2_aL ph pv (s2_sv S R s)ᶜ =
  s2_aL ph pv (s2_sv S R 0)ᶜ := by
  have pH := s2_pf ph pv s2_hE fun _ ↦ rfl; have pV := s2_pf ph pv s2_vE fun _ ↦ rfl
  have h1 {g cf} (gi : Function.Involutive g) (mp : MeasurePreserving cf (s2_aL ph pv) (s2_aL ph
    pv)) (ha : ∀ ω x y, R (cf ω) (g x) (g y) ↔ R ω x y) {i j} (hs : ∀ v, g v ∈ S i ↔ v ∈ S j) :
    s2_aL ph pv (s2_sv S R i)ᶜ = s2_aL ph pv (s2_sv S R j)ᶜ := by
      rw [← mp.measure_preimage (show s2_M (s2_sv S R i) from
        s2_mX fun u ↦ (s2_mC _).inter (s2_mI hR u)).compl.nullMeasurableSet]
      have hi : ∀ ω u, s2_nf (R ω) u ↔ s2_nf (R (cf ω)) (g u) :=
        fun ω ↦ s2_eI ⟨g, g, gi, gi⟩ fun x y ↦ (ha ω x y).symm
      exact congr_arg _ (Set.ext fun ω ↦ not_congr
        ⟨fun ⟨u, m, I⟩ ↦ ⟨g u, (hs _).1 (by rwa [gi]), (hi ω _).2 (by rwa [gi])⟩,
         fun ⟨u, m, I⟩ ↦ ⟨g u, (hs u).2 m, (hi ω u).1 I⟩⟩)
  fin_cases s; exacts [rfl, h1 iH pH aH s1, (h1 iV pV aV s2).trans (h1 iH pH aH s1), h1 iV pV aV s3]

private theorem anisoBondLaw_selfDual_no_percolation {ph pv : Set.Icc (0 : ℝ) 1}
    (hsum : (ph : ℝ) + (pv : ℝ) = 1) (hph : 0 < (ph : ℝ)) (hpv : 0 < (pv : ℝ)) :
    ∀ᵐ ω ∂(anisoBondLaw ph pv), ∀ v : Vertex, (openCluster ω v).Finite := by
  classical
  let μ := s2_aL ph pv; have p1 : (ph : ℝ) < 1 := by linarith
  have q1 : (pv : ℝ) < 1 := by linarith
  have mpD : MeasurePreserving dualConfig μ μ := ⟨s2_mr s2_dq true, by
    rw [anisoBondLaw_map_dualConfig, show unitFlip pv = ph by ext; simp [unitFlip]; linarith,
      show unitFlip ph = pv by ext; simp [unitFlip]; linarith]⟩
  let Pc : Set s2_C := {ω | ∃ v, (openCluster ω v).Infinite}
  have mPc : s2_M Pc := s2_mX (s2_mI s2_mA)
  rw [ae_iff, show {ω | ¬ ∀ v, (openCluster ω v).Finite} = Pc by ext; simp [Pc, Set.not_finite]]
  by_contra hne
  have hP1 : μ Pc = 1 := ((anisoBondLaw_isErgodicLaw ph pv).2 Pc mPc fun z ↦ Set.ext fun _ ↦ by
    simp only [Set.mem_preimage, Pc, Set.mem_ofPred, s2_nS]
    exact ⟨fun ⟨v, h⟩ ↦ ⟨v + z, h⟩, fun ⟨v, h⟩ ↦ ⟨v - z, by simpa using h⟩⟩).resolve_left hne
  let Ps : ℕ → Set s2_C := fun k ↦ {ω | ∃ v, s2_l1 v ≤ k ∧ (openCluster ω v).Infinite}
  have mPs : ∀ k, s2_M (Ps k) := fun _ ↦ s2_mX fun v ↦ (s2_mC _).inter (s2_mI s2_mA v)
  have hU : μ (⋃ k, Ps k) = 1 := (congr_arg μ <| Set.ext fun ω ↦ by
    simp only [Set.mem_iUnion, Ps, Pc, Set.mem_ofPred]
    exact ⟨fun ⟨_, v, _, g⟩ ↦ ⟨v, g⟩, fun ⟨v, g⟩ ↦ ⟨_, v, le_rfl, g⟩⟩).trans hP1
  have hmP : Monotone Ps := fun _ _ h _ ⟨v, l, I⟩ ↦ ⟨v, l.trans h, I⟩
  have ht : Filter.Tendsto (fun k ↦ μ.real (Ps k)) .atTop (nhds 1) := by
    simpa only [Measure.real, hU, ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.tendsto_toReal (hU.symm ▸ ENNReal.one_ne_top)).comp
        (tendsto_measure_iUnion_atTop (μ := μ) hmP)
  obtain ⟨n₀, hn₀⟩ := (ht.eventually (lt_mem_nhds (by norm_num : 1 - (1 / 8 : ℝ) ^ 4 < 1))).exists
  have hPc : ∀ k ≥ n₀, μ.real (Ps k)ᶜ < (1 / 8) ^ 4 := fun k hk ↦ by
    rw [s2_rc (mPs k)]; linarith [hn₀.trans_le (s2_rm (μ := μ) (hmP hk))]
  let n := n₀ + 1; have hn : 1 ≤ n := Nat.succ_pos _
  have mDX : ∀ x y, s2_M {ω | dualDiamondExtAdj n ω x y} := fun x y ↦
    (s2_mC _).inter <| (s2_mC _).inter <| (s2_mC _).inter (mpD.1 (s2_mA x y))
  let Ep := s2_sv (diamondSide n) (openAdjIn (diamondExt n))
  let Ed := s2_sv (dualDiamondSide n) (dualDiamondExtAdj n)
  have mEp : ∀ s, s2_M (Ep s) := fun _ ↦ s2_mX fun u ↦ (s2_mC _).inter (s2_mI (s2_mi _) u)
  have mEd : ∀ s, s2_M (Ed s) := fun _ ↦ s2_mX fun u ↦ (s2_mC _).inter (s2_mI mDX u)
  have ps : ∀ s, μ (Ep s)ᶜ = μ (Ep 0)ᶜ := s2_sq ph pv _ _ (s2_mi _) (fun v ↦ (-v.1, v.2))
    (fun v ↦ (v.1, -v.2)) (fun ⟨_, _⟩ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp)
    (fun _ _ _ ↦ by simp [openAdjIn, diamondExt, s2_aH])
    (fun _ _ _ ↦ by simp [openAdjIn, diamondExt, s2_aV])
    (fun _ ↦ by simp [diamondSide]) (fun _ ↦ by simp [diamondSide]) (fun _ ↦ by simp [diamondSide])
  have nH : ∀ v : s2_V, dualL1Norm2 (-v.1 - 1, v.2) = dualL1Norm2 v := fun _ ↦ by
    simp only [dualL1Norm2]; omega
  have nV : ∀ v : s2_V, dualL1Norm2 (v.1, -v.2 - 1) = dualL1Norm2 v := fun _ ↦ by
    simp only [dualL1Norm2]; omega
  have ds : ∀ s, μ (Ed s)ᶜ = μ (Ed 0)ᶜ := s2_sq ph pv _ _ mDX (fun v ↦ (-v.1 - 1, v.2))
    (fun v ↦ (v.1, -v.2 - 1)) (fun ⟨_, _⟩ ↦ by ext <;> simp) (fun ⟨_, _⟩ ↦ by ext <;> simp)
    (fun ω _ _ ↦ by
      rw [dualDiamondExtAdj, show dualConfig (s2_rx s2_hE false ω) =
        shift (1, 0) (s2_rx s2_hE false (dualConfig ω)) from funext fun ⟨⟨_, _⟩, b⟩ ↦ by
          cases b <;> exact congr_arg (!ω ·) (by ext <;> simp [s2_hE, dualEdge] <;> omega)]
      simp only [nH, s2_as, Prod.mk_add_mk, sub_add_cancel, add_zero, s2_aH]; rfl)
    (fun ω _ _ ↦ by
      rw [dualDiamondExtAdj, show dualConfig (s2_rx s2_vE false ω) =
        shift (0, 1) (s2_rx s2_vE false (dualConfig ω)) from funext fun ⟨⟨_, _⟩, b⟩ ↦ by
          cases b <;> exact congr_arg (!ω ·) (by ext <;> simp [s2_vE, dualEdge] <;> omega)]
      simp only [nV, s2_as, Prod.mk_add_mk, sub_add_cancel, add_zero, s2_aV]; rfl)
    (fun _ ↦ by simp [dualDiamondSide, nH]; omega) (fun _ ↦ by simp [dualDiamondSide, nV]; omega)
    (fun _ ↦ by simp [dualDiamondSide, nV]; omega)
  have qd : ∀ u : s2_V, ∃ s : Fin 4, (s = 0 ∧ 0 ≤ u.1 ∧ 0 ≤ u.2) ∨ (s = 1 ∧ u.1 < 0 ∧ 0 ≤ u.2) ∨ (s
    = 2 ∧ u.1 < 0 ∧ u.2 < 0) ∨ (s = 3 ∧ 0 ≤ u.1 ∧ u.2 < 0) := fun u ↦ by
    by_cases x : 0 ≤ u.1 <;> by_cases y : 0 ≤ u.2
    exacts [⟨0, by simp [x, y]⟩, ⟨3, by simp [x]; omega⟩,
      ⟨1, by simp [y]; omega⟩, ⟨2, by simp; omega⟩]
  have b4 : ∀ (r' : s2_E → s2_I) (A : Fin 4 → Set s2_C), (∀ i, s2_M (A i)) → (∀ i, IsIncreasingEvent
    (A i)) → (∀ i, s2_pL r' (A i) = s2_pL r' (A 0)) → (s2_pL r').real (⋂ i, A i) < (1 / 8) ^ 4 →
    (s2_pL r').real (A 0) < 1 / 8 := fun r' A mA iA eq hl ↦ by
      have hf : (s2_pL r').real (A 0) ^ 4 ≤ (s2_pL r').real (⋂ i, A i) := by
        simpa [Measure.real, eq, ENNReal.toReal_pow] using
          ENNReal.toReal_mono (measure_ne_top _ _) (s2_fN r' A mA iA)
      have hlt := hf.trans_lt hl; have : 0 ≤ (s2_pL r').real (A 0) := measureReal_nonneg
      by_contra g; exact hlt.not_ge (by gcongr; linarith)
  have hEp : ∀ s, μ.real (Ep s)ᶜ < 1 / 8 := fun s ↦ by
    rw [show μ.real (Ep s)ᶜ = μ.real (Ep 0)ᶜ by simp [Measure.real, ps s]]
    let N := s2_rx (.refl s2_E) true; have mN := s2_mr (.refl s2_E) true
    let r' : s2_E → s2_I := fun e ↦ unitFlip (if e.2 then pv else ph)
    have pr : ∀ S, s2_M S → μ S = s2_pL r' (N ⁻¹' S) := fun S hS ↦ by
      rw [← Measure.map_apply mN hS, s2_mx]
      exact congr_arg (s2_pL · _) (funext fun _ ↦ Subtype.ext (by simp [r', unitFlip]))
    rw [Measure.real, pr _ (mEp 0).compl]
    refine b4 r' (fun i ↦ N ⁻¹' (Ep i)ᶜ) (fun i ↦ mN (mEp i).compl) (fun _ ω₁ ω₂ h h1 ⟨u, m, I⟩ ↦
      h1 ⟨u, m, I.mono fun _ ↦ s2_mn fun _ _ ⟨a, b, e, he, g⟩ ↦ ⟨a, b, e, by
        simp only [N, s2_rx, ↓reduceIte, Equiv.refl_apply, Bool.not_eq_true'] at he ⊢
        exact (ω₁ e).eq_false_or_eq_true.symm.elim id fun k ↦ absurd (h e k) (by simp [he]), g⟩⟩)
      (fun i ↦ by rw [← pr _ (mEp i).compl, ← pr _ (mEp 0).compl, ps i]) ?_
    rw [Measure.real, ← Set.preimage_iInter, ← pr _ (.iInter fun i ↦ (mEp i).compl)]
    refine (s2_rm (μ := μ) (Y := (Ps n)ᶜ) fun ω h ⟨v, hv, I⟩ ↦ ?_).trans_lt (hPc n (Nat.le_succ _))
    obtain ⟨u, hu, _, uI⟩ := s2_lD hv I; obtain ⟨i, hi⟩ := qd u
    refine Set.mem_iInter.1 h i ⟨u, ⟨hu, ?_⟩, uI.mono fun _ ↦ s2_mn fun _ _ ⟨ab, o⟩ ↦ by
      have := s2_z1 (s2_gA o); simp only [openAdjIn, diamondExt, Set.mem_ofPred, s2_l1] at *
      exact ⟨by omega, by omega, o⟩⟩
    rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp <;> omega
  have hEd : ∀ s, μ.real (Ed s)ᶜ < 1 / 8 := fun s ↦ by
    rw [show μ.real (Ed s)ᶜ = μ.real (Ed 0)ᶜ by simp [Measure.real, ds s]]
    refine b4 _ (fun i ↦ (Ed i)ᶜ) (fun i ↦ (mEd i).compl) (fun _ ω₁ ω₂ h h1 ⟨u, m, I⟩ ↦
      h1 ⟨u, m, I.mono fun _ ↦ s2_mn fun _ _ ⟨a, b, c, f, hf, g⟩ ↦ ⟨a, b, c, f, by
        simp only [dualConfig, Bool.not_eq_true'] at hf ⊢
        exact (ω₁ _).eq_false_or_eq_true.symm.elim id fun k ↦ absurd (h _ k) (by simp [hf]), g⟩⟩) ds
      ((s2_rm (μ := μ) (Y := dualConfig ⁻¹' (Ps n₀)ᶜ) fun ω h ⟨v, hv, I⟩ ↦ ?_).trans_lt
        ((s2_pr mpD (mPs n₀).compl).trans_lt (hPc n₀ le_rfl)))
    obtain ⟨u, hu, _, uI⟩ := s2_ls (L := dualL1Norm2) (R := 2 * n)
      (fun ab _ _ ↦ by have := s2_gA ab; simp only [dualL1Norm2, s2_ga] at *; omega)
      ((s2_fl (2 * n)).subset fun _ g ↦ by
        simp only [Set.mem_ofPred, dualL1Norm2, s2_l1] at *; omega)
      (by simp only [dualL1Norm2, s2_l1, n] at hv ⊢; omega) I
    obtain ⟨i, hi⟩ := qd u; refine Set.mem_iInter.1 h i ⟨u, ⟨hu, ?_⟩, uI.mono fun _ ↦
      s2_mn fun _ _ ⟨c, o⟩ ↦ by
        have g := s2_gA o; refine ⟨?_, ?_, c, o⟩ <;> rcases c with c | c <;>
          (simp only [dualL1Norm2, s2_ga] at c g ⊢; omega)⟩
    rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp <;> omega
  let Fv := Ep 0 ∩ Ep 2 ∩ Ed 1 ∩ Ed 3
  have mFv : s2_M Fv := (((mEp 0).inter (mEp 2)).inter (mEd 1)).inter (mEd 3)
  have pFv : μ Fv ≠ 0 := fun hz ↦ by
    have h1 : μ.real Fvᶜ = 1 := by rw [s2_rc mFv]; simp [Measure.real, hz]
    linarith [hEp 0, hEp 2, hEd 1, hEd 3, (s2_ru (μ := μ) (X := Fvᶜ)
      (Y := (Ep 0)ᶜ ∪ (Ep 2)ᶜ ∪ (Ed 1)ᶜ) (Z := (Ed 3)ᶜ) fun _ ↦ by
        simp only [Fv, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto),
      measureReal_union_le (μ := μ) ((Ep 0)ᶜ ∪ (Ep 2)ᶜ) (Ed 1)ᶜ,
      measureReal_union_le (μ := μ) (Ep 0)ᶜ (Ep 2)ᶜ]
  let K := s2_iE n
  have pK : ∀ ω, openAdjIn (diamondExt n) ω = openAdj (s2_pt K (fun _ ↦ false) ω) := fun ω ↦ by
    ext x y; refine ⟨fun ⟨a, b, e, o, g⟩ ↦ ⟨e, by
      rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [s2_pt, K, (s2_nE hn).2 ⟨‹_›, ‹_›⟩, o], g⟩,
      fun ⟨e, o, g⟩ ↦ by
        have m : e ∉ K := fun k ↦ by simp [s2_pt, k] at o
        have ⟨a, b⟩ := (s2_nE hn).1 m; simp only [s2_pt, m, ↓reduceIte] at o
        rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›, e, o, by simp⟩⟩
  have dK : ∀ ω, dualDiamondExtAdj n ω = openAdj (dualConfig (s2_pt K (fun _ ↦ true) ω)) := fun ω ↦
    by ext x y; refine ⟨fun ⟨a, b, c, f, o, g⟩ ↦ ⟨f, by
        have m : dualEdge f ∉ K := by
          rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [(s2_dN hn f).2 ⟨a, b, c⟩, (s2_dN hn f).2 ⟨b, a, c.symm⟩]
        simpa [dualConfig, s2_pt, m] using o, g⟩, fun ⟨f, o, g⟩ ↦ ?_⟩
       have m : dualEdge f ∉ K := fun k ↦ by simp [dualConfig, s2_pt, k] at o
       have ⟨a, b, c⟩ := (s2_dN hn f).1 m; simp only [dualConfig, s2_pt, m, ↓reduceIte] at o
       rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       exacts [⟨a, b, c, f, o, by simp⟩, ⟨b, a, c.symm, f, o, by simp⟩]
  have uq : μ s2_2I = 0 := by
    convert ae_iff.1 (anisoBondLaw_unique_infinite_cluster hph p1 hpv q1) using 2; ext; simp [s2_2I]
  have fS {S R} (hR : ∀ x y, s2_M {ω | R ω x y}) {f b i j} (u0 : μ (f ⁻¹' s2_2I) = 0) (eq : ∀ ω, R ω
    = openAdj (f (s2_pt K (fun _ ↦ b) ω))) (hs : Fv ⊆ s2_sv S R i ∩ s2_sv S R j) : μ (Fv \ {ω | ∃ u
    ∈ S i, ∃ w ∈ S j, s2_rt (R ω) u w}) = 0 := by
      by_contra h; refine (s2_fe hph p1 hpv q1 K (fun _ ↦ b) (mFv.diff <| s2_mX fun u ↦ (s2_mC
        _).inter <| s2_mX fun w ↦ (s2_mC _).inter (s2_mt hR u w)) (pos_iff_ne_zero.2 h) ?_).ne' u0
      rintro _ ⟨ω, ⟨hF, nH⟩, rfl⟩; obtain ⟨⟨u, hu, uI⟩, w, hw, wI⟩ := hs hF
      exact ⟨u, w, show s2_nf _ u from eq ω ▸ uI, show s2_nf _ w from eq ω ▸ wI,
        fun g ↦ nH ⟨u, hu, w, hw, show s2_rt (R ω) u w by rwa [eq ω]⟩⟩
  have fp0 := fS (s2_mi _) (f := id) uq pK (i := 0) (j := 2) fun _ h ↦ h.1.1
  have fd0 := fS mDX ((mpD.measure_preimage s2_m2.nullMeasurableSet).trans uq) dK fun _ h ↦
    ⟨h.1.2, h.2⟩
  obtain ⟨ω, f, h⟩ := nonempty_of_measure_ne_zero fun z ↦ pFv <| measure_mono_null
    (Set.subset_sdiff_union Fv _) (measure_union_null z (measure_union_null fp0 fd0))
  exact diamond_exterior_primal_dual_disjoint ω hn
    ⟨not_not.1 fun g ↦ h (.inl ⟨f, g⟩), not_not.1 fun g ↦ h (.inr ⟨f, g⟩)⟩

private abbrev s3_I : Type := Set.Icc (0 : ℝ) 1

private abbrev s3_RTG := @Relation.ReflTransGen Vertex

private noncomputable abbrev s3_al := anisoBondLaw

private def s3_cn (S : Set Vertex) (u v : Vertex) : Set Configuration :=
  {ω | s3_RTG (openAdjIn S ω) u v}

private theorem s3_prA (ph pv : s3_I) : IsProbabilityMeasure (s3_al ph pv) := by
  unfold s3_al anisoBondLaw; infer_instance

private theorem s3_rtg_mono {r₁ r₂ : Vertex → Vertex → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    {u v : Vertex} (hp : s3_RTG r₁ u v) : s3_RTG r₂ u v := by
  induction hp with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (h _ _ hab)

private theorem s3_rmono {μ : Measure Configuration} [IsFiniteMeasure μ]
    {A B : Set Configuration} (h : A ⊆ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono h)

private theorem s3_rcompl {μ : Measure Configuration} [IsProbabilityMeasure μ]
    {A : Set Configuration} (hA : MeasurableSet A) : μ.real Aᶜ = 1 - μ.real A := by
  simp [Measure.real, prob_compl_eq_one_sub hA,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]

private def s3_ep (ph pv : s3_I) (e : Edge) : ℝ := if e.2 then (pv : ℝ) else (ph : ℝ)

private theorem s3_ep_nn (ph pv : s3_I) (e : Edge) : 0 ≤ s3_ep ph pv e := by
  unfold s3_ep; cases e.2 <;> [exact ph.2.1; exact pv.2.1]

private def s3_dep (F : Finset Edge) (A : Set Configuration) : Prop :=
  ∀ ω₁ ω₂, (∀ e ∈ F, ω₁ e = ω₂ e) → ω₁ ∈ A → ω₂ ∈ A

private noncomputable def s3_ext (F : Finset Edge) (σ : F → Bool) : Configuration :=
  fun e ↦ if h : e ∈ F then σ ⟨e, h⟩ else false

private noncomputable def s3_wt (r : Edge → ℝ) (F : Finset Edge) (σ : F → Bool) : ℝ :=
  ∏ e : F, if σ e then r e.1 else 1 - r e.1

private def s3_cyl (F : Finset Edge) (σ : F → Bool) : Set Configuration :=
  (F : Set Edge).pi fun e ↦ if h : e ∈ F then {σ ⟨e, h⟩} else Set.univ

private theorem s3_cyl_ms (F : Finset Edge) (σ : F → Bool) : MeasurableSet (s3_cyl F σ) :=
  MeasurableSet.pi F.countable_toSet fun _ _ ↦ trivial

private theorem s3_mcyl (F : Finset Edge) (σ : F → Bool) (ω : Configuration) :
    ω ∈ s3_cyl F σ ↔ ∀ e : F, ω e.1 = σ e := by
  simp only [s3_cyl, Set.mem_pi, Finset.mem_coe]
  exact ⟨fun h e ↦ by simpa [e.2] using h e.1 e.2, fun h e he ↦ by simpa [he] using h ⟨e, he⟩⟩

private theorem s3_cyl_r (ph pv : s3_I) (F : Finset Edge) (σ : F → Bool) :
    (s3_al ph pv).real (s3_cyl F σ) = s3_wt (s3_ep ph pv) F σ := by
  unfold s3_cyl s3_wt Measure.real
  have hpi : s3_al ph pv ((F : Set Edge).pi fun e ↦ if h : e ∈ F then {σ ⟨e, h⟩} else Set.univ) =
      ∏ e ∈ F, bernoulliMeasure true false (if e.2 then pv else ph)
        (if h : e ∈ F then {σ ⟨e, h⟩} else Set.univ) :=
    Measure.infinitePi_pi (μ := fun e : Edge ↦
      bernoulliMeasure true false (if e.2 then pv else ph)) fun _ _ ↦ trivial
  rw [hpi, ENNReal.toReal_prod, ← Finset.prod_attach F]; refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [dif_pos e.2]; change (bernoulliMeasure true false (if e.1.2 then pv else ph)).real {σ e} = _
  unfold s3_ep; cases e.1.2 <;> cases σ e <;> simp

private noncomputable def s3_fib (F : Finset Edge) (A : Set Configuration) : Finset (F → Bool) :=
  @Finset.filter (F → Bool) (fun σ ↦ s3_ext F σ ∈ A) (Classical.decPred _) Finset.univ

private theorem s3_mfib (F : Finset Edge) (A : Set Configuration) (σ : F → Bool) :
    σ ∈ s3_fib F A ↔ s3_ext F σ ∈ A := by
  unfold s3_fib; simp [@Finset.mem_filter _ _ (Classical.decPred _)]

private theorem s3_dep_biU {F : Finset Edge} {A : Set Configuration} (hA : s3_dep F A) :
    A = ⋃ σ ∈ s3_fib F A, s3_cyl F σ := by
  ext ω; simp only [Set.mem_iUnion, s3_mfib, s3_mcyl]
  exact ⟨fun h ↦ ⟨fun e ↦ ω e.1, hA ω _ (fun e he ↦ by simp [s3_ext, he]) h, fun _ ↦ rfl⟩,
    fun ⟨σ, hσ, hω⟩ ↦ hA _ ω (fun e he ↦ by simp [s3_ext, he, hω ⟨e, he⟩]) hσ⟩

private theorem s3_dep_ms {F : Finset Edge} {A : Set Configuration} (hA : s3_dep F A) :
    MeasurableSet A :=
  s3_dep_biU hA ▸ Finset.measurableSet_biUnion _ fun σ _ ↦ s3_cyl_ms F σ

private noncomputable def s3_poly (F : Finset Edge) (A : Set Configuration) (r : Edge → ℝ) : ℝ :=
  have := Classical.decPred (· ∈ A)
  ∑ σ : F → Bool, if s3_ext F σ ∈ A then s3_wt r F σ else 0

private theorem s3_poly_eq (ph pv : s3_I) {F : Finset Edge} {A : Set Configuration}
    (hA : s3_dep F A) : s3_poly F A (s3_ep ph pv) = (s3_al ph pv).real A := by
  have := s3_prA ph pv; have hd : Set.PairwiseDisjoint (s3_fib F A : Set (F → Bool)) (s3_cyl F) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne <| funext fun e ↦
      ((s3_mcyl F _ ω).1 h₁ e).symm.trans ((s3_mcyl F _ ω).1 h₂ e)
  conv_rhs => rw [s3_dep_biU hA, measureReal_biUnion_finset hd fun σ _ ↦ s3_cyl_ms F σ]
  simp_rw [s3_cyl_r]; unfold s3_poly s3_fib
  have := Classical.decPred (fun σ : F → Bool ↦ s3_ext F σ ∈ A); rw [Finset.sum_filter]

private theorem s3_indep (ph pv : s3_I) {F G : Finset Edge} (hFG : Disjoint F G)
    {A B : Set Configuration} (hA : s3_dep F A) (hB : s3_dep G B) :
    (s3_al ph pv).real (A ∩ B) = (s3_al ph pv).real A * (s3_al ph pv).real B := by
  have := s3_prA ph pv
  have hcyl (σ : F → Bool) (τ : G → Bool) : (s3_al ph pv).real (s3_cyl F σ ∩ s3_cyl G τ) =
      s3_wt (s3_ep ph pv) F σ * s3_wt (s3_ep ph pv) G τ := by
    let μ : (F ∪ G : Finset Edge) → Bool := fun e ↦
      if h : e.1 ∈ F then σ ⟨e.1, h⟩ else τ ⟨e.1, (Finset.mem_union.1 e.2).resolve_left h⟩
    have heq : s3_cyl F σ ∩ s3_cyl G τ = s3_cyl (F ∪ G) μ := by
      ext ω; simp only [Set.mem_inter_iff, s3_mcyl, μ]
      refine ⟨fun ⟨h1, h2⟩ e ↦ ?_, fun h ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩⟩
      · split_ifs with hf
        · exact h1 ⟨e.1, hf⟩
        · exact h2 ⟨e.1, (Finset.mem_union.1 e.2).resolve_left hf⟩
      · simpa [e.2] using h ⟨e.1, Finset.mem_union_left G e.2⟩
      · simpa [Finset.disjoint_right.1 hFG e.2] using h ⟨e.1, Finset.mem_union_right F e.2⟩
    rw [heq, s3_cyl_r]; unfold s3_wt
    let g (e : Edge) : ℝ := if hf : e ∈ F then
        if σ ⟨e, hf⟩ then s3_ep ph pv e else 1 - s3_ep ph pv e
      else if hg : e ∈ G then if τ ⟨e, hg⟩ then s3_ep ph pv e else 1 - s3_ep ph pv e else 1
    have hp (H : Finset Edge) (ν : H → Bool)
        (hk : ∀ e : H, (if ν e then s3_ep ph pv e.1 else 1 - s3_ep ph pv e.1) = g e.1) :
        (∏ e : H, if ν e then s3_ep ph pv e.1 else 1 - s3_ep ph pv e.1) = ∏ e ∈ H, g e := by
      rw [← Finset.prod_attach H]; exact Finset.prod_congr rfl fun e _ ↦ hk e
    rw [hp (F ∪ G) μ fun e ↦ by
        by_cases hf : e.1 ∈ F
        · simp [μ, g, hf]
        · simp [μ, g, hf, (Finset.mem_union.1 e.2).resolve_left hf],
      Finset.prod_union hFG, hp F σ fun e ↦ by simp [g, e.2],
      hp G τ fun e ↦ by simp [g, e.2, Finset.disjoint_right.1 hFG e.2]]
  have hAB : A ∩ B = ⋃ p ∈ s3_fib F A ×ˢ s3_fib G B, s3_cyl F p.1 ∩ s3_cyl G p.2 := by
    conv_lhs => rw [s3_dep_biU hA, s3_dep_biU hB]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨⟨σ, h1, h2⟩, τ, h3, h4⟩ ↦ ⟨σ, τ, ⟨h1, h3⟩, h2, h4⟩,
      fun ⟨σ, τ, ⟨h1, h3⟩, h2, h4⟩ ↦ ⟨⟨σ, h1, h2⟩, τ, h3, h4⟩⟩
  have hd : Set.PairwiseDisjoint ((s3_fib F A ×ˢ s3_fib G B : Finset ((F → Bool) × (G → Bool))) :
      Set ((F → Bool) × (G → Bool)))
      (fun p ↦ s3_cyl F p.1 ∩ s3_cyl G p.2) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun ω ⟨a1, b1⟩ ⟨a2, b2⟩ ↦ hne <| Prod.ext
      (funext fun e ↦ ((s3_mcyl F _ ω).1 a1 e).symm.trans ((s3_mcyl F _ ω).1 a2 e))
      (funext fun e ↦ ((s3_mcyl G _ ω).1 b1 e).symm.trans ((s3_mcyl G _ ω).1 b2 e))
  rw [hAB, measureReal_biUnion_finset hd fun p _ ↦ (s3_cyl_ms F p.1).inter (s3_cyl_ms G p.2)]
  simp_rw [hcyl, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul,
    ← s3_poly_eq ph pv hA, ← s3_poly_eq ph pv hB]
  unfold s3_poly s3_fib; have := Classical.decPred (fun σ : F → Bool ↦ s3_ext F σ ∈ A)
  have := Classical.decPred (fun τ : G → Bool ↦ s3_ext G τ ∈ B)
  rw [Finset.sum_filter, Finset.sum_filter]

private def s3_setE (ω : Configuration) (e : Edge) (b : Bool) : Configuration :=
  Function.update ω e b

private def s3_piv (A : Set Configuration) (e : Edge) : Set Configuration :=
  {ω | s3_setE ω e true ∈ A ∧ s3_setE ω e false ∉ A}

private theorem s3_piv_dep {F : Finset Edge} {A : Set Configuration} (hA : s3_dep F A) (e : Edge) :
    s3_dep (F.erase e) (s3_piv A e) := by
  intro ω₁ ω₂ h ⟨h1, h0⟩
  have hq (b : Bool) (f : Edge) (hf : f ∈ F) : s3_setE ω₁ e b f = s3_setE ω₂ e b f := by
    by_cases hfe : f = e
    · simp [s3_setE, hfe]
    · simp [s3_setE, hfe, h f (Finset.mem_erase.2 ⟨hfe, hf⟩)]
  exact ⟨hA _ _ (hq true) h1, fun h2 ↦ h0 (hA _ _ (fun f hf ↦ (hq false f hf).symm) h2)⟩

private theorem s3_eprob (ph pv : s3_I) (e : Edge) (b : Bool) :
    (s3_al ph pv).real {ω | ω e = b} = if b then s3_ep ph pv e else 1 - s3_ep ph pv e := by
  have hc : ({ω | ω e = b} : Set Configuration) = s3_cyl {e} (fun _ ↦ b) := by ext; simp [s3_mcyl]
  rw [hc, s3_cyl_r]; simp [s3_wt]

private theorem s3_edep (e : Edge) (b : Bool) : s3_dep {e} {ω | ω e = b} :=
  fun _ _ h h1 ↦ (h e (Finset.mem_singleton_self e)).symm.trans h1

private theorem s3_poly_congr {F : Finset Edge} {A : Set Configuration} {r₁ r₂ : Edge → ℝ}
    (h : ∀ e ∈ F, r₁ e = r₂ e) : s3_poly F A r₁ = s3_poly F A r₂ := by
  unfold s3_poly s3_wt; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs
  · exact Finset.prod_congr rfl fun x _ ↦ by rw [h x.1 x.2]
  · rfl

private theorem s3_poly_sp {F : Finset Edge} {A : Set Configuration} (hA : s3_dep F A)
    (hinc : IsIncreasingEvent A) (r : Edge → ℝ) {e : Edge} (he : e ∈ F) (c : ℝ) :
    s3_poly F A (Function.update r e c) =
      s3_poly F A (Function.update r e 0) + c * s3_poly (F.erase e) (s3_piv A e) r := by
  have := Classical.decPred (· ∈ A); have := Classical.decPred (· ∈ s3_piv A e)
  let G := F.erase e
  let upd (τ : G → Bool) (b : Bool) (x : F) : Bool :=
    if hx : x.1 = e then b else τ ⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩
  let eqv : (G → Bool) × Bool ≃ (F → Bool) :=
    { toFun := fun p ↦ upd p.1 p.2
      invFun := fun σ ↦ (fun x ↦ σ ⟨x.1, Finset.mem_of_mem_erase x.2⟩, σ ⟨e, he⟩)
      left_inv := fun ⟨τ, b⟩ ↦ by
        ext x
        · simp [upd, Finset.ne_of_mem_erase x.2]
        · simp [upd]
      right_inv := fun σ ↦ by
        ext x; by_cases hx : x.1 = e
        · subst hx; simp [upd]
        · simp [upd, hx] }
  have hsum (d : ℝ) : s3_poly F A (Function.update r e d) = ∑ τ : G → Bool, s3_wt r G τ *
      ((if s3_ext F (upd τ true) ∈ A then d else 0) +
       (if s3_ext F (upd τ false) ∈ A then 1 - d else 0)) := by
    unfold s3_poly; rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hpr (b : Bool) : s3_wt (Function.update r e d) F (upd τ b) =
        (if b then d else 1 - d) * s3_wt r G τ := by
      unfold s3_wt; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨e, he⟩ : F))]
      congr 1
      · simp [upd]
      · refine Finset.prod_bij (fun x hx ↦ ⟨x.1, Finset.mem_erase.2
            ⟨fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h), x.2⟩⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congr_arg (·.1) h))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩, Finset.mem_erase.2
            ⟨fun h ↦ Finset.ne_of_mem_erase y.2 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
            rfl⟩) fun x hx ↦ ?_
        have hne : x.1 ≠ e := fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h); simp [upd, hne]
    simp only [eqv, Equiv.coe_fn_mk, Fintype.sum_bool, hpr]
    by_cases ht : s3_ext F (upd τ true) ∈ A <;>
      by_cases hf : s3_ext F (upd τ false) ∈ A <;> simp [ht, hf] <;> ring
  rw [hsum c, hsum 0]; unfold s3_poly
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hext (b : Bool) : s3_ext F (upd τ b) ∈ A ↔ s3_setE (s3_ext G τ) e b ∈ A := by
    have hg (f : Edge) (hf : f ∈ F) : s3_ext F (upd τ b) f = s3_setE (s3_ext G τ) e b f := by
      by_cases hfe : f = e
      · subst hfe; simp [s3_ext, upd, s3_setE, hf]
      · have hfG : f ∈ G := Finset.mem_erase.2 ⟨hfe, hf⟩
        simp [s3_ext, upd, s3_setE, hfe, hf, hfG]
    exact ⟨hA _ _ hg, hA _ _ fun f hf ↦ (hg f hf).symm⟩
  have hpiv : s3_ext (F.erase e) τ ∈ s3_piv A e ↔
      s3_ext F (upd τ true) ∈ A ∧ s3_ext F (upd τ false) ∉ A := by
    change s3_setE (s3_ext G τ) e true ∈ A ∧ s3_setE (s3_ext G τ) e false ∉ A ↔ _
    rw [hext true, hext false]
  by_cases hf : s3_ext F (upd τ false) ∈ A
  · have ht : s3_ext F (upd τ true) ∈ A := hinc _ _ (fun f h1 ↦ by
      by_cases hF : f ∈ F
      · by_cases hfe : f = e
        · subst hfe; simp [s3_ext, upd, hF]
        · simpa [s3_ext, upd, hF, hfe] using h1
      · simp [s3_ext, hF] at h1) hf
    have hnp : s3_ext (F.erase e) τ ∉ s3_piv A e := fun h ↦ (hpiv.1 h).2 hf
    simp only [if_pos hf, if_pos ht, if_neg hnp]; ring
  · by_cases ht : s3_ext F (upd τ true) ∈ A
    · have hp : s3_ext (F.erase e) τ ∈ s3_piv A e := hpiv.2 ⟨ht, hf⟩
      simp only [if_neg hf, if_pos ht, if_pos hp]; ring
    · have hnp : s3_ext (F.erase e) τ ∉ s3_piv A e := fun h ↦ ht (hpiv.1 h).1
      simp only [if_neg hf, if_neg ht, if_neg hnp]; ring

private theorem s3_russo {F : Finset Edge} {A : Set Configuration} (hA : s3_dep F A)
    (hinc : IsIncreasingEvent A) (a : Edge → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ s3_poly F A (fun e ↦ s * a e))
      (∑ e ∈ F, a e * s3_poly (F.erase e) (s3_piv A e) (fun f ↦ t * a f)) t := by
  have := Classical.decPred (· ∈ A)
  let r (s : ℝ) (e : Edge) : ℝ := s * a e
  have hd : HasDerivAt (fun s ↦ s3_poly F A (r s))
      (∑ σ : F → Bool, if s3_ext F σ ∈ A then
        ∑ x : F, (∏ y ∈ Finset.univ.erase x, if σ y then r t y.1 else 1 - r t y.1) *
          (if σ x then a x.1 else -a x.1) else 0) t :=
    HasDerivAt.fun_sum fun σ _ ↦ by
      by_cases hσ : s3_ext F σ ∈ A
      · simp only [if_pos hσ]; exact HasDerivAt.fun_finsetProd fun x _ ↦ by
          cases σ x <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ((hasDerivAt_const t (1 : ℝ)).sub
              ((hasDerivAt_id t).mul_const (a x.1))).congr_deriv (by ring)
          · exact ((hasDerivAt_id t).mul_const (a x.1)).congr_deriv (one_mul _)
      · simp only [if_neg hσ]; exact hasDerivAt_const t 0
  refine hd.congr_deriv ?_
  rw [← Finset.sum_attach F (fun e ↦ a e * s3_poly (F.erase e) (s3_piv A e) (r t))]
  trans ∑ x : F, a x.1 * ∑ σ : F → Bool, if s3_ext F σ ∈ A then
      (∏ y ∈ Finset.univ.erase x, if σ y then r t y.1 else 1 - r t y.1) *
        (if σ x then (1 : ℝ) else -1) else 0
  · trans ∑ σ : F → Bool, ∑ x : F, if s3_ext F σ ∈ A then
        (∏ y ∈ Finset.univ.erase x, if σ y then r t y.1 else 1 - r t y.1) *
          (if σ x then a x.1 else -a x.1) else 0
    · exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> cases σ x <;> simp <;> ring
  refine Finset.sum_congr rfl fun x _ ↦ congr_arg (a x.1 * ·) ?_
  have hsp := s3_poly_sp hA hinc (r t) x.2 1; rw [show s3_poly (F.erase x.1) (s3_piv A x.1) (r t) =
    s3_poly F A (Function.update (r t) x.1 1) - s3_poly F A (Function.update (r t) x.1 0) by
      linarith]
  unfold s3_poly s3_wt; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : s3_ext F σ ∈ A
  · simp only [if_pos hσ]
    have hf (c : ℝ) : (∏ y : F, if σ y then Function.update (r t) x.1 c y.1
        else 1 - Function.update (r t) x.1 c y.1) = (if σ x then c else 1 - c) *
        ∏ y ∈ Finset.univ.erase x, if σ y then r t y.1 else 1 - r t y.1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]; congr 1
      · simp
      · exact Finset.prod_congr rfl fun y hy ↦ by
          simp [show y.1 ≠ x.1 from fun h ↦ Finset.ne_of_mem_erase hy (Subtype.ext h)]
    rw [hf 1, hf 0]; cases hbx : σ x <;> simp
  · simp [if_neg hσ]

private theorem s3_amono {ph₁ pv₁ ph₂ pv₂ : s3_I} (hh : (ph₁ : ℝ) ≤ ph₂) (hv : (pv₁ : ℝ) ≤ pv₂)
    {F : Finset Edge} {A : Set Configuration} (hA : s3_dep F A) (hinc : IsIncreasingEvent A) :
    (s3_al ph₁ pv₁).real A ≤ (s3_al ph₂ pv₂).real A := by
  rw [← s3_poly_eq ph₁ pv₁ hA, ← s3_poly_eq ph₂ pv₂ hA]
  suffices ∀ (G : Finset Edge) (r₁ r₂ : Edge → ℝ),
      (∀ e ∈ F, 0 ≤ r₁ e ∧ r₁ e ≤ r₂ e ∧ r₂ e ≤ 1) →
      (∀ e ∈ F, e ∉ G → r₁ e = r₂ e) → s3_poly F A r₁ ≤ s3_poly F A r₂ from
    this F (s3_ep ph₁ pv₁) (s3_ep ph₂ pv₂)
      (fun e _ ↦ by
        unfold s3_ep; cases e.2
        · exact ⟨ph₁.2.1, hh, ph₂.2.2⟩
        · exact ⟨pv₁.2.1, hv, pv₂.2.2⟩)
      (fun _ h1 h2 ↦ (h2 h1).elim)
  intro G; induction G using Finset.induction_on with
  | empty => exact fun _ _ _ h ↦ (s3_poly_congr fun e he ↦ h e he (by simp)).le
  | @insert e G _ ih =>
    intro r₁ r₂ hle heq
    by_cases heF : e ∈ F
    · let rm := Function.update r₁ e (r₂ e)
      have h1 : s3_poly F A r₁ ≤ s3_poly F A rm := by
        have ha := s3_poly_sp hA hinc r₁ heF (r₁ e); rw [Function.update_eq_self] at ha
        have hb := s3_poly_sp hA hinc r₁ heF (r₂ e)
        have hnn : 0 ≤ s3_poly (F.erase e) (s3_piv A e) r₁ := Finset.sum_nonneg fun τ _ ↦ by
          split_ifs
          · exact Finset.prod_nonneg fun y _ ↦ by
              have hy := hle y.1 (Finset.mem_of_mem_erase y.2); split_ifs <;> linarith
          · exact le_rfl
        change s3_poly F A r₁ ≤ s3_poly F A (Function.update r₁ e (r₂ e))
        nlinarith [(hle e heF).2.1]
      refine h1.trans (ih rm r₂ (fun f hf ↦ ?_) fun f hf hfG ↦ ?_)
      · by_cases hfe : f = e
        · subst hfe; simp [rm, (hle f hf).1.trans (hle f hf).2.1, (hle f hf).2.2]
        · simp [rm, hfe, hle f hf]
      · by_cases hfe : f = e
        · simp [rm, hfe]
        · simp [rm, hfe, heq f hf (by simp [hfe, hfG])]
    · exact ih r₁ r₂ hle fun f hf hfG ↦
        heq f hf (by simp [show f ≠ e from fun h ↦ heF (h ▸ hf), hfG])

private noncomputable def s3_box (n : ℕ) : Finset Vertex :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

private theorem s3_mbox (n : ℕ) (v : Vertex) : v ∈ s3_box n ↔ v ∈ boxSet n := by
  simp only [s3_box, Finset.mem_product, Finset.mem_Icc, boxSet, Set.mem_ofPred]; omega

private noncomputable def s3_eIn (S : Finset Vertex) : Finset Edge :=
  (S ×ˢ ({false, true} : Finset Bool)).filter fun e ↦ e.1 + step e.2 ∈ S

private theorem s3_meIn (S : Finset Vertex) (e : Edge) :
    e ∈ s3_eIn S ↔ e.1 ∈ S ∧ e.1 + step e.2 ∈ S := by
  simp only [s3_eIn, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton]; cases e.2 <;> simp

private theorem s3_cn_dep (S : Finset Vertex) (u v : Vertex) :
    s3_dep (s3_eIn S) (s3_cn (S : Set Vertex) u v) := by
  intro ω₁ ω₂ h hp; induction hp with
  | refl => exact .refl
  | tail _ hxy ih =>
    rcases hxy with ⟨hx, hy, e, he, hd⟩; have heS : e ∈ s3_eIn S := (s3_meIn S e).2 <| by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
    exact ih.tail ⟨hx, hy, e, h e heS ▸ he, hd⟩

private theorem s3_cn_inc (S : Set Vertex) (u v : Vertex) : IsIncreasingEvent (s3_cn S u v) := by
  intro _ _ h hp; induction hp with
  | refl => exact .refl
  | tail _ hxy ih => rcases hxy with ⟨hx, hy, e, he, hd⟩; exact ih.tail ⟨hx, hy, e, h e he, hd⟩

private def s3_rB (n : ℕ) (z : Vertex) : Set Configuration :=
  {ω | ∃ y ∈ boxBoundary n, ω ∈ s3_cn (boxSet n) z y}

private theorem s3_astep {x y : Vertex} {ω} (h : openAdj ω x y) :
    (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1 := by
  rcases h with ⟨⟨⟨a, b⟩, v⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> cases v <;> simp [step]

private theorem s3_rB_iff (n : ℕ) :
    s3_rB n 0 = {ω | ∃ y ∈ boxBoundary n, s3_RTG (openAdj ω) 0 y} := by
  ext ω
  refine ⟨fun ⟨y, hy, hp⟩ ↦ ⟨y, hy, s3_rtg_mono (fun _ _ h ↦ h.2.2) hp⟩, fun ⟨y, hy, hp⟩ ↦ ?_⟩
  suffices ∀ w, s3_RTG (openAdj ω) 0 w → w ∈ boxSet n ∧ ω ∈ s3_cn (boxSet n) 0 w ∨ ω ∈ s3_rB n 0
    from (this y hp).elim (fun h ↦ ⟨y, hy, h.2⟩) id
  intro w hw; induction hw with
  | refl => exact .inl ⟨⟨by simp, by simp⟩, .refl⟩
  | @tail a b _ hab ih =>
    refine ih.elim (fun ⟨ha, hpa⟩ ↦ ?_) .inr
    by_cases hb : b ∈ boxSet n
    · exact .inl ⟨hb, hpa.tail ⟨ha, hb, hab⟩⟩
    · have := s3_astep hab
      exact .inr ⟨a, by simp only [boxSet, boxBoundary, Set.mem_ofPred] at ha hb ⊢; omega, hpa⟩

private theorem s3_rB_dep (n : ℕ) (z : Vertex) : s3_dep (s3_eIn (s3_box n)) (s3_rB n z) := by
  have hs : (s3_box n : Set Vertex) = boxSet n := Set.ext (s3_mbox n)
  exact fun ω₁ ω₂ h ⟨y, hy, hp⟩ ↦ ⟨y, hy, hs ▸ s3_cn_dep (s3_box n) z y ω₁ ω₂ h (hs.symm ▸ hp)⟩

private theorem s3_rB_inc (n : ℕ) (z : Vertex) : IsIncreasingEvent (s3_rB n z) :=
  fun _ _ h ⟨y, hy, hp⟩ ↦ ⟨y, hy, s3_cn_inc (boxSet n) z y _ _ h hp⟩

private theorem s3_ash (z : Vertex) (ω : Configuration) (x y : Vertex) :
    openAdj (shift z ω) x y ↔ openAdj ω (x + z) (y + z) := by
  refine ⟨fun ⟨⟨v, b⟩, he, hd⟩ ↦ ⟨(v + z, b), he, ?_⟩,
    fun ⟨⟨v, b⟩, he, hd⟩ ↦ ⟨(v - z, b), by simpa [shift] using he, ?_⟩⟩
  · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [add_right_comm]
  · rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
      exact ⟨eq_sub_of_add_eq h1,
        by rw [eq_sub_of_add_eq h2]; change v + step b - z = v - z + step b; abel⟩

private theorem s3_hit {ω} {k : ℕ} {w : Vertex} (hp : s3_RTG (openAdj ω) 0 w)
    (hge : k ≤ max w.1.natAbs w.2.natAbs) : ω ∈ s3_rB k 0 := by
  suffices ∀ u, s3_RTG (openAdj ω) 0 u → max u.1.natAbs u.2.natAbs < k ∨ ω ∈ s3_rB k 0 from
    (this w hp).resolve_left (not_lt.2 hge)
  intro u hu; induction hu with
  | refl =>
    by_cases hk : k = 0
    · rw [s3_rB_iff]; exact .inr ⟨0, by simp [boxBoundary, hk], .refl⟩
    · exact .inl (by simp; omega)
  | @tail p q h0p hpq ih =>
    refine ih.elim (fun _ ↦ ?_) .inr
    by_cases hq : max q.1.natAbs q.2.natAbs < k
    · exact .inl hq
    · have := s3_astep hpq; rw [s3_rB_iff]
      exact .inr ⟨q, by simp [boxBoundary]; omega, h0p.tail hpq⟩

private theorem s3_sh_sub {ω} {x w : Vertex} (hp : s3_RTG (openAdj ω) x w) :
    s3_RTG (openAdj (shift x ω)) 0 (w - x) := by
  induction hp with
  | refl => simpa using Relation.ReflTransGen.refl
  | @tail p q _ hpq ih => exact ih.tail ((s3_ash x ω (p - x) (q - x)).2 (by simpa using hpq))

private theorem s3_sh_add {ω} {z u w : Vertex} (hp : s3_RTG (openAdj (shift z ω)) u w) :
    s3_RTG (openAdj ω) (u + z) (w + z) := by
  induction hp with
  | refl => exact .refl
  | @tail p q _ hpq ih => exact ih.tail ((s3_ash z ω p q).1 hpq)

private theorem s3_rect_ms (a b c d : ℤ) (vt : Bool) :
    MeasurableSet {ω | if vt then VertCrossRect ω a b c d else HorizCrossRect ω a b c d} := by
  let N := max (max a.natAbs b.natAbs) (max c.natAbs d.natAbs)
  have hs : rectSet a b c d ⊆ (s3_box N : Set Vertex) := fun v hv ↦ by
    rw [Finset.mem_coe, s3_mbox]; simp only [rectSet, boxSet, Set.mem_ofPred] at hv ⊢; omega
  have htr (ω₁ ω₂) (h : ∀ e ∈ s3_eIn (s3_box N), ω₁ e = ω₂ e) (x y)
      (hxy : ω₁ ∈ s3_cn (rectSet a b c d) x y) : ω₂ ∈ s3_cn (rectSet a b c d) x y := by
    induction hxy with
    | refl => exact .refl
    | tail _ hpq ih =>
      rcases hpq with ⟨hp, hq, e, he, hd⟩; have heF : e ∈ s3_eIn (s3_box N) := (s3_meIn _ _).2 <| by
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hs ‹_›, hs ‹_›⟩
      exact ih.tail ⟨hp, hq, e, h e heF ▸ he, hd⟩
  refine s3_dep_ms (F := s3_eIn (s3_box N)) fun ω₁ ω₂ h ↦ ?_
  cases vt <;> exact fun ⟨x, y, hx, hy, h1, h2, hxy⟩ ↦ ⟨x, y, hx, hy, h1, h2, htr ω₁ ω₂ h x y hxy⟩

private theorem s3_shr (ph pv : s3_I) (z : Vertex) {A : Set Configuration} (hA : MeasurableSet A) :
    (s3_al ph pv).real (shift z ⁻¹' A) = (s3_al ph pv).real A := by
  simp [Measure.real, ((anisoBondLaw_isErgodicLaw ph pv).1 z).measure_preimage hA.nullMeasurableSet]

private theorem s3_inf_eq (v : Vertex) :
    {ω | (openCluster ω v).Infinite} = ⋂ n : ℕ, shift v ⁻¹' s3_rB (n + 1) 0 := by
  ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_preimage, s3_rB_iff]
  refine ⟨fun hinf n ↦ ?_, fun hall hfin ↦ ?_⟩
  · obtain ⟨w, hwC, hwN⟩ := hinf.exists_notMem_finset ((s3_box n).image (· + v))
    have hn : w - v ∉ boxSet n :=
      fun hm ↦ hwN (Finset.mem_image.2 ⟨_, (s3_mbox n _).2 hm, by simp⟩)
    exact (Set.ext_iff.1 (s3_rB_iff (n + 1)) _).1
      (s3_hit (s3_sh_sub hwC) (by simp only [boxSet, Set.mem_ofPred] at hn; omega))
  · let B := hfin.toFinset.sup fun w ↦ max (w.1 - v.1).natAbs (w.2 - v.2).natAbs
    obtain ⟨y, hy, hpy⟩ := hall B
    have hw : y + v ∈ openCluster ω v := show s3_RTG (openAdj ω) v (y + v) by
      simpa using s3_sh_add hpy
    have hle := Finset.le_sup (f := fun u : Vertex ↦ max (u.1 - v.1).natAbs (u.2 - v.2).natAbs)
      (hfin.mem_toFinset.2 hw)
    have hmax : max y.1.natAbs y.2.natAbs = B + 1 := by simpa [boxBoundary] using hy
    have hsub : (y + v).1 - v.1 = y.1 ∧ (y + v).2 - v.2 = y.2 := ⟨by simp, by simp⟩
    rw [hsub.1, hsub.2] at hle; omega

private theorem s3_rB_lim (ph pv : s3_I) :
    Filter.Tendsto (fun n : ℕ ↦ (s3_al ph pv).real (s3_rB (n + 1) 0))
      Filter.atTop (nhds ((s3_al ph pv).real {ω | (openCluster ω 0).Infinite})) := by
  have := s3_prA ph pv; have h0 : shift 0 = id := by ext _ ⟨_, _⟩; simp [shift]
  have heq : {ω | (openCluster ω 0).Infinite} = ⋂ n : ℕ, s3_rB (n + 1) 0 := by
    simpa [h0] using s3_inf_eq 0
  have hanti : Antitone (fun n : ℕ ↦ s3_rB (n + 1) 0) := fun m n hmn ω hω ↦ by
    rcases (Set.ext_iff.1 (s3_rB_iff (n + 1)) ω).1 hω with ⟨y, hy, hp⟩
    exact s3_hit hp (by simp only [boxBoundary, Set.mem_ofPred] at hy; omega)
  rw [heq]; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
    tendsto_measure_iInter_atTop (fun n ↦ (s3_dep_ms (s3_rB_dep (n + 1) 0)).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩

private noncomputable def s3_bd (S : Finset Vertex) : Finset (Edge × Vertex × Vertex) :=
  (S ×ˢ ({false, true} : Finset Bool) ×ˢ ({false, true} : Finset Bool)).biUnion fun t ↦
    let y := if t.2.2 then t.1 + step t.2.1 else t.1 - step t.2.1
    if y ∉ S then {((if t.2.2 then t.1 else y, t.2.1), t.1, y)} else ∅

private theorem s3_mbd (S : Finset Vertex) (e : Edge) (x y : Vertex) : (e, x, y) ∈ s3_bd S ↔
    x ∈ S ∧ y ∉ S ∧ ((x = e.1 ∧ y = e.1 + step e.2) ∨ (y = e.1 ∧ x = e.1 + step e.2)) := by
  unfold s3_bd; rw [Finset.mem_biUnion]; constructor
  · rintro ⟨⟨x', b, f⟩, ht, hm⟩; have hx' : x' ∈ S := (Finset.mem_product.1 ht).1
    let y' := if f then x' + step b else x' - step b
    change (e, x, y) ∈ (if y' ∉ S then {((if f then x' else y', b), x', y')} else ∅) at hm
    by_cases hy : y' ∉ S
    · rw [if_pos hy, Finset.mem_singleton] at hm
      rcases Prod.mk.inj hm with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      cases f <;> simp_all [y']
    · rw [if_neg hy] at hm; simp at hm
  · rintro ⟨hx, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(e.1, e.2, true), Finset.mem_product.2 ⟨hx, by cases e.2 <;> simp⟩, by simp [hy]⟩
    · exact ⟨(e.1 + step e.2, e.2, false), Finset.mem_product.2 ⟨hx, by cases e.2 <;> simp⟩,
        by simp [hy]⟩

private noncomputable def s3_phi (ph pv : s3_I) (S : Finset Vertex) : ℝ :=
  ∑ b ∈ s3_bd S, s3_ep ph pv b.1 * (s3_al ph pv).real (s3_cn (S : Set Vertex) 0 b.2.1)

private theorem s3_phi_mono {ph₁ pv₁ ph₂ pv₂ : s3_I} (hh : (ph₁ : ℝ) ≤ ph₂) (hv : (pv₁ : ℝ) ≤ pv₂)
    (S : Finset Vertex) : s3_phi ph₁ pv₁ S ≤ s3_phi ph₂ pv₂ S :=
  Finset.sum_le_sum fun b _ ↦ mul_le_mul (by unfold s3_ep; cases b.1.2 <;> assumption)
    (s3_amono hh hv (s3_cn_dep S 0 b.2.1) (s3_cn_inc _ 0 b.2.1))
    measureReal_nonneg (s3_ep_nn ph₂ pv₂ b.1)

private def s3_sc (t : ℝ) (a : s3_I) (h0 : 0 ≤ t) (h1 : t * (a : ℝ) ≤ 1) : s3_I :=
  ⟨t * a, ⟨mul_nonneg h0 a.2.1, h1⟩⟩

private noncomputable def s3_kE (S K : Finset Vertex) : Finset Edge :=
  (s3_eIn S).filter fun e ↦ e.1 ∈ K ∨ e.1 + step e.2 ∈ K

private theorem s3_cl_dep (S K : Finset Vertex) (hKS : K ⊆ S) (h0K : (0 : Vertex) ∈ K) :
    s3_dep (s3_kE S K) {ω | ∀ z ∈ S, ω ∈ s3_cn (S : Set Vertex) 0 z ↔ z ∈ K} := by
  intro ω₁ ω₂ h h1 z hzS; have hf (u) (hp : ω₁ ∈ s3_cn (S : Set Vertex) 0 u) :
      u ∈ K ∧ ω₂ ∈ s3_cn (S : Set Vertex) 0 u := by
    induction hp with
    | refl => exact ⟨h0K, .refl⟩
    | @tail p q h0p hpq ih =>
      rcases hpq with ⟨hpS, hqS, e, he, hd⟩
      have hqK := (h1 q hqS).1 (h0p.tail ⟨hpS, hqS, e, he, hd⟩)
      have heK : e ∈ s3_kE S K := Finset.mem_filter.2 <| by
        rw [s3_meIn]; rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hpS, hqS⟩, .inl ih.1⟩
        · exact ⟨⟨hqS, hpS⟩, .inl hqK⟩
      exact ⟨hqK, ih.2.tail ⟨hpS, hqS, e, h e heK ▸ he, hd⟩⟩
  have hb (u) (hp : ω₂ ∈ s3_cn (S : Set Vertex) 0 u) : u ∈ K := by
    induction hp with
    | refl => exact h0K
    | @tail p q _ hpq ih =>
      rcases hpq with ⟨hpS, hqS, e, he, hd⟩; have heK : e ∈ s3_kE S K := Finset.mem_filter.2 <| by
        rw [s3_meIn]; rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hpS, hqS⟩, .inl ih⟩
        · exact ⟨⟨hqS, hpS⟩, .inr ih⟩
      exact (h1 q hqS).1 (((h1 p (hKS ih)).2 ih).tail ⟨hpS, hqS, e, (h e heK).symm ▸ he, hd⟩)
  exact ⟨hb z, fun hzK ↦ (hf z ((h1 z hzS).2 hzK)).2⟩

private theorem s3_dct_sub (ph pv : s3_I) {m : ℕ} (hm : 1 ≤ m) {S : Finset Vertex}
    (h0S : (0 : Vertex) ∈ S) (hSm : ∀ v ∈ S, v ∈ boxSet (m - 1)) {α : ℝ} (hα0 : 0 ≤ α)
    (hphi : s3_phi ph pv S ≤ α) (R : ℕ) : (s3_al ph pv).real (s3_rB R 0) ≤ α ^ (R / m) := by
  have := s3_prA ph pv
  induction R using Nat.strong_induction_on with | h R ih =>
  by_cases hRm : R < m
  · rw [Nat.div_eq_of_lt hRm, pow_zero]; exact measureReal_le_one
  push Not at hRm
  let cl (K : Finset Vertex) : Set Configuration :=
    {ω | ∀ z ∈ S, ω ∈ s3_cn (S : Set Vertex) 0 z ↔ z ∈ K}
  let oE (K : Finset Vertex) := (s3_eIn (s3_box R)).filter fun e ↦ e.1 ∉ K ∧ e.1 + step e.2 ∉ K
  let oR (K : Finset Vertex) (y : Vertex) : Set Configuration := {ω | ∃ w,
    max (w.1 - y.1).natAbs (w.2 - y.2).natAbs = R - m ∧ ω ∈ s3_cn {u | u ∈ boxSet R ∧ u ∉ K} y w}
  let fk (x : Vertex) := S.powerset.filter fun K ↦ (0 : Vertex) ∈ K ∧ x ∈ K
  have hcov : s3_rB R 0 ⊆
      ⋃ b ∈ s3_bd S, ⋃ K ∈ fk b.2.1, cl K ∩ ({ω | ω b.1 = true} ∩ oR K b.2.2) := by
    intro ω ⟨w, hw, hpw⟩
    let K := @Finset.filter Vertex (fun z ↦ ω ∈ s3_cn (S : Set Vertex) 0 z) (Classical.decPred _) S
    have hmK (z) : z ∈ K ↔ z ∈ S ∧ ω ∈ s3_cn (S : Set Vertex) 0 z :=
      @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have h0K : (0 : Vertex) ∈ K := (hmK 0).2 ⟨h0S, .refl⟩
    have hlast (u) (hp : ω ∈ s3_cn (boxSet R) 0 u) : u ∈ K ∨ ∃ x ∈ K, ∃ y ∉ K,
        openAdj ω x y ∧ ω ∈ s3_cn {q | q ∈ boxSet R ∧ q ∉ K} y u := by
      induction hp with
      | refl => exact .inl h0K
      | @tail p q _ hpq ihp =>
        by_cases hqK : q ∈ K
        · exact .inl hqK
        · refine ihp.elim (fun hpK ↦ .inr ⟨p, hpK, q, hqK, hpq.2.2, .refl⟩) ?_
          rintro ⟨x, hxK, y, hyK, hxy, hyu⟩
          have hpN : p ∉ K := by cases hyu with | refl => exact hyK | tail _ ht => exact ht.2.1.2
          exact .inr ⟨x, hxK, y, hyK, hxy, hyu.tail ⟨⟨hpq.1, hpN⟩, ⟨hpq.2.1, hqK⟩, hpq.2.2⟩⟩
    have hwK : w ∉ K := fun h ↦ by
      have hb := hSm w ((hmK w).1 h).1
      simp only [boxSet, boxBoundary, Set.mem_ofPred] at hb hw; omega
    obtain ⟨x, hxK, y, hyK, ⟨e, he, hd⟩, hyw⟩ := (hlast w hpw).resolve_left hwK
    obtain ⟨hxS, h0x⟩ := (hmK x).1 hxK
    have hyS : y ∉ S := fun h ↦ hyK ((hmK y).2 ⟨h, h0x.tail ⟨hxS, h, e, he, hd⟩⟩)
    have hoff : ω ∈ oR K y := by
      have ha (u) (hp : ω ∈ s3_cn {q | q ∈ boxSet R ∧ q ∉ K} y u) :
          max (u.1 - y.1).natAbs (u.2 - y.2).natAbs < R - m ∨ ω ∈ oR K y := by
        induction hp with
        | refl =>
          exact if h0 : R - m = 0 then .inr ⟨y, by simp [h0], .refl⟩ else .inl (by simp; omega)
        | @tail p q hyp hpq ihp =>
          refine ihp.elim (fun _ ↦ ?_) .inr
          by_cases hq : max (q.1 - y.1).natAbs (q.2 - y.2).natAbs < R - m
          · exact .inl hq
          · have := s3_astep hpq.2.2; exact .inr ⟨q, by omega, hyp.tail hpq⟩
      have hxm := hSm x hxS; have := s3_astep ⟨e, he, hd⟩; exact (ha w hyw).resolve_left
        (by simp only [boxSet, boxBoundary, Set.mem_ofPred] at hxm hw; omega)
    exact Set.mem_iUnion₂.2 ⟨(e, x, y), (s3_mbd S e x y).2 ⟨hxS, hyS, hd⟩, Set.mem_iUnion₂.2
      ⟨K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun z hz ↦ ((hmK z).1 hz).1, h0K, hxK⟩,
        fun z hz ↦ by simp [hmK, hz], he, hoff⟩⟩
  have hod (K y) : s3_dep (oE K) (oR K y) := fun ω₁ ω₂ h ⟨w, hw, hpw⟩ ↦ ⟨w, hw, by
    clear hw; induction hpw with
    | refl => exact .refl
    | tail _ hpq ihp =>
      rcases hpq with ⟨⟨hpR, hpK⟩, ⟨hqR, hqK⟩, e, he, hd⟩; have heO : e ∈ oE K := by
        simp only [oE, Finset.mem_filter, s3_meIn, s3_mbox]
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨⟨‹_›, ‹_›⟩, ‹_›, ‹_›⟩
      exact ihp.tail ⟨⟨hpR, hpK⟩, ⟨hqR, hqK⟩, e, h e heO ▸ he, hd⟩⟩
  have htm : ∀ b ∈ s3_bd S, ∀ K ∈ fk b.2.1,
      (s3_al ph pv).real (cl K ∩ ({ω | ω b.1 = true} ∩ oR K b.2.2)) ≤
        (s3_al ph pv).real (cl K) * s3_ep ph pv b.1 * α ^ ((R - m) / m) := by
    rintro ⟨e, x, y⟩ hb K hK; obtain ⟨_, hyS, hd⟩ := (s3_mbd S e x y).1 hb
    obtain ⟨hKS, h0K, hxK⟩ := Finset.mem_filter.1 hK; rw [Finset.mem_powerset] at hKS
    have hd1 : Disjoint ({e} : Finset Edge) (oE K) := Finset.disjoint_singleton_left.2 fun h ↦ by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_filter.1 h).2.1 hxK
      · exact (Finset.mem_filter.1 h).2.2 hxK
    have hd2 : Disjoint (s3_kE S K) ({e} ∪ oE K) := Finset.disjoint_left.2 fun f hf1 hf2 ↦ by
      obtain ⟨hfS, hfK⟩ := Finset.mem_filter.1 hf1; rw [s3_meIn] at hfS
      rcases Finset.mem_union.1 hf2 with hfe | hfo
      · rw [Finset.mem_singleton] at hfe; subst hfe
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hyS hfS.2
        · exact hyS hfS.1
      · exact hfK.elim (Finset.mem_filter.1 hfo).2.1 (Finset.mem_filter.1 hfo).2.2
    have h23 : s3_dep ({e} ∪ oE K) ({ω | ω e = true} ∩ oR K y) := fun _ _ h ⟨a, b⟩ ↦
      ⟨s3_edep e true _ _ (fun f hf ↦ h f (Finset.mem_union_left _ hf)) a,
        hod K y _ _ (fun f hf ↦ h f (Finset.mem_union_right _ hf)) b⟩
    rw [s3_indep ph pv hd2 (s3_cl_dep S K hKS h0K) h23,
      s3_indep ph pv hd1 (s3_edep e true) (hod K y), s3_eprob, if_pos rfl, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg measureReal_nonneg (s3_ep_nn ph pv e))
    have hsub : oR K y ⊆ shift y ⁻¹' s3_rB (R - m) 0 := fun ω ⟨w, hw, hpw⟩ ↦ by
      rw [Set.mem_preimage, s3_rB_iff]; exact ⟨w - y, by simpa [boxBoundary] using hw,
        s3_sh_sub (s3_rtg_mono (fun _ _ h ↦ h.2.2) hpw)⟩
    exact (s3_rmono hsub).trans <| (s3_shr ph pv y (s3_dep_ms (s3_rB_dep _ 0))).trans_le
      (ih (R - m) (Nat.sub_lt (by omega) (by omega)))
  have hsK : ∀ b ∈ s3_bd S, ∑ K ∈ fk b.2.1, (s3_al ph pv).real (cl K) =
      (s3_al ph pv).real (s3_cn (S : Set Vertex) 0 b.2.1) := fun b hb ↦ by
    have hxS := ((s3_mbd S b.1 b.2.1 b.2.2).1 hb).1
    have hp : s3_cn (S : Set Vertex) 0 b.2.1 = ⋃ K ∈ fk b.2.1, cl K := by
      ext ω; simp only [Set.mem_iUnion]; refine ⟨fun h ↦ ?_,
        fun ⟨K, hK, hc⟩ ↦ (hc b.2.1 hxS).2 (Finset.mem_filter.1 hK).2.2⟩
      let K := @Finset.filter Vertex (fun z ↦ ω ∈ s3_cn (S : Set Vertex) 0 z)
        (Classical.decPred _) S
      have hm (z) : z ∈ K ↔ z ∈ S ∧ ω ∈ s3_cn (S : Set Vertex) 0 z :=
        @Finset.mem_filter _ _ (Classical.decPred _) _ _
      exact ⟨K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun z hz ↦ ((hm z).1 hz).1,
        (hm 0).2 ⟨h0S, .refl⟩, (hm b.2.1).2 ⟨hxS, h⟩⟩, fun z hz ↦ by simp [hm, hz]⟩
    have hd : Set.PairwiseDisjoint (fk b.2.1 : Set _) cl := fun K₁ h1 K₂ h2 hne ↦
      Set.disjoint_left.2 fun ω w1 w2 ↦ hne <| Finset.ext fun z ↦
        if hz : z ∈ S then (w1 z hz).symm.trans (w2 z hz)
        else iff_of_false (fun h ↦ hz (Finset.mem_powerset.1 (Finset.mem_filter.1 h1).1 h))
          (fun h ↦ hz (Finset.mem_powerset.1 (Finset.mem_filter.1 h2).1 h))
    rw [hp, measureReal_biUnion_finset hd fun K hK ↦ s3_dep_ms (s3_cl_dep S K
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1) (Finset.mem_filter.1 hK).2.1)]
  calc (s3_al ph pv).real (s3_rB R 0)
      ≤ ∑ b ∈ s3_bd S, ∑ K ∈ fk b.2.1,
          (s3_al ph pv).real (cl K) * s3_ep ph pv b.1 * α ^ ((R - m) / m) :=
        (s3_rmono hcov).trans <| (measureReal_biUnion_finset_le _ _).trans <|
          Finset.sum_le_sum fun b hb ↦ (measureReal_biUnion_finset_le _ _).trans <|
            Finset.sum_le_sum (htm b hb)
    _ = s3_phi ph pv S * α ^ ((R - m) / m) := by
        unfold s3_phi; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [← hsK b hb, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ α ^ (R / m) := by
        have hd : R / m = (R - m) / m + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel hRm]
          exact Nat.add_div_right (R - m) (by omega)
        rw [hd, pow_succ']; exact mul_le_mul_of_nonneg_right hphi (pow_nonneg hα0 _)

private theorem s3_decay_phi {ph pv : s3_I} (hph1 : (ph : ℝ) < 1) (hpv1 : (pv : ℝ) < 1)
    {S : Finset Vertex} (h0S : (0 : Vertex) ∈ S) (hphi : s3_phi ph pv S < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (s3_al ph pv).real (s3_rB n 0) ≤ Real.exp (-c * (n : ℝ)) := by
  have := s3_prA ph pv
  let m : ℕ := S.sup (fun v ↦ max v.1.natAbs v.2.natAbs) + 1
  have hm0 : 0 < m := Nat.succ_pos _; have hSm (v) (hv : v ∈ S) : v ∈ boxSet (m - 1) := by
    have h : max v.1.natAbs v.2.natAbs ≤ m - 1 :=
      Finset.le_sup (f := fun u : Vertex ↦ max u.1.natAbs u.2.natAbs) hv
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  let q := max (ph : ℝ) (pv : ℝ)
  have hq1 : 0 < 1 - q := by linarith [max_lt hph1 hpv1]
  let α := max (max (s3_phi ph pv S) (1 - (1 - q) ^ 4)) (1 / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα1 : α < 1 := max_lt (max_lt hphi (by linarith [pow_pos hq1 4])) (by norm_num)
  have hdct := s3_dct_sub ph pv hm0 h0S hSm hα0.le ((le_max_left _ _).trans (le_max_left _ _))
  have hiso (n : ℕ) (hn : 1 ≤ n) : (s3_al ph pv).real (s3_rB n 0) ≤ α := by
    let st : Finset Edge := {((0, 0), false), ((-1, 0), false), ((0, 0), true), ((0, -1), true)}
    have hdj : Disjoint (s3_rB n 0) (s3_cyl st fun _ ↦ false) :=
      Set.disjoint_left.2 fun ω hω hc ↦ by
        rcases (Set.ext_iff.1 (s3_rB_iff n) ω).1 hω with ⟨y, hy, hpy⟩
        have hf (u) (hp : s3_RTG (openAdj ω) 0 u) : u = 0 ∨ ∃ z, openAdj ω 0 z := by
          induction hp with
          | refl => exact .inl rfl
          | @tail p q _ hpq ih => exact ih.elim (fun h ↦ .inr ⟨q, h ▸ hpq⟩) .inr
        obtain ⟨_, ⟨⟨a, b⟩, v⟩, he, hd⟩ := (hf y hpy).resolve_left fun h ↦ by
          subst h; simp [boxBoundary] at hy; omega
        have hm : ((a, b), v) ∈ st := by
          cases v <;> rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [st]
          · have := Prod.mk.inj h2; dsimp [step] at this
            have hab : a = -1 ∧ b = 0 := ⟨by omega, by omega⟩; simp [hab, st]
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [st]
          · have := Prod.mk.inj h2; dsimp [step] at this
            have hab : a = 0 ∧ b = -1 := ⟨by omega, by omega⟩; simp [hab, st]
        exact absurd ((s3_mcyl st _ ω).1 hc ⟨_, hm⟩) (by simp [he])
    have hs : (s3_al ph pv).real (s3_rB n 0) + (s3_al ph pv).real (s3_cyl st fun _ ↦ false) ≤ 1 :=
      (measureReal_union hdj (s3_cyl_ms st _)).symm.trans_le measureReal_le_one
    have hg : (1 - q) ^ 4 ≤ (s3_al ph pv).real (s3_cyl st fun _ ↦ false) := by
      rw [s3_cyl_r]; unfold s3_wt
      have hc : Fintype.card st = 4 := by rw [Fintype.card_coe]; simp [st]
      rw [show (1 - q) ^ 4 = ∏ _ : st, (1 - q) by rw [Finset.prod_const, Finset.card_univ, hc]]
      have hpl (u : Finset (Subtype (· ∈ st))) : ∏ _ ∈ u, (1 - q) ≤
          ∏ x ∈ u, if false = true then s3_ep ph pv x.1 else 1 - s3_ep ph pv x.1 :=
        u.induction_on (by simp) fun x v hx ih ↦ by
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ hq1.le)
            (by unfold s3_ep; cases x.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              linarith [ph.2.2, pv.2.2])
          simp only [Bool.false_eq_true, ↓reduceIte, sub_le_sub_iff_left]
          unfold s3_ep; cases x.1.2 <;> [exact le_max_left _ _; exact le_max_right _ _]
      exact hpl Finset.univ
    exact (by linarith : (s3_al ph pv).real (s3_rB n 0) ≤ 1 - (1 - q) ^ 4).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hm2 : (0 : ℝ) < 2 * m := by positivity
  have hl : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα0 hα1)
  refine ⟨-Real.log α / (2 * m), div_pos hl hm2, fun n hn ↦ ?_⟩
  let k : ℕ := max (n / m) 1
  have hk : (n : ℝ) ≤ 2 * m * k := by
    by_cases h : n < 2 * m
    · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right (n / m) 1
      have h2 : (n : ℝ) ≤ 2 * m := by exact_mod_cast h.le
      nlinarith
    · have hq : 2 ≤ n / m := (Nat.le_div_iff_mul_le hm0).2 (by omega)
      have hn' : n ≤ 2 * (m * (n / m)) := by
        have := Nat.div_add_mod n m; have := Nat.mod_lt n hm0
        have := Nat.mul_le_mul_left m hq; omega
      have h1 : ((n / m : ℕ) : ℝ) ≤ k := by exact_mod_cast le_max_left (n / m) 1
      have h2 : (n : ℝ) ≤ (2 * (m * (n / m)) : ℕ) := by exact_mod_cast hn'
      push_cast at h2; nlinarith
  have hpw : (s3_al ph pv).real (s3_rB n 0) ≤ α ^ k := by
    by_cases h0 : n / m = 0
    · simpa [k, h0] using hiso n hn
    · rw [show k = n / m from max_eq_left (Nat.pos_of_ne_zero h0)]; exact hdct n
  refine hpw.trans ?_
  conv_lhs => rw [← Real.exp_log hα0]
  rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
  have hc := mul_le_mul_of_nonneg_left hk (div_pos hl hm2).le
  have heq : -Real.log α / (2 * m) * (2 * m * k) = -(k : ℝ) * Real.log α := by
    field_simp [hm2.ne']
  rw [heq] at hc; linarith

private noncomputable def s3_uS (n : ℕ) (ω : Configuration) : Finset Vertex :=
  @Finset.filter Vertex (fun z ↦ ω ∉ s3_rB n z) (fun _ ↦ Classical.propDecidable _) (s3_box n)

private theorem s3_muS (n : ℕ) (ω : Configuration) (z : Vertex) :
    z ∈ s3_uS n ω ↔ z ∈ s3_box n ∧ ω ∉ s3_rB n z :=
  @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _

private theorem s3_dct_exp {ph pv : s3_I} (hph1 : (ph : ℝ) < 1) (hpv1 : (pv : ℝ) < 1)
    {n : ℕ} (hn1 : 1 ≤ n) {ah av : ℝ} (hah : 0 ≤ ah) (hav : 0 ≤ av) :
    let FU := (s3_box (n - 1)).powerset.filter fun U ↦ (0 : Vertex) ∈ U
    (∑ U ∈ FU, (s3_al ph pv).real {ω | s3_uS n ω = U} = 1 - (s3_al ph pv).real (s3_rB n 0)) ∧
    ∑ U ∈ FU, (s3_al ph pv).real {ω | s3_uS n ω = U} *
      ∑ b ∈ s3_bd U, (if b.1.2 then av else ah) / (1 - s3_ep ph pv b.1) *
        (s3_al ph pv).real (s3_cn (U : Set Vertex) 0 b.2.1) ≤
      ∑ e ∈ s3_eIn (s3_box n), (if e.2 then av else ah) *
        (s3_al ph pv).real (s3_piv (s3_rB n 0) e) := by
  have := s3_prA ph pv; intro FU
  let F := s3_eIn (s3_box n); let A := s3_rB n 0
  let uE (U : Finset Vertex) : Set Configuration := {ω | s3_uS n ω = U}
  have hUn : ∀ U ∈ FU, U ⊆ s3_box n := fun U hU v hv ↦ by
    have h := (s3_mbox (n - 1) v).1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1 hv)
    exact (s3_mbox n v).2 ⟨h.1.trans (Nat.sub_le n 1), h.2.trans (Nat.sub_le n 1)⟩
  have hud : ∀ U ∈ FU, s3_dep (F \ s3_eIn U) (uE U) := fun U _ ω₁ ω₂ h h1 ↦ by
    change s3_uS n ω₂ = U; subst h1; have heF {r s e} (hr : r ∈ boxSet n) (hs : s ∈ boxSet n)
        (hd : (r = e.1 ∧ s = e.1 + step e.2) ∨ (s = e.1 ∧ r = e.1 + step e.2))
        (hnot : ω₁ ∈ s3_rB n r ∨ ω₁ ∈ s3_rB n s) : e ∈ F \ s3_eIn (s3_uS n ω₁) := by
      simp only [F, Finset.mem_sdiff, s3_meIn, s3_mbox]
      have hn (u) (hu : ω₁ ∈ s3_rB n u) : u ∉ s3_uS n ω₁ := fun hm ↦ ((s3_muS n ω₁ u).1 hm).2 hu
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨hr, hs⟩, fun g ↦ hnot.elim (fun k ↦ hn _ k g.1) (fun k ↦ hn _ k g.2)⟩
      · exact ⟨⟨hs, hr⟩, fun g ↦ hnot.elim (fun k ↦ hn _ k g.2) (fun k ↦ hn _ k g.1)⟩
    refine Finset.ext fun z ↦ ?_; simp only [s3_muS]
    refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨y, hy, hpy⟩ ↦ ?_, fun ⟨y, hy, hpy⟩ ↦ ⟨y, hy, ?_⟩⟩
    · suffices ∀ q, ω₂ ∈ s3_cn (boxSet n) z q → ω₁ ∈ s3_rB n q → ω₁ ∈ s3_rB n z from
        this y hpy ⟨y, hy, .refl⟩
      intro q hp; induction hp with
      | refl => exact id
      | @tail r s _ hrs ih =>
        intro hs; rcases hrs with ⟨hrB, hsB, e, he, hd⟩; rcases hs with ⟨w, hw, hsw⟩
        exact ih ⟨w, hw, .head ⟨hrB, hsB, e, (h e (heF hrB hsB hd (.inr ⟨w, hw, hsw⟩))).symm ▸ he,
          hd⟩ hsw⟩
    · suffices ∀ q, ω₁ ∈ s3_cn (boxSet n) z q → ω₁ ∈ s3_rB n q → ω₂ ∈ s3_cn (boxSet n) z q from
        this y hpy ⟨y, hy, .refl⟩
      intro q hp; induction hp with
      | refl => exact fun _ ↦ .refl
      | @tail r s _ hrs ih =>
        intro hs; rcases hs with ⟨w, hw, hsw⟩; have hr : ω₁ ∈ s3_rB n r := ⟨w, hw, .head hrs hsw⟩
        rcases hrs with ⟨hrB, hsB, e, he, hd⟩
        exact (ih hr).tail ⟨hrB, hsB, e, h e (heF hrB hsB hd (.inl hr)) ▸ he, hd⟩
  refine ⟨?_, ?_⟩
  · have hp : Aᶜ = ⋃ U ∈ FU, uE U := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, uE, Set.mem_ofPred]
      refine ⟨fun hn ↦ ⟨s3_uS n ω, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun z hz ↦ ?_,
        (s3_muS n ω 0).2 ⟨(s3_mbox n 0).2 ⟨by simp, by simp⟩, hn⟩⟩, rfl⟩,
        fun ⟨U, hU, he⟩ ↦ ((s3_muS n ω 0).1 (he.symm ▸ (Finset.mem_filter.1 hU).2)).2⟩
      obtain ⟨hzB, hzn⟩ := (s3_muS n ω z).1 hz; rw [s3_mbox] at hzB ⊢
      have hnb : z ∉ boxBoundary n := fun hb ↦ hzn ⟨z, hb, .refl⟩
      simp only [boxSet, boxBoundary, Set.mem_ofPred] at hzB hnb ⊢; omega
    have hdj : Set.PairwiseDisjoint (FU : Set _) uE :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← measureReal_biUnion_finset hdj fun U hU ↦ s3_dep_ms (hud U hU), ← hp,
      s3_rcompl (s3_dep_ms (s3_rB_dep n 0))]
  have hbF : 1 ≤ n → ∀ U ∈ FU, ∀ b ∈ s3_bd U, b.1 ∈ F := by
    rintro hn1 U hU ⟨e, x, y⟩ hb; obtain ⟨hxU, _, hd⟩ := (s3_mbd U e x y).1 hb
    have hx1 := (s3_mbox (n - 1) x).1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1 hxU)
    have := s3_astep (ω := fun _ ↦ true) ⟨e, rfl, hd⟩
    have hxB : x ∈ boxSet n := by simp only [boxSet, Set.mem_ofPred] at hx1 ⊢; omega
    have hyB : y ∈ boxSet n := by simp only [boxSet, Set.mem_ofPred] at hx1 ⊢; omega
    rw [s3_meIn, s3_mbox, s3_mbox]; rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
  have hpe : ∀ e ∈ F, ∑ U ∈ FU, ∑ b ∈ (s3_bd U).filter (·.1 = e),
      (s3_al ph pv).real (uE U) * (s3_al ph pv).real (s3_cn (U : Set Vertex) 0 b.2.1) ≤
      (1 - s3_ep ph pv e) * (s3_al ph pv).real (s3_piv A e) := fun e _ ↦ by
    let ps := FU.biUnion fun U ↦ ((s3_bd U).filter (·.1 = e)).image (U, ·)
    let ev (p : Finset Vertex × (Edge × Vertex × Vertex)) :=
      uE p.1 ∩ s3_cn (p.1 : Set Vertex) 0 p.2.2.1
    have hmp {p} (hp : p ∈ ps) : p.1 ∈ FU ∧ p.2 ∈ s3_bd p.1 ∧ p.2.1 = e := by
      rcases Finset.mem_biUnion.1 hp with ⟨U, hU, hm⟩
      rcases Finset.mem_image.1 hm with ⟨b, hb, rfl⟩; exact ⟨hU, Finset.mem_filter.1 hb⟩
    have hdj : Set.PairwiseDisjoint (ps : Set _) ev := by
      rintro ⟨U₁, e₁, x₁, y₁⟩ h1 ⟨U₂, e₂, x₂, y₂⟩ h2 hne
      refine Set.disjoint_left.2 fun ω w1 w2 ↦ hne ?_
      obtain ⟨_, b1, rfl⟩ := hmp h1; obtain ⟨_, b2, he2⟩ := hmp h2
      cases w1.1.symm.trans w2.1; cases he2; obtain ⟨h1x, h1y, d1⟩ := (s3_mbd U₁ e₁ x₁ y₁).1 b1
      obtain ⟨h2x, h2y, d2⟩ := (s3_mbd U₁ e₁ x₂ y₂).1 b2
      rcases d1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        first | (subst h3 h4; rfl) | exact (h1y (h4 ▸ h2x)).elim | exact (h2y (h4 ▸ h1x)).elim
    have hsub : ⋃ p ∈ ps, ev p ⊆ s3_piv A e ∩ {ω | ω e = false} := by
      rintro ω hω; rcases Set.mem_iUnion₂.1 hω with ⟨⟨U, e', x, y⟩, hp, hUω, h0x⟩
      obtain ⟨hU, hb, rfl⟩ := hmp hp; dsimp at hU hUω h0x hb
      obtain ⟨hxU, hyU, hd⟩ := (s3_mbd U e' x y).1 hb
      have h0n : ω ∉ A := ((s3_muS n ω 0).1 (hUω.symm ▸ (Finset.mem_filter.1 hU).2)).2
      have hxB := (s3_mbox n x).1 (hUn U hU hxU); have hyB : y ∈ s3_box n := by
        have hf := (s3_meIn _ _).1 (hbF hn1 U hU _ hb)
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hf.2; exact hf.1]
      have hyA : ω ∈ s3_rB n y := Classical.byContradiction fun hn ↦
        hyU (hUω ▸ (s3_muS n ω y).2 ⟨hyB, hn⟩)
      have hef : ω e' = false := by
        cases hbe : ω e'
        · rfl
        · rcases hyA with ⟨w, hw, hyw⟩
          exact (((s3_muS n ω x).1 (hUω.symm ▸ hxU)).2
            ⟨w, hw, .head ⟨hxB, (s3_mbox n y).1 hyB, e', hbe, hd⟩ hyw⟩).elim
      have hle (f) (hf : ω f = true) : s3_setE ω e' true f = true := by
        by_cases hfe : f = e' <;> simp [s3_setE, hfe, hf]
      have h0x' : s3_setE ω e' true ∈ s3_cn (boxSet n) 0 x :=
        s3_rtg_mono (fun p q g ↦ ⟨(s3_mbox n p).1 (hUn U hU g.1),
          (s3_mbox n q).1 (hUn U hU g.2.1), g.2.2⟩) (s3_cn_inc _ 0 x ω _ hle h0x)
      rcases s3_rB_inc n y ω _ hle hyA with ⟨w, hw, hyw⟩
      refine ⟨⟨⟨w, hw, (h0x'.tail ⟨hxB, (s3_mbox n y).1 hyB, e', by simp [s3_setE], hd⟩).trans
        hyw⟩, ?_⟩, hef⟩
      rwa [show s3_setE ω e' false = ω by ext f; by_cases hf : f = e' <;> simp [s3_setE, hf, hef]]
    calc _ = ∑ p ∈ ps, (s3_al ph pv).real (ev p) := by
          rw [Finset.sum_biUnion fun U₁ _ U₂ _ hne ↦ Finset.disjoint_left.2 fun p h1 h2 ↦ by
            rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.1 h2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
          exact Finset.sum_congr rfl fun b _ ↦
            (s3_indep ph pv disjoint_sdiff_self_left (hud U hU) (s3_cn_dep U 0 b.2.1)).symm
      _ = (s3_al ph pv).real (⋃ p ∈ ps, ev p) := (measureReal_biUnion_finset hdj fun p hp ↦
          (s3_dep_ms (hud p.1 (hmp hp).1)).inter (s3_dep_ms (s3_cn_dep p.1 0 p.2.2.1))).symm
      _ ≤ (1 - s3_ep ph pv e) * (s3_al ph pv).real (s3_piv A e) := by
          refine (s3_rmono hsub).trans (le_of_eq ?_)
          rw [s3_indep ph pv (by simp) (s3_piv_dep (s3_rB_dep n 0) e) (s3_edep e false),
            s3_eprob, if_neg Bool.false_ne_true, mul_comm]
  have h1m (e) : 0 < 1 - s3_ep ph pv e := by
    unfold s3_ep; cases e.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  calc _ = ∑ e ∈ F, (if e.2 then av else ah) / (1 - s3_ep ph pv e) *
        ∑ U ∈ FU, ∑ b ∈ (s3_bd U).filter (·.1 = e),
          (s3_al ph pv).real (uE U) * (s3_al ph pv).real (s3_cn (U : Set Vertex) 0 b.2.1) := by
        trans ∑ U ∈ FU, ∑ e ∈ F, (if e.2 then av else ah) / (1 - s3_ep ph pv e) *
          ∑ b ∈ (s3_bd U).filter (·.1 = e),
            (s3_al ph pv).real (uE U) * (s3_al ph pv).real (s3_cn (U : Set Vertex) 0 b.2.1)
        · refine Finset.sum_congr rfl fun U hU ↦ ?_; rw [Finset.mul_sum]
          conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (hbF hn1 U hU)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.1 hb).2]; ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun e he ↦ by
        have ha : 0 ≤ if e.2 then av else ah := by cases e.2 <;> assumption
        have hp := h1m e
        exact (mul_le_mul_of_nonneg_left (hpe e he) (div_nonneg ha hp.le)).trans_eq
          (by rw [← mul_assoc, div_mul_cancel₀ _ hp.ne'])

private theorem s3_dct_ray {ah av : s3_I} {t₀ t₁ m : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ < t₁)
    (ht₁ : t₁ ≤ 1) (hm0 : 0 ≤ m) (hmle : m ≤ ah ∧ m ≤ av)
    (hh1 : t₁ * ah < 1) (hv1 : t₁ * av < 1)
    (hphi : ∀ S : Finset Vertex, (0 : Vertex) ∈ S →
      1 ≤ s3_phi (s3_sc t₀ ah ht₀.le (mul_le_one₀ (h01.le.trans ht₁) ah.2.1 ah.2.2))
        (s3_sc t₀ av ht₀.le (mul_le_one₀ (h01.le.trans ht₁) av.2.1 av.2.2)) S) :
    (t₁ - t₀) / (t₁ * (1 - t₀ * m)) ≤
      (s3_al (s3_sc t₁ ah (ht₀.trans h01).le (mul_le_one₀ ht₁ ah.2.1 ah.2.2))
        (s3_sc t₁ av (ht₀.trans h01).le (mul_le_one₀ ht₁ av.2.1 av.2.2))).real
        {ω | (openCluster ω 0).Infinite} := by
  have hm1 : t₁ * m < 1 := (mul_le_mul_of_nonneg_left hmle.1 (ht₀.trans h01).le).trans_lt hh1
  let a (e : Edge) : ℝ := if e.2 then (av : ℝ) else (ah : ℝ)
  let mkH (t : ℝ) (ht : t ∈ Set.Icc t₀ t₁) :=
    s3_sc t ah (ht₀.le.trans ht.1) (mul_le_one₀ (ht.2.trans ht₁) ah.2.1 ah.2.2)
  let mkV (t : ℝ) (ht : t ∈ Set.Icc t₀ t₁) :=
    s3_sc t av (ht₀.le.trans ht.1) (mul_le_one₀ (ht.2.trans ht₁) av.2.1 av.2.2)
  refine ge_of_tendsto (s3_rB_lim _ _) (Filter.Eventually.of_forall fun k ↦ ?_)
  let n := k + 1; let F := s3_eIn (s3_box n); let A := s3_rB n 0
  let g (t : ℝ) := s3_poly F A (fun e ↦ t * a e)
  let gp (t : ℝ) := ∑ e ∈ F, a e * s3_poly (F.erase e) (s3_piv A e) (fun f ↦ t * a f)
  let H (t : ℝ) := t * (1 - g t) / (1 - t * m)
  have hHd (t : ℝ) (ht : 1 - t * m ≠ 0) :
      HasDerivAt H ((1 - g t - t * (1 - t * m) * gp t) / (1 - t * m) ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s ↦ 1 - g s) (0 - gp t) t :=
      (hasDerivAt_const t 1).sub (s3_russo (s3_rB_dep n 0) (s3_rB_inc n 0) a t)
    have hnum : HasDerivAt (fun s ↦ s * (1 - g s)) (1 - g t - t * gp t) t :=
      (h1.mul h2).congr_deriv (by ring)
    have hinv : HasDerivAt (fun s ↦ (1 - s * m)⁻¹) (m * ((1 - t * m) ^ 2)⁻¹) t := by
      rw [hasDerivAt_iff_tendsto_slope, sq (1 - t * m)]
      have hc : Continuous fun s : ℝ ↦ 1 - s * m :=
        continuous_const.sub (continuous_id.mul continuous_const)
      have hlm : Filter.Tendsto (fun s : ℝ ↦ m * ((1 - s * m) * (1 - t * m))⁻¹)
          (nhdsWithin t {t}ᶜ) (nhds (m * ((1 - t * m) * (1 - t * m))⁻¹)) :=
        (continuous_const.continuousAt.mul
          ((hc.mul continuous_const).continuousAt.inv₀ (mul_ne_zero ht ht))).tendsto.mono_left
          nhdsWithin_le_nhds
      refine hlm.congr' ?_
      filter_upwards [(hc.continuousAt.eventually_ne ht).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hst
      change 1 - s * m ≠ 0 at hs
      have hne : s - t ≠ 0 := sub_ne_zero.2 hst
      rw [slope_def_field, inv_sub_inv hs ht, show 1 - t * m - (1 - s * m) = (s - t) * m by ring,
        div_eq_mul_inv, div_eq_mul_inv, mul_assoc (s - t), mul_right_comm (s - t),
        mul_inv_cancel₀ hne, one_mul]
    have hm := (hnum.mul hinv).congr_deriv
      (show (1 - g t - t * gp t) * (1 - t * m)⁻¹ + t * (1 - g t) * (m * ((1 - t * m) ^ 2)⁻¹) =
        (1 - g t - t * (1 - t * m) * gp t) / (1 - t * m) ^ 2 by field_simp [ht]; ring)
    exact (show (fun s ↦ s * (1 - g s) * (1 - s * m)⁻¹) = H by ext; simp [H, div_eq_mul_inv]) ▸ hm
  have hpos (t : ℝ) (ht : t ≤ t₁) : 0 < 1 - t * m := by linarith [mul_le_mul_of_nonneg_right ht hm0]
  have hanti : AntitoneOn H (Set.Icc t₀ t₁) := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    (fun t ht ↦ (hHd t (hpos t ht.2).ne').continuousAt.continuousWithinAt)
    (fun t ht ↦ (hHd t (hpos t (interior_subset ht).2).ne').differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; have htI : t ∈ Set.Icc t₀ t₁ := ⟨ht.1.le, ht.2.le⟩
      have hd := hpos t ht.2.le; have htp : 0 < t := ht₀.trans ht.1
      rw [(hHd t hd.ne').deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      let ph := mkH t htI; let pv := mkV t htI
      have hr : (fun e ↦ t * a e) = s3_ep ph pv := by ext f; unfold s3_ep a; cases f.2 <;> rfl
      have hph1 : (ph : ℝ) < 1 := (mul_le_mul_of_nonneg_right ht.2.le ah.2.1).trans_lt hh1
      have hpv1 : (pv : ℝ) < 1 := (mul_le_mul_of_nonneg_right ht.2.le av.2.1).trans_lt hv1
      obtain ⟨hsum, hexp⟩ := s3_dct_exp hph1 hpv1 k.succ_pos ah.2.1 av.2.1
      have hg : g t = (s3_al ph pv).real A := by
        change s3_poly F A _ = _; rw [hr, s3_poly_eq ph pv (s3_rB_dep n 0)]
      have hgp : gp t = ∑ e ∈ F, a e * (s3_al ph pv).real (s3_piv A e) := Finset.sum_congr rfl
        fun e _ ↦ by rw [hr, s3_poly_eq ph pv (s3_piv_dep (s3_rB_dep n 0) e)]
      suffices 1 - g t ≤ t * (1 - t * m) * gp t by linarith
      rw [hg, ← hsum, hgp]
      calc _ ≤ ∑ U ∈ _, (s3_al ph pv).real {ω | s3_uS n ω = U} * s3_phi ph pv U :=
            Finset.sum_le_sum fun U hU ↦ le_mul_of_one_le_right measureReal_nonneg <|
              (hphi U (Finset.mem_filter.1 hU).2).trans <| s3_phi_mono
                (mul_le_mul_of_nonneg_right ht.1.le ah.2.1)
                (mul_le_mul_of_nonneg_right ht.1.le av.2.1) U
        _ ≤ t * (1 - t * m) * ∑ U ∈ _, (s3_al ph pv).real {ω | s3_uS n ω = U} *
              ∑ b ∈ s3_bd U, a b.1 / (1 - s3_ep ph pv b.1) *
                (s3_al ph pv).real (s3_cn (U : Set Vertex) 0 b.2.1) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun U _ ↦ ?_
            rw [← mul_assoc, mul_comm (t * (1 - t * m)), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            unfold s3_phi; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
            rw [mul_assoc]
            have h1e : 0 < 1 - s3_ep ph pv b.1 := by
              unfold s3_ep; cases b.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
            have ha0 : 0 ≤ a b.1 := by unfold a; cases b.1.2 <;> [exact ah.2.1; exact av.2.1]
            have hal : m ≤ a b.1 := by unfold a; cases b.1.2 <;> [exact hmle.1; exact hmle.2]
            calc s3_ep ph pv b.1
                = t * (a b.1 * ((1 - s3_ep ph pv b.1) / (1 - s3_ep ph pv b.1))) := by
                  rw [div_self h1e.ne', mul_one, ← hr]
              _ ≤ t * ((1 - t * m) * (a b.1 / (1 - s3_ep ph pv b.1))) := by
                  refine mul_le_mul_of_nonneg_left ?_ htp.le; rw [mul_div_left_comm]
                  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ha0 h1e.le)
                  exact sub_le_sub_left (by rw [← hr]; exact mul_le_mul_of_nonneg_left hal htp.le) 1
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (mul_nonneg htp.le hd.le)
  have hle := hanti ⟨le_rfl, h01.le⟩ ⟨h01.le, le_rfl⟩ h01.le
  have hge (t : ℝ) (ht : t ∈ Set.Icc t₀ t₁) : g t = (s3_al (mkH t ht) (mkV t ht)).real A := by
    change s3_poly F A _ = _; rw [show (fun e ↦ t * a e) = s3_ep (mkH t ht) (mkV t ht) by
      ext f; unfold s3_ep a; cases f.2 <;> rfl]
    exact s3_poly_eq _ _ (s3_rB_dep n 0)
  have hg0 : 0 ≤ g t₀ := (hge t₀ ⟨le_rfl, h01.le⟩).symm ▸ measureReal_nonneg
  have hd0 := hpos t₀ h01.le; have hd1 := hpos t₁ le_rfl; have ht1p : 0 < t₁ := ht₀.trans h01
  dsimp only [H] at hle; rw [div_le_div_iff₀ hd1 hd0] at hle
  rw [← hge t₁ ⟨h01.le, le_rfl⟩, div_le_iff₀ (mul_pos ht1p hd0)]
  have : t₁ * (1 - g t₁) * (1 - t₀ * m) ≤ t₀ * (1 - t₁ * m) :=
    hle.trans (by linarith [mul_nonneg (mul_nonneg ht₀.le hg0) hd1.le])
  linarith

private theorem s3_hc_fail (ph pv : s3_I) {L : ℕ} (hL : 1 ≤ L) (W : ℕ) :
    1 - (s3_al ph pv).real {ω | HorizCross ω L W} ≤
      (L : ℝ) * (s3_al (unitFlip pv) (unitFlip ph)).real (s3_rB (W + 1) 0) := by
  have := s3_prA ph pv; have hmH : MeasurableSet {ω | HorizCross ω L W} := by
    simpa [HorizCross] using s3_rect_ms 0 L 0 W false
  have hmV : MeasurableSet {ω | VertCrossRect ω 0 ((L : ℤ) - 1) (-1) W} := by
    simpa using s3_rect_ms 0 ((L : ℤ) - 1) (-1) W true
  have hmD : Measurable dualConfig := measurable_pi_iff.2 fun e ↦
    (measurable_of_countable Bool.not).comp (measurable_pi_apply (dualEdge e))
  rw [← s3_rcompl hmH, show ({ω | HorizCross ω L W} : Set Configuration)ᶜ =
    dualConfig ⁻¹' {ω | VertCrossRect ω 0 ((L : ℤ) - 1) (-1) W} by
      ext ω; simp [horizCross_iff_not_dual_vertCross ω hL W]]
  have hdm : (s3_al ph pv).real (dualConfig ⁻¹' {ω | VertCrossRect ω 0 ((L : ℤ) - 1) (-1) W}) =
      (s3_al (unitFlip pv) (unitFlip ph)).real {ω | VertCrossRect ω 0 ((L : ℤ) - 1) (-1) W} := by
    simp [Measure.real, s3_al, ← anisoBondLaw_map_dualConfig ph pv, Measure.map_apply hmD hmV]
  rw [hdm]; have := s3_prA (unitFlip pv) (unitFlip ph)
  have hcov : {ω | VertCrossRect ω 0 ((L : ℤ) - 1) (-1) W} ⊆
      ⋃ i ∈ Finset.range L, shift ((i : ℤ), -1) ⁻¹' s3_rB (W + 1) 0 := by
    rintro ω ⟨x, y, hx, _, hxc, hyd, hxy⟩; simp only [rectSet, Set.mem_ofPred] at hx
    refine Set.mem_iUnion₂.2 ⟨x.1.toNat, Finset.mem_range.2 (by omega), ?_⟩
    rw [Set.mem_preimage, show ((x.1.toNat : ℤ), (-1 : ℤ)) = x from Prod.ext (by omega) hxc.symm]
    refine s3_hit (s3_sh_sub (s3_rtg_mono (fun _ _ h ↦ h.2.2) hxy)) ?_
    have h2 : (y - x).2 = (W : ℤ) + 1 := by change y.2 - x.2 = _; omega
    exact (show (y - x).2.natAbs = W + 1 by omega) ▸ le_max_right _ _
  refine (s3_rmono hcov).trans ((measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_))
  simp [s3_shr _ _ _ (s3_dep_ms (s3_rB_dep (W + 1) 0))]

private def s3_trE (e : Edge) : Edge := ((e.1.2, e.1.1), !e.2)

private def s3_tr (ω : Configuration) : Configuration := fun e ↦ ω (s3_trE e)

private theorem s3_tr_adj {ω} {p q : Vertex} (h : openAdj (s3_tr ω) p q) :
    openAdj ω (p.2, p.1) (q.2, q.1) := by
  rcases h with ⟨⟨⟨a, b⟩, v⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    exact ⟨((b, a), !v), he, by cases v <;> simp [step]⟩

private theorem s3_map_tr (ph pv : s3_I) : (s3_al ph pv).map s3_tr = s3_al pv ph := by
  have hinv : Function.Involutive s3_trE := fun ⟨⟨_, _⟩, b⟩ ↦ by cases b <;> rfl
  let eqv : Edge ≃ Edge := hinv.toPerm
  have hmT : Measurable s3_tr := measurable_pi_iff.2 fun e ↦ measurable_pi_apply (eqv e)
  symm; exact (Measure.eq_infinitePi (μ := fun e : Edge ↦
    bernoulliMeasure true false (if e.2 then ph else pv)) fun s t ht ↦ by
    rw [Measure.map_apply hmT (MeasurableSet.pi s.countable_toSet fun e _ ↦ ht e),
      show s3_tr ⁻¹' (s : Set Edge).pi t =
        (s.map eqv.toEmbedding : Set Edge).pi fun e ↦ t (eqv e) by
        ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
          Equiv.toEmbedding_apply, s3_tr]
        exact ⟨by rintro h _ ⟨f, hf, rfl⟩; simpa [eqv, hinv f] using h f hf,
          fun h f hf ↦ by simpa [eqv, hinv f] using h (eqv f) ⟨f, hf, rfl⟩⟩,
      show s3_al ph pv ((s.map eqv.toEmbedding : Set Edge).pi fun e ↦ t (eqv e)) = _ from
        Measure.infinitePi_pi (μ := fun e : Edge ↦
          bernoulliMeasure true false (if e.2 then pv else ph)) fun e _ ↦ ht (eqv e),
      Finset.prod_map]
    exact Finset.prod_congr rfl fun ⟨⟨_, _⟩, b⟩ _ ↦ by cases b <;> simp [eqv, s3_trE]).symm

private theorem anisoBondLaw_subcritical_exp_decay {ph pv : Set.Icc (0 : ℝ) 1}
    (hsub : (ph : ℝ) + (pv : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (anisoBondLaw ph pv).real
        {ω : Configuration | ∃ y ∈ boxBoundary n, Relation.ReflTransGen (openAdj ω) 0 y} ≤
        Real.exp (-c * (n : ℝ)) := by
  simp_rw [← s3_rB_iff]
  let ε := (1 - ((ph : ℝ) + pv)) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let ph' : s3_I := ⟨ph + ε, ⟨by linarith [ph.2.1], by dsimp [ε]; linarith [pv.2.1]⟩⟩
  let pv' : s3_I := ⟨pv + ε, ⟨by linarith [pv.2.1], by dsimp [ε]; linarith [ph.2.1]⟩⟩
  have hh0 : 0 < (ph' : ℝ) := by change 0 < (ph : ℝ) + ε; linarith [ph.2.1]
  have hv0 : 0 < (pv' : ℝ) := by change 0 < (pv : ℝ) + ε; linarith [pv.2.1]
  let s : ℝ := ph' + pv'; have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by change (ph : ℝ) + ε + (pv + ε) < 1; dsimp [ε]; linarith
  let ah : s3_I := ⟨ph' / s, ⟨div_nonneg hh0.le hs0.le, (div_le_one hs0).2 (by linarith)⟩⟩
  let av : s3_I := ⟨pv' / s, ⟨div_nonneg hv0.le hs0.le, (div_le_one hs0).2 (by linarith)⟩⟩
  have hah0 : 0 < (ah : ℝ) := div_pos hh0 hs0; have hav0 : 0 < (av : ℝ) := div_pos hv0 hs0
  have hsum : (ah : ℝ) + av = 1 := by
    change (ph' : ℝ) / s + pv' / s = 1; rw [← add_div, div_self hs0.ne']
  have hex : ∃ S : Finset Vertex, (0 : Vertex) ∈ S ∧ s3_phi ph' pv' S < 1 := by
    by_contra hall; push Not at hall
    have hlow := s3_dct_ray (ah := ah) (av := av) (t₀ := s) (t₁ := 1) (m := 0) hs0 hs1 le_rfl
      le_rfl ⟨ah.2.1, av.2.1⟩ (by linarith) (by linarith)
      fun S h0S ↦ by
        have eh : s3_sc s ah hs0.le (mul_le_one₀ (hs1.le.trans le_rfl) ah.2.1 ah.2.2) = ph' :=
          Subtype.ext (mul_div_cancel₀ _ hs0.ne')
        have ev : s3_sc s av hs0.le (mul_le_one₀ (hs1.le.trans le_rfl) av.2.1 av.2.2) = pv' :=
          Subtype.ext (mul_div_cancel₀ _ hs0.ne')
        rw [eh, ev]; exact hall S h0S
    have h1eq : s3_al (s3_sc 1 ah zero_le_one (mul_le_one₀ le_rfl ah.2.1 ah.2.2))
        (s3_sc 1 av zero_le_one (mul_le_one₀ le_rfl av.2.1 av.2.2)) = anisoBondLaw ah av := by
      congr 1 <;> exact Subtype.ext (one_mul _)
    have := s3_prA ah av
    have h0 : (anisoBondLaw ah av).real {ω | (openCluster ω 0).Infinite} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).2 <| measure_mono_null
        (fun (ω : Configuration) (hω : (openCluster ω 0).Infinite)
          (h' : ∀ v, (openCluster ω v).Finite) ↦ hω (h' 0))
        (ae_iff.1 (anisoBondLaw_selfDual_no_percolation hsum hah0 hav0))
    have : 1 - s ≤ 0 := by simpa [h1eq, h0] using hlow
    linarith
  obtain ⟨S, h0S, hphi⟩ := hex
  obtain ⟨c, hc, hd⟩ := s3_decay_phi (by linarith) (by linarith) h0S hphi
  exact ⟨c, hc, fun n hn ↦ (s3_amono (show (ph : ℝ) ≤ (ph : ℝ) + ε by linarith)
    (show (pv : ℝ) ≤ (pv : ℝ) + ε by linarith) (s3_rB_dep n 0) (s3_rB_inc n 0)).trans (hd n hn)⟩

private theorem bondLaw_subcritical_exp_decay {p : Set.Icc (0 : ℝ) 1} (hp : (p : ℝ) < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (bondLaw p).real
        {ω : Configuration | ∃ y ∈ boxBoundary n, Relation.ReflTransGen (openAdj ω) 0 y} ≤
        Real.exp (-c * (n : ℝ)) := by
  rw [← anisoBondLaw_eq_bondLaw p]; exact anisoBondLaw_subcritical_exp_decay (by linarith)

private theorem bondLaw_supercritical_rect_crossing {p : Set.Icc (0 : ℝ) 1} (hp : 1 / 2 < (p : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ L W : ℕ, 1 ≤ L →
      1 - (L : ℝ) * Real.exp (-c * ((W : ℝ) + 1)) ≤
        (bondLaw p).real {ω : Configuration | HorizCross ω L W} ∧
      1 - (L : ℝ) * Real.exp (-c * ((W : ℝ) + 1)) ≤
        (bondLaw p).real {ω : Configuration | VertCross ω W L} := by
  obtain ⟨c, hc, hd⟩ := bondLaw_subcritical_exp_decay
    (p := unitFlip p) (by change 1 - (p : ℝ) < 1 / 2; linarith)
  refine ⟨c, hc, fun L W hL ↦ ?_⟩; have hh : 1 - (L : ℝ) * Real.exp (-c * ((W : ℝ) + 1)) ≤
      (bondLaw p).real {ω | HorizCross ω L W} := by
    have hf := s3_hc_fail p p hL W; unfold s3_al at hf
    rw [anisoBondLaw_eq_bondLaw p, anisoBondLaw_eq_bondLaw (unitFlip p), s3_rB_iff] at hf
    have h1 := hd (W + 1) (Nat.succ_pos W); push_cast at h1
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)]
  refine ⟨hh, ?_⟩
  have hmT : Measurable s3_tr := measurable_pi_iff.2 fun e ↦ measurable_pi_apply (s3_trE e)
  have hmV : MeasurableSet {ω | VertCross ω W L} := by
    simpa [VertCross] using s3_rect_ms 0 W 0 L true
  have htr {ω} {A B : ℕ} {x y} (hxy : s3_tr ω ∈ s3_cn (rectSet 0 A 0 B) x y) :
      ω ∈ s3_cn (rectSet 0 B 0 A) (x.2, x.1) (y.2, y.1) := by
    induction hxy with
    | refl => exact .refl
    | tail _ g ih => exact ih.tail ⟨⟨g.1.2.2.1, g.1.2.2.2, g.1.1, g.1.2.1⟩,
        ⟨g.2.1.2.2.1, g.2.1.2.2.2, g.2.1.1, g.2.1.2.1⟩, s3_tr_adj g.2.2⟩
  have hveq : (bondLaw p).real {ω | VertCross ω W L} = (bondLaw p).real {ω | HorizCross ω L W} := by
    unfold Measure.real; have hmt := s3_map_tr p p; unfold s3_al at hmt
    rw [← anisoBondLaw_eq_bondLaw p, ← hmt, Measure.map_apply hmT hmV, hmt]; congr 2; ext ω
    have hi : s3_tr (s3_tr ω) = ω := by ext ⟨⟨_, _⟩, b⟩; cases b <;> rfl
    exact ⟨fun ⟨x, y, hx, hy, a, b, h⟩ ↦ ⟨(x.2, x.1), (y.2, y.1),
        ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩, ⟨hy.2.2.1, hy.2.2.2, hy.1, hy.2.1⟩, a, b, htr h⟩,
      fun ⟨x, y, hx, hy, a, b, h⟩ ↦ ⟨(x.2, x.1), (y.2, y.1),
        ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩, ⟨hy.2.2.1, hy.2.2.2, hy.1, hy.2.1⟩, a, b,
        htr (ω := s3_tr ω) (hi.symm ▸ h)⟩⟩
  rwa [hveq]

private lemma s4_isHIf {M W : ℕ} {v : Vertex} :
    isHighwayVertex M W v = true ↔ v.1.emod (M : ℤ) < (W : ℤ) ∨ v.2.emod (M : ℤ) < (W : ℤ) := by
  simp [isHighwayVertex]

private lemma s4_isHMo {M W : ℕ} {u v : Vertex} (b : Bool)
    (hx : u.1.emod (M : ℤ) = v.1.emod (M : ℤ)) (hy : u.2.emod (M : ℤ) = v.2.emod (M : ℤ)) :
    isHighwayEdge M W (u, b) = isHighwayEdge M W (v, b) := by
  have h1 : (u + step b).1.emod M = (v + step b).1.emod M := by
    change (u.1 + (step b).1) % M = (v.1 + (step b).1) % M
    rw [Int.add_emod, show u.1 % M = v.1 % M from hx, ← Int.add_emod]
  have h2 : (u + step b).2.emod M = (v + step b).2.emod M := by
    change (u.2 + (step b).2) % M = (v.2 + (step b).2) % M
    rw [Int.add_emod, show u.2 % M = v.2 % M from hy, ← Int.add_emod]
  simp only [isHighwayEdge, isHighwayVertex, hx, hy, h1, h2]

private lemma s4_higDeEq {M W : ℕ} (hW : 1 ≤ W) (hWM : W < M) :
    ((M * W + (M - W) * (W - 1) : ℕ) : ℝ) / (M : ℝ) ^ 2 = highwayRetentionDensity M W := by
  simp only [highwayRetentionDensity, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hWM.le,
    Nat.cast_sub hW, Nat.cast_one]; ring

private lemma s4_higDeLt {M W : ℕ} (hW : 1 ≤ W) (hWM : W < M) :
    highwayRetentionDensity M W < 1 := by
  have : 0 < M := by omega
  rw [highwayRetentionDensity, div_lt_one (by positivity)]
  nlinarith [sq_nonneg ((M : ℝ) - W), Nat.cast_lt (α := ℝ).2 hWM, Nat.one_le_cast (α := ℝ).2 hW]

private theorem highway_torus_edge_count_and_density {M W : ℕ} (hW : 1 ≤ W) (hWM : W < M) :
    (∀ b : Bool,
      ((Finset.univ : Finset (Fin M × Fin M)).filter
        (fun u ↦ isHighwayEdge M W (((u.1.1 : ℤ), (u.2.1 : ℤ)), b) = true)).card =
        M * W + (M - W) * (W - 1)) ∧
    0 < highwayRetentionDensity M W ∧
    highwayRetentionDensity M W < 2 * (W : ℝ) / (M : ℝ) := by
  have hlt (k : ℕ) (hk : k ≤ M) : (Finset.univ.filter fun x : Fin M ↦ x.1 < k).card = k :=
    (Finset.card_bij (t := Finset.range k) (fun (x : Fin M) _ ↦ x.1)
      (fun _ h ↦ Finset.mem_range.2 (Finset.mem_filter.1 h).2) (fun _ _ _ _ ↦ Fin.ext)
      fun n hn ↦ ⟨⟨n, (Finset.mem_range.1 hn).trans_le hk⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hn⟩, rfl⟩).trans
      (Finset.card_range k)
  have hge (k : ℕ) (hk : k ≤ M) : (Finset.univ.filter fun x : Fin M ↦ k ≤ x.1).card = M - k := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : Fin M ↦ x.1 < k)
    simp only [not_lt, hlt k hk, Finset.card_univ, Fintype.card_fin] at this; omega
  have hf : ((Finset.univ : Finset (Fin M × Fin M)).filter
      fun u ↦ isHighwayEdge M W (((u.1.1 : ℤ), (u.2.1 : ℤ)), false) = true).card =
      M * W + (M - W) * (W - 1) := by
    let A : Finset (Fin M × Fin M) := Finset.univ ×ˢ Finset.univ.filter (fun y : Fin M ↦ y.1 < W)
    let B : Finset (Fin M × Fin M) := Finset.univ.filter (fun x : Fin M ↦ x.1 < W - 1) ×ˢ
      Finset.univ.filter (fun y : Fin M ↦ W ≤ y.1)
    have he : Finset.univ.filter
        (fun u : Fin M × Fin M ↦ isHighwayEdge M W (((u.1.1 : ℤ), (u.2.1 : ℤ)), false) = true) =
        A ∪ B := by
      ext ⟨x, y⟩
      have xm : (x.1 : ℤ).emod M = x.1 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.2)
      have ym : (y.1 : ℤ).emod M = y.1 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast y.2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, A, B, isHighwayEdge, Bool.and_eq_true, s4_isHIf, step,
        Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add, add_zero, xm, ym, Nat.cast_lt]
      by_cases hy : y.1 < W
      · simp [hy]
      · simp only [hy, or_false, false_or, not_lt.1 hy, and_true]
        by_cases hx1 : x.1 + 1 < M
        · have : ((x.1 : ℤ) + 1).emod M = x.1 + 1 :=
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx1)
          rw [this]; omega
        · have : ((x.1 : ℤ) + 1).emod M = 0 := by
            rw [show (x.1 : ℤ) + 1 = M by exact_mod_cast (show x.1 + 1 = M by omega)]
            exact Int.emod_self
          rw [this]; omega
    rw [he, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ a b ↦ by
      simp only [A, B, Finset.mem_product, Finset.mem_filter] at a b; omega)]
    simp [A, B, hlt W hWM.le, hlt (W - 1) (by omega), hge W hWM.le, Fintype.card_fin, mul_comm]
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  refine ⟨fun b ↦ by
    cases b
    · exact hf
    · rw [← hf]; refine Finset.card_bij' (fun u _ ↦ u.swap) (fun u _ ↦ u.swap) ?_ ?_
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
        (intro ⟨_, _⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          isHighwayEdge, Bool.and_eq_true, s4_isHIf, step, ↓reduceIte,
          Bool.false_eq_true, Prod.fst_add, Prod.snd_add, add_zero] at h ⊢; tauto),
    by rw [← s4_higDeEq hW hWM]
       exact div_pos (Nat.cast_pos.2 (by nlinarith)) (sq_pos_of_pos hM),
    by rw [highwayRetentionDensity, div_lt_div_iff₀ (sq_pos_of_pos hM) hM]
       nlinarith [Nat.one_le_cast (α := ℝ).2 hW, Nat.cast_lt (α := ℝ).2 hWM]⟩

private def s4_depen {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (J : Finset ι) (A : Set (∀ i, α i)) : Prop :=
  MeasurableSet A ∧ ∀ x y : ∀ i, α i, (∀ i ∈ J, x i = y i) → (x ∈ A ↔ y ∈ A)

private lemma s4_depBi {ι κ : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [DecidableEq ι] (s : Finset κ) {J : κ → Finset ι} {A : κ → Set (∀ i, α i)}
    (hA : ∀ k ∈ s, s4_depen (J k) (A k)) : s4_depen (s.biUnion J) (⋂ k ∈ s, A k) :=
  ⟨s.measurableSet_biInter fun k hk ↦ (hA k hk).1, fun x y h ↦ Set.mem_iInter₂.trans <|
    (forall_congr' fun k ↦ forall_congr' fun hk ↦ (hA k hk).2 x y fun i hi ↦
      h i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩)).trans Set.mem_iInter₂.symm⟩

private lemma s4_pi_gen {ι : Type*} (α : ι → Type*) [∀ i, MeasurableSpace (α i)] :
    let C : Set (Set (∀ i, α i)) := {E | ∃ (J : Finset ι) (s : ∀ i, Set (α i)),
      (∀ i ∈ J, MeasurableSet (s i)) ∧ E = (J : Set ι).pi s}
    IsPiSystem C ∧ (MeasurableSpace.pi : MeasurableSpace (∀ i, α i)) =
      MeasurableSpace.generateFrom C := by
  classical
  refine ⟨?_, le_antisymm (iSup_le fun i ↦ MeasurableSpace.comap_le_iff_le_map.2 fun s hs ↦
      MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun j ↦ if h : j = i then h ▸ s else .univ,
        by rintro j hj; obtain rfl := Finset.mem_singleton.1 hj; simpa using hs, by ext; simp⟩)
    (MeasurableSpace.generateFrom_le
      fun _ ⟨J, s, hs, e⟩ ↦ e ▸ MeasurableSet.pi J.countable_toSet hs)⟩
  rintro _ ⟨J₁, s₁, h₁, rfl⟩ _ ⟨J₂, s₂, h₂, rfl⟩ _
  refine ⟨J₁ ∪ J₂, fun i ↦ (if i ∈ J₁ then s₁ i else .univ) ∩ if i ∈ J₂ then s₂ i else .univ,
    fun i _ ↦ .inter (by by_cases h : i ∈ J₁ <;> simp [h, h₁])
      (by by_cases h : i ∈ J₂ <;> simp [h, h₂]), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
  exact ⟨fun ⟨a, b⟩ i _ ↦ ⟨by by_cases h : i ∈ J₁ <;> simp [h, a],
      by by_cases h : i ∈ J₂ <;> simp [h, b]⟩,
    fun h ↦ ⟨fun i hi ↦ by simpa [hi] using (h i (.inl hi)).1,
      fun i hi ↦ by simpa [hi] using (h i (.inr hi)).2⟩⟩

private lemma s4_eqIn {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure (∀ i, α i))
    (hμ : ∀ (J : Finset ι) (s : ∀ i, Set (α i)), (∀ i ∈ J, MeasurableSet (s i)) →
      μ ((J : Set ι).pi s) = ∏ i ∈ J, ν i (s i)) : μ = Measure.infinitePi ν := by
  have hu : μ .univ = 1 := by simpa using hμ ∅ (fun _ ↦ .univ) (by simp)
  have : IsProbabilityMeasure μ := ⟨hu⟩
  obtain ⟨hpi, hg⟩ := s4_pi_gen α
  exact ext_of_generate_finite _ hg hpi
    (by rintro _ ⟨J, s, hs, rfl⟩; rw [hμ J s hs, Measure.infinitePi_pi ν hs]) (by simp [hu])

private lemma s4_piFiAp {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    {J : Finset ι} {A : Set (∀ i, α i)} (hA : s4_depen J A) : have := fun i ↦ Fintype.ofFinite (α i)
    ∃ S : Finset (∀ i : J, α i.1), (∀ x, x ∈ A ↔ (fun i : J ↦ x i.1) ∈ S) ∧
      Measure.infinitePi ν A = ∑ f ∈ S, ∏ i : J, ν i.1 {f i} := by
  classical
  let _ := fun i ↦ Fintype.ofFinite (α i)
  have hne (i) : Nonempty (α i) := ⟨(nonempty_of_measure_ne_zero (by simp : ν i .univ ≠ 0)).some⟩
  let S : Finset (∀ i : J, α i.1) := Finset.univ.filter fun f ↦
    (fun i ↦ if h : i ∈ J then f ⟨i, h⟩ else (hne i).some) ∈ A
  have hm (x) : x ∈ A ↔ (fun i : J ↦ x i.1) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hA.2 x _ fun i hi ↦ (dif_pos hi : (if h : i ∈ J then x i else _) = x i).symm
  have he : A = ⋃ f ∈ S, (J : Set ι).pi fun i ↦ if h : i ∈ J then {f ⟨i, h⟩} else .univ := by
    ext x; simp only [hm x, Set.mem_iUnion, Set.mem_pi, Finset.mem_coe]
    exact ⟨fun hx ↦ ⟨_, hx, fun i hi ↦ by simp [hi]⟩, fun ⟨f, hf, h⟩ ↦ by
      exact (show (fun i : J ↦ x i.1) = f from funext fun ⟨i, hi⟩ ↦ by
        simpa [hi] using h i hi) ▸ hf⟩
  refine ⟨S, hm, ?_⟩
  have hms (f : ∀ i : J, α i.1) (i) (hi : i ∈ J) :
      MeasurableSet (if h : i ∈ J then ({f ⟨i, h⟩} : Set (α i)) else .univ) := by
    rw [dif_pos hi]; exact measurableSet_singleton _
  rw [he, measure_biUnion_finset (fun f _ g _ hfg ↦ Set.disjoint_left.2 fun x hf hg ↦ hfg <|
      funext fun ⟨i, hi⟩ ↦ by
        have a := hf i hi; have b := hg i hi
        simp only [dif_pos hi, Set.mem_singleton_iff] at a b; exact a.symm.trans b)
    fun f _ ↦ MeasurableSet.pi J.countable_toSet (hms f)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Measure.infinitePi_pi ν (hms f), ← Finset.prod_attach J]
  exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi]

private lemma s4_infInOf {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    {J₁ J₂ : Finset ι} (hd : Disjoint J₁ J₂)
    {A₁ A₂ : Set (∀ i, α i)} (h₁ : s4_depen J₁ A₁) (h₂ : s4_depen J₂ A₂) :
    Measure.infinitePi ν (A₁ ∩ A₂) = Measure.infinitePi ν A₁ * Measure.infinitePi ν A₂ := by
  classical
  have hne (i) : Nonempty (α i) := ⟨(nonempty_of_measure_ne_zero (by simp : ν i .univ ≠ 0)).some⟩
  obtain ⟨S₁, m₁, p₁⟩ := s4_piFiAp ν h₁; obtain ⟨S₂, m₂, p₂⟩ := s4_piFiAp ν h₂
  obtain ⟨S, m, p⟩ := s4_piFiAp ν (J := J₁ ∪ J₂) ⟨h₁.1.inter h₂.1, fun x y h ↦
    and_congr (h₁.2 x y fun i hi ↦ h i (Finset.mem_union_left _ hi))
      (h₂.2 x y fun i hi ↦ h i (Finset.mem_union_right _ hi))⟩
  let g (q : (∀ i : J₁, α i.1) × (∀ i : J₂, α i.1)) (i : ι) : α i :=
    if h : i ∈ J₁ then q.1 ⟨i, h⟩ else if h' : i ∈ J₂ then q.2 ⟨i, h'⟩ else (hne i).some
  rw [p, p₁, p₂, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun f _ ↦ (fun i ↦ f ⟨i.1, Finset.mem_union_left _ i.2⟩,
    fun i ↦ f ⟨i.1, Finset.mem_union_right _ i.2⟩)) (fun q _ i ↦ g q i.1) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    let x (i : ι) : α i := if h : i ∈ J₁ ∪ J₂ then f ⟨i, h⟩ else (hne i).some
    have hx := (m x).2
      ((funext fun ⟨_, hi⟩ ↦ dif_pos hi : (fun i : ↥(J₁ ∪ J₂) ↦ x i.1) = f).symm ▸ hf)
    exact Finset.mem_product.2
      ⟨(funext fun i ↦ dif_pos (Finset.mem_union_left _ i.2) :
          (fun i : J₁ ↦ x i.1) = _) ▸ (m₁ x).1 hx.1,
       (funext fun i ↦ dif_pos (Finset.mem_union_right _ i.2) :
          (fun i : J₂ ↦ x i.1) = _) ▸ (m₂ x).1 hx.2⟩
  · rintro ⟨f₁, f₂⟩ hq; obtain ⟨a, b⟩ := Finset.mem_product.1 hq
    exact (m (g (f₁, f₂))).1 ⟨(m₁ _).2 ((funext fun ⟨_, hi⟩ ↦ dif_pos hi :
        (fun i : J₁ ↦ g (f₁, f₂) i.1) = f₁).symm ▸ a),
      (m₂ _).2 ((funext fun ⟨_, hi⟩ ↦ by simp [g, Finset.disjoint_right.1 hd hi, hi] :
        (fun i : J₂ ↦ g (f₁, f₂) i.1) = f₂).symm ▸ b)⟩
  · intro f _; refine funext fun ⟨i, hi⟩ ↦ ?_; by_cases h : i ∈ J₁
    · simp [g, h]
    · simp [g, h, (Finset.mem_union.1 hi).resolve_left h]
  · rintro ⟨f₁, f₂⟩ _; exact Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [g, hi])
      (funext fun ⟨i, hi⟩ ↦ by simp [g, Finset.disjoint_right.1 hd hi, hi])
  · intro f _
    have pr (K : Finset ι) (hK : K ⊆ J₁ ∪ J₂) : ∏ i : K, ν i.1 {f ⟨i.1, hK i.2⟩} =
        ∏ i ∈ K, ν i (if h : i ∈ J₁ ∪ J₂ then {f ⟨i, h⟩} else .univ) := by
      rw [← Finset.prod_attach K]; exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hK hi]
    rw [pr _ subset_rfl, pr J₁ Finset.subset_union_left, pr J₂ Finset.subset_union_right,
      Finset.prod_union hd]

private lemma s4_infIIOf {ι κ : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset κ) (J : κ → Finset ι) (A : κ → Set (∀ i, α i))
    (hd : (s : Set κ).PairwiseDisjoint J) (hA : ∀ k ∈ s, s4_depen (J k) (A k)) :
    Measure.infinitePi ν (⋂ k ∈ s, A k) = ∏ k ∈ s, Measure.infinitePi ν (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, s4_infInOf ν
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb ↦ hd (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hb) fun h ↦ ha (h.symm ▸ hb))
      (hA a (Finset.mem_insert_self a s))
      (s4_depBi s fun b hb ↦ hA b (Finset.mem_insert_of_mem hb)),
      ih (hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
        fun b hb ↦ hA b (Finset.mem_insert_of_mem hb)]

private lemma s4_infReII {ι κ : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset κ) (J : κ → Finset ι) (A : κ → Set (∀ i, α i))
    (hd : (s : Set κ).PairwiseDisjoint J) (hA : ∀ k ∈ s, s4_depen (J k) (A k)) :
    (Measure.infinitePi ν).real (⋂ k ∈ s, A k) = ∏ k ∈ s, (Measure.infinitePi ν).real (A k) := by
  simp [measureReal_def, s4_infIIOf ν s J A hd hA, ENNReal.toReal_prod]

private lemma s4_infSi {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] (i : ι)
    {s : Set (α i)} (hs : MeasurableSet s) : Measure.infinitePi ν {x | x i ∈ s} = ν i s := by
  classical
  have := Measure.infinitePi_pi ν (s := ({i} : Finset ι))
    (t := fun j ↦ if h : j = i then h ▸ s else .univ)
    (by rintro j hj; obtain rfl := Finset.mem_singleton.1 hj; simpa using hs)
  rw [Finset.prod_singleton, dif_pos rfl] at this
  exact (congrArg _ (Set.ext fun _ ↦ by simp)).trans this

private lemma s4_infMaCo {ι κ β : Type*} [MeasurableSpace β]
    (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (ν i)] (emb : κ ↪ ι) :
    (Measure.infinitePi ν).map (fun x k ↦ x (emb k)) = Measure.infinitePi (fun k ↦ ν (emb k)) := by
  classical
  refine s4_eqIn _ _ fun J s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_lambda _ fun k ↦ measurable_pi_apply (emb k))
    (MeasurableSet.pi J.countable_toSet hs)]
  let t (i : ι) : Set β := if h : ∃ k ∈ J, emb k = i then s h.choose else .univ
  have ht (k) (hk : k ∈ J) : t (emb k) = s k := by
    have ex : ∃ k' ∈ J, emb k' = emb k := ⟨k, hk, rfl⟩
    dsimp only [t]; rw [dif_pos ex, emb.injective ex.choose_spec.2]
  rw [show (fun (x : ι → β) k ↦ x (emb k)) ⁻¹' (J : Set κ).pi s = ((J.map emb) : Set ι).pi t by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map]
      exact ⟨by rintro h _ ⟨k, hk, rfl⟩; exact (ht k hk).symm ▸ h k hk,
        fun h k hk ↦ ht k hk ▸ h (emb k) ⟨k, hk, rfl⟩⟩,
    Measure.infinitePi_pi ν (by
      rintro _ h; obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 h; rw [ht k hk]; exact hs k hk),
    Finset.prod_map]
  exact Finset.prod_congr rfl fun k hk ↦ by rw [ht k hk]

private lemma s4_infPrIn {ι β : Type*} [MeasurableSpace β]
    (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (ν i)] (e : ι ≃ ι) (hν : ∀ i, ν (e i) = ν i) :
    MeasurePreserving (fun (x : ι → β) i ↦ x (e i)) (Measure.infinitePi ν) (Measure.infinitePi ν) :=
  ⟨measurable_pi_lambda _ fun i ↦ measurable_pi_apply (e i),
    (s4_infMaCo ν e.toEmbedding).trans (congrArg Measure.infinitePi (funext hν))⟩

private lemma s4_piApFi {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : Measure (∀ i, α i)) [IsFiniteMeasure P] {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ (J : Finset ι) (C : Set (∀ i, α i)), s4_depen J C ∧ P (symmDiff A C) < ε := by
  classical
  let ok (S : Set (∀ i, α i)) := MeasurableSet S ∧ ∀ δ : ENNReal, 0 < δ →
    ∃ J C, s4_depen J C ∧ P (symmDiff S C) < δ
  have h0 : ok ∅ := ⟨.empty, fun δ hδ ↦ ⟨∅, ∅, ⟨.empty, fun _ _ _ ↦ .rfl⟩, by simp [hδ]⟩⟩
  have hu {S₁ S₂} (a : ok S₁) (b : ok S₂) : ok (S₁ ∪ S₂) := ⟨a.1.union b.1, fun δ hδ ↦ by
    by_cases ht : δ = ⊤; · exact ht ▸ ⟨∅, ∅, ⟨.empty, fun _ _ _ ↦ .rfl⟩, measure_lt_top P _⟩
    have h2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
    obtain ⟨J₁, C₁, c₁, l₁⟩ := a.2 _ h2; obtain ⟨J₂, C₂, c₂, l₂⟩ := b.2 _ h2
    refine ⟨J₁ ∪ J₂, C₁ ∪ C₂, ⟨c₁.1.union c₂.1, fun x y h ↦ or_congr
      (c₁.2 x y fun i hi ↦ h i (Finset.mem_union_left _ hi))
      (c₂.2 x y fun i hi ↦ h i (Finset.mem_union_right _ hi))⟩,
      lt_of_le_of_lt ((measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _))
        (ENNReal.add_halves δ ▸ ENNReal.add_lt_add l₁ l₂)⟩
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢; tauto⟩
  let ms : MeasurableSpace (∀ i, α i) :=
    { MeasurableSet' := ok, measurableSet_empty := h0
      measurableSet_compl := fun S ⟨hm, ha⟩ ↦ ⟨hm.compl, fun δ hδ ↦ by
        obtain ⟨J, C, c, l⟩ := ha δ hδ
        exact ⟨J, Cᶜ, ⟨c.1.compl, fun x y h ↦ not_congr (c.2 x y h)⟩,
          (show symmDiff Sᶜ Cᶜ = symmDiff S C by
            ext; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto) ▸ l⟩⟩
      measurableSet_iUnion := fun f hf ↦ ⟨.iUnion fun n ↦ (hf n).1, fun δ hδ ↦ by
        by_cases ht : δ = ⊤
        · exact ⟨∅, ∅, ⟨.empty, fun _ _ _ ↦ .rfl⟩, ht.symm ▸ measure_lt_top P _⟩
        have h2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
        let B (N : ℕ) := ⋃ n ∈ Finset.range N, f n
        have hB (N) : ok (B N) := by
          induction N with
          | zero => simpa [B] using h0
          | succ N ih =>
            have heq : B N ∪ f N = B (N + 1) := Set.ext fun _ ↦ by
              simp only [B, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
                Nat.lt_succ_iff_lt_or_eq]
              exact ⟨fun h ↦ h.elim (fun ⟨i, l, m⟩ ↦ ⟨i, .inl l, m⟩) (⟨N, .inr rfl, ·⟩),
                fun ⟨i, l, m⟩ ↦ l.elim (fun l ↦ .inl ⟨i, l, m⟩) fun e ↦ .inr (e ▸ m)⟩
            exact heq ▸ hu ih (hf N)
        have hU : (⋃ N, B N) = ⋃ n, f n := Set.ext fun _ ↦ by
          simp only [B, Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
        have hd : Filter.Tendsto (fun N ↦ P ((⋃ n, f n) \ B N)) Filter.atTop (nhds 0) := by
          have : (fun N ↦ P ((⋃ n, f n) \ B N)) = fun N ↦ P (⋃ n, f n) - P (B N) := funext fun N ↦
            measure_sdiff (Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion f n)
              (hB N).1.nullMeasurableSet (measure_ne_top P _)
          rw [this, ← tsub_self (P (⋃ n, f n))]
          exact ENNReal.Tendsto.sub tendsto_const_nhds (hU ▸ tendsto_measure_iUnion_atTop
            fun _ _ h ↦ Set.biUnion_mono (Finset.range_mono h) fun _ _ ↦ subset_rfl)
            (.inl (measure_ne_top P _))
        obtain ⟨N, hN⟩ := ((tendsto_order.1 hd).2 _ h2).exists
        obtain ⟨J, C, c, l⟩ := (hB N).2 _ h2
        refine ⟨J, C, c, lt_of_le_of_lt ((measure_mono (symmDiff_triangle _ (B N) _)).trans
          (measure_union_le _ _)) ?_⟩
        rw [symmDiff_of_ge (Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion f n),
          ← ENNReal.add_halves δ]; exact ENNReal.add_lt_add hN l⟩ }
  exact ((show (MeasurableSpace.pi : MeasurableSpace (∀ i, α i)) ≤ ms from iSup_le fun i ↦
    MeasurableSpace.comap_le_iff_le_map.2 fun s hs ↦ ⟨@measurable_pi_apply ι α _ i s hs,
      fun δ hδ ↦ ⟨{i}, (· i) ⁻¹' s, ⟨@measurable_pi_apply ι α _ i s hs, fun x y h ↦ by
        change x i ∈ s ↔ y i ∈ s
        rw [h i (Finset.mem_singleton_self i)]⟩, by simp [hδ]⟩⟩) A hA).2 ε hε

private lemma s4_meaSyAb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A B : Set Ω) : |P.real A - P.real B| ≤ P.real (symmDiff A B) :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((measureReal_mono fun x h ↦ by
      by_cases hb : x ∈ B; exacts [.inl hb, .inr (.inl ⟨h, hb⟩)]).trans (measureReal_union_le B _)),
    sub_le_iff_le_add'.2 ((measureReal_mono fun x h ↦ by
      by_cases ha : x ∈ A; exacts [.inl ha, .inr (.inr ⟨h, ha⟩)]).trans (measureReal_union_le A _))⟩

private lemma s4_proLeOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) : P.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ A)).trans (by simp)

private lemma s4_proZeOr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω}
    (h : P.real A = P.real A * P.real A) : P A = 0 ∨ P A = 1 := by
  rcases mul_eq_zero.1 (show P.real A * (P.real A - 1) = 0 by linarith) with h0 | h1
  · exact .inl ((@measureReal_eq_zero_iff _ _ P A (measure_ne_top P A)).1 h0)
  · exact .inr <| le_antisymm prob_le_one (by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P A),
        show (P A).toReal = 1 by rw [← measureReal_def]; linarith]; simp)

private lemma s4_piZeOn {ι β : Type*} [MeasurableSpace β] [Finite β]
    [MeasurableSingletonClass β] (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (ν i)]
    (e : ℕ → ι ≃ ι) (hν : ∀ n i, ν (e n i) = ν i)
    (hesc : ∀ J : Finset ι, ∃ n, Disjoint J (J.map (e n).toEmbedding))
    {A : Set (ι → β)} (hA : MeasurableSet A)
    (hinv : ∀ n, (fun (x : ι → β) i ↦ x (e n i)) ⁻¹' A = A) :
    Measure.infinitePi ν A = 0 ∨ Measure.infinitePi ν A = 1 := by
  let P := Measure.infinitePi ν
  refine s4_proZeOr P (eq_of_abs_sub_nonpos <| le_of_not_gt fun hpos ↦ ?_)
  set ε := |P.real A - P.real A * P.real A| / 5
  have hε : 0 < ε := by positivity
  obtain ⟨J, C, hC, hlt⟩ := s4_piApFi P hA (ENNReal.ofReal_pos.2 hε)
  have hsd : P.real (symmDiff A C) ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le).trans (by rw [ENNReal.toReal_ofReal hε.le])
  obtain ⟨n, hd⟩ := hesc J
  let T (x : ι → β) (i : ι) := x (e n i)
  have hpr := s4_infPrIn ν (e n) (hν n)
  have hf : P.real (C ∩ T ⁻¹' C) = P.real C * P.real C := by
    rw [measureReal_def, s4_infInOf ν hd hC
      ⟨hpr.1 hC.1, fun _ _ h ↦ hC.2 _ _ fun i hi ↦ h _ (Finset.mem_map_of_mem _ hi)⟩,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hpr.measureReal_preimage hC.1.nullMeasurableSet]
  have h1 : |P.real A - P.real (C ∩ T ⁻¹' C)| ≤ 2 * ε := by
    rw [show P.real A = P.real (A ∩ T ⁻¹' A) by rw [hinv n, Set.inter_self]]
    refine (s4_meaSyAb P _ _).trans (((measureReal_mono (show
      symmDiff (A ∩ T ⁻¹' A) (C ∩ T ⁻¹' C) ⊆ symmDiff A C ∪ T ⁻¹' symmDiff A C from fun x hx ↦ by
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage] at hx ⊢
        tauto)).trans (measureReal_union_le _ _)).trans ?_)
    rw [hpr.measureReal_preimage (hA.symmDiff hC.1).nullMeasurableSet]; linarith
  have h2 : |P.real C * P.real C - P.real A * P.real A| ≤ 2 * ε := by
    rw [show P.real C * P.real C - P.real A * P.real A =
      (P.real C - P.real A) * (P.real C + P.real A) by ring, abs_mul, abs_sub_comm,
      abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
    nlinarith [s4_meaSyAb P A C, s4_proLeOn P C, s4_proLeOn P A,
      @measureReal_nonneg _ _ P C, @measureReal_nonneg _ _ P A]
  rw [← hf] at h2
  linarith [abs_sub_le (P.real A) (P.real (C ∩ T ⁻¹' C)) (P.real A * P.real A),
    show 5 * ε = |P.real A - P.real A * P.real A| by dsimp [ε]; ring]

private lemma s4_meaOfBo {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Bool)
    (ht : MeasurableSet {x | f x = true}) : Measurable f := fun s _ ↦ by
  classical
  rw [show f ⁻¹' s = (if true ∈ s then {x | f x = true} else ∅) ∪
    if false ∈ s then {x | f x = true}ᶜ else ∅ by ext x; cases h : f x <;> simp [h]]
  exact MeasurableSet.union (by split_ifs <;> simp [ht]) (by split_ifs <;> simp [ht.compl])

private lemma s4_berTr (p : Set.Icc (0 : ℝ) 1) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  simp [bernoulliMeasure, ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl

private lemma s4_berFa (p : Set.Icc (0 : ℝ) 1) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  have := prob_compl_eq_one_sub (μ := bernoulliMeasure true false p) (measurableSet_singleton true)
  rwa [show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp, s4_berTr,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p.2.1] at this

private lemma s4_berEq (p : Set.Icc (0 : ℝ) 1) (s : Set Bool)
    [Decidable (true ∈ s)] [Decidable (false ∈ s)] :
    bernoulliMeasure true false p s = (if true ∈ s then ENNReal.ofReal p else 0) +
      if false ∈ s then ENNReal.ofReal (1 - p) else 0 := by
  conv_lhs => rw [show s = (if true ∈ s then {true} else ∅) ∪ if false ∈ s then {false} else ∅ by
    ext b; cases b <;> simp]
  rw [measure_union (by split_ifs <;> simp) (by split_ifs <;> simp)]
  congr 1 <;> split_ifs
  exacts [s4_berTr p, measure_empty, s4_berFa p, measure_empty]

private def s4_edgeS (z : Vertex) : Edge ≃ Edge where
  toFun e := (e.1 + z, e.2)
  invFun e := (e.1 - z, e.2)
  left_inv _ := by simp
  right_inv _ := by simp

private def s4_trans (ω : Configuration) : Configuration := fun e ↦ ω ((e.1.2, e.1.1), !e.2)

private lemma s4_bonIs (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (bondLaw p) := by
  unfold bondLaw; infer_instance

private lemma s4_bonShPr (p : Set.Icc (0 : ℝ) 1) (z : Vertex) :
    MeasurePreserving (shift z) (bondLaw p) (bondLaw p) :=
  s4_infPrIn _ (s4_edgeS z) fun _ ↦ rfl

private lemma s4_proMo {r₁ r₂ : Edge → Set.Icc (0 : ℝ) 1}
    (hle : ∀ e, (r₁ e : ℝ) ≤ r₂ e) {A : Set Configuration} (hA : MeasurableSet A)
    (hinc : IsIncreasingEvent A) : productBondLaw r₁ A ≤ productBondLaw r₂ A := by
  let s (e : Edge) : Set.Icc (0 : ℝ) 1 :=
    if h : (r₁ e : ℝ) < 1 then ⟨((r₂ e : ℝ) - r₁ e) / (1 - r₁ e),
      div_nonneg (sub_nonneg.2 (hle e)) (sub_nonneg.2 (r₁ e).2.2),
      (div_le_one (sub_pos.2 h)).2 (by linarith [(r₂ e).2.2])⟩ else ⟨0, le_rfl, zero_le_one⟩
  let ν : Edge ⊕ Edge → Measure Bool := Sum.elim (fun e ↦ bernoulliMeasure true false (r₁ e))
    fun e ↦ bernoulliMeasure true false (s e)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by cases i <;> dsimp [ν] <;> infer_instance
  let Q := Measure.infinitePi ν
  let φ₁ (x : Edge ⊕ Edge → Bool) (e : Edge) := x (Sum.inl e)
  let φ₂ (x : Edge ⊕ Edge → Bool) (e : Edge) := x (Sum.inl e) || x (Sum.inr e)
  have hm₁ : Measurable φ₁ := measurable_pi_lambda _ fun e ↦ measurable_pi_apply (Sum.inl e)
  have hm₂ : Measurable φ₂ := measurable_pi_lambda _ fun e ↦ s4_meaOfBo _ <|
    by simpa only [φ₂, Bool.or_eq_true, Set.ofPred_or] using
      (measurableSet_eq_fun (measurable_pi_apply (Sum.inl e)) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply (Sum.inr e)) measurable_const)
  have hp₂ : Q.map φ₂ = productBondLaw r₂ := s4_eqIn _ _ fun J t _ ↦ by
    rw [Measure.map_apply hm₂ (MeasurableSet.pi J.countable_toSet fun _ _ ↦ .of_discrete),
      show φ₂ ⁻¹' (J : Set Edge).pi t = ⋂ e ∈ J, {x | φ₂ x e ∈ t e} by ext; simp [Set.mem_pi],
      s4_infIIOf ν J (fun e ↦ {Sum.inl e, Sum.inr e})
        (fun e ↦ {x | φ₂ x e ∈ t e})
        (fun _ _ _ _ h ↦ by simp [Finset.disjoint_left, h]) fun e _ ↦
        ⟨hm₂ (measurable_pi_apply e .of_discrete),
          fun _ _ h ↦ by dsimp [φ₂]; rw [h _ (by simp), h _ (by simp)]⟩]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hf : Q {x | φ₂ x e = false} = ENNReal.ofReal (1 - (r₂ e : ℝ)) := by
      rw [show {x : Edge ⊕ Edge → Bool | φ₂ x e = false} =
          {x | x (Sum.inl e) = false} ∩ {x | x (Sum.inr e) = false} by ext; simp [φ₂],
        show Q ({x | x (.inl e) = false} ∩ {x | x (.inr e) = false}) = _ from
          s4_infInOf ν (J₁ := {Sum.inl e}) (J₂ := {Sum.inr e}) (by simp)
            ⟨measurableSet_eq_fun (measurable_pi_apply (Sum.inl e))
              (measurable_const (a := false)),
              fun _ _ h ↦ by dsimp; rw [h _ (Finset.mem_singleton_self _)]⟩
            ⟨measurableSet_eq_fun (measurable_pi_apply (Sum.inr e))
              (measurable_const (a := false)),
              fun _ _ h ↦ by dsimp; rw [h _ (Finset.mem_singleton_self _)]⟩,
        show Measure.infinitePi ν {x | x (.inl e) = false} = ν (.inl e) {false} from
          s4_infSi ν (.inl e) (measurableSet_singleton false),
        show Measure.infinitePi ν {x | x (.inr e) = false} = ν (.inr e) {false} from
          s4_infSi ν (.inr e) (measurableSet_singleton false)]
      dsimp only [ν, Sum.elim_inl, Sum.elim_inr]; rw [s4_berFa, s4_berFa,
        ← ENNReal.ofReal_mul (sub_nonneg.2 (r₁ e).2.2)]; congr 1
      by_cases h : (r₁ e : ℝ) < 1
      · have : (1 : ℝ) - r₁ e ≠ 0 := (sub_pos.2 h).ne'; simp only [s, dif_pos h]; field_simp; ring
      · have h1 : (r₁ e : ℝ) = 1 := le_antisymm (r₁ e).2.2 (not_lt.1 h)
        have h2 : (r₂ e : ℝ) = 1 := le_antisymm (r₂ e).2.2 (by linarith [hle e])
        simp [h1, h2]
    have hmf : MeasurableSet {x | φ₂ x e = false} :=
      hm₂ (measurable_pi_apply e (measurableSet_singleton false))
    have ht : Q {x | φ₂ x e = true} = ENNReal.ofReal (r₂ e : ℝ) := by
      have := prob_compl_eq_one_sub (μ := Q) hmf
      rwa [show {x | φ₂ x e = false}ᶜ = {x | φ₂ x e = true} by ext; simp, hf,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.2 (r₂ e).2.2),
        sub_sub_cancel] at this
    classical
    rw [show {x : Edge ⊕ Edge → Bool | φ₂ x e ∈ t e} =
        (if true ∈ t e then {x | φ₂ x e = true} else ∅) ∪
          if false ∈ t e then {x | φ₂ x e = false} else ∅ by ext x; cases h : φ₂ x e <;> simp [h],
      measure_union (by split_ifs <;> simp [Set.disjoint_left])
        (by split_ifs <;> simp [hmf]), s4_berEq]
    congr 1 <;> split_ifs <;> [exact ht; exact measure_empty; exact hf; exact measure_empty]
  rw [← show Q.map φ₁ = productBondLaw r₁ from
      s4_infMaCo ν ⟨Sum.inl, Sum.inl_injective⟩,
    ← hp₂, Measure.map_apply hm₁ hA, Measure.map_apply hm₂ hA]
  exact measure_mono fun _ ↦ hinc _ _ fun _ h ↦ by simp only [φ₂, Bool.or_eq_true]; exact .inl h

private lemma s4_bonMo {p₁ p₂ : Set.Icc (0 : ℝ) 1} (hle : (p₁ : ℝ) ≤ (p₂ : ℝ))
    {A : Set Configuration} (hA : MeasurableSet A) (hinc : IsIncreasingEvent A) :
    bondLaw p₁ A ≤ bondLaw p₂ A := s4_proMo (fun _ ↦ hle) hA hinc

private lemma s4_rtgMo {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b)
    {x y : α} (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y := by
  induction hxy with | refl => exact .refl | tail _ s ih => exact ih.tail (h _ _ s)

private lemma s4_surReSy {d ω : Configuration} {x y : Vertex}
    (h : Relation.ReflTransGen (survives d ω) x y) : Relation.ReflTransGen (survives d ω) y x := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact (Relation.ReflTransGen.single <|
      let ⟨e, o, c, p⟩ := s; ⟨e, o, c, p.symm⟩).trans ih

private def s4_relSt {α : Type*} (r : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, s4_relSt r n x z ∧ r z y

private lemma s4_meaRe {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    (r : Ω → α → α → Prop) (hr : ∀ x y, MeasurableSet {ω | r ω x y}) (x y : α) :
    MeasurableSet {ω | Relation.ReflTransGen (r ω) x y} := by
  have hiff (ω) : Relation.ReflTransGen (r ω) x y ↔ ∃ n, s4_relSt (r ω) n x y :=
    ⟨fun h ↦ by induction h with
      | refl => exact ⟨0, rfl⟩ | tail _ s ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, _, h, s⟩,
     fun ⟨n, h⟩ ↦ by
      have go : ∀ m z, s4_relSt (r ω) m x z → Relation.ReflTransGen (r ω) x z := fun m ↦ by
        induction m with
        | zero => rintro _ rfl; exact .refl
        | succ _ ih => rintro _ ⟨w, a, b⟩; exact (ih w a).tail b
      exact go n y h⟩
  have hm (n) : ∀ y, MeasurableSet {ω | s4_relSt (r ω) n x y} := by
    induction n with
    | zero => intro; exact MeasurableSet.const _
    | succ _ ih => intro y; simpa only [s4_relSt, Set.ofPred_exists, Set.ofPred_and] using
        MeasurableSet.iUnion fun z ↦ (ih z).inter (hr z y)
  simpa only [hiff, Set.ofPred_exists] using MeasurableSet.iUnion fun n ↦ hm n y

private lemma s4_meaSuPr (x y : Vertex) :
    MeasurableSet {p : Configuration × Configuration | survives p.1 p.2 x y} := by
  simpa only [survives, Set.ofPred_exists, Set.ofPred_and] using MeasurableSet.iUnion fun e ↦
    (measurableSet_eq_fun (f := fun p : Configuration × Configuration ↦ p.2 e)
      ((measurable_pi_apply e).comp measurable_snd) measurable_const).inter <|
      (measurableSet_eq_fun (f := fun p : Configuration × Configuration ↦ p.1 e)
        ((measurable_pi_apply e).comp measurable_fst) measurable_const).inter (.const _)

private lemma s4_meaSuIn (v : Vertex) :
    MeasurableSet {p : Configuration × Configuration | (survivingCluster p.1 p.2 v).Infinite} := by
  have hinf (S : Set Vertex) : S.Infinite ↔ ∀ n : ℕ, ∃ w ∈ S, n < max w.1.natAbs w.2.natAbs :=
    ⟨fun h n ↦ by
      by_contra hn; push Not at hn; let B := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n
      refine h (B.finite_toSet.subset fun w g ↦ ?_)
      have := hn w g; simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]; omega,
     fun h hf ↦ by
      obtain ⟨w, hw, hl⟩ := h (hf.toFinset.sup fun u ↦ max u.1.natAbs u.2.natAbs)
      exact hl.not_ge (Finset.le_sup (f := fun u : Vertex ↦ max u.1.natAbs u.2.natAbs)
        (hf.mem_toFinset.2 hw))⟩
  have he : {p : Configuration × Configuration | (survivingCluster p.1 p.2 v).Infinite} =
      ⋂ n : ℕ, ⋃ w : Vertex, {p | Relation.ReflTransGen (survives p.1 p.2) v w} ∩
        {p | n < max w.1.natAbs w.2.natAbs} := by ext; simp [hinf, survivingCluster]
  exact he ▸ .iInter fun _ ↦ .iUnion fun w ↦ (s4_meaRe _ s4_meaSuPr v w).inter (.const _)

private lemma s4_meaExSu : MeasurableSet {p : Configuration × Configuration |
      ∃ v : Vertex, (survivingCluster p.1 p.2 v).Infinite} :=
  by simpa only [Set.ofPred_exists] using
    MeasurableSet.iUnion s4_meaSuIn

private lemma s4_meaExSu2 (d : Configuration) :
    MeasurableSet {ω : Configuration | ∃ v : Vertex, (survivingCluster d ω v).Infinite} :=
  measurable_prodMk_left s4_meaExSu

private lemma s4_surShIf (z : Vertex) (d ω : Configuration) (x y : Vertex) :
    survives (shift z d) (shift z ω) x y ↔ survives d ω (x + z) (y + z) :=
  ⟨fun ⟨e, o, c, h⟩ ↦ ⟨(e.1 + z, e.2), o, c, by
    have : e.1 + step e.2 + z = e.1 + z + step e.2 := by ext <;> simp <;> ring
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [this]⟩,
   fun ⟨e, o, c, h⟩ ↦ ⟨(e.1 - z, e.2), by simpa [shift] using o, by simpa [shift] using c, by
    have hs : e.1 + step e.2 - z = e.1 - z + step e.2 := by ext <;> simp <;> ring
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> exact
      ⟨eq_sub_of_add_eq h1, (eq_sub_of_add_eq h2).trans hs⟩⟩⟩

private lemma s4_surShIn (z : Vertex) (d ω : Configuration) (v : Vertex) :
    (survivingCluster (shift z d) (shift z ω) v).Infinite ↔
      (survivingCluster d ω (v + z)).Infinite := by
  have hr (d' ω' : Configuration) (z' a b : Vertex)
      (h : Relation.ReflTransGen (survives (shift z' d') (shift z' ω')) a b) :
      Relation.ReflTransGen (survives d' ω') (a + z') (b + z') := by
    induction h with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail ((s4_surShIf z' d' ω' _ _).1 s)
  have hsd (f : Configuration) : shift (-z) (shift z f) = f := funext fun _ ↦ by simp [shift]
  exact ⟨fun h ↦ (h.image (f := (· + z)) fun _ _ _ _ e ↦ add_right_cancel (b := z) e).mono
      (by rintro _ ⟨w, hw, rfl⟩; exact hr d ω z v w hw),
    fun h ↦ (h.image (f := (· - z)) fun _ _ _ _ e ↦ sub_left_injective e).mono
      (by rintro _ ⟨w, hw, rfl⟩
          have g : Relation.ReflTransGen (survives d ω) (v + z) w := hw
          rw [← hsd d, ← hsd ω] at g; have := hr (shift z d) (shift z ω) (-z) (v + z) w g
          rwa [add_neg_cancel_right, ← sub_eq_add_neg] at this)⟩

private lemma s4_opeToSu {S : Set Vertex} {d ω : Configuration}
    (hS : ∀ e : Edge, e.1 ∈ S → e.1 + step e.2 ∈ S → d e = false) {x y : Vertex}
    (h : Relation.ReflTransGen (openAdjIn S ω) x y) : Relation.ReflTransGen (survives d ω) x y :=
  s4_rtgMo (fun _ _ ⟨hx, hy, e, o, p⟩ ↦ ⟨e, o, p.elim (fun ⟨a, b⟩ ↦ hS e (a ▸ hx) (b ▸ hy))
    (fun ⟨a, b⟩ ↦ hS e (a ▸ hy) (b ▸ hx)), p⟩) h

private lemma s4_rtgTr {a b c d : ℤ} {ω : Configuration} {x y : Vertex}
    (h : Relation.ReflTransGen (openAdjIn (rectSet a b c d) (s4_trans ω)) x y) :
    Relation.ReflTransGen (openAdjIn (rectSet c d a b) ω) x.swap y.swap :=
  h.lift Prod.swap fun _ _ ⟨hu, hv, ⟨⟨p, q⟩, o⟩, ho, he⟩ ↦
    ⟨⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩, ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩, ((q, p), !o), ho, by
      cases o <;> rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> [left; right; left; right] <;>
        simp [a1, a2, step]⟩

private lemma s4_verIfTr (ω : Configuration) (a b c d : ℤ) :
    VertCrossRect ω a b c d ↔ HorizCrossRect (s4_trans ω) c d a b := by
  have ht : s4_trans (s4_trans ω) = ω := funext fun ⟨⟨_, _⟩, _⟩ ↦ by simp [s4_trans]
  exact ⟨fun ⟨x, y, hx, hy, a1, a2, hp⟩ ↦ ⟨x.swap, y.swap, ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩,
      ⟨hy.2.2.1, hy.2.2.2, hy.1, hy.2.1⟩, a1, a2,
      s4_rtgTr (ω := s4_trans ω) (by simpa [ht] using hp)⟩,
    fun ⟨x, y, hx, hy, a1, a2, hp⟩ ↦ ⟨x.swap, y.swap, ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩,
      ⟨hy.2.2.1, hy.2.2.2, hy.1, hy.2.1⟩, a1, a2, s4_rtgTr hp⟩⟩

private noncomputable def s4_rectE (a b c d : ℤ) : Finset Edge :=
  ((Finset.Icc a b ×ˢ Finset.Icc c d) ×ˢ (Finset.univ : Finset Bool)).filter fun e ↦
    @ite _ (e.1 + step e.2 ∈ rectSet a b c d) (Classical.propDecidable _) true false = true

private lemma s4_memReIf {a b c d : ℤ} {e : Edge} :
    e ∈ s4_rectE a b c d ↔ e.1 ∈ rectSet a b c d ∧ e.1 + step e.2 ∈ rectSet a b c d := by
  rcases e with ⟨⟨x, y⟩, b⟩
  simp only [s4_rectE, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_univ, and_true, ite_eq_left_iff, Bool.false_eq_true, imp_false,
    Classical.not_not, rectSet, Set.mem_ofPred, and_assoc]

private lemma s4_msOp (a b : Vertex) : MeasurableSet {ω : Configuration | openAdj ω a b} := by
  have : {ω : Configuration | openAdj ω a b} = ⋃ e : Edge,
      (fun ω : Configuration ↦ ω e) ⁻¹' {true} ∩
        {_ω | (a = e.1 ∧ b = e.1 + step e.2) ∨ (b = e.1 ∧ a = e.1 + step e.2)} := by
    ext; simp [openAdj]
  rw [this]; exact MeasurableSet.iUnion fun e ↦
    (measurable_pi_apply e (measurableSet_singleton true)).inter (.const _)

private lemma s4_depHo (a b c d : ℤ) : s4_depen (s4_rectE a b c d) {ω | HorizCrossRect ω a b c d} :=
  ⟨by simpa only [HorizCrossRect, Set.ofPred_exists, Set.ofPred_and] using
      MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun y ↦
      (MeasurableSet.const _).inter <| (MeasurableSet.const _).inter <|
      (MeasurableSet.const _).inter <| (MeasurableSet.const _).inter <|
      s4_meaRe (openAdjIn (rectSet a b c d))
        (fun a' b' ↦ (MeasurableSet.const _).inter <|
          (MeasurableSet.const _).inter (s4_msOp a' b')) x y, fun ω₁ ω₂ h ↦ by
    have hr : openAdjIn (rectSet a b c d) ω₁ = openAdjIn (rectSet a b c d) ω₂ := funext fun _ ↦
      funext fun _ ↦ propext <| and_congr_right fun hu ↦ and_congr_right fun hv ↦
        exists_congr fun e ↦ and_congr_left fun p ↦ by
          rw [h e (s4_memReIf.2 (p.elim (fun ⟨q1, q2⟩ ↦ ⟨q1 ▸ hu, q2 ▸ hv⟩)
            fun ⟨q1, q2⟩ ↦ ⟨q1 ▸ hv, q2 ▸ hu⟩))]
    simp only [Set.mem_ofPred, HorizCrossRect, hr]⟩

private lemma s4_depVe (a b c d : ℤ) :
    s4_depen (s4_rectE a b c d) {ω | VertCrossRect ω a b c d} := by
  have hd := s4_depHo c d a b
  simp_rw [s4_verIfTr]
  refine ⟨(show Measurable s4_trans from
      measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _) hd.1,
    fun _ _ h ↦ hd.2 _ _ fun ⟨⟨u, v⟩, o⟩ he ↦ h ((v, u), !o) ?_⟩
  obtain ⟨p, q⟩ := s4_memReIf.1 he
  refine s4_memReIf.2 ⟨⟨p.2.2.1, p.2.2.2, p.1, p.2.1⟩, ?_⟩
  cases o <;> simp only [rectSet, Set.mem_ofPred, step, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true, Prod.fst_add, Prod.snd_add] at q ⊢ <;> omega

private lemma s4_horFaLe {p : Set.Icc (0 : ℝ) 1} {c₀ : ℝ} (hc : ∀ L W : ℕ, 1 ≤ L →
      1 - (L : ℝ) * Real.exp (-c₀ * ((W : ℝ) + 1)) ≤ (bondLaw p).real {ω | HorizCross ω L W})
    (a c : ℤ) (L W : ℕ) :
    (bondLaw p).real {ω | ¬ HorizCrossRect ω a (a + (L : ℤ)) c (c + (W : ℤ))} ≤
      (L : ℝ) * Real.exp (-c₀ * ((W : ℝ) + 1)) := by
  have := s4_bonIs p
  by_cases hL : L = 0
  · subst hL
    have : {ω : Configuration | ¬ HorizCrossRect ω a (a + (0 : ℕ)) c (c + W)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ h ↦ h ⟨(a, c), (a, c),
        ⟨le_rfl, by omega, le_rfl, by omega⟩, ⟨le_rfl, by omega, le_rfl, by omega⟩, rfl,
        by omega, .refl⟩
    rw [measureReal_def, this]; simp
  · have hm (u : Vertex) : u ∈ rectSet 0 L 0 W ↔ u + (a, c) ∈ rectSet a (a + L) c (c + W) := by
      simp only [rectSet, Set.mem_ofPred, Prod.fst_add, Prod.snd_add]; omega
    have ac (u : Vertex) (b : Bool) : u + step b + (a, c) = u + (a, c) + step b := by
      ext <;> simp <;> ring
    have hsh (ω) : HorizCross (shift (a, c) ω) L W ↔ HorizCrossRect ω a (a + L) c (c + W) :=
      ⟨fun ⟨x, y, hx, hy, h1, h2, hp⟩ ↦ ⟨x + (a, c), y + (a, c), (hm x).1 hx, (hm y).1 hy,
          by simp [h1, add_comm], by simp [h2, add_comm], hp.lift (· + (a, c)) fun u v ⟨hu, hv, e,
            o, q⟩ ↦
            ⟨(hm u).1 hu, (hm v).1 hv, (e.1 + (a, c), e.2), o, by
              rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> [left; right] <;> simp [q1, q2, ac]⟩⟩,
       fun ⟨x, y, hx, hy, h1, h2, hp⟩ ↦ ⟨x - (a, c), y - (a, c),
          (hm _).2 (by rwa [sub_add_cancel]), (hm _).2 (by rwa [sub_add_cancel]),
          by simp [h1], by simp [h2], hp.lift (· - (a, c)) fun u v ⟨hu, hv, e, o, q⟩ ↦
            ⟨(hm _).2 (by rwa [sub_add_cancel]), (hm _).2 (by rwa [sub_add_cancel]),
              (e.1 - (a, c), e.2), by simpa [shift] using o, by
              have hs : e.1 + step e.2 - (a, c) = e.1 - (a, c) + step e.2 := by
                ext <;> simp <;> ring
              rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> [left; right] <;>
                exact ⟨by simp [q1], by simp [q2, hs]⟩⟩⟩⟩
    have hpr : (bondLaw p).real {ω | HorizCrossRect ω a (a + L) c (c + W)} =
        (bondLaw p).real {ω | HorizCross ω L W} := by
      exact (congrArg (bondLaw p).real (Set.ext fun ω ↦ (hsh ω).symm)).trans
        ((s4_bonShPr p (a, c)).measureReal_preimage
          (s4_depHo 0 L 0 W).1.nullMeasurableSet)
    have := probReal_compl_eq_one_sub (μ := bondLaw p)
      (s4_depHo a (a + L) c (c + W)).1
    change (bondLaw p).real {ω | HorizCrossRect ω a (a + L) c (c + W)}ᶜ ≤ _
    linarith [hc L W (Nat.pos_of_ne_zero hL)]

private lemma s4_verFaLe {p : Set.Icc (0 : ℝ) 1} {c₀ : ℝ} (hc : ∀ L W : ℕ, 1 ≤ L →
      1 - (L : ℝ) * Real.exp (-c₀ * ((W : ℝ) + 1)) ≤ (bondLaw p).real {ω | HorizCross ω L W})
    (a c : ℤ) (W L : ℕ) : (bondLaw p).real {ω | ¬ VertCrossRect ω a (a + (W : ℤ)) c (c + (L : ℤ))} ≤
      (L : ℝ) * Real.exp (-c₀ * ((W : ℝ) + 1)) := by
  have htp : MeasurePreserving s4_trans (bondLaw p) (bondLaw p) :=
    s4_infPrIn _ ⟨fun e ↦ ((e.1.2, e.1.1), !e.2),
      fun e ↦ ((e.1.2, e.1.1), !e.2), fun ⟨⟨_, _⟩, _⟩ ↦ by simp, fun ⟨⟨_, _⟩, _⟩ ↦ by simp⟩
      fun _ ↦ rfl
  have he : {ω | ¬ VertCrossRect ω a (a + W) c (c + L)} =
      s4_trans ⁻¹' {ω | HorizCrossRect ω c (c + L) a (a + W)}ᶜ :=
    Set.ext fun ω ↦ not_congr (s4_verIfTr ω _ _ _ _)
  rw [he, htp.measureReal_preimage
    (s4_depHo c (c + L) a (a + W)).1.compl.nullMeasurableSet]
  exact s4_horFaLe hc c a L W

private lemma s4_triHo {ω : Configuration} {a₀ a b b₀ c d : ℤ}
    (ha : a₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₀) {x y : Vertex}
    (hx : x ∈ rectSet a₀ b₀ c d) (hxa : x.1 = a₀) (hyb : y.1 = b₀)
    (hxy : Relation.ReflTransGen (openAdjIn (rectSet a₀ b₀ c d) ω) x y) :
    ∃ x' y' : Vertex, x' ∈ rectSet a b c d ∧ y' ∈ rectSet a b c d ∧ x'.1 = a ∧ y'.1 = b ∧
      Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω) x' y' ∧
      Relation.ReflTransGen (openAdjIn (rectSet a₀ b₀ c d) ω) x x' := by
  have hst {u v} (h : openAdj ω u v) : |u.1 - v.1| ≤ 1 := by
    rcases h with ⟨⟨_, o⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> cases o <;> simp [step]
  have key {z} (hxz : Relation.ReflTransGen (openAdjIn (rectSet a₀ b₀ c d) ω) x z) :
      (∃ x' y', x' ∈ rectSet a b c d ∧ y' ∈ rectSet a b c d ∧ x'.1 = a ∧ y'.1 = b ∧
        Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω) x' y' ∧
        Relation.ReflTransGen (openAdjIn (rectSet a₀ b₀ c d) ω) x x') ∨
      z.1 < b ∧ (z.1 < a ∨ ∃ x' ∈ rectSet a b c d, x'.1 = a ∧
        Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω) x' z ∧
        Relation.ReflTransGen (openAdjIn (rectSet a₀ b₀ c d) ω) x x') := by
    induction hxz with
    | refl =>
      by_cases hxb : b ≤ x.1
      · exact .inl ⟨x, x, ⟨by omega, by omega, hx.2.2⟩, ⟨by omega, by omega, hx.2.2⟩,
          by omega, by omega, .refl, .refl⟩
      · by_cases hxa' : x.1 < a
        · exact .inr ⟨not_le.1 hxb, .inl hxa'⟩
        · exact .inr ⟨not_le.1 hxb, .inr ⟨x, ⟨by omega, by omega, hx.2.2⟩, by omega, .refl, .refl⟩⟩
    | @tail u v huv hsp ih =>
      have := abs_le.1 (hst hsp.2.2)
      refine ih.elim .inl fun ⟨hub, hua⟩ ↦ ?_
      by_cases hvb : b ≤ v.1
      · have hv : v ∈ rectSet a b c d := ⟨by omega, by omega, hsp.2.1.2.2⟩
        exact .inl (hua.elim (fun _ ↦ ⟨v, v, hv, hv, by omega, by omega, .refl, huv.tail hsp⟩)
          fun ⟨x', r, e, p, q⟩ ↦ ⟨x', v, r, hv, e, by omega,
            p.tail ⟨⟨(Relation.ReflTransGen.cases_tail p).elim (fun h ↦ h ▸ r.1)
              fun ⟨_, _, t⟩ ↦ t.2.1.1, hub.le, hsp.1.2.2⟩, hv, hsp.2.2⟩, q⟩)
      · by_cases hva : v.1 < a
        · exact .inr ⟨not_le.1 hvb, .inl hva⟩
        · have hv : v ∈ rectSet a b c d := ⟨by omega, by omega, hsp.2.1.2.2⟩
          exact .inr ⟨not_le.1 hvb, .inr (hua.elim (fun _ ↦ ⟨v, hv, by omega, .refl, huv.tail hsp⟩)
            fun ⟨x', r, e, p, q⟩ ↦ ⟨x', r, e,
              p.tail ⟨⟨(Relation.ReflTransGen.cases_tail p).elim (fun h ↦ h ▸ r.1)
              fun ⟨_, _, t⟩ ↦ t.2.1.1, hub.le, hsp.1.2.2⟩, hv, hsp.2.2⟩, q⟩)⟩
  exact (key hxy).resolve_right fun h ↦ by omega

private lemma s4_triVe {ω : Configuration} {a b c₀ c d d₀ : ℤ}
    (hc : c₀ ≤ c) (hcd : c ≤ d) (hd : d ≤ d₀) {x y : Vertex}
    (hx : x ∈ rectSet a b c₀ d₀) (hxc : x.2 = c₀) (hyd : y.2 = d₀)
    (hxy : Relation.ReflTransGen (openAdjIn (rectSet a b c₀ d₀) ω) x y) :
    ∃ x' y' : Vertex, x' ∈ rectSet a b c d ∧ y' ∈ rectSet a b c d ∧ x'.2 = c ∧ y'.2 = d ∧
      Relation.ReflTransGen (openAdjIn (rectSet a b c d) ω) x' y' ∧
      Relation.ReflTransGen (openAdjIn (rectSet a b c₀ d₀) ω) x x' := by
  have ht : s4_trans (s4_trans ω) = ω := funext fun ⟨⟨_, _⟩, _⟩ ↦ by simp [s4_trans]
  obtain ⟨x', y', r1, r2, a1, a2, p1, p2⟩ := s4_triHo (ω := s4_trans ω) hc hcd hd
    (x := x.swap) (y := y.swap) ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩ hxc hyd
    (s4_rtgTr (ω := s4_trans ω) (by simpa [ht] using hxy))
  exact ⟨x'.swap, y'.swap, ⟨r1.2.2.1, r1.2.2.2, r1.1, r1.2.1⟩,
    ⟨r2.2.2.1, r2.2.2.2, r2.1, r2.2.1⟩, a1, a2, s4_rtgTr p1, s4_rtgTr p2⟩

private lemma s4_hv_link {del ω : Configuration} {a₀ a b b₀ c₀ c d d₀ : ℤ}
    (ha : a₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₀) (hc : c₀ ≤ c) (hcd : c ≤ d) (hd : d ≤ d₀)
    (hH : ∀ e : Edge, e.1 ∈ rectSet a₀ b₀ c d → e.1 + step e.2 ∈ rectSet a₀ b₀ c d → del e = false)
    (hV : ∀ e : Edge, e.1 ∈ rectSet a b c₀ d₀ → e.1 + step e.2 ∈ rectSet a b c₀ d₀ → del e = false)
    {xh yh xv yv : Vertex} (hxh : xh ∈ rectSet a₀ b₀ c d) (hxa : xh.1 = a₀) (hyb : yh.1 = b₀)
    (hph : Relation.ReflTransGen (openAdjIn (rectSet a₀ b₀ c d) ω) xh yh)
    (hxv : xv ∈ rectSet a b c₀ d₀) (hxc : xv.2 = c₀) (hyd : yv.2 = d₀)
    (hpv : Relation.ReflTransGen (openAdjIn (rectSet a b c₀ d₀) ω) xv yv) :
    Relation.ReflTransGen (survives del ω) xh xv := by
  obtain ⟨xh', yh', r1, r2, e1, e2, ph', pxh⟩ := s4_triHo ha hab hb hxh hxa hyb hph
  obtain ⟨xv', yv', r3, r4, e3, e4, pv', pxv⟩ := s4_triVe hc hcd hd hxv hxc hyd hpv
  obtain ⟨_, _, z1, z2⟩ := horizCrossRect_vertCrossRect_meet hab hcd r1 r2 e1 e2 ph' r3 r4 e3 e4 pv'
  have hs : rectSet a b c d ⊆ rectSet a₀ b₀ c d := fun _ u ↦ ⟨ha.trans u.1, u.2.1.trans hb, u.2.2⟩
  exact (s4_opeToSu hH pxh).trans <| (s4_opeToSu (fun e p q ↦ hH e (hs p) (hs q)) z1).trans <|
      s4_surReSy <| (s4_opeToSu hV pxv).trans <| s4_opeToSu (fun e p q ↦ hH e (hs p) (hs q)) z2

private theorem highway_supercritical_percolation {p : Set.Icc (0 : ℝ) 1} (hp : 1 / 2 < (p : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ M W : ℕ, 1 ≤ W → W < M →
      3 * (M : ℝ) * Real.exp (-c * (W : ℝ)) ≤ (1 / 3 : ℝ) ^ 21 →
      ∀ u : Vertex, ∀ᵐ ω ∂(bondLaw p),
        ∃ v : Vertex, (survivingCluster (shift u (highwayDeletion M W)) ω v).Infinite := by
  have := s4_bonIs p
  obtain ⟨c, hc0, hcr⟩ := bondLaw_supercritical_rect_crossing hp
  have hcH (L W : ℕ) (hL : 1 ≤ L) := (hcr L W hL).1
  refine ⟨c, hc0, fun M W hW hWM hexp u ↦ ?_⟩
  have hW' : (1 : ℤ) ≤ W := Nat.one_le_cast.2 hW
  have hWM' : (W : ℤ) < M := Nat.cast_lt.2 hWM
  let hR (i j : ℤ) := rectSet (i * M) ((i + 1) * M + W - 1) (j * M) (j * M + W - 1)
  let vR (i j : ℤ) := rectSet (i * M) (i * M + W - 1) (j * M) ((j + 1) * M + W - 1)
  let gP (ω : Configuration) (E : Edge) : Prop :=
    if E.2 then
      VertCrossRect ω (E.1.1 * M) (E.1.1 * M + W - 1) (E.1.2 * M) ((E.1.2 + 1) * M + W - 1) ∧
      HorizCrossRect ω (E.1.1 * M) (E.1.1 * M + W - 1) (E.1.2 * M) (E.1.2 * M + W - 1)
    else
      HorizCrossRect ω (E.1.1 * M) ((E.1.1 + 1) * M + W - 1) (E.1.2 * M) (E.1.2 * M + W - 1) ∧
      VertCrossRect ω (E.1.1 * M) (E.1.1 * M + W - 1) (E.1.2 * M) (E.1.2 * M + W - 1)
  let good (ω : Configuration) (E : Edge) : Bool :=
    @ite _ (gP ω E) (Classical.propDecidable _) true false
  let supp (E : Edge) : Finset Edge :=
    if E.2 then s4_rectE (E.1.1 * M) (E.1.1 * M + W - 1) (E.1.2 * M) ((E.1.2 + 1) * M + W - 1)
    else s4_rectE (E.1.1 * M) ((E.1.1 + 1) * M + W - 1) (E.1.2 * M) (E.1.2 * M + W - 1)
  have hgd (E : Edge) : s4_depen (supp E) {ω | good ω E = false} := by
    have sub {a b c' d b' d' : ℤ} (h1 : b ≤ b') (h2 : d ≤ d') :
        s4_rectE a b c' d ⊆ s4_rectE a b' c' d' := fun _ he ↦ by
      obtain ⟨q1, q2⟩ := s4_memReIf.1 he
      exact s4_memReIf.2 ⟨⟨q1.1, q1.2.1.trans h1, q1.2.2.1, q1.2.2.2.trans h2⟩,
        ⟨q2.1, q2.2.1.trans h1, q2.2.2.1, q2.2.2.2.trans h2⟩⟩
    rw [show {ω | good ω E = false} = {ω | gP ω E}ᶜ by ext; simp [good]]
    cases h : E.2 <;> simp only [gP, supp, h, ↓reduceIte, Bool.false_eq_true]
    · have d1 := s4_depHo (E.1.1 * M) ((E.1.1 + 1) * M + W - 1)
        (E.1.2 * M) (E.1.2 * M + W - 1)
      have d2 := s4_depVe (E.1.1 * M) (E.1.1 * M + W - 1)
        (E.1.2 * M) (E.1.2 * M + W - 1)
      have hs := sub (a := E.1.1 * M) (c' := E.1.2 * M) (b := E.1.1 * M + W - 1)
        (b' := (E.1.1 + 1) * M + W - 1) (d := E.1.2 * M + W - 1) (by nlinarith) le_rfl
      exact ⟨(d1.1.inter d2.1).compl, fun _ _ f ↦ not_congr <|
        and_congr (d1.2 _ _ f) (d2.2 _ _ fun _ e ↦ f _ (hs e))⟩
    · have d1 := s4_depVe (E.1.1 * M) (E.1.1 * M + W - 1)
        (E.1.2 * M) ((E.1.2 + 1) * M + W - 1)
      have d2 := s4_depHo (E.1.1 * M) (E.1.1 * M + W - 1)
        (E.1.2 * M) (E.1.2 * M + W - 1)
      have hs := sub (a := E.1.1 * M) (c' := E.1.2 * M) (b := E.1.1 * M + W - 1)
        (d := E.1.2 * M + W - 1) (d' := (E.1.2 + 1) * M + W - 1) le_rfl (by nlinarith)
      exact ⟨(d1.1.inter d2.1).compl, fun _ _ f ↦ not_congr <|
        and_congr (d1.2 _ _ f) (d2.2 _ _ fun _ e ↦ f _ (hs e))⟩
  have hfail (E : Edge) : (bondLaw p).real {ω | good ω E = false} ≤ (1 / 3 : ℝ) ^ 21 := by
    have hWc : ((W - 1 : ℕ) : ℝ) + 1 = W := by exact_mod_cast Nat.sub_add_cancel hW
    have hSq (a : ℤ) : a + ((W - 1 : ℕ) : ℤ) = a + W - 1 := by omega
    have hLg (a : ℤ) : a * M + ((M + W - 1 : ℕ) : ℤ) = (a + 1) * M + W - 1 := by
      rw [show ((M + W - 1 : ℕ) : ℤ) = (M : ℤ) + W - 1 by omega]; ring
    have hbd : (((M + W - 1 : ℕ) : ℝ) + (W - 1 : ℕ)) * Real.exp (-c * W) ≤ (1 / 3 : ℝ) ^ 21 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show (M + W - 1) + (W - 1) ≤ 3 * M by omega))
        (Real.exp_nonneg _)).trans hexp
    cases h : E.2
    · have f1 := s4_horFaLe hcH (E.1.1 * M) (E.1.2 * M) (M + W - 1) (W - 1)
      have f2 := s4_verFaLe hcH (E.1.1 * M) (E.1.2 * M) (W - 1) (W - 1)
      rw [hLg, hSq, hWc] at f1; rw [hSq, hSq, hWc] at f2
      refine ((measureReal_mono fun ω hw ↦ ?_).trans (measureReal_union_le _ _)).trans
        ((add_le_add f1 f2).trans (by rwa [← add_mul]))
      simp only [good, gP, h, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred, ite_eq_right_iff,
        reduceCtorEq, imp_false, not_and_or] at hw; exact hw
    · have f1 := s4_verFaLe hcH (E.1.1 * M) (E.1.2 * M) (W - 1) (M + W - 1)
      have f2 := s4_horFaLe hcH (E.1.1 * M) (E.1.2 * M) (W - 1) (W - 1)
      rw [hSq, hLg, hWc] at f1; rw [hSq, hSq, hWc] at f2
      refine ((measureReal_mono fun ω hw ↦ ?_).trans (measureReal_union_le _ _)).trans
        ((add_le_add f1 f2).trans (by rwa [← add_mul]))
      simp only [good, gP, h, ↓reduceIte, Set.mem_ofPred, ite_eq_right_iff, reduceCtorEq,
        imp_false, not_and_or] at hw; exact hw
  let inc (v : Vertex) : Finset Edge :=
    {(v, false), (v, true), (v - (1, 0), false), (v - (0, 1), true)}
  have hinc {v e} : e ∈ inc v ↔ EdgeIncident e v := by
    rcases e with ⟨⟨a, b⟩, o⟩; cases o <;> simp [inc, EdgeIncident, step, Prod.ext_iff] <;> omega
  let conf (e : Edge) : Finset Edge := (inc e.1 ∪ inc (e.1 + step e.2)).erase e
  have hconf {e f} : f ∈ conf e ↔ f ≠ e ∧ EdgesShareVertex e f := by
    simp only [conf, Finset.mem_erase, ne_eq, Finset.mem_union, hinc, EdgesShareVertex,
      EdgeIncident]
    exact ⟨fun ⟨h, q⟩ ↦ ⟨h, q.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)⟩,
      fun ⟨h, _, a, b⟩ ↦ ⟨h, a.elim (fun r ↦ .inl (r ▸ b)) fun r ↦ .inr (r ▸ b)⟩⟩
  have hdv {q x : ℤ} (h1 : q * M ≤ x) (h2 : x < (q + 1) * M) : x.ediv M = q := by
    change x / M = q; rw [show x = (x - q * M) + M * q by ring,
      Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
  have hpos : 0 < bondLaw p {ω | (openCluster (good ω) 0).Infinite} :=
    bounded_dependence_bond_peierls (bondLaw p) good
      (fun E ↦ by simpa [show {ω | good ω E = true} = {ω | good ω E = false}ᶜ by ext; simp]
        using (hgd E).1.compl) conf 6
      (fun _ _ h ↦ let ⟨a, v, b, d⟩ := hconf.1 h; hconf.2 ⟨a.symm, v, d, b⟩)
      (fun e ↦ by
        have h4 (v) : (inc v).card ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
            (Finset.card_insert_le _ _).trans (by simp)
        have hme : e ∈ inc e.1 ∩ inc (e.1 + step e.2) :=
          Finset.mem_inter.2 ⟨hinc.2 (.inl rfl), hinc.2 (.inr rfl)⟩
        have := Finset.card_union_add_card_inter (inc e.1) (inc (e.1 + step e.2))
        have : 1 ≤ (inc e.1 ∩ inc (e.1 + step e.2)).card := Finset.card_pos.2 ⟨e, hme⟩
        have := Finset.card_erase_of_mem
          (Finset.mem_union_left (inc (e.1 + step e.2)) (Finset.mem_inter.1 hme).1)
        have := h4 e.1; have := h4 (e.1 + step e.2); dsimp only [conf]; omega)
      fun I hI ↦ by
        have hiS {E e} (he : e ∈ supp E) : EdgeIncident E (e.1.1.ediv M, e.1.2.ediv M) := by
          cases h : E.2 <;> simp only [supp, h, ↓reduceIte, Bool.false_eq_true,
            s4_memReIf, rectSet, Set.mem_ofPred] at he
          · have hy := hdv he.1.2.2.1 (by linarith [he.1.2.2.2])
            by_cases hx : e.1.1 < (E.1.1 + 1) * M
            · exact .inl (Prod.ext (hdv he.1.1 hx) hy)
            · exact .inr (by simp [h, step, Prod.ext_iff,
                hdv (not_lt.1 hx) (by linarith [he.1.2.1]), hy])
          · have hx := hdv he.1.1 (by linarith [he.1.2.1])
            by_cases hy : e.1.2 < (E.1.2 + 1) * M
            · exact .inl (Prod.ext hx (hdv he.1.2.2.1 hy))
            · exact .inr (by simp [h, step, Prod.ext_iff, hx,
                hdv (not_lt.1 hy) (by linarith [he.1.2.2.2])])
        rw [show {ω | ∀ e ∈ I, good ω e = false} = ⋂ e ∈ I, {ω | good ω e = false} by ext; simp,
          show (bondLaw p).real _ = (Measure.infinitePi _).real _ from rfl,
          s4_infReII _ I supp _ (fun E hE F hF hne ↦
            Finset.disjoint_left.2 fun _ a b ↦ hI E hE F hF hne
              (hconf.2 ⟨hne.symm, _, hiS a, hiS b⟩)) fun E _ ↦ hgd E]
        exact (Finset.prod_le_prod (fun _ _ ↦ measureReal_nonneg) fun E _ ↦ hfail E).trans
          (by rw [Finset.prod_const])
  let del := highwayDeletion M W
  have hdH {i j} (e : Edge) (a : e.1 ∈ hR i j) (b : e.1 + step e.2 ∈ hR i j) : del e = false := by
    have m {y : ℤ} (h1 : j * M ≤ y) (h2 : y ≤ j * M + W - 1) : y.emod M < W := by
      change y % M < W; rw [show y = (y - j * M) + j * M by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
    simp only [del, highwayDeletion, Bool.not_eq_false', isHighwayEdge, Bool.and_eq_true, s4_isHIf]
    exact ⟨.inr (m a.2.2.1 a.2.2.2), .inr (m b.2.2.1 b.2.2.2)⟩
  have hdV {i j} (e : Edge) (a : e.1 ∈ vR i j) (b : e.1 + step e.2 ∈ vR i j) : del e = false := by
    have m {x : ℤ} (h1 : i * M ≤ x) (h2 : x ≤ i * M + W - 1) : x.emod M < W := by
      change x % M < W; rw [show x = (x - i * M) + i * M by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
    simp only [del, highwayDeletion, Bool.not_eq_false', isHighwayEdge, Bool.and_eq_true, s4_isHIf]
    exact ⟨.inl (m a.1 a.2.1), .inl (m b.1 b.2.1)⟩
  have hdS {i j} (e : Edge)
      (a : e.1 ∈ rectSet (i * M) (i * M + W - 1) (j * M) (j * M + W - 1))
      (b : e.1 + step e.2 ∈ rectSet (i * M) (i * M + W - 1) (j * M) (j * M + W - 1)) :
      del e = false :=
    hdH (i := i) (j := j) e ⟨a.1, by nlinarith [a.2.1], a.2.2⟩ ⟨b.1, by nlinarith [b.2.1], b.2.2⟩
  have hch {ω} (hinf : (openCluster (good ω) 0).Infinite) :
      ∃ v, (survivingCluster del ω v).Infinite := by
    let lcr (E : Edge) (x : Vertex) : Prop :=
      if E.2 then ∃ y, x ∈ vR E.1.1 E.1.2 ∧ x.2 = E.1.2 * M ∧ y.2 = (E.1.2 + 1) * M + W - 1 ∧
        Relation.ReflTransGen (openAdjIn (vR E.1.1 E.1.2) ω) x y
      else ∃ y, x ∈ hR E.1.1 E.1.2 ∧ x.1 = E.1.1 * M ∧ y.1 = (E.1.1 + 1) * M + W - 1 ∧
        Relation.ReflTransGen (openAdjIn (hR E.1.1 E.1.2) ω) x y
    have hex {E} (hE : good ω E = true) : ∃ x, lcr E x := by
      have hg : gP ω E := by simpa [good] using hE
      cases h : E.2 <;> simp only [gP, lcr, h, ↓reduceIte, Bool.false_eq_true] at hg ⊢ <;>
        exact let ⟨x, y, hx, _, a, b, q⟩ := hg.1; ⟨x, y, hx, a, b, q⟩
    have hHV {E F s x y} (hE : E.2 = false) (hF : F.2 = true) (iE : EdgeIncident E s)
        (iF : EdgeIncident F s) (lx : lcr E x) (ly : lcr F y) :
        Relation.ReflTransGen (survives del ω) x y := by
      simp only [lcr, hE, hF, ↓reduceIte, Bool.false_eq_true] at lx ly
      obtain ⟨x', hx, a1, a2, px⟩ := lx; obtain ⟨y', hy, b1, b2, py⟩ := ly
      have sE : E.1.2 = s.2 ∧ E.1.1 * M ≤ s.1 * M ∧ s.1 * M + W - 1 ≤ (E.1.1 + 1) * M + W - 1 := by
        rcases iE with rfl | rfl
        · exact ⟨rfl, le_rfl, by nlinarith⟩
        · simp only [hE, Bool.false_eq_true, ↓reduceIte, step, Prod.fst_add, Prod.snd_add,
            add_zero]; exact ⟨by simp, by linarith, by linarith⟩
      have sF : F.1.1 = s.1 ∧ F.1.2 * M ≤ s.2 * M ∧ s.2 * M + W - 1 ≤ (F.1.2 + 1) * M + W - 1 := by
        rcases iF with rfl | rfl
        · exact ⟨rfl, le_rfl, by nlinarith⟩
        · exact ⟨by simp [hF, step], by simp [hF, step]; linarith, by simp [hF, step]⟩
      dsimp only [hR] at hx px; dsimp only [vR] at hy py; rw [sE.1] at hx px; rw [sF.1] at hy py
      exact s4_hv_link sE.2.1 (by omega) sE.2.2 sF.2.1 (by omega) sF.2.2 hdH hdV
        hx a1 a2 px hy b1 b2 py
    have sameO {E F : Edge} {s} (hne : E ≠ F) (hO : E.2 = F.2)
        (iE : EdgeIncident E s) (iF : EdgeIncident F s) : s = E.1 ∨ s = F.1 :=
      iE.elim .inl fun h1 ↦ iF.elim .inr fun h2 ↦ absurd (Prod.ext (add_right_cancel
        (hO ▸ h1.symm.trans h2)) hO) hne
    have hmeet {E F s x y} (hE : good ω E = true) (hF : good ω F = true)
        (iE : EdgeIncident E s) (iF : EdgeIncident F s) (lx : lcr E x) (ly : lcr F y) :
        Relation.ReflTransGen (survives del ω) x y := by
      have gE : gP ω E := by simpa [good] using hE
      have gF : gP ω F := by simpa [good] using hF
      have lnkH {G z u u' s'} (bG : G.2 = false) (iG : EdgeIncident G s') (lz : lcr G z)
          (hu : u ∈ rectSet (s'.1 * M) (s'.1 * M + W - 1) (s'.2 * M) (s'.2 * M + W - 1))
          (c1 : u.2 = s'.2 * M) (c2 : u'.2 = s'.2 * M + W - 1)
          (pu : Relation.ReflTransGen (openAdjIn (rectSet (s'.1 * M) (s'.1 * M + W - 1)
            (s'.2 * M) (s'.2 * M + W - 1)) ω) u u') :
          Relation.ReflTransGen (survives del ω) z u := by
        simp only [lcr, bG, Bool.false_eq_true, ↓reduceIte] at lz; obtain ⟨z', hz, a1, a2, pz⟩ := lz
        have hs : G.1.2 = s'.2 ∧ G.1.1 * M ≤ s'.1 * M ∧
            s'.1 * M + W - 1 ≤ (G.1.1 + 1) * M + W - 1 := by
          rcases iG with rfl | rfl
          · exact ⟨rfl, le_rfl, by nlinarith⟩
          · simp only [bG, Bool.false_eq_true, ↓reduceIte, step, Prod.fst_add, Prod.snd_add,
              add_zero]; exact ⟨by simp, by linarith, by linarith⟩
        dsimp only [hR] at hz pz; rw [hs.1] at hz pz
        exact s4_hv_link hs.2.1 (by omega) hs.2.2 le_rfl (by omega) le_rfl hdH hdS
          hz a1 a2 pz hu c1 c2 pu
      have lnkV {G z u u' s'} (bG : G.2 = true) (iG : EdgeIncident G s') (lz : lcr G z)
          (hu : u ∈ rectSet (s'.1 * M) (s'.1 * M + W - 1) (s'.2 * M) (s'.2 * M + W - 1))
          (c1 : u.1 = s'.1 * M) (c2 : u'.1 = s'.1 * M + W - 1)
          (pu : Relation.ReflTransGen (openAdjIn (rectSet (s'.1 * M) (s'.1 * M + W - 1)
            (s'.2 * M) (s'.2 * M + W - 1)) ω) u u') :
          Relation.ReflTransGen (survives del ω) u z := by
        simp only [lcr, bG, ↓reduceIte] at lz; obtain ⟨z', hz, a1, a2, pz⟩ := lz
        have hs : G.1.1 = s'.1 ∧ G.1.2 * M ≤ s'.2 * M ∧
            s'.2 * M + W - 1 ≤ (G.1.2 + 1) * M + W - 1 := by
          rcases iG with rfl | rfl
          · exact ⟨rfl, le_rfl, by nlinarith⟩
          · exact ⟨by simp [bG, step], by simp [bG, step]; linarith, by simp [bG, step]⟩
        dsimp only [vR] at hz pz; rw [hs.1] at hz pz
        exact s4_hv_link le_rfl (by omega) le_rfl hs.2.1 (by omega) hs.2.2 hdS hdV
          hu c1 c2 pu hz a1 a2 pz
      by_cases hEF : E = F
      · subst hEF; cases hb : E.2
        · obtain ⟨u, u', hu, _, c1, c2, pu⟩ := (by simpa [gP, hb] using gE : _ ∧ _).2
          exact (lnkH hb (.inl rfl) lx hu c1 c2 pu).trans
            (s4_surReSy (lnkH hb (.inl rfl) ly hu c1 c2 pu))
        · obtain ⟨u, u', hu, _, c1, c2, pu⟩ := (by simpa [gP, hb] using gE : _ ∧ _).2
          exact (s4_surReSy (lnkV hb (.inl rfl) lx hu c1 c2 pu)).trans
            (lnkV hb (.inl rfl) ly hu c1 c2 pu)
      · cases bE : E.2 <;> cases bF : F.2
        · have ⟨u, u', hu, _, c1, c2, pu⟩ : VertCrossRect ω (s.1 * M) (s.1 * M + W - 1)
              (s.2 * M) (s.2 * M + W - 1) := (sameO hEF (bE.trans bF.symm) iE iF).elim
            (fun h ↦ h ▸ (by simpa [gP, bE] using gE : _ ∧ _).2)
            fun h ↦ h ▸ (by simpa [gP, bF] using gF : _ ∧ _).2
          exact (lnkH bE iE lx hu c1 c2 pu).trans
            (s4_surReSy (lnkH bF iF ly hu c1 c2 pu))
        · exact hHV bE bF iE iF lx ly
        · exact s4_surReSy (hHV bF bE iF iE ly lx)
        · have ⟨u, u', hu, _, c1, c2, pu⟩ : HorizCrossRect ω (s.1 * M) (s.1 * M + W - 1)
              (s.2 * M) (s.2 * M + W - 1) := (sameO hEF (bE.trans bF.symm) iE iF).elim
            (fun h ↦ h ▸ (by simpa [gP, bE] using gE : _ ∧ _).2)
            fun h ↦ h ▸ (by simpa [gP, bF] using gF : _ ∧ _).2
          exact (s4_surReSy (lnkV bE iE lx hu c1 c2 pu)).trans
            (lnkV bF iF ly hu c1 c2 pu)
    have hE0 : ∀ s ∈ openCluster (good ω) 0, ∃ E x, good ω E = true ∧ EdgeIncident E s ∧ lcr E x :=
      fun s hs ↦ by
        obtain ⟨t, ht1, ht2⟩ := (hinf.sdiff (Set.finite_singleton s)).nonempty
        have sym {a b} (h : Relation.ReflTransGen (openAdj (good ω)) a b) :
            Relation.ReflTransGen (openAdj (good ω)) b a := by
          induction h with
          | refl => exact .refl
          | tail _ s ih => exact (Relation.ReflTransGen.single <|
              let ⟨e, o, q⟩ := s; ⟨e, o, q.symm⟩).trans ih
        rcases Relation.ReflTransGen.cases_head ((sym hs).trans ht1) with rfl | ⟨_, ⟨E, o, q⟩, _⟩
        · exact absurd rfl ht2
        · obtain ⟨x, hx⟩ := hex o
          exact ⟨E, x, o, q.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.2, hx⟩
    obtain ⟨E₀, v₀, g₀, i₀, l₀⟩ := hE0 0 .refl
    refine ⟨v₀, fun hfin ↦ hinf ?_⟩
    let nb (v : Vertex) : Finset Vertex :=
      let q := (v.1.ediv M, v.2.ediv M); {q, q + (1, 0), q + (0, 1)}
    refine (hfin.biUnion fun v _ ↦ (nb v).finite_toSet).subset fun s hs ↦ ?_
    obtain ⟨Es, vs, gs, is, ls⟩ := hE0 s hs
    have hconn {t} (ht : Relation.ReflTransGen (openAdj (good ω)) 0 t) :
        ∀ Et vt, good ω Et = true → EdgeIncident Et t → lcr Et vt →
          Relation.ReflTransGen (survives del ω) v₀ vt := by
      induction ht with
      | refl => intro _ _ gt it lt; exact hmeet g₀ gt i₀ it l₀ lt
      | tail _ hsp ih =>
        intro _ _ gt it lt; rcases hsp with ⟨Em, gm, q⟩; obtain ⟨vm, lm⟩ := hex gm
        exact (ih Em vm gm (q.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.2) lm).trans
          (hmeet gm gt (q.elim (fun h ↦ .inr h.2) fun h ↦ .inl h.1) it lm lt)
    have hq : (vs.1.ediv M, vs.2.ediv M) = Es.1 := by
      cases hb : Es.2 <;> simp only [lcr, hb, ↓reduceIte, Bool.false_eq_true] at ls <;>
        obtain ⟨_, hv, _, _, _⟩ := ls <;>
        exact Prod.ext (hdv hv.1 (by linarith [hv.2.1])) (hdv hv.2.2.1 (by linarith [hv.2.2.2]))
    refine Set.mem_iUnion₂.2 ⟨vs, hconn hs Es vs gs is ls, ?_⟩
    have hq1 : vs.1.ediv M = Es.1.1 := (Prod.mk.inj hq).1
    have hq2 : vs.2.ediv M = Es.1.2 := (Prod.mk.inj hq).2
    rcases is with rfl | rfl
    · simp [nb, hq1, hq2]
    · cases hb : Es.2
      · exact Finset.mem_insert.2 (.inr (Finset.mem_insert.2 (.inl (by ext <;> simp [step, hq1,
        hq2]))))
      · exact Finset.mem_insert.2 (.inr (Finset.mem_insert.2 (.inr (Finset.mem_singleton.2
          (by ext <;> simp [step, hq1, hq2])))))
  let Ev := {ω : Configuration | ∃ v, (survivingCluster del ω v).Infinite}
  have hEv1 : bondLaw p Ev = 1 := (s4_piZeOn (fun _ : Edge ↦ bernoulliMeasure true false p)
    (fun n ↦ s4_edgeS ((n : ℤ) * M, 0))
    (fun _ _ ↦ rfl) (fun J ↦ ⟨2 * J.sup (fun e ↦ e.1.1.natAbs) + 1,
      Finset.disjoint_left.2 fun g h1 h2 ↦ by
        obtain ⟨f, hf, he⟩ := Finset.mem_map.1 h2
        set B : ℕ := J.sup fun e ↦ e.1.1.natAbs
        have a : |g.1.1| ≤ B := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_le.2
            (Finset.le_sup (f := fun e : Edge ↦ e.1.1.natAbs) h1)
        have b : |f.1.1| ≤ B := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_le.2
            (Finset.le_sup (f := fun e : Edge ↦ e.1.1.natAbs) hf)
        have h3 : f.1.1 + ((2 * B + 1 : ℕ) : ℤ) * M = g.1.1 := congrArg (·.1.1) he
        push_cast at h3; nlinarith [abs_le.1 a, abs_le.1 b]⟩)
    (s4_meaExSu2 del) fun n ↦ Set.ext fun ω ↦ by
      have hd : shift ((n : ℤ) * M, 0) del = del := funext fun e ↦ congrArg (!·) <|
        s4_isHMo e.2 (show (e.1.1 + n * M) % M = e.1.1 % M from
          Int.add_mul_emod_self_right e.1.1 n M) (by simp)
      change (∃ v, (survivingCluster del (shift _ ω) v).Infinite) ↔
        ∃ v, (survivingCluster del ω v).Infinite
      have h1 (v) : (survivingCluster del (shift ((n : ℤ) * M, 0) ω) v).Infinite ↔
          (survivingCluster del ω (v + ((n : ℤ) * M, 0))).Infinite := by
        conv_lhs => rw [← hd]
        exact s4_surShIn _ _ _ v
      simp only [h1]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨_, h⟩, fun ⟨v, h⟩ ↦
        ⟨v - ((n : ℤ) * M, 0), by simpa using h⟩⟩).resolve_left
    (lt_of_lt_of_le hpos (measure_mono fun _ ↦ hch)).ne'
  rw [ae_iff, show {ω | ¬ ∃ v, (survivingCluster (shift u del) ω v).Infinite} =
      {ω | ∃ v, (survivingCluster (shift u del) ω v).Infinite}ᶜ from rfl,
    ← (s4_bonShPr p u).measure_preimage
    (s4_meaExSu2 _).compl.nullMeasurableSet]
  refine measure_mono_null (fun ω h ↦ show ω ∈ {w | ∃ v, (survivingCluster del w v).Infinite}ᶜ
      from fun ⟨v, hv⟩ ↦ (Set.mem_preimage.1 h) ⟨v - u, ?_⟩)
    ((prob_compl_eq_zero_iff (s4_meaExSu2 del)).2 hEv1)
  exact (s4_surShIn u del ω (v - u)).2 (by rwa [sub_add_cancel])

private def s4_finSh {M : ℕ} (hM : 1 ≤ M) (u : Fin M) (t : ℤ) : Fin M :=
  ⟨(((u.1 : ℤ) + t) % M).toNat, by
    have h0 : (0 : ℤ) < M := by omega
    exact (Int.toNat_lt (Int.emod_nonneg _ h0.ne')).2 (Int.emod_lt_of_pos _ h0)⟩

private lemma s4_finCo {M : ℕ} (hM : 1 ≤ M) (u : Fin M) (t : ℤ) :
    ((s4_finSh hM u t).1 : ℤ) = ((u.1 : ℤ) + t) % (M : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private def s4_finSh2 {M : ℕ} (hM : 1 ≤ M) (t : ℤ) : Fin M ≃ Fin M where
  toFun u := s4_finSh hM u t
  invFun u := s4_finSh hM u (-t)
  left_inv u := Fin.ext <| Int.ofNat.inj <| by
    change ((s4_finSh hM (s4_finSh hM u t) (-t)).1 : ℤ) = u.1
    rw [s4_finCo, s4_finCo, Int.emod_add_emod, add_neg_cancel_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)
  right_inv u := Fin.ext <| Int.ofNat.inj <| by
    change ((s4_finSh hM (s4_finSh hM u (-t)) t).1 : ℤ) = u.1
    rw [s4_finCo, s4_finCo, Int.emod_add_emod, neg_add_cancel_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)

private def s4_torus {M : ℕ} (hM : 1 ≤ M) (z : Vertex) : Fin M × Fin M ≃ Fin M × Fin M :=
  (s4_finSh2 hM z.1).prodCongr (s4_finSh2 hM z.2)

private noncomputable def s4_unif (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ENNReal)⁻¹ • ∑ a : α, Measure.dirac a

private lemma s4_uniAp {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (s : Set α) [DecidablePred (· ∈ s)] :
    s4_unif α s = (Fintype.card α : ENNReal)⁻¹ * (Finset.univ.filter (· ∈ s)).card := by
  simp [s4_unif, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s)), Set.indicator_apply]

private lemma s4_uniIs (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] : IsProbabilityMeasure (s4_unif α) :=
  ⟨by classical rw [s4_uniAp]; simp [ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

private lemma s4_crt_bij {M : ℕ → ℕ} (hM : ∀ k, 1 ≤ M k)
    (hcop : Pairwise fun j k ↦ (M j).Coprime (M k)) (r : ℕ)
    (t : ∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) : Function.Bijective
      (fun (z : Fin (∏ k ∈ Finset.range r, M k) × Fin (∏ k ∈ Finset.range r, M k))
      (k : Fin r) ↦ s4_torus (hM k.1) (z.1.1, z.2.1) (t k)) := by
  set Pr := ∏ k ∈ Finset.range r, M k
  have pdvd (s : Finset ℕ) {d : ℤ} (hd : ∀ k ∈ s, (M k : ℤ) ∣ d) :
      ((∏ k ∈ s, M k : ℕ) : ℤ) ∣ d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Nat.cast_mul]
      have hcp : (M a).Coprime (∏ k ∈ s, M k) := Nat.Coprime.prod_right fun k hk ↦
        hcop fun h : a = k ↦ has (h ▸ hk)
      exact (hcp.cast (R := ℤ)).mul_dvd (hd a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hd k (Finset.mem_insert_of_mem hk))
  have inj1 (f : Fin r → ℤ) (a b : Fin Pr)
      (h : ∀ k : Fin r, (f k + a.1) % M k.1 = (f k + b.1) % M k.1) : a = b := by
    obtain ⟨c, hc⟩ := pdvd (Finset.range r) (d := (a.1 : ℤ) - b.1) fun k hk ↦
      Int.dvd_of_emod_eq_zero <| by
        rw [← add_sub_add_left_eq_sub _ _ (f ⟨k, Finset.mem_range.1 hk⟩), Int.sub_emod,
          h ⟨k, Finset.mem_range.1 hk⟩, sub_self, Int.zero_emod]
    have : c = 0 := by
      by_contra h0
      have h1 : (Pr : ℤ) ≤ |(a.1 : ℤ) - b.1| := by
        rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg Pr)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg Pr) (Int.one_le_abs h0)
      have : |(a.1 : ℤ) - b.1| < (Pr : ℤ) := abs_lt.2 ⟨by omega, by omega⟩; omega
    rw [this, mul_zero] at hc; exact Fin.ext (by omega)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun z₁ z₂ hz ↦ Prod.ext
    (inj1 (fun k ↦ (t k).1.1) z₁.1 z₂.1 fun k ↦ by
      simpa [s4_torus, s4_finSh2, s4_finCo] using
        congrArg (fun p : Fin (M k.1) × Fin (M k.1) ↦ (p.1.1 : ℤ)) (congrFun hz k))
    (inj1 (fun k ↦ (t k).2.1) z₁.2 z₂.2 fun k ↦ by
      simpa [s4_torus, s4_finSh2, s4_finCo] using
        congrArg (fun p : Fin (M k.1) × Fin (M k.1) ↦ (p.2.1 : ℤ)) (congrFun hz k)), ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Pr,
    ← Fin.prod_univ_eq_prod_range M r, Finset.prod_mul_distrib]

private noncomputable def s4_tNu (M : ℕ → ℕ) (k : ℕ) : Measure (Fin (M k) × Fin (M k)) :=
  s4_unif (Fin (M k) × Fin (M k))

private lemma s4_tNuPr {M : ℕ → ℕ} (hM : ∀ k, 1 ≤ M k) (k : ℕ) :
    IsProbabilityMeasure (s4_tNu M k) := by
  have : Nonempty (Fin (M k)) := ⟨⟨0, hM k⟩⟩; exact s4_uniIs _

private def s4_tSh {M : ℕ → ℕ} (hM : ∀ k, 1 ≤ M k) (z : Vertex)
    (x : ∀ k, Fin (M k) × Fin (M k)) (k : ℕ) : Fin (M k) × Fin (M k) :=
  s4_torus (hM k) z (x k)

private lemma s4_tShPr {M : ℕ → ℕ} (hM : ∀ k, 1 ≤ M k) (z : Vertex) :
    MeasurePreserving (s4_tSh hM z) (Measure.infinitePi (s4_tNu M))
      (Measure.infinitePi (s4_tNu M)) := by
  have := s4_tNuPr hM
  have hm : Measurable (s4_tSh hM z) := measurable_pi_iff.2 fun k ↦
    (measurable_of_finite _).comp (measurable_pi_apply k)
  refine ⟨hm, s4_eqIn _ _ fun J s _ ↦ ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi J.countable_toSet fun _ _ ↦ .of_discrete),
    show s4_tSh hM z ⁻¹' (J : Set ℕ).pi s =
      (J : Set ℕ).pi (fun k ↦ s4_torus (hM k) z ⁻¹' s k) from rfl,
    Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  classical
  change s4_unif _ (s4_torus (hM k) z ⁻¹' s k) = s4_unif _ (s k)
  rw [s4_uniAp, s4_uniAp]; congr 2
  exact Finset.card_bij' (fun u _ ↦ s4_torus (hM k) z u)
    (fun v _ ↦ (s4_torus (hM k) z).symm v) (fun _ h ↦ by simpa using h)
    (fun _ h ↦ by simpa using h) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma s4_tErg {M : ℕ → ℕ} (hM : ∀ k, 1 ≤ M k)
    (hcop : Pairwise fun j k ↦ (M j).Coprime (M k))
    {Φ : (∀ k, Fin (M k) × Fin (M k)) → Configuration} (hΦ : Measurable Φ)
    (heq : ∀ z x, Φ (s4_tSh hM z x) = shift z (Φ x)) :
    IsProbabilityMeasure ((Measure.infinitePi (s4_tNu M)).map Φ) ∧
      IsErgodicLaw ((Measure.infinitePi (s4_tNu M)).map Φ) := by
  classical
  have := s4_tNuPr hM
  set P := Measure.infinitePi (s4_tNu M)
  have hmp : IsProbabilityMeasure (P.map Φ) := Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have msh (z : Vertex) : Measurable (shift z) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + z, e.2)
  refine ⟨hmp, fun z ↦ ⟨msh z, by
    rw [Measure.map_map (msh z) hΦ,
      show shift z ∘ Φ = Φ ∘ s4_tSh hM z from funext fun x ↦ (heq z x).symm,
      ← Measure.map_map hΦ (s4_tShPr hM z).measurable, (s4_tShPr hM z).map_eq]⟩,
    fun A hA hinv ↦ ?_⟩
  set B := Φ ⁻¹' A
  have hB : MeasurableSet B := hΦ hA
  have hBi (z : Vertex) : s4_tSh hM z ⁻¹' B = B := by
    ext x; change Φ (s4_tSh hM z x) ∈ A ↔ Φ x ∈ A
    rw [heq, ← Set.mem_preimage, hinv z]
  have h0 (k : ℕ) : Nonempty (Fin (M k)) := ⟨⟨0, hM k⟩⟩
  have hcyl (r : ℕ) (t : ∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) :
      P (B ∩ {x | ∀ k : Fin r, x k.1 = t k}) =
        P B * P {x | ∀ k : Fin r, x k.1 = t k} := by
    let cyl (u : ∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) : Set (∀ k, Fin (M k) × Fin (M k)) :=
      {x | ∀ k : Fin r, x k.1 = u k}
    have mc (u) : MeasurableSet (cyl u) := by
      simpa only [cyl, Set.ofPred_forall] using MeasurableSet.iInter fun k : Fin r ↦
        measurableSet_eq_fun (measurable_pi_apply k.1) measurable_const
    have hpc (u) : P (cyl u) =
        (Fintype.card (∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) : ENNReal)⁻¹ := by
      rw [show cyl u = ((Finset.range r : Set ℕ).pi fun k ↦
          if h : k < r then ({u ⟨k, h⟩} : Set _) else .univ) by
          ext x; simp only [cyl, Set.mem_ofPred, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
          exact ⟨fun h k hk ↦ by rw [dif_pos hk]; exact h ⟨k, hk⟩,
            fun h ⟨k, hk⟩ ↦ by simpa [hk] using h k hk⟩,
        Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete, Fintype.card_pi, Nat.cast_prod,
        ← Fin.prod_univ_eq_prod_range (fun k ↦ (s4_tNu M k)
          (if h : k < r then ({u ⟨k, h⟩} : Set _) else .univ)) r,
        ENNReal.prod_inv_distrib fun k _ _ _ _ ↦ .inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [dif_pos k.2]; change s4_unif _ {u k} = _
      rw [s4_uniAp, show Finset.univ.filter (· ∈ ({u k} : Set _)) = {u k} by ext; simp]; simp
    have heqB (u) : P (B ∩ cyl u) = P (B ∩ cyl t) := by
      obtain ⟨z, hz⟩ := (s4_crt_bij hM hcop r u).2 t
      have hpre : s4_tSh hM (z.1.1, z.2.1) ⁻¹' cyl t = cyl u := by
        ext x; simp only [cyl, Set.mem_preimage, Set.mem_ofPred, s4_tSh]
        exact forall_congr' fun k ↦ by
          rw [← congrFun hz k]; exact (s4_torus (hM k.1) _).injective.eq_iff
      rw [← (s4_tShPr hM (z.1.1, z.2.1)).measure_preimage (hB.inter (mc t)).nullMeasurableSet,
        Set.preimage_inter, hBi, hpre]
    have hsum : P B = (Fintype.card (∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) : ENNReal) *
        P (B ∩ cyl t) := by
      have hun : B = ⋃ u, B ∩ cyl u := by
        ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, cyl, Set.mem_ofPred]
        exact ⟨fun h ↦ ⟨fun k ↦ x k.1, h, fun _ ↦ rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      conv_lhs => rw [hun]
      rw [measure_iUnion (fun _ _ h ↦ Set.disjoint_left.2 fun _ a b ↦
          h (funext fun k ↦ (a.2 k).symm.trans (b.2 k))) (fun u ↦ hB.inter (mc u)),
        tsum_fintype]
      simp [heqB]
    rw [hsum, hpc t, mul_right_comm, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
  have hind {J : Finset ℕ} {C : Set (∀ k, Fin (M k) × Fin (M k))} (hC : s4_depen J C) :
      P (B ∩ C) = P B * P C := by
    let r := J.sup id + 1
    have hJr {k} (hk : k ∈ J) : k < r := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    let ext (t : ∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) (k : ℕ) : Fin (M k) × Fin (M k) :=
      if h : k < r then t ⟨k, h⟩ else (⟨0, hM k⟩, ⟨0, hM k⟩)
    let S : Finset (∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) :=
      Finset.univ.filter fun t ↦ ext t ∈ C
    let cyl (t : ∀ k : Fin r, Fin (M k.1) × Fin (M k.1)) : Set (∀ k, Fin (M k) × Fin (M k)) :=
      {x | ∀ k : Fin r, x k.1 = t k}
    have mc (t) : MeasurableSet (cyl t) := by
      simpa only [cyl, Set.ofPred_forall] using MeasurableSet.iInter fun k : Fin r ↦
        measurableSet_eq_fun (measurable_pi_apply k.1) measurable_const
    have hCeq : C = ⋃ t ∈ S, cyl t := by
      ext x; simp only [S, cyl, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred]
      exact ⟨fun hx ↦ ⟨fun k ↦ x k.1, (hC.2 x _ fun k hk ↦ by simp [ext, hJr hk]).1 hx,
          fun _ ↦ rfl⟩,
        fun ⟨t, ht, hx⟩ ↦ (hC.2 _ x fun k hk ↦ by simp [ext, hJr hk, hx ⟨k, hJr hk⟩]).1 ht⟩
    have hd : (S : Set _).PairwiseDisjoint cyl := fun _ _ _ _ h ↦
      Set.disjoint_left.2 fun _ a b ↦ h (funext fun k ↦ (a k).symm.trans (b k))
    rw [hCeq, Set.inter_iUnion₂, measure_biUnion_finset
        (fun _ a _ b h ↦ (hd a b h).mono Set.inter_subset_right Set.inter_subset_right)
        (fun t _ ↦ hB.inter (mc t)),
      measure_biUnion_finset hd (fun t _ ↦ mc t), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hcyl r t
  have hself : P B = P B * P B := by
    refine le_antisymm ?_ ?_ <;> refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    · obtain ⟨J, C, hC, hsd⟩ := s4_piApFi P hB (ENNReal.coe_pos.2 (half_pos hε))
      have h1 : P B ≤ P (B ∩ C) + P (symmDiff B C) :=
        (measure_mono fun x hx ↦ by
          by_cases g : x ∈ C; · exact .inl ⟨hx, g⟩
          · exact .inr (.inl ⟨hx, g⟩)).trans (measure_union_le _ _)
      have h2 : P C ≤ P B + P (symmDiff B C) :=
        (measure_mono fun x hx ↦ by
          by_cases g : x ∈ B; · exact .inl g
          · exact .inr (.inr ⟨hx, g⟩)).trans (measure_union_le _ _)
      calc P B ≤ P B * P C + P (symmDiff B C) := by rwa [hind hC] at h1
        _ ≤ P B * (P B + P (symmDiff B C)) + P (symmDiff B C) :=
            add_le_add (mul_le_mul_right h2 _) le_rfl
        _ ≤ P B * P B + (P (symmDiff B C) + P (symmDiff B C)) := by
            rw [mul_add, add_assoc]
            exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_left' prob_le_one) le_rfl)
        _ ≤ P B * P B + ε := add_le_add le_rfl ((add_le_add hsd.le hsd.le).trans_eq (by
            rw [← ENNReal.coe_add, add_halves]))
    · obtain ⟨J, C, hC, hsd⟩ := s4_piApFi P hB (ENNReal.coe_pos.2 hε)
      have h1 : P B ≤ P C + P (symmDiff B C) :=
        (measure_mono fun x hx ↦ by
          by_cases g : x ∈ C; · exact .inl g
          · exact .inr (.inl ⟨hx, g⟩)).trans (measure_union_le _ _)
      calc P B * P B ≤ P B * (P C + P (symmDiff B C)) := mul_le_mul_right h1 _
        _ = P (B ∩ C) + P B * P (symmDiff B C) := by rw [mul_add, hind hC]
        _ ≤ P B + ε := add_le_add (measure_mono Set.inter_subset_left)
            ((mul_le_of_le_one_left' prob_le_one).trans hsd.le)
  rw [Measure.map_apply hΦ hA]
  by_cases h0B : P B = 0; · exact .inl h0B
  exact .inr <| (ENNReal.mul_eq_left h0B (measure_ne_top P B)).1 hself.symm

private lemma s4_twoPoGt (x : ℝ) : ∃ k : ℕ, x < 2 ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, hn.trans (by exact_mod_cast n.lt_two_pow_self)⟩

private noncomputable def s4_pSeq (k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2 + (1 / 2 : ℝ) ^ (k + 2), by positivity, by
    linarith [pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (Nat.le_add_left 2 k)]⟩

private lemma s4_pSeGtHa (k : ℕ) : 1 / 2 < (s4_pSeq k : ℝ) := by
  dsimp [s4_pSeq]; linarith [show (0 : ℝ) < (1 / 2) ^ (k + 2) by positivity]

private theorem fermatNumber_pairwise_coprime_and_coprime_four :
    Pairwise (fun a b : ℕ ↦ Nat.Coprime (fermatNumber a) (fermatNumber b)) ∧
      ∀ a : ℕ, Nat.Coprime (fermatNumber a) 4 := by
  have hpr (b : ℕ) : ∏ j ∈ Finset.range b, fermatNumber j = 2 ^ 2 ^ b - 1 := by
    induction b with
    | zero => simp
    | succ b ih =>
      set t := 2 ^ 2 ^ b
      have ht : 1 ≤ t := Nat.one_le_two_pow
      rw [Finset.prod_range_succ, ih, fermatNumber, pow_succ, pow_mul]
      change (t - 1) * (t + 1) = t ^ 2 - 1
      zify [ht, show 1 ≤ t ^ 2 by nlinarith]; ring
  have hc2 (a : ℕ) : (fermatNumber a).Coprime 2 := Nat.coprime_two_right.2
    ⟨2 ^ (2 ^ a - 1), by
      have : 2 ^ 2 ^ a = 2 * 2 ^ (2 ^ a - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := a)), pow_succ']
      unfold fermatNumber; omega⟩
  have hlt {a b : ℕ} (h : a < b) : (fermatNumber a).Coprime (fermatNumber b) := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem fermatNumber (Finset.mem_range.2 h)
    rw [hpr b] at hk; have : fermatNumber b = 2 + fermatNumber a * k := by
      have : 1 ≤ 2 ^ 2 ^ b := Nat.one_le_two_pow; dsimp only [fermatNumber] at hk ⊢; omega
    rw [this]; exact (Nat.coprime_add_mul_left_right (m := fermatNumber a) 2 k).2 (hc2 a)
  exact ⟨fun _ _ h ↦ (lt_or_gt_of_ne h).elim hlt fun g ↦ (hlt g).symm, fun a ↦ (hc2 a).pow_right 2⟩

private lemma s4_expLiLe {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x * Real.exp (-c * x) ≤ 4 / (c ^ 2 * x) := by
  have h1 := mul_self_le_mul_self (by positivity)
    ((by linarith : c * x / 2 ≤ c * x / 2 + 1).trans (Real.add_one_le_exp (c * x / 2)))
  rw [← Real.exp_add, add_halves] at h1
  rw [show -c * x = -(c * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; nlinarith

private lemma s4_infPrBo (ρ : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hρb : ∀ k, ρ k < ε * (1 / 2 : ℝ) ^ (k + 2)) :
    let ηSeq (N : ℕ) := ∏ k ∈ Finset.range N, (1 - ρ k)
    let η := ⨅ N, ηSeq N
    1 - ε < η ∧ η < 1 ∧ (∀ N, η ≤ ηSeq N) ∧ Filter.Tendsto ηSeq Filter.atTop (nhds η) := by
  intro ηSeq η
  have pg (N) : 1 - ∑ k ∈ Finset.range N, ρ k ≤ ηSeq N := by
    induction N with
    | zero => simp [ηSeq]
    | succ N ih =>
      rw [show ηSeq (N + 1) = ηSeq N * (1 - ρ N) from Finset.prod_range_succ _ N,
        Finset.sum_range_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (hρ1 N).le),
        Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) ↦ (hρ0 k).le, hρ0 N]
  have gm (N) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 := by
    have : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (N + 1) := by
      induction N with | zero => norm_num | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    linarith [show (0 : ℝ) < (1 / 2) ^ (N + 1) by positivity]
  have lb (N) : 1 - ε / 2 ≤ ηSeq N := by
    have : ∑ k ∈ Finset.range N, ρ k ≤ ε * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (hρb k).le
    nlinarith [pg N, gm N]
  have bd : BddBelow (Set.range ηSeq) := ⟨1 - ε / 2, by rintro _ ⟨N, rfl⟩; exact lb N⟩
  exact ⟨lt_of_lt_of_le (by linarith) (le_ciInf lb),
    (ciInf_le bd 1).trans_lt (by simp [ηSeq, hρ0 0]), ciInf_le bd,
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun N ↦
      by dsimp only [ηSeq]; rw [Finset.prod_range_succ]
         exact mul_le_of_le_one_right (by linarith [lb N]) (by linarith [hρ0 N])) bd⟩

private lemma s4_zerShAn {μ : Measure Configuration} [IsProbabilityMeasure μ]
    (hsup : ∀ k, ∀ᵐ d ∂μ, ∀ᵐ ω ∂(bondLaw (s4_pSeq k)), ∃ v, (survivingCluster d ω v).Infinite) :
    ∀ p : Set.Icc (0 : ℝ) 1, 1 / 2 < (p : ℝ) →
      ∀ᵐ ω ∂(μ.prod (bondLaw p)), ∃ v, (survivingCluster ω.1 ω.2 v).Infinite := fun p hp ↦ by
  have := s4_bonIs p
  obtain ⟨k, hk⟩ := s4_twoPoGt (((p : ℝ) - 1 / 2)⁻¹)
  have hkp : (s4_pSeq k : ℝ) ≤ p := by
    have := (inv_le_comm₀ (sub_pos.2 hp) (by positivity : (0 : ℝ) < 2 ^ (k + 2))).1
      (hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k 2)))
    dsimp [s4_pSeq]; rw [one_div, inv_pow]; linarith
  have := s4_bonIs (s4_pSeq k)
  rw [Measure.ae_prod_iff_ae_ae s4_meaExSu]
  exact (hsup k).mono fun d hd ↦
    have hm := s4_meaExSu2 d
    (prob_compl_eq_zero_iff hm).2 <| le_antisymm prob_le_one <|
      ((prob_compl_eq_zero_iff hm).1 hd) ▸ s4_bonMo hkp hm fun _ _ h ⟨v, hv⟩ ↦
        ⟨v, hv.mono fun _ ↦ s4_rtgMo fun _ _ ⟨e, o, c, q⟩ ↦ ⟨e, h e o, c, q⟩⟩

private lemma s4_cascade {ε : ℝ} (hε : 0 < ε) :
    ∃ a W : ℕ → ℕ, StrictMono a ∧ (∀ k, 1 ≤ W k ∧ W k < fermatNumber (a k)) ∧
      (∀ k, highwayRetentionDensity (fermatNumber (a k)) (W k) < ε * (1 / 2 : ℝ) ^ (k + 2)) ∧
      ∀ k u, ∀ᵐ ω ∂(bondLaw (s4_pSeq k)), ∃ v,
        (survivingCluster (shift u (highwayDeletion (fermatNumber (a k)) (W k))) ω v).Infinite := by
  have step (m : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : ∃ p : ℕ × ℕ, m ≤ p.1 ∧ 1 ≤ p.2 ∧
      p.2 < fermatNumber p.1 ∧ highwayRetentionDensity (fermatNumber p.1) p.2 < t ∧
      3 * (fermatNumber p.1 : ℝ) * Real.exp (-c * p.2) ≤ (1 / 3 : ℝ) ^ 21 := by
    obtain ⟨s, hs⟩ := s4_twoPoGt (2 / t)
    obtain ⟨K, hK⟩ := s4_twoPoGt (24 * (2 : ℝ) ^ s / (c ^ 2 * (1 / 3 : ℝ) ^ 21))
    let a := max m (s + K + 1); let W := 2 ^ (2 ^ a - s)
    have : s + K < 2 ^ a := (by omega : s + K < a).trans a.lt_two_pow_self
    have hW1 : 1 ≤ W := Nat.one_le_two_pow
    have hWM : W < fermatNumber a := (Nat.pow_le_pow_right (by omega)
      (Nat.sub_le (2 ^ a) s)).trans_lt (Nat.lt_succ_self _)
    have hp : 2 ^ s * W = 2 ^ 2 ^ a := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hM1 : (2 : ℝ) ^ s * W < fermatNumber a := by
      exact_mod_cast (show 2 ^ s * W < 2 ^ 2 ^ a + 1 by omega)
    have hM2 : (fermatNumber a : ℝ) ≤ 2 * (2 : ℝ) ^ s * W := by
      rw [mul_assoc]; exact_mod_cast (show 2 ^ 2 ^ a + 1 ≤ 2 * (2 ^ s * W) by
        have := Nat.mul_pos (Nat.two_pow_pos s) hW1; omega)
    have hW0 : (0 : ℝ) < W := Nat.cast_pos.2 hW1
    have hKW : (2 : ℝ) ^ K ≤ W := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨(a, W), le_max_left _ _, hW1, hWM,
      ((highway_torus_edge_count_and_density hW1 hWM).2.2.trans
        (div_lt_div_of_pos_left (by positivity) (by positivity) hM1)).trans ?_, ?_⟩
    · rw [mul_div_mul_right 2 _ hW0.ne', div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ ht).1 hs]
    · refine ((show 3 * (fermatNumber a : ℝ) * Real.exp (-c * W) ≤
          6 * 2 ^ s * (W * Real.exp (-c * W)) by nlinarith [Real.exp_pos (-c * W)]).trans
        (mul_le_mul_of_nonneg_left (s4_expLiLe hc hW0) (by positivity))).trans ?_
      rw [show 6 * (2 : ℝ) ^ s * (4 / (c ^ 2 * W)) = 24 * 2 ^ s / (c ^ 2 * W) by ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hKW (by positivity))).trans
        ((div_le_iff₀ (by positivity)).2 (by
          nlinarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 2 * (1 / 3) ^ 21)).1 hK]))
  choose c hc hp using fun k ↦ highway_supercritical_percolation (s4_pSeGtHa k)
  choose nx hnx using fun k m ↦ step m (hc k) (by positivity : 0 < ε * (1 / 2 : ℝ) ^ (k + 2))
  let sq : ℕ → ℕ × ℕ := Nat.rec (nx 0 0) fun k p ↦ nx (k + 1) (p.1 + 1)
  have h (k) : 1 ≤ (sq k).2 ∧ (sq k).2 < fermatNumber (sq k).1 ∧
      highwayRetentionDensity (fermatNumber (sq k).1) (sq k).2 < ε * (1 / 2 : ℝ) ^ (k + 2) ∧
      3 * (fermatNumber (sq k).1 : ℝ) * Real.exp (-c k * (sq k).2) ≤ (1 / 3 : ℝ) ^ 21 :=
    by cases k with | zero => exact (hnx 0 0).2 | succ k => exact (hnx (k + 1) _).2
  exact ⟨fun k ↦ (sq k).1, fun k ↦ (sq k).2, strictMono_nat_of_lt_succ fun k ↦ (hnx (k + 1) _).1,
    fun k ↦ ⟨(h k).1, (h k).2.1⟩, fun k ↦ (h k).2.2.1,
    fun k u ↦ hp k _ _ (h k).1 (h k).2.1 (h k).2.2.2 u⟩

private lemma s4_uniPe {M : ℕ} (hM : 1 ≤ M) {f : Configuration}
    (hper : ∀ {u v} (b), u.1 % (M : ℤ) = v.1 % M → u.2 % (M : ℤ) = v.2 % M → f (u, b) = f (v, b))
    (cnt : ℕ) (hc : ∀ b, (Finset.univ.filter fun u : Fin M × Fin M ↦
      f ((u.1.1, u.2.1), b) = true).card = cnt) (e : Edge) (val : Bool) :
    s4_unif (Fin M × Fin M) {u | f (e.1 + ((u.1.1 : ℤ), (u.2.1 : ℤ)), e.2) = val} =
      ENNReal.ofReal ((if val then (cnt : ℝ) else (M * M : ℕ) - cnt) / (M : ℝ) ^ 2) := by
  classical
  have hsh : (Finset.univ.filter fun u : Fin M × Fin M ↦
      f (e.1 + ((u.1.1 : ℤ), (u.2.1 : ℤ)), e.2) = true).card = cnt := by
    refine (Finset.card_bij' (fun u _ ↦ s4_torus hM e.1 u)
      (fun v _ ↦ (s4_torus hM e.1).symm v) ?_ ?_
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)).trans (hc e.2)
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine (hper e.2 ?_ ?_).trans hu
      · change ((s4_finSh hM u.1 e.1.1).1 : ℤ) % M = (e.1.1 + u.1.1) % M
        rw [s4_finCo, Int.emod_emod, add_comm]
      · change ((s4_finSh hM u.2 e.1.2).1 : ℤ) % M = (e.1.2 + u.2.1) % M
        rw [s4_finCo, Int.emod_emod, add_comm]
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine (hper e.2 ?_ ?_).trans hv
      · change (e.1.1 + (s4_finSh hM v.1 (-e.1.1)).1) % M = _
        rw [s4_finCo, Int.add_emod_emod]; congr 1; ring
      · change (e.1.2 + (s4_finSh hM v.2 (-e.1.2)).1) % M = _
        rw [s4_finCo, Int.add_emod_emod]; congr 1; ring
  have hle : cnt ≤ M * M := hsh ▸ (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
  rw [s4_uniAp, Fintype.card_prod, Fintype.card_fin]
  have hcd : (Finset.univ.filter fun u : Fin M × Fin M ↦
      f (e.1 + ((u.1.1 : ℤ), (u.2.1 : ℤ)), e.2) = val).card = if val then cnt else M * M - cnt := by
    cases val
    · have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun u : Fin M × Fin M ↦ f (e.1 + ((u.1.1 : ℤ), (u.2.1 : ℤ)), e.2) = true
      simp only [Bool.not_eq_true, hsh, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] at this; simp; omega
    · simp [hsh]
  have hnn : (0 : ℝ) ≤ if val then (cnt : ℝ) else (M * M : ℕ) - cnt := by
    cases val
    · exact sub_nonneg.2 (Nat.cast_le.2 hle)
    · exact Nat.cast_nonneg cnt
  change ((M * M : ℕ) : ENNReal)⁻¹ * ((Finset.univ.filter fun u : Fin M × Fin M ↦
      f (e.1 + ((u.1.1 : ℤ), (u.2.1 : ℤ)), e.2) = val).card : ENNReal) = _
  rw [hcd, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), sq, ← Nat.cast_mul,
    ENNReal.ofReal_natCast (M * M)]
  congr 1; cases val
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, ← Nat.cast_sub hle,
      ENNReal.ofReal_natCast]
  · simp [ENNReal.ofReal_natCast]

private lemma s4_posDel :
    ∃ μ : Measure Configuration, IsProbabilityMeasure μ ∧ IsErgodicLaw μ ∧
      0 < μ {d | d (0, false) = true} ∧
      ∀ p : Set.Icc (0 : ℝ) 1, 1 / 2 < (p : ℝ) →
        ∀ᵐ ω ∂(μ.prod (bondLaw p)), ∃ v, (survivingCluster ω.1 ω.2 v).Infinite := by
  obtain ⟨a, W, ha, hW, hρb, hperc⟩ := s4_cascade (ε := 1 / 2) (by norm_num)
  let M (k : ℕ) := fermatNumber (a k)
  have hM (k) : 1 ≤ M k := by have := (hW k).1; have := (hW k).2; dsimp [M]; omega
  have hcop : Pairwise fun j k ↦ (M j).Coprime (M k) := fun _ _ h ↦
    fermatNumber_pairwise_coprime_and_coprime_four.1 (ha.injective.ne h)
  let ρ (k : ℕ) := highwayRetentionDensity (M k) (W k)
  obtain ⟨hηl, _, _, hηt⟩ := s4_infPrBo ρ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun k ↦ (highway_torus_edge_count_and_density (hW k).1 (hW k).2).2.1)
    (fun k ↦ s4_higDeLt (hW k).1 (hW k).2) hρb
  set η : ℝ := ⨅ N, ∏ k ∈ Finset.range N, (1 - ρ k)
  have := s4_tNuPr hM
  set P := Measure.infinitePi (s4_tNu M)
  let atk (x : ∀ k, Fin (M k) × Fin (M k)) (k : ℕ) : Vertex := ((x k).1.1, (x k).2.1)
  let okE (x : ∀ k, Fin (M k) × Fin (M k)) (k : ℕ) (e : Edge) : Prop :=
    isHighwayEdge (M k) (W k) (e.1 + atk x k, e.2) = false
  let Φ (x : ∀ k, Fin (M k) × Fin (M k)) (e : Edge) : Bool :=
    @ite _ (∀ k, okE x k e) (Classical.propDecidable _) true false
  let Ek (e : Edge) (k : ℕ) : Set (∀ k, Fin (M k) × Fin (M k)) := {x | okE x k e}
  have mEk (e k) : MeasurableSet (Ek e k) := by
    let g : Fin (M k) × Fin (M k) → Bool := fun u ↦
      isHighwayEdge (M k) (W k) (e.1 + ((u.1.1 : ℤ), (u.2.1 : ℤ)), e.2)
    exact measurableSet_eq_fun ((measurable_of_finite g).comp (measurable_pi_apply k))
      measurable_const
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun e ↦ measurable_to_countable' fun b ↦ by
    cases b
    · convert (MeasurableSet.iInter (mEk e)).compl using 1; ext x; simp [Φ, Ek]
    · convert MeasurableSet.iInter (mEk e) using 1; ext x; simp [Φ, Ek]
  have hΦeq (z x) : Φ (s4_tSh hM z x) = shift z (Φ x) := funext fun e ↦ by
    have hc : (∀ k, okE (s4_tSh hM z x) k e) ↔ ∀ k, okE x k (e.1 + z, e.2) :=
      forall_congr' fun k ↦ Iff.of_eq <| congrArg (· = false) <| s4_isHMo e.2
        (by
          change (e.1.1 + ((s4_finSh (hM k) (x k).1 z.1).1 : ℤ)) % M k =
            (e.1.1 + z.1 + (x k).1.1) % M k
          rw [s4_finCo, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_right_comm, add_assoc])
        (by
          change (e.1.2 + ((s4_finSh (hM k) (x k).2 z.2).1 : ℤ)) % M k =
            (e.1.2 + z.2 + (x k).2.1) % M k
          rw [s4_finCo, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_right_comm, add_assoc])
    by_cases h : ∀ k, okE x k (e.1 + z, e.2)
    · exact (if_pos (hc.2 h)).trans (if_pos h : shift z (Φ x) e = _).symm
    · exact (if_neg (mt hc.1 h)).trans (if_neg h : shift z (Φ x) e = _).symm
  let μ := P.map Φ
  obtain ⟨hμp, hμe⟩ := s4_tErg hM hcop hΦm hΦeq
  have hm0 : μ {d | d (0, false) = true} = ENNReal.ofReal η := by
    let e0 : Edge := (0, false)
    rw [Measure.map_apply hΦm (measurableSet_eq_fun (measurable_pi_apply e0) measurable_const),
      show Φ ⁻¹' {d | d e0 = true} = ⋂ N, ⋂ k ∈ Finset.range N, Ek e0 k by
        ext x; simp only [Φ, Ek, Set.mem_preimage, Set.mem_ofPred, Set.mem_iInter,
          Finset.mem_range]
        by_cases h : ∀ k, okE x k e0
        · exact ⟨fun _ _ k _ ↦ h k, fun _ ↦ if_pos h⟩
        · exact ⟨fun e ↦ False.elim (Bool.false_ne_true ((if_neg h).symm.trans e)),
            fun g ↦ False.elim (h fun k ↦ g (k + 1) k (Nat.lt_succ_self k))⟩]
    refine tendsto_nhds_unique (tendsto_measure_iInter_atTop
      (fun N ↦ ((Finset.range N).measurableSet_biInter fun k _ ↦ mEk e0 k).nullMeasurableSet)
      (fun _ _ h ↦ Set.biInter_mono (Finset.range_mono h) fun _ _ ↦ subset_rfl)
      ⟨0, measure_ne_top P _⟩) ?_
    have hPN (N) : P (⋂ k ∈ Finset.range N, Ek e0 k) =
        ENNReal.ofReal (∏ k ∈ Finset.range N, (1 - ρ k)) := by
      rw [s4_infIIOf _ (Finset.range N) (fun k ↦ {k}) _
          (fun _ _ _ _ h ↦ Finset.disjoint_singleton.2 h)
          (fun k _ ↦ ⟨mEk e0 k, fun _ _ h ↦ by dsimp [Ek, okE, atk]; rw [h k (by simp)]⟩),
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦ sub_nonneg.2 (s4_higDeLt (hW k).1 (hW k).2).le]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      let sk : Set (Fin (M k) × Fin (M k)) :=
        {u | isHighwayEdge (M k) (W k) (e0.1 + ((u.1.1 : ℤ), (u.2.1 : ℤ)), e0.2) = false}
      have hEk : P (Ek e0 k) = s4_tNu M k sk := s4_infSi (s4_tNu M) k (s := sk) .of_discrete
      rw [hEk, show s4_tNu M k sk = _ from s4_uniPe (hM k) (fun b a1 a2 ↦ s4_isHMo b a1 a2) _
          (highway_torus_edge_count_and_density (hW k).1 (hW k).2).1 e0 false,
        if_neg Bool.false_ne_true, sub_div, ← s4_higDeEq (hW k).1 (hW k).2,
        Nat.cast_mul, ← sq, div_self (by have := hM k; positivity)]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hηt).congr fun N ↦ (hPN N).symm
  have hsup (k) : ∀ᵐ d ∂μ, ∀ᵐ ω ∂(bondLaw (s4_pSeq k)), ∃ v, (survivingCluster d ω v).Infinite := by
    have := s4_bonIs (s4_pSeq k)
    have hm : MeasurableSet {d : Configuration | ∀ᵐ ω ∂(bondLaw (s4_pSeq k)),
        ∃ v, (survivingCluster d ω v).Infinite} := by
      rw [show {d : Configuration | ∀ᵐ ω ∂(bondLaw (s4_pSeq k)),
          ∃ v, (survivingCluster d ω v).Infinite} = (fun d ↦ bondLaw (s4_pSeq k)
          {ω | ∃ v, (survivingCluster d ω v).Infinite}) ⁻¹' {1} from
        Set.ext fun d ↦ prob_compl_eq_zero_iff (s4_meaExSu2 d)]
      exact (measurable_measure_prodMk_left s4_meaExSu) (measurableSet_singleton 1)
    exact (ae_map_iff hΦm.aemeasurable hm).2 <| ae_of_all P fun x ↦
      (hperc k (atk x k)).mono fun ω ⟨v, hv⟩ ↦
        ⟨v, hv.mono fun _ ↦ s4_rtgMo fun _ _ ⟨e, o, c, q⟩ ↦ ⟨e, o, if_neg fun hk ↦ by
          have : isHighwayEdge (M k) (W k) (e.1 + atk x k, e.2) = true := by
            exact Eq.mp (Bool.not_eq_false' _) c
          exact Bool.false_ne_true ((hk k).symm.trans this), q⟩⟩
  exact ⟨μ, hμp, hμe, by rw [hm0]; exact ENNReal.ofReal_pos.2 (by linarith), s4_zerShAn hsup⟩

theorem not_near_critical_deletion_conjecture :
    ¬ (∀ μ : Measure Configuration, IsProbabilityMeasure μ → IsErgodicLaw μ →
      (∃ vertical : Bool, 0 < μ {d | d (0, vertical) = true}) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ p : Set.Icc (0 : ℝ) 1, 1 / 2 < (p : ℝ) → (p : ℝ) < 1 / 2 + ε →
          ∀ᵐ ω ∂(μ.prod (bondLaw p)), ∀ v : Vertex,
            {w | Relation.ReflTransGen (survives ω.1 ω.2) v w}.Finite) := by
  intro H
  obtain ⟨μ, hp, he, hm, hz⟩ := s4_posDel
  obtain ⟨ε, hε, hfin⟩ := H μ hp he ⟨false, hm⟩
  let p : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / 2 + min (ε / 2) (1 / 4), by positivity, by linarith [min_le_right (ε / 2) (1 / 4)]⟩
  have : IsProbabilityMeasure (bondLaw p) := by unfold bondLaw; infer_instance
  have hmp : 0 < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
  obtain ⟨_, ⟨v, hv⟩, hf⟩ := ((hz p (by dsimp [p]; linarith)).and (hfin p
    (by dsimp [p]; linarith) (by dsimp [p]; linarith [min_le_left (ε / 2) (1 / 4)]))).exists
  exact hv (hf v)
end Mathoverflow334203

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334203.main) :=
  Mathoverflow334203.not_near_critical_deletion_conjecture
