import OMAStatements.S_arxiv_2403_12708

namespace OMA.P_arxiv_2403_12708

open OMA.S_arxiv_2403_12708
open scoped unitInterval
open Set Filter

noncomputable section

def minNorm : TNorm where
  op := min
  cont := continuous_fst.min continuous_snd
  assoc := min_assoc
  comm := min_comm
  mono := fun _ _ _ h => min_le_min h le_rfl
  unit := fun _ => min_eq_left unitInterval.le_one'

def dirac {X : Type} [TopologicalSpace X] (x : X) : Measures minNorm X :=
  ⟨fun f => f x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def addAtom {X : Type} [TopologicalSpace X] (a : I) (x : X)
    (m : Measures minNorm X) : Measures minNorm X := by
  refine ⟨fun f => max (min a (f x)) (m.val f), ?_, ?_, ?_⟩
  · change max (min a 1) (m.val (ContinuousMap.const X 1)) = 1
    rw [m.property.1, max_eq_right (le_trans (min_le_left _ _) unitInterval.le_one')]
  · intro b f
    have hm := m.property.2.1 b f
    change m.val (scale minNorm b f) = min b (m.val f) at hm
    change max (min a (min b (f x))) (m.val (scale minNorm b f)) =
      min b (max (min a (f x)) (m.val f))
    rw [hm]
    exact (congrArg (fun z => z ⊔ (b ⊓ m.val f)) (inf_left_comm a b (f x))).trans
      (inf_sup_left b (a ⊓ f x) (m.val f)).symm
  · intro f g
    change max (min a (max (f x) (g x))) (m.val (joinMap f g)) =
      max (max (min a (f x)) (m.val f)) (max (min a (g x)) (m.val g))
    rw [m.property.2.2 f g]
    change (a ⊓ (f x ⊔ g x)) ⊔ (m.val f ⊔ m.val g) =
      (a ⊓ f x ⊔ m.val f) ⊔ (a ⊓ g x ⊔ m.val g)
    rw [inf_sup_left, sup_sup_sup_comm]

local instance threeTopology : TopologicalSpace (Fin 3) := ⊥
local instance threeDiscrete : DiscreteTopology (Fin 3) := ⟨rfl⟩

abbrev M := Measures minNorm (Fin 3)

def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

lemma zero_lt_half : (0 : I) < half := by
  change (0 : ℝ) < 1 / 2
  norm_num

def pointProbe (i : Fin 3) : C(Fin 3, I) :=
  ⟨fun j => if j = i then 1 else 0, continuous_of_discreteTopology⟩

def p : C(M, I) := coordinate _ (pointProbe 0)
def q : C(M, I) := coordinate _ (pointProbe 1)

def first : M := addAtom 1 0 (dirac 1)
def third : M := dirac 2

def curve (a : I) : M := addAtom a 0 (addAtom half 1 third)

lemma continuous_curve : Continuous curve := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro f
  change Continuous (fun a : I => max (min a (f 0)) (max (min half (f 1)) (f 2)))
  exact (continuous_id.min continuous_const).max continuous_const

def witness : Measures minNorm M := addAtom half first (dirac third)

/- This function is zero on the two atoms of the witness. It controls any
difference between the two coordinate probes after truncation at one half. -/
def test : C(M, I) :=
  ⟨fun x => min (max (p x) (q x)) (unitInterval.symm (min (p x) (q x))),
    (p.continuous.max q.continuous).min
      (unitInterval.continuous_symm.comp (p.continuous.min q.continuous))⟩

lemma test_first : test first = 0 := by
  have hp : p first = 1 := by
    change max (min (1 : I) (if (0 : Fin 3) = 0 then 1 else 0))
      (if (1 : Fin 3) = 0 then 1 else 0) = 1
    simp
  have hq : q first = 1 := by
    change max (min (1 : I) (if (0 : Fin 3) = 1 then 1 else 0))
      (if (1 : Fin 3) = 1 then 1 else 0) = 1
    simp
  change min (max (p first) (q first)) (unitInterval.symm (min (p first) (q first))) = 0
  rw [hp, hq, max_self, min_self, unitInterval.symm_one, min_eq_right unitInterval.le_one']

lemma test_third : test third = 0 := by
  have hp : p third = 0 := by
    change (if (2 : Fin 3) = 0 then (1 : I) else 0) = 0
    simp
  have hq : q third = 0 := by
    change (if (2 : Fin 3) = 1 then (1 : I) else 0) = 0
    simp
  change min (max (p third) (q third)) (unitInterval.symm (min (p third) (q third))) = 0
  rw [hp, hq, max_self, min_self, unitInterval.symm_zero, min_eq_left unitInterval.le_one']

lemma truncated_join :
    joinMap (scale minNorm half p) test = joinMap (scale minNorm half q) test := by
  apply ContinuousMap.ext
  intro x
  change max (min half (p x)) (test x) = max (min half (q x)) (test x)
  by_cases h : min (p x) (q x) ≤ half
  · have hs : half ≤ unitInterval.symm (min (p x) (q x)) :=
      (unitInterval.half_le_symm_iff _).2 h
    have hp : min half (p x) ≤ test x :=
      le_min (le_trans (min_le_right _ _) (le_max_left _ _))
        (le_trans (min_le_left _ _) hs)
    have hq : min half (q x) ≤ test x :=
      le_min (le_trans (min_le_right _ _) (le_max_right _ _))
        (le_trans (min_le_left _ _) hs)
    rw [max_eq_right hp, max_eq_right hq]
  · have hl := le_of_lt (lt_of_not_ge h)
    rw [min_eq_left (le_trans hl (min_le_left _ _)),
      min_eq_left (le_trans hl (min_le_right _ _))]

lemma curve_probes (a : I) : p (curve a) = a ∧ q (curve a) = half := by
  constructor
  · change max (min a (if (0 : Fin 3) = 0 then 1 else 0))
      (max (min half (if (1 : Fin 3) = 0 then 1 else 0))
        (if (2 : Fin 3) = 0 then 1 else 0)) = a
    simp [min_eq_left unitInterval.le_one']
  · change max (min a (if (0 : Fin 3) = 1 then 1 else 0))
      (max (min half (if (1 : Fin 3) = 1 then 1 else 0))
        (if (2 : Fin 3) = 1 then 1 else 0)) = half
    simp [min_eq_left unitInterval.le_one']

lemma barycenter_not_open : ¬ OpenBarycenter minNorm (measureSet minNorm (Fin 3)) := by
  rintro ⟨b, hb, hopen⟩
  let V : Set (Measures minNorm M) := {m | m.val test < half}
  have hV : IsOpen V :=
    isOpen_lt ((continuous_apply test).comp continuous_subtype_val) continuous_const
  have hw : witness ∈ V := by
    change max (min half (test first)) (test third) < half
    rw [test_first, test_third, min_eq_right unitInterval.nonneg', max_self]
    exact zero_lt_half
  have hb_witness : b witness = curve half := by
    apply Subtype.ext
    funext f
    rw [hb]
    change max (min half (max (min 1 (f 0)) (f 1))) (f 2) =
      max (min half (f 0)) (max (min half (f 1)) (f 2))
    rw [min_eq_right unitInterval.le_one']
    rw [inf_sup_left, sup_assoc]
  have hpre : IsOpen (curve ⁻¹' (b '' V)) := (hopen V hV).preimage continuous_curve
  have hmem : half ∈ curve ⁻¹' (b '' V) := ⟨witness, hw, hb_witness⟩
  haveI : Filter.NeBot (nhdsWithin half (Iio half)) :=
    nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_half⟩
  have hevent : ∀ᶠ a in nhds half, a ∈ curve ⁻¹' (b '' V) := hpre.mem_nhds hmem
  obtain ⟨a, ha, hm⟩ := Filter.Eventually.exists_lt hevent
  obtain ⟨m, hmV, hma⟩ := hm
  have hp : m.val p = a := by
    change m.val (coordinate _ (pointProbe 0)) = a
    rw [← hb, hma]
    exact (curve_probes a).1
  have hq : m.val q = half := by
    change m.val (coordinate _ (pointProbe 1)) = half
    rw [← hb, hma]
    exact (curve_probes a).2
  have heq := congrArg m.val truncated_join
  rw [m.property.2.2, m.property.2.2, m.property.2.1, m.property.2.1, hp, hq] at heq
  change max (min half a) (m.val test) = max (min half half) (m.val test) at heq
  change m.val test < half at hmV
  rw [min_eq_right ha.le, min_self, max_eq_left hmV.le] at heq
  exact (max_lt ha hmV).ne heq

end

end OMA.P_arxiv_2403_12708

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_12708.main) := by
  open OMA.P_arxiv_2403_12708 in
  intro h
  letI := threeTopology
  letI := threeDiscrete
  exact barycenter_not_open (h.2 minNorm (Fin 3))
