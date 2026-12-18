import OMAStatements.S_mo_131698

/-!
# Topology of Asymmetric Symmetric Products

Original Lean counterexample by @jacklarmer, Left to Solve #173323 (Apache-2.0).
Source: https://github.com/lefttosolve2/open-math-agents/pull/173323
Shortened by @science-prince. Compared with @HamsaOmar-dev's #249160.
Question by Sean Lawton: https://mathoverflow.net/questions/131698

The two closed semicircles of ℝ / 4ℤ give a loop in the orbit space. Addition sends
it to a path whose lift runs from 2 to 6. For the CW structure, openness of the
covering projection gives continuity of the inverse charts directly.
-/

namespace OMA.P_mo_131698

open Topology Set Metric OMA.S_mo_131698

noncomputable section

instance : Fact ((4 : ℝ) > 0) := ⟨by norm_num⟩

abbrev T := AddCircle (4 : ℝ)
def q (x : ℝ) : T := (x : AddCircle (4 : ℝ))
lemma cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (4 : ℝ)

lemma inj (a : ℝ) : InjOn q (Ico a (a + 4)) :=
  fun _ hx _ hy => (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp

def off (i : Fin 2) : ℝ := 2 * (i : ℕ)

lemma endpoint (i : Fin 2) : q (off i + 2) = q (off (Equiv.swap 0 1 i)) := by
  have h : q 4 = q 0 := AddCircle.coe_period 4
  fin_cases i <;> norm_num [off, h]

lemma norm1 (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  have e : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Fin.fin_one_eq_zero i]
  exact (congrArg (‖·‖) e).symm.trans (by rw [pi_norm_const, Real.norm_eq_abs])

lemma inside (v : Fin 1 → ℝ) : v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ -1 < v 0 ∧ v 0 < 1 := by
  rw [mem_ball_zero_iff, norm1, abs_lt]

/-- Each edge translates the coordinate by the midpoint of the arc, then projects. -/
def edge (i : Fin 2) (v : Fin 1 → ℝ) : T := q (off i + 1 + v 0)

lemma edge_inj (i : Fin 2) : InjOn (edge i) (ball 0 1) := by
  intro v hv w hw h
  rw [inside] at hv hw
  have e : off i + 1 + v 0 = off i + 1 + w 0 :=
    inj (off i) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  funext j
  rw [Fin.fin_one_eq_zero j, add_left_cancel e]

abbrev Cell (n : ℕ) := {_i : Fin 2 // n < 2}

def chart : (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) T
  | 0, i => PartialEquiv.single 0 (q (off i.1))
  | 1, i => (edge_inj i.1).toPartialEquiv _ _
  | _ + 2, i => absurd i.2 (by omega)

def interval (n : ℕ) (i : Fin 2) : Set ℝ :=
  if n = 0 then {off i} else Ioo (off i) (off i + 2)

lemma cells : ∀ (n : ℕ) (i : Cell n), chart n i '' ball 0 1 = q '' interval n i.1
  | 0, i => by
    change (fun _ => q (off i.1)) '' ball (0 : Fin 0 → ℝ) 1 = q '' {off i.1}
    rw [image_singleton, (nonempty_ball.2 one_pos).image_const]
  | 1, i => by
    change edge i.1 '' ball 0 1 = q '' Ioo (off i.1) (off i.1 + 2)
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [inside] at hv
      exact ⟨off i.1 + 1 + v 0, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨y, ⟨a, b⟩, rfl⟩
      exact ⟨fun _ => y - (off i.1 + 1), (inside _).2 ⟨by linarith, by linarith⟩,
        by simp [edge]⟩
  | _ + 2, i => absurd i.2 (by omega)

lemma bounds (n : ℕ) (i : Fin 2) : interval n i ⊆ Ico 0 (0 + 4) := by
  intro x hx
  unfold interval at hx
  split_ifs at hx <;> fin_cases i <;> norm_num [off] at hx <;> constructor <;> linarith

lemma separated : (univ : Set (Σ n, Cell n)).PairwiseDisjoint
    (fun ni => chart ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, ⟨i, hn⟩⟩ - ⟨m, ⟨j, hm⟩⟩ - h
  change Disjoint (chart n ⟨i, hn⟩ '' ball 0 1) (chart m ⟨j, hm⟩ '' ball 0 1)
  rw [cells, cells]
  apply disjoint_image_image
  intro x hx y hy e
  obtain rfl := inj 0 (bounds n i hx) (bounds m j hy) e
  change x ∈ interval n i at hx
  change x ∈ interval m j at hy
  obtain ⟨rfl, rfl⟩ : n = m ∧ i = j := by
    fin_cases i <;> fin_cases j <;> unfold interval at hx hy <;> split_ifs at hx hy <;>
      norm_num [off] at hx hy ⊢ <;> first | omega | linarith
  exact h rfl

lemma vertex (j : Fin 2) : q (off j) ∈ chart 0 ⟨j, by decide⟩ '' ball 0 1 :=
  ⟨0, mem_ball_self one_pos, rfl⟩

instance cw : CWComplex (univ : Set T) := by
  refine CWComplex.mkFinite _ Cell chart (Filter.eventually_atTop.2
    ⟨2, fun n hn => ⟨fun i => absurd i.2 (by omega)⟩⟩) (fun _ => inferInstance)
    ?_ ?_ ?_ separated ?_ ?_
  · rintro (_|_|n) i
    · change ({0} : Set (Fin 0 → ℝ)) = ball 0 1
      ext v
      simp [Subsingleton.elim v 0]
    · rfl
    · exact absurd i.2 (by omega)
  · rintro (_|_|n) i
    · exact continuousOn_const
    · change ContinuousOn (edge i.1) _
      exact (cov.continuous.comp (by fun_prop)).continuousOn
    · exact absurd i.2 (by omega)
  · rintro (_|_|n) i
    · exact continuousOn_const
    · have h : IsOpenMap (edge i.1) := cov.isOpenMap.comp
        ((isOpenMap_add_left (off i.1 + 1)).comp (isOpenMap_eval 0))
      exact (h.domRestrict isOpen_ball).continuousOn_image_of_leftInvOn (chart 1 i).leftInvOn
    · exact absurd i.2 (by omega)
  · rintro (_|_|n) i v hv
    · rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv
      exact absurd hv zero_ne_one
    · have point (j : Fin 2) : q (off j) ∈ ⋃ (m < 1) (k : Cell m), chart m k '' closedBall 0 1 := by
        simp only [mem_iUnion]
        exact ⟨0, one_pos, ⟨j, by decide⟩, image_mono ball_subset_closedBall (vertex j)⟩
      change q (off i.1 + 1 + v 0) ∈ _
      rw [mem_sphere_zero_iff_norm, norm1] at hv
      rcases abs_cases (v 0) with h | h
      · rw [show off i.1 + 1 + v 0 = off i.1 + 2 by linarith, endpoint]
        exact point _
      · rw [show off i.1 + 1 + v 0 = off i.1 by linarith]
        exact point _
    · exact absurd i.2 (by omega)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, ⟨a,b⟩, rfl⟩ : ∃ y ∈ Ico (0 : ℝ) (0 + 4), q y = x :=
      ⟨_, (AddCircle.equivIco 4 0 x).2, AddCircle.coe_equivIco⟩
    simp only [mem_iUnion]
    have cover (i : Fin 2) (l : off i ≤ y) (u : y ≤ off i + 2) :
        q y ∈ chart 1 ⟨i, by decide⟩ '' closedBall 0 1 := by
      change q y ∈ edge i '' closedBall 0 1
      refine ⟨fun _ => y - (off i + 1), ?_, by simp [edge]⟩
      rw [mem_closedBall_zero_iff, norm1, abs_le]
      constructor <;> linarith
    rcases le_or_gt y 2 with h | h
    · exact ⟨1, _, cover 0 (by simpa [off] using a) (by simpa [off] using h)⟩
    · exact ⟨1, _, cover 1 (by simp [off]; linarith) (by norm_num [off]; linarith)⟩

/-- Both vertices and one open edge form the corresponding closed semicircle. -/
def arc (i : Fin 2) : CWComplex.Subcomplex (univ : Set T) where
  carrier := q '' Icc (off i) (off i + 2)
  I n := {j : Cell n | n = 0 ∨ j.1 = i}
  closed' := (isCompact_Icc.image cov.continuous).isClosed
  union' := by
    rw [empty_union]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, ⟨j, hj⟩, hx⟩
      change x ∈ chart n j '' ball 0 1 at hx
      rw [cells] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      change n = 0 ∨ j.1 = i at hj
      unfold interval at hy
      split_ifs at hy with hn
      · rw [show y = off j.1 from hy]
        have : j.1 = i ∨ j.1 = Equiv.swap 0 1 i := by
          generalize j.1 = k
          fin_cases k <;> fin_cases i <;> decide
        rcases this with h | h
        · rw [h]
          exact ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
        · rw [h, ← endpoint]
          exact ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩
      · rw [hj.resolve_left hn] at hy
        exact ⟨y, Ioo_subset_Icc_self hy, rfl⟩
    · rintro ⟨y, ⟨a,b⟩, rfl⟩
      rcases a.eq_or_lt with e | l
      · rw [← e]
        exact ⟨0, ⟨⟨i, by decide⟩, Or.inl rfl⟩, vertex i⟩
      rcases b.eq_or_lt with e | u
      · rw [e, endpoint]
        exact ⟨0, ⟨⟨_, by decide⟩, Or.inl rfl⟩, vertex _⟩
      · refine ⟨1, ⟨⟨i, by decide⟩, Or.inr rfl⟩, ?_⟩
        change q y ∈ chart 1 ⟨i, by decide⟩ '' ball 0 1
        rw [cells]
        exact ⟨y, show y ∈ Ioo (off i) (off i + 2) from ⟨l, u⟩, rfl⟩

abbrev E (i : Fin 2) : Set T := arc i

lemma sc (i : Fin 2) : IsSimplyConnected (E i) := by
  have h : InjOn q (Icc (off i) (off i + 2)) :=
    (inj (off i)).mono (Icc_subset_Ico_right (by linarith))
  have hc : Continuous (Equiv.Set.imageOfInjOn q _ h) :=
    (cov.continuous.comp continuous_subtype_val).subtype_mk _
  have : ContractibleSpace (Icc (off i) (off i + 2)) :=
    (convex_Icc _ _).contractibleSpace ⟨off i, le_rfl, by linarith⟩
  exact hc.homeoOfEquivCompactToT2.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance

abbrev Q := Quotient (permSetoid E)

def total : Q → T := Quotient.lift (fun y : saturation E => ∑ i, y.1 i) (by
  rintro y z ⟨σ, h⟩
  exact (Equiv.sum_comp σ y.1).symm.trans (Finset.sum_congr rfl fun i _ => (h i).symm))

lemma total_cont : Continuous total :=
  Continuous.quotient_lift (by fun_prop) _

/-- Moving along each edge simultaneously swaps the endpoints. -/
def pair (t : unitInterval) : saturation E :=
  ⟨fun i => q (off i + 2 * t), 1, fun i =>
    ⟨off i + 2 * t, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩⟩

def loop : Path (⟦pair 0⟧ : Q) ⟦pair 0⟧ where
  toFun t := ⟦pair t⟧
  continuous_toFun := continuous_quotient_mk'.comp (Continuous.subtype_mk
    (continuous_pi fun i => cov.continuous.comp (by fun_prop)) _)
  source' := rfl
  target' := by
    refine Quotient.sound ⟨Equiv.swap 0 1, fun i => ?_⟩
    change q (off i + 2 * (0 : ℝ)) = q (off (Equiv.swap 0 1 i) + 2 * (1 : ℝ))
    simp [endpoint]

lemma winding (t : unitInterval) : total (loop t) = q (4 * t + 2) := by
  change (∑ i : Fin 2, q (off i + 2 * t)) = _
  rw [Fin.sum_univ_two]
  change q (off 0 + 2 * t + (off 1 + 2 * t)) = _
  congr 1
  norm_num [off]
  ring

lemma notSC : ¬ SimplyConnectedSpace Q := by
  intro h
  have hom := (SimplyConnectedSpace.paths_homotopic loop (Path.refl _)).map ⟨total, total_cont⟩
  have h₀ : total (loop 0) = q 2 := by rw [winding]; norm_num
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hom 2 h₀ h₀
  have lift : (⟨fun t : unitInterval => 4 * (t : ℝ) + 2, by fun_prop⟩ : C(unitInterval, ℝ)) =
      cov.liftPath (loop.map total_cont).toContinuousMap 2 h₀ :=
    (cov.eq_liftPath_iff' h₀).mpr ⟨funext fun t => (winding t).symm, by simp⟩
  have c : cov.liftPath ((Path.refl (⟦pair 0⟧ : Q)).map total_cont).toContinuousMap 2 h₀ =
      ContinuousMap.const unitInterval (2 : ℝ) := cov.liftPath_const h₀
  rw [← lift, c] at key
  norm_num at key

end
end OMA.P_mo_131698

open OMA.P_mo_131698 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131698.main) := by
  intro h
  exact notSC (h T 2 arc sc)
