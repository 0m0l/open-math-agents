import OMAStatements.S_mo_137614
import Mathlib

namespace OMA.D137614
open Set Metric Topology

theorem exists_inj_seq {α : Type*} (T : ℕ → Set α) (hT : ∀ k, (T k).Infinite) :
    ∃ c : ℕ → α, Function.Injective c ∧ ∀ k, c k ∈ T k := by
  classical
  let pick : ℕ → List α → α := fun k l => Classical.choose ((hT k).exists_notMem_finset l.toFinset)
  have hpick : ∀ k l, pick k l ∈ T k ∧ pick k l ∉ l.toFinset := fun k l =>
    Classical.choose_spec ((hT k).exists_notMem_finset l.toFinset)
  let L : ℕ → List α := fun k => Nat.rec [] (fun k l => l ++ [pick k l]) k
  have hL : ∀ k, L (k + 1) = L k ++ [pick k (L k)] := fun k => rfl
  have hmem : ∀ j k, j < k → pick j (L j) ∈ L k := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [hL]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
      · exact List.mem_append_left _ (ih h)
      · subst h; exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨fun k => pick k (L k), ?_, fun k => (hpick k (L k)).1⟩
  intro j k hjk
  simp only at hjk
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hmem j k h
    rw [hjk] at this
    exact (hpick k (L k)).2 (List.mem_toFinset.mpr this)
  · have := hmem k j h
    rw [← hjk] at this
    exact (hpick j (L j)).2 (List.mem_toFinset.mpr this)

section CW
open Topology.RelCWComplex Topology.CWComplex
variable {P : Type*} [MetricSpace P] [Topology.CWComplex (univ : Set P)]

abbrev Cl (P : Type*) [MetricSpace P] [Topology.CWComplex (univ : Set P)] :=
  Σ n, Topology.RelCWComplex.cell (univ : Set P) n

theorem closedCell_sub (σ : Cl P) : ∃ F : Finset (Cl P),
    closedCell (C := (univ : Set P)) σ.1 σ.2 ⊆ ⋃ τ ∈ F, openCell (C := (univ : Set P)) τ.1 τ.2 := by
  classical
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set P)) σ.1 σ.2
  refine ⟨insert σ ((Finset.range σ.1).biUnion fun m => (I m).map ⟨Sigma.mk m, sigma_mk_injective⟩), ?_⟩
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
  intro z hz
  rcases hz with hz | hz
  · have := hI hz
    simp only [mem_iUnion] at this
    obtain ⟨m, hm, j, hj, hz'⟩ := this
    simp only [mem_iUnion]
    refine ⟨⟨m, j⟩, ?_, hz'⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact Or.inr ⟨m, hm, j, hj, rfl⟩
  · simp only [mem_iUnion]
    exact ⟨σ, Finset.mem_insert_self _ _, hz⟩

theorem isClosed_of_sparse (S : Set P)
    (hS : ∀ τ : Cl P, (S ∩ openCell (C := (univ : Set P)) τ.1 τ.2).Subsingleton) : IsClosed S := by
  rw [CWComplex.closed (univ : Set P) S (subset_univ _)]
  intro n j
  obtain ⟨F, hF⟩ := closedCell_sub (⟨n, j⟩ : Cl P)
  apply Set.Finite.isClosed
  apply Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet F)
    (fun τ _ => (hS τ).finite))
  intro z hz
  have := hF hz.2
  simp only [mem_iUnion] at this
  obtain ⟨τ, hτ, hz'⟩ := this
  simp only [mem_iUnion]
  exact ⟨τ, hτ, hz.1, hz'⟩

theorem mem_some_openCell (z : P) : ∃ τ : Cl P, z ∈ openCell (C := (univ : Set P)) τ.1 τ.2 := by
  have h := CWComplex.iUnion_openCell_eq_complex (C := (univ : Set P))
  have hz : z ∈ ⋃ (n : ℕ) (j : Topology.RelCWComplex.cell (univ : Set P) n),
      openCell (C := (univ : Set P)) n j := by rw [h]; trivial
  simp only [mem_iUnion] at hz
  obtain ⟨n, j, h⟩ := hz
  exact ⟨⟨n, j⟩, h⟩

theorem cell_eq_of_mem {τ σ : Cl P} {z : P} (h1 : z ∈ openCell (C := (univ : Set P)) τ.1 τ.2)
    (h2 : z ∈ openCell (C := (univ : Set P)) σ.1 σ.2) : τ = σ := by
  have := RelCWComplex.eq_of_not_disjoint_openCell (C := (univ : Set P)) (n := τ.1) (j := τ.2)
    (m := σ.1) (i := σ.2) (Set.not_disjoint_iff.mpr ⟨z, h1, h2⟩)
  exact this

theorem locally_finite (x : P) : ∃ ε > 0,
    {τ : Cl P | (openCell (C := (univ : Set P)) τ.1 τ.2 ∩ ball x ε).Nonempty}.Finite := by
  by_contra hcon
  push Not at hcon
  have hinf : ∀ k : ℕ, {τ : Cl P | (openCell (C := (univ : Set P)) τ.1 τ.2 ∩
      ball x (1 / ((k : ℝ) + 1))).Nonempty}.Infinite := fun k =>
    Set.not_finite.mp (hcon _ (by positivity))
  obtain ⟨c, hcinj, hc⟩ := exists_inj_seq _ hinf
  choose y hy using hc
  set S := {z | ∃ k, y k = z ∧ z ≠ x} with hSdef
  have hsparse : ∀ τ : Cl P, (S ∩ openCell (C := (univ : Set P)) τ.1 τ.2).Subsingleton := by
    rintro τ a ⟨⟨k, rfl, -⟩, ha⟩ b ⟨⟨l, rfl, -⟩, hb⟩
    have e1 := cell_eq_of_mem (hy k).1 ha
    have e2 := cell_eq_of_mem (hy l).1 hb
    rw [hcinj (e1.trans e2.symm)]
  have hclosed := isClosed_of_sparse S hsparse
  have hxS : x ∉ S := by rintro ⟨k, -, hk⟩; exact hk rfl
  apply hxS
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hmono : ∀ m, k ≤ m → dist x (y m) < ε := by
    intro m hm
    have h1 := (hy m).2
    rw [mem_ball] at h1
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hm 1
    rw [dist_comm]; linarith
  by_cases hk1 : y k = x
  · by_cases hk2 : y (k + 1) = x
    · exfalso
      have h1 : x ∈ openCell (C := (univ : Set P)) (c k).1 (c k).2 := hk1 ▸ (hy k).1
      have h2 : x ∈ openCell (C := (univ : Set P)) (c (k + 1)).1 (c (k + 1)).2 := hk2 ▸ (hy (k + 1)).1
      have := hcinj (cell_eq_of_mem h1 h2)
      omega
    · exact ⟨y (k + 1), ⟨k + 1, rfl, hk2⟩, hmono _ (by omega)⟩
  · exact ⟨y k, ⟨k, rfl, hk1⟩, hmono _ le_rfl⟩

theorem compact_nbhd (x : P) : ∃ ε > 0, IsCompact (closedBall x ε) := by
  obtain ⟨ε, hε, hfin⟩ := locally_finite x
  refine ⟨ε / 2, by positivity, ?_⟩
  have hK : IsCompact (⋃ τ ∈ hfin.toFinset, closedCell (C := (univ : Set P)) τ.1 τ.2) :=
    (hfin.toFinset).isCompact_biUnion (fun τ _ => RelCWComplex.isCompact_closedCell)
  apply hK.of_isClosed_subset isClosed_closedBall
  intro z hz
  obtain ⟨τ, hτ⟩ := mem_some_openCell z
  simp only [mem_iUnion]
  refine ⟨τ, ?_, RelCWComplex.openCell_subset_closedCell _ _ hτ⟩
  rw [Set.Finite.mem_toFinset]
  refine ⟨z, hτ, ?_⟩
  rw [mem_ball]
  rw [mem_closedBall] at hz
  linarith

end CW
end OMA.D137614
namespace OMA.D137614
open Set Metric Topology

universe u v

abbrev Y0 := ↥(closedBall (0 : Fin 1 → ℝ) 1)

def clampV (v : Fin 1 → ℝ) : Fin 1 → ℝ := fun i => max (-1) (min 1 (v i))

theorem clampV_cont : Continuous clampV :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem clampV_mem (v : Fin 1 → ℝ) : clampV v ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le, clampV]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampV_of_mem {v : Fin 1 → ℝ} (hv : v ∈ closedBall (0 : Fin 1 → ℝ) 1) : clampV v = v := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hv
  funext i
  have h := hv i
  rw [Real.norm_eq_abs, abs_le] at h
  rw [clampV, min_eq_right h.2, max_eq_right h.1]

abbrev Yu := ULift.{v} Y0

def toY (v : Fin 1 → ℝ) : Yu.{v} := ⟨⟨clampV v, clampV_mem v⟩⟩

theorem toY_cont : Continuous toY.{v} :=
  continuous_uliftUp.comp (clampV_cont.subtype_mk _)

def endpt (b : Bool) : Yu.{v} := ⟨⟨fun _ => if b then 1 else -1, by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; split_ifs <;> simp⟩⟩

def cellY : ℕ → Type v
  | 0 => ULift.{v} Bool
  | 1 => PUnit.{v + 1}
  | _ + 2 => PEmpty.{v + 1}

def pt0Map {Z : Type*} (z : Z) : PartialEquiv (Fin 0 → ℝ) Z where
  toFun _ := z
  invFun _ := 0
  source := ball 0 1
  target := {z}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hy := (mem_singleton_iff.mp hy).symm

def segMap : PartialEquiv (Fin 1 → ℝ) Yu.{v} where
  toFun := toY
  invFun y := y.down.val
  source := ball 0 1
  target := {y | y.down.val ∈ ball (0 : Fin 1 → ℝ) 1}
  map_source' v hv := by
    show clampV v ∈ ball (0 : Fin 1 → ℝ) 1
    rw [clampV_of_mem (ball_subset_closedBall hv)]; exact hv
  map_target' y hy := hy
  left_inv' v hv := clampV_of_mem (ball_subset_closedBall hv)
  right_inv' y _ := by
    apply ULift.ext; apply Subtype.ext
    exact clampV_of_mem y.down.2

def mapY : (n : ℕ) → cellY.{v} n → PartialEquiv (Fin n → ℝ) Yu.{v}
  | 0, b => pt0Map (endpt (ULift.down b))
  | 1, _ => segMap
  | _ + 2, e => PEmpty.elim e

end OMA.D137614
namespace OMA.D137614
open Set Metric Topology

universe u v

theorem endpt_norm (b : Bool) : ‖((endpt.{v} b).down : Fin 1 → ℝ)‖ = 1 := by
  have : ((endpt.{v} b).down : Fin 1 → ℝ) = fun _ => if b then 1 else -1 := rfl
  rw [this, pi_norm_const]
  split_ifs <;> simp

theorem endpt_inj : endpt.{v} true ≠ endpt.{v} false := by
  intro h
  have := congrArg (fun y : Yu.{v} => (y.down : Fin 1 → ℝ) 0) h
  simp [endpt] at this
  norm_num at this

theorem endpt_injective : Function.Injective endpt.{v} := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd h.symm endpt_inj
  · exact absurd h endpt_inj
  · rfl

theorem img0 (b : Bool) : (pt0Map (endpt.{v} b)) '' ball (0 : Fin 0 → ℝ) 1 = {endpt.{v} b} := by
  ext y
  simp only [mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; exact ⟨0, mem_ball_self one_pos, rfl⟩

theorem img1 : (segMap.{v}) '' ball (0 : Fin 1 → ℝ) 1 ⊆ {y | y.down.val ∈ ball (0 : Fin 1 → ℝ) 1} :=
  fun _ ⟨v, hv, h⟩ => h ▸ segMap.map_source' hv

theorem endpt_not_mem (b : Bool) : endpt.{v} b ∉ {y : Yu.{v} | y.down.val ∈ ball (0 : Fin 1 → ℝ) 1} := by
  intro h
  simp only [mem_setOf_eq, mem_ball, dist_zero_right] at h
  rw [endpt_norm] at h
  exact lt_irrefl _ h

theorem cellY_empty : ∀ᶠ n in Filter.atTop, IsEmpty (cellY.{v} n) := by
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show IsEmpty PEmpty
  infer_instance

theorem cellY_finite : ∀ n, Finite (cellY.{v} n)
  | 0 => show Finite (ULift Bool) from inferInstance
  | 1 => show Finite PUnit from inferInstance
  | _ + 2 => show Finite PEmpty from inferInstance

theorem mapY_source : ∀ n (i : cellY.{v} n), (mapY n i).source = ball 0 1
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, e => PEmpty.elim e

theorem mapY_cont : ∀ n (i : cellY.{v} n), ContinuousOn (mapY n i) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, _ => toY_cont.continuousOn
  | _ + 2, e => PEmpty.elim e

theorem mapY_cont_symm : ∀ n (i : cellY.{v} n), ContinuousOn (mapY n i).symm (mapY n i).target
  | 0, _ => continuousOn_const
  | 1, _ => (continuous_subtype_val.comp continuous_uliftDown).continuousOn
  | _ + 2, e => PEmpty.elim e

theorem mapY_disj : (univ : Set (Σ n, cellY.{v} n)).PairwiseDisjoint
    (fun ni => mapY ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨_ | _ | n, i⟩ _ ⟨_ | _ | m, j⟩ _ hne
  · simp only [Function.onFun]
    change Disjoint ((pt0Map (endpt i.down)) '' ball (0 : Fin 0 → ℝ) 1)
      ((pt0Map (endpt j.down)) '' ball (0 : Fin 0 → ℝ) 1)
    rw [img0, img0, disjoint_singleton]
    intro h
    apply hne
    have hij : i.down = j.down := endpt_injective h
    rw [show i = j from ULift.ext _ _ hij]
  · simp only [Function.onFun]
    change Disjoint ((pt0Map (endpt i.down)) '' ball (0 : Fin 0 → ℝ) 1) (segMap '' ball (0 : Fin 1 → ℝ) 1)
    rw [img0, disjoint_singleton_left]
    exact fun h => endpt_not_mem _ (img1 h)
  · exact PEmpty.elim j
  · simp only [Function.onFun]
    change Disjoint (segMap '' ball (0 : Fin 1 → ℝ) 1) ((pt0Map (endpt j.down)) '' ball (0 : Fin 0 → ℝ) 1)
    rw [img0, disjoint_singleton_right]
    exact fun h => endpt_not_mem _ (img1 h)
  · exact absurd rfl hne
  · exact PEmpty.elim j
  · exact PEmpty.elim i
  · exact PEmpty.elim i
  · exact PEmpty.elim i

theorem mapY_mapsTo : ∀ n (i : cellY.{v} n), MapsTo (mapY n i) (sphere 0 1)
    (⋃ (m < n) (j : cellY.{v} m), mapY m j '' closedBall 0 1)
  | 0, _ => by
    intro x hx
    exfalso
    rw [mem_sphere, dist_zero_right, show x = 0 from Subsingleton.elim _ _, norm_zero] at hx
    norm_num at hx
  | 1, _ => by
    intro x hx
    have hx0 : x = fun _ => x 0 := by funext i; fin_cases i; rfl
    rw [mem_sphere, dist_zero_right, hx0, pi_norm_const, Real.norm_eq_abs] at hx
    have hb : toY.{v} x = endpt (decide (x 0 = 1)) := by
      apply ULift.ext; apply Subtype.ext
      funext i
      fin_cases i
      show clampV x 0 = (if decide (x 0 = 1) then 1 else -1)
      rcases abs_eq (zero_le_one) |>.mp hx with h | h
      · simp [clampV, h]
      · norm_num [clampV, h]
    simp only [mem_iUnion]
    refine ⟨0, Nat.zero_lt_one, ⟨decide (x 0 = 1)⟩, 0, mem_closedBall_self zero_le_one, ?_⟩
    exact hb.symm
  | _ + 2, e => PEmpty.elim e

end OMA.D137614
namespace OMA.D137614
open Set Metric Topology

universe u v

theorem mapY_union : ⋃ (n : ℕ) (j : cellY.{v} n), mapY n j '' closedBall 0 1 = univ := by
  apply eq_univ_of_forall
  intro y
  simp only [mem_iUnion]
  refine ⟨1, PUnit.unit, y.down.val, y.down.2, ?_⟩
  show toY y.down.val = y
  apply ULift.ext; apply Subtype.ext
  exact clampV_of_mem y.down.2

instance cwY : Topology.CWComplex (univ : Set Yu.{v}) :=
  Topology.CWComplex.mkFinite univ cellY mapY cellY_empty cellY_finite mapY_source mapY_cont
    mapY_cont_symm mapY_disj mapY_mapsTo mapY_union

instance finY : Topology.RelCWComplex.Finite (univ : Set Yu.{v}) :=
  Topology.CWComplex.finite_mkFinite univ cellY mapY cellY_empty cellY_finite mapY_source mapY_cont
    mapY_cont_symm mapY_disj mapY_mapsTo mapY_union

abbrev Xu := ULift.{u} Unit

def cellX : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | _ + 1 => PEmpty.{u + 1}

def mapX : (n : ℕ) → cellX.{u} n → PartialEquiv (Fin n → ℝ) Xu.{u}
  | 0, _ => pt0Map (⟨()⟩ : Xu.{u})
  | _ + 1, e => PEmpty.elim e

theorem cellX_empty : ∀ᶠ n in Filter.atTop, IsEmpty (cellX.{u} n) := by
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show IsEmpty PEmpty
  infer_instance

theorem cellX_finite : ∀ n, Finite (cellX.{u} n)
  | 0 => show Finite PUnit from inferInstance
  | _ + 1 => show Finite PEmpty from inferInstance

theorem mapX_source : ∀ n (i : cellX.{u} n), (mapX n i).source = ball 0 1
  | 0, _ => rfl
  | _ + 1, e => PEmpty.elim e

theorem mapX_cont : ∀ n (i : cellX.{u} n), ContinuousOn (mapX n i) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | _ + 1, e => PEmpty.elim e

theorem mapX_cont_symm : ∀ n (i : cellX.{u} n), ContinuousOn (mapX n i).symm (mapX n i).target
  | 0, _ => continuousOn_const
  | _ + 1, e => PEmpty.elim e

theorem mapX_disj : (univ : Set (Σ n, cellX.{u} n)).PairwiseDisjoint
    (fun ni => mapX ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨_ | n, i⟩ _ ⟨_ | m, j⟩ _ hne
  · exact absurd rfl hne
  · exact PEmpty.elim j
  · exact PEmpty.elim i
  · exact PEmpty.elim i

theorem mapX_mapsTo : ∀ n (i : cellX.{u} n), MapsTo (mapX n i) (sphere 0 1)
    (⋃ (m < n) (j : cellX.{u} m), mapX m j '' closedBall 0 1)
  | 0, _ => by
    intro x hx
    exfalso
    rw [mem_sphere, dist_zero_right, show x = 0 from Subsingleton.elim _ _, norm_zero] at hx
    norm_num at hx
  | _ + 1, e => PEmpty.elim e

theorem mapX_union : ⋃ (n : ℕ) (j : cellX.{u} n), mapX n j '' closedBall 0 1 = univ := by
  apply eq_univ_of_forall
  intro y
  simp only [mem_iUnion]
  exact ⟨0, PUnit.unit, 0, mem_closedBall_self zero_le_one, Subsingleton.elim _ _⟩

instance cwX : Topology.CWComplex (univ : Set Xu.{u}) :=
  Topology.CWComplex.mkFinite univ cellX mapX cellX_empty cellX_finite mapX_source mapX_cont
    mapX_cont_symm mapX_disj mapX_mapsTo mapX_union

instance finX : Topology.RelCWComplex.Finite (univ : Set Xu.{u}) :=
  Topology.CWComplex.finite_mkFinite univ cellX mapX cellX_empty cellX_finite mapX_source mapX_cont
    mapX_cont_symm mapX_disj mapX_mapsTo mapX_union

def gmap : C(Xu.{u}, Yu.{v}) := ContinuousMap.const _ (endpt true)

theorem gmap_cellular : OMA.S_mo_137614.IsCellular gmap.{u, v} := by
  intro n x _
  show endpt true ∈ (Topology.RelCWComplex.skeleton (univ : Set Yu.{v}) n).carrier
  rw [Topology.RelCWComplex.Subcomplex.mem_carrier, SetLike.mem_coe, Topology.RelCWComplex.mem_skeleton_iff]
  right
  refine ⟨0, by simp, (⟨true⟩ : cellY.{v} 0), ?_⟩
  show endpt true ∈ (mapY 0 (⟨true⟩ : cellY.{v} 0)) '' ball 0 1
  exact ⟨0, mem_ball_self one_pos, rfl⟩

end OMA.D137614
namespace OMA.D137614
open Set Metric Topology

universe u v

abbrev PS := OMA.S_mo_137614.MappingPathSpace gmap.{u, v}

def x0 : PS.{u, v} := ⟨(⟨()⟩, ContinuousMap.const _ (endpt true)), rfl⟩

theorem const_mem (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (fun _ : Fin 1 => c) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

def rampV (δ : ℝ) (n : ℕ) (t : unitInterval) : ℝ := 1 - δ * min 1 ((2 : ℝ) ^ n * (t : ℝ))

theorem rampV_bounds (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) (t : unitInterval) :
    0 ≤ rampV δ n t ∧ rampV δ n t ≤ 1 := by
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have hm0 : 0 ≤ min 1 ((2 : ℝ) ^ n * (t : ℝ)) := le_min zero_le_one (by positivity)
  have hm1 : min 1 ((2 : ℝ) ^ n * (t : ℝ)) ≤ 1 := min_le_left _ _
  unfold rampV
  constructor <;> nlinarith

def gam (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) : C(unitInterval, Yu.{v}) where
  toFun t := ⟨⟨fun _ => rampV δ n t, const_mem _ (rampV_bounds δ h0 h1 n t).1
    (rampV_bounds δ h0 h1 n t).2⟩⟩
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro _
    unfold rampV
    fun_prop

theorem dist_Yu (a b : Yu.{v}) : dist a b = dist (a.down : Fin 1 → ℝ) (b.down : Fin 1 → ℝ) := rfl

def pp (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) : PS.{u, v} :=
  ⟨(⟨()⟩, gam δ h0 h1 n), by
    apply ULift.ext; apply Subtype.ext
    funext i
    show rampV δ n 0 = (if true then 1 else -1)
    simp [rampV]⟩

theorem pp_close (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) : dist (pp.{u, v} δ h0 h1 n) x0 ≤ δ := by
  rw [Subtype.dist_eq, Prod.dist_eq]
  apply max_le
  · exact (dist_eq_zero.mpr (Subsingleton.elim _ _)).le.trans h0
  · apply (ContinuousMap.dist_le h0).mpr
    intro t
    rw [dist_Yu]
    show dist (fun _ : Fin 1 => rampV δ n t) (fun _ : Fin 1 => (if true then (1 : ℝ) else -1)) ≤ δ
    rw [dist_pi_const, Real.dist_eq]
    simp only [if_true, rampV]
    have hm0 : 0 ≤ min 1 ((2 : ℝ) ^ n * (t : ℝ)) := le_min zero_le_one (by have := t.2.1; positivity)
    have hm1 : min 1 ((2 : ℝ) ^ n * (t : ℝ)) ≤ 1 := min_le_left _ _
    rw [abs_le]; constructor <;> nlinarith

theorem pp_sep (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n m : ℕ) (hnm : n < m) :
    δ / 2 ≤ dist (pp.{u, v} δ h0 h1 n) (pp δ h0 h1 m) := by
  rw [Subtype.dist_eq, Prod.dist_eq]
  refine le_trans ?_ (le_max_right _ _)
  have ht : (1 / (2 : ℝ) ^ m) ∈ unitInterval := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  refine le_trans ?_ (ContinuousMap.dist_apply_le_dist (⟨1 / (2 : ℝ) ^ m, ht⟩ : unitInterval))
  rw [dist_Yu]
  show δ / 2 ≤ dist (fun _ : Fin 1 => rampV δ n ⟨1 / (2 : ℝ) ^ m, ht⟩)
    (fun _ : Fin 1 => rampV δ m ⟨1 / (2 : ℝ) ^ m, ht⟩)
  rw [dist_pi_const, Real.dist_eq]
  simp only [rampV]
  have e1 : (2 : ℝ) ^ m * (1 / 2 ^ m) = 1 := by field_simp
  have e2 : (2 : ℝ) ^ n * (1 / 2 ^ m) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ m = 2 ^ n * 2 ^ (m - n) := by rw [← pow_add]; congr 1; omega
    rw [this]
    have : (2 : ℝ) ≤ 2 ^ (m - n) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - n) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hpos : 0 ≤ (2 : ℝ) ^ n * (1 / 2 ^ m) := by positivity
  rw [e1, min_self, min_eq_right (by linarith)]
  have hx1 : (2 : ℝ) ^ n * (1 / 2 ^ m) ≤ 1 := by linarith
  rw [abs_of_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hx1 h0])]
  nlinarith [mul_le_mul_of_nonneg_left e2 h0]

theorem no_cw (cw : Topology.CWComplex (univ : Set PS.{u, v})) : False := by
  obtain ⟨ε, hε, hK⟩ := @compact_nbhd PS.{u, v} _ cw x0.{u, v}
  set δ := min ε 1 with hδ
  have h0 : 0 ≤ δ := le_min hε.le zero_le_one
  have hδpos : 0 < δ := lt_min hε zero_lt_one
  have h1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨t, htfin, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (δ / 4) (by positivity)
  have hmem : ∀ n, ∃ y ∈ t, pp.{u, v} δ h0 h1 n ∈ ball y (δ / 4) := by
    intro n
    have hn : pp.{u, v} δ h0 h1 n ∈ closedBall x0.{u, v} ε := by
      rw [mem_closedBall]; exact (pp_close.{u, v} δ h0 h1 n).trans hδε
    have := hcover hn
    simp only [mem_iUnion] at this
    obtain ⟨y, hy, h⟩ := this
    exact ⟨y, hy, h⟩
  choose f hf using hmem
  haveI : Finite t := htfin.to_subtype
  obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨f n, (hf n).1⟩ : t))
  have heq' : f n = f m := congrArg Subtype.val heq
  have d1 := (hf n).2
  have d2 := (hf m).2
  rw [mem_ball] at d1 d2
  rw [heq'] at d1
  have hd : dist (pp.{u, v} δ h0 h1 n) (pp.{u, v} δ h0 h1 m) < δ / 2 := by
    calc dist (pp.{u, v} δ h0 h1 n) (pp.{u, v} δ h0 h1 m) ≤ dist (pp.{u, v} δ h0 h1 n) (f m) + dist (f m) (pp.{u, v} δ h0 h1 m) :=
          dist_triangle _ _ _
      _ < δ / 4 + δ / 4 := by rw [dist_comm (f m)]; linarith
      _ = δ / 2 := by ring
  rcases Nat.lt_or_gt_of_ne hnm with hlt | hlt
  · have := pp_sep.{u, v} δ h0 h1 n m hlt
    linarith
  · have := pp_sep.{u, v} δ h0 h1 m n hlt
    rw [dist_comm] at this
    linarith

end OMA.D137614

open OMA.D137614 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137614.main) := by
  intro h
  obtain ⟨cw⟩ := h Xu Yu gmap gmap_cellular
  exact no_cw cw
