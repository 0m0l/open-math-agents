-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_1906_09999

open scoped BigOperators RealInnerProductSpace
open Set

namespace OMA.Work

open OMA.S_arxiv_1906_09999

lemma inner_real (a b : ℝ) : ⟪a, b⟫ = a * b := by
  first
  | rfl
  | exact mul_comm b a

def mesh : Mesh ℝ 1 5 4 where
  point i := (i.val : ℝ)
  vertex t := ![t.castSucc, t.succ]

lemma mesh_vertices (t : Fin 4) :
    mesh.vertices t = {t.castSucc, t.succ} := by
  fin_cases t <;> decide

lemma mesh_points (t : Fin 4) :
    mesh.point '' (mesh.vertices t : Set (Fin 5)) =
      {(t.val : ℝ), (t.val : ℝ) + 1} := by
  have hs : mesh.point t.succ = (t.val : ℝ) + 1 := by
    change ((t.val + 1 : ℕ) : ℝ) = (t.val : ℝ) + 1
    simp only [Nat.cast_add, Nat.cast_one]
  rw [mesh_vertices]
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases hi with rfl | rfl
    · exact Or.inl hx.symm
    · exact Or.inr (hx.symm.trans hs)
  · rintro (hx | hx)
    · exact ⟨t.castSucc, Or.inl rfl, hx.symm⟩
    · exact ⟨t.succ, Or.inr rfl, hs.trans hx.symm⟩

lemma hull_unit (a : ℝ) :
    convexHull ℝ ({a, a + 1} : Set ℝ) = Icc a (a + 1) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Icc _ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith
  · intro x hx
    have ha : a ∈ convexHull ℝ ({a, a + 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hb : a + 1 ∈ convexHull ℝ ({a, a + 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hc :
        (a + 1 - x) • a + (x - a) • (a + 1) ∈
          convexHull ℝ ({a, a + 1} : Set ℝ) :=
      (convex_convexHull ℝ _) ha hb
        (by linarith [hx.2])
        (by linarith [hx.1])
        (by ring)
    have he :
        (a + 1 - x) • a + (x - a) • (a + 1) = x := by
      change (a + 1 - x) * a + (x - a) * (a + 1) = x
      ring
    simpa only [he] using hc

lemma mesh_simplex (t : Fin 4) :
    mesh.simplex t = Icc (t.val : ℝ) ((t.val : ℝ) + 1) := by
  unfold Mesh.simplex
  rw [mesh_points, hull_unit]

lemma mesh_vertices_inter (s t : Fin 4) :
    mesh.vertices s ∩ mesh.vertices t =
      if s = t then mesh.vertices s
      else if s.val + 1 = t.val then {t.castSucc}
      else if t.val + 1 = s.val then {s.castSucc}
      else ∅ := by
  fin_cases s <;> fin_cases t <;> decide

lemma mesh_intersections (s t : Fin 4) :
    mesh.simplex s ∩ mesh.simplex t =
      convexHull ℝ
        (mesh.point ''
          ((mesh.vertices s ∩ mesh.vertices t : Finset (Fin 5)) :
            Set (Fin 5))) := by
  by_cases hst : s = t
  · subst t
    simp [Mesh.simplex]
  · rw [mesh_simplex s, mesh_simplex t, mesh_vertices_inter s t]
    simp only [if_neg hst]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
      fin_cases s <;> fin_cases t <;>
        norm_num [mesh] at hst <;>
        norm_num [mesh] at ha hb hc hd <;>
        norm_num [mesh] <;> linarith
    · intro hx
      fin_cases s <;> fin_cases t <;>
        norm_num [mesh] at hst <;>
        norm_num [mesh] at hx <;>
        norm_num [mesh] <;> subst x <;> norm_num

lemma mesh_region : mesh.region = Icc (0 : ℝ) 4 := by
  ext x
  simp only [Mesh.region, Set.mem_iUnion, mesh_simplex, Set.mem_Icc]
  constructor
  · rintro ⟨t, ha, hb⟩
    have ht : t.val < 4 := t.isLt
    have h0 : (0 : ℝ) ≤ (t.val : ℝ) := by positivity
    have h3 : (t.val : ℝ) ≤ 3 := by
      exact_mod_cast (show t.val ≤ 3 by omega)
    constructor <;> linarith only [ha, hb, h0, h3]
  · intro hx
    by_cases h1 : x ≤ 1
    · refine ⟨0, ?_⟩
      constructor <;> norm_num <;> linarith [hx.1, hx.2]
    · by_cases h2 : x ≤ 2
      · refine ⟨1, ?_⟩
        constructor <;> norm_num <;> linarith [hx.1, hx.2]
      · by_cases h3 : x ≤ 3
        · refine ⟨2, ?_⟩
          constructor <;> norm_num <;> linarith [hx.1, hx.2]
        · refine ⟨3, ?_⟩
          constructor <;> norm_num <;> linarith [hx.1, hx.2]

lemma mesh_interior :
    interior mesh.region = Ioo (0 : ℝ) 4 := by
  rw [mesh_region, interior_Icc]

lemma mesh_edge (t : Fin 4) (j : Fin 1) :
    mesh.edge t j = (1 : ℝ) := by
  fin_cases t <;> fin_cases j <;> norm_num [Mesh.edge, mesh]

lemma mesh_det (t : Fin 4) : (mesh.gram t).det = 1 := by
  rw [Matrix.det_fin_one]
  change ⟪mesh.edge t 0, mesh.edge t 0⟫ = (1 : ℝ)
  norm_num [mesh_edge, inner_real]

lemma mesh_volume (t : Fin 4) : mesh.cellVolume t = 1 := by
  unfold Mesh.cellVolume
  rw [mesh_det]
  norm_num

lemma mesh_conforming : mesh.Conforming := by
  refine ⟨?_, ?_, ?_, ?_, mesh_intersections, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  · decide
  · intro t
    rw [mesh_det]
    norm_num
  · decide
  · rw [mesh_region]
    exact convex_Icc _ _
  · rw [mesh_interior]
    exact ⟨1, by norm_num⟩

def v : Fin 5 → ℝ := ![0, 12, 13, 12, 0]

def z : Fin 5 → ℝ := ![0, 18, -6, 18, 0]

def g : Fin 4 → ℝ := ![12, 1, -1, -12]

def h : Fin 4 → ℝ := ![18, -24, 24, -18]

lemma v_boundary : mesh.ZeroBoundary v := by
  intro i hi
  rw [mesh_interior] at hi
  fin_cases i <;> norm_num [mesh, v] at *

lemma z_boundary : mesh.ZeroBoundary z := by
  intro i hi
  rw [mesh_interior] at hi
  fin_cases i <;> norm_num [mesh, z] at *

lemma boundary_values {w : Fin 5 → ℝ} (hw : mesh.ZeroBoundary w) :
    w 0 = 0 ∧ w 4 = 0 := by
  constructor
  · apply hw 0
    rw [mesh_interior]
    norm_num [mesh]
  · apply hw 4
    rw [mesh_interior]
    norm_num [mesh]

lemma v_gradients : mesh.HasGradients v g := by
  intro t j
  rw [mesh_edge, inner_real]
  fin_cases t <;> fin_cases j
  · change (12 : ℝ) * 1 = 12 - 0
    norm_num
  · change (1 : ℝ) * 1 = 13 - 12
    norm_num
  · change (-1 : ℝ) * 1 = 12 - 13
    norm_num
  · change (-12 : ℝ) * 1 = 0 - 12
    norm_num

lemma z_gradients : mesh.HasGradients z h := by
  intro t j
  rw [mesh_edge, inner_real]
  fin_cases t <;> fin_cases j
  · change (18 : ℝ) * 1 = 18 - 0
    norm_num
  · change (-24 : ℝ) * 1 = -6 - 18
    norm_num
  · change (24 : ℝ) * 1 = 18 - (-6)
    norm_num
  · change (-18 : ℝ) * 1 = 0 - 18
    norm_num

lemma gradient_value (w : Fin 5 → ℝ) (k : Fin 4 → ℝ)
    (hk : mesh.HasGradients w k) (t : Fin 4) :
    k t = w t.succ - w t.castSucc := by
  have ht := hk t (0 : Fin 1)
  rw [mesh_edge, inner_real, mul_one] at ht
  simpa [mesh] using ht

lemma mass_stiffness (w : Fin 5 → ℝ) (k : Fin 4 → ℝ)
    (hw : mesh.ZeroBoundary w) (hk : mesh.HasGradients w k) :
    mesh.mass z w = mesh.stiffness g k := by
  obtain ⟨hw0, hw4⟩ := boundary_values hw
  have hw4' : w ((2 : Fin 3).succ.succ) = 0 := hw4
  have hk' : k = fun t => w t.succ - w t.castSucc := by
    funext t
    exact gradient_value w k hk t
  rw [hk']
  simp only [Mesh.mass, Mesh.stiffness, mesh_volume, inner_real]
  norm_num [Fin.sum_univ_succ, mesh, z, g, hw0, hw4] <;>
    simp only [hw0, hw4, hw4'] <;> ring

lemma pairing_formula :
    mesh.pairing (3 / 4) g h =
      432 / Real.sqrt (144 + (3 / 4 : ℝ) ^ 2) -
        48 / Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) := by
  simp only [Mesh.pairing, mesh_volume, inner_real]
  norm_num [Fin.sum_univ_succ, g, h] <;> ring

lemma pairing_negative : mesh.pairing (3 / 4) g h < 0 := by
  have hsmall :
      Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4 : ℝ) := by
    rw [show (1 : ℝ) + (3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 by
      norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hbig :
      (12 : ℝ) ≤ Real.sqrt (144 + (3 / 4 : ℝ) ^ 2) := by
    calc
      (12 : ℝ) = Real.sqrt ((12 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)).symm
      _ ≤ Real.sqrt (144 + (3 / 4 : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        norm_num
  have hpos :
      0 < Real.sqrt (144 + (3 / 4 : ℝ) ^ 2) := by
    linarith only [hbig]
  have hbound :
      432 / Real.sqrt (144 + (3 / 4 : ℝ) ^ 2) ≤ (36 : ℝ) := by
    apply (div_le_iff₀ hpos).2
    linarith only [hbig]
  rw [pairing_formula, hsmall]
  exact sub_neg.mpr (lt_of_le_of_lt hbound (by norm_num))

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09999.main) := by
  intro H
  have hp := H ℝ 1 5 4 (by norm_num) (by simp)
    OMA.Work.mesh OMA.Work.mesh_conforming
    OMA.Work.v OMA.Work.z OMA.Work.g OMA.Work.h (3 / 4)
    (by norm_num)
    OMA.Work.v_boundary OMA.Work.z_boundary
    OMA.Work.v_gradients OMA.Work.z_gradients
    OMA.Work.mass_stiffness
  exact (not_le_of_gt OMA.Work.pairing_negative) hp
