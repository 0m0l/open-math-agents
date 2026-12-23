import OMAStatements.S_mo_508345
import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_508345 Set

namespace KleinAction

variable {d : ℕ}

lemma ext {g h : Gamma d} (hm : g.m = h.m) (hu : ∀ i, g.u i = h.u i) (hn : g.n = h.n) :
    g = h := by
  have hu' := funext hu
  cases g
  cases h
  simp only at hm hu' hn
  congr

lemma sign_add (n k : ℤ) : ε (n+k) = ε n * ε k := by
  unfold ε
  split_ifs <;> omega

lemma sign_neg (n : ℤ) : ε (-n) = ε n := by
  unfold ε
  split_ifs <;> omega

lemma sign_sq (n : ℤ) : ε n * ε n = 1 := by
  unfold ε
  split <;> norm_num

lemma sign_zero : ε 0 = 1 := rfl

instance gammaGroup : Group (Gamma d) where
  mul := product
  one := ⟨0, 0, 0⟩
  inv g := ⟨-ε g.n * g.m, fun i => -ε g.n * g.u i, -g.n⟩
  mul_assoc g h k := by
    change product (product g h) k = product g (product h k)
    apply ext <;> simp only [product, sign_add] <;> intros <;> ring
  one_mul g := by
    change product ⟨0,0,0⟩ g = g
    apply ext <;> simp [product, sign_zero]
  mul_one g := by
    change product g ⟨0,0,0⟩ = g
    apply ext <;> simp [product]
  inv_mul_cancel g := by
    change product ⟨-ε g.n * g.m, fun i => -ε g.n * g.u i, -g.n⟩ g = ⟨0,0,0⟩
    apply ext <;> simp [product, sign_neg]

lemma mul_formula (g h : Gamma d) : g * h = product g h := rfl

def character : Gamma d →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd g.n
  map_one' := rfl
  map_mul' _ _ := rfl

lemma char_onto : Function.Surjective (character (d := d)) := by
  intro y
  exact ⟨⟨0,0,y.toAdd⟩, rfl⟩

lemma act_one (x : ℝ) : act (1 : Gamma d) x = x := by
  change act (⟨0,0,0⟩ : Gamma d) x = _
  simp [act, sign_zero]

lemma act_mul (g h : Gamma d) (x : ℝ) : act (g*h) x = act g (act h x) := by
  simp only [mul_formula, act, product, sign_add, Int.cast_add, Int.cast_mul]
  ring

abbrev Lattice (d : ℕ) := Multiplicative (ℤ × (Fin d → ℤ))

lemma sign_two (n : ℤ) : ε (2*n) = 1 := by
  simp [ε]

def lattice : Lattice d →* Gamma d where
  toFun y := ⟨0, y.toAdd.2, 2 * y.toAdd.1⟩
  map_one' := by
    change (⟨0, 0, 2 * 0⟩ : Gamma d) = ⟨0, 0, 0⟩
    simp
  map_mul' v w := by
    apply ext <;> simp [mul_formula, product, sign_two, mul_add]

lemma lattice_m (v : Lattice d) : (lattice v).m = 0 := rfl
lemma lattice_u (v : Lattice d) : (lattice v).u = v.toAdd.2 := rfl
lemma lattice_n (v : Lattice d) : (lattice v).n = 2 * v.toAdd.1 := rfl

lemma lattice_inj : Function.Injective (lattice (d := d)) := by
  intro x y h
  have hn := congrArg Gamma.n h
  have hu := congrArg Gamma.u h
  rw [lattice_n, lattice_n] at hn
  rw [lattice_u, lattice_u] at hu
  apply Multiplicative.toAdd.injective
  exact Prod.ext (by omega) hu

lemma in_lattice (g : Gamma d) :
    (∃ v, g = lattice v) ↔ g.m = 0 ∧ g.n % 2 = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [lattice_m, lattice_n]
    exact ⟨rfl, by omega⟩
  · rintro ⟨hm, hn⟩
    refine ⟨Multiplicative.ofAdd (g.n / 2, g.u), ext hm (fun _ => rfl) ?_⟩
    change g.n = 2 * (g.n / 2)
    omega

def reflection (j : ℤ) : Gamma d := ⟨j,0,1⟩

lemma in_reflection (j : ℤ) (g : Gamma d) :
    (∃ v, g = reflection j * lattice v) ↔ g.m = j ∧ g.n % 2 ≠ 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp only [mul_formula, product, lattice_m, lattice_n, reflection, mul_zero, add_zero]
    exact ⟨trivial, by omega⟩
  · rintro ⟨hm, hn⟩
    refine ⟨Multiplicative.ofAdd ((g.n - 1) / 2, -g.u), ?_⟩
    apply ext
    · change g.m = j + ε 1 * 0
      simpa using hm
    · intro i
      change g.u i = 0 + (-1) * (-g.u i)
      ring
    · change g.n = 1 + 2 * ((g.n - 1) / 2)
      omega



lemma act_plus (g : Gamma d) (h : g.n % 2 = 0) (x : ℝ) : act g x = 2 * g.m + x := by
  simp [act, ε, h]

lemma act_minus (g : Gamma d) (h : g.n % 2 ≠ 0) (x : ℝ) : act g x = 2 * g.m - x := by
  simp [act, ε, h, sub_eq_add_neg]

lemma map_vertex (g : Gamma d) (j : ℤ) :
    act g '' vertex j = vertex (2 * g.m + ε g.n * j) := by
  simp [vertex, act]

lemma map_edge_plus (g : Gamma d) (h : g.n % 2 = 0) (j : ℤ) :
    act g '' edge j = edge (2*g.m+j) := by
  ext x
  simp only [edge, mem_image, mem_Icc, Int.cast_add, Int.cast_mul, Int.cast_ofNat, act_plus g h]
  constructor
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨hx, hx'⟩
    exact ⟨x - 2*g.m, ⟨by linarith, by linarith⟩, by ring⟩

lemma map_edge_minus (g : Gamma d) (h : g.n % 2 ≠ 0) (j : ℤ) :
    act g '' edge j = edge (2*g.m-j-1) := by
  ext x
  simp only [edge, mem_image, mem_Icc, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat,
    act_minus g h]
  constructor
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨hx, hx'⟩
    exact ⟨2*g.m - x, ⟨by linarith, by linarith⟩, by ring⟩

lemma cellular (g : Gamma d) (j : ℤ) :
    (∃ k, act g '' vertex j = vertex k) ∧ ∃ k, act g '' edge j = edge k := by
  refine ⟨⟨_, map_vertex g j⟩, ?_⟩
  by_cases h : g.n % 2 = 0
  · exact ⟨_, map_edge_plus g h j⟩
  · exact ⟨_, map_edge_minus g h j⟩

lemma same_edge (i j : ℤ) : edge i = edge j ↔ i = j := by
  constructor
  · intro h
    have he := (Icc_eq_Icc_iff (show (i : ℝ) ≤ i + 1 by linarith)).mp h
    exact_mod_cast he.1
  · exact congrArg edge

/-- The edge stabilizer is precisely the lattice. A reflection would need
an odd translation to reverse the edge, whereas all translations are even. -/
lemma fixes_edge (g : Gamma d) (j : ℤ) :
    act g '' edge j = edge j ↔ g.m = 0 ∧ g.n % 2 = 0 := by
  by_cases h : g.n % 2 = 0
  · rw [map_edge_plus g h, same_edge]
    omega
  · rw [map_edge_minus g h, same_edge]
    omega

lemma fixes_vertex (g : Gamma d) (j : ℤ) :
    act g '' vertex j = vertex j ↔
      (g.m = 0 ∧ g.n % 2 = 0) ∨ (g.m = j ∧ g.n % 2 ≠ 0) := by
  rw [map_vertex]
  simp only [vertex, singleton_eq_singleton_iff, Int.cast_inj, ε]
  split <;> omega

lemma cells (s : Set ℝ) (hs : Cell s) :
    (∀ g : Gamma d, act g '' s = s → ∀ x ∈ s, act g x = x) ∧
    StabilizerCertificate (d := d) s := by
  obtain ⟨j, rfl | rfl⟩ := hs
  · constructor
    · intro g h x hx
      have hy : act g x ∈ vertex j := h ▸ mem_image_of_mem (act g) hx
      exact (mem_singleton_iff.mp hy).trans (mem_singleton_iff.mp hx).symm
    · refine ⟨lattice, lattice_inj, reflection j, fun g => ?_⟩
      rw [fixes_vertex, exists_or, in_lattice, in_reflection]
  · constructor
    · intro g h x _
      obtain ⟨hm, hn⟩ := (fixes_edge g j).mp h
      rw [act_plus g hn, hm]
      simp
    · refine ⟨lattice, lattice_inj, 1, fun g => ?_⟩
      simp only [one_mul, or_self, fixes_edge, in_lattice]



/-- Recover the translation lattice intrinsically. Its elements are
exactly those conjugate to their inverses. We write the conjugacy
condition in the form g h g = h to avoid a choice of inverse. -/
abbrev V (d : ℕ) := ℤ × (Fin d → ℤ)

def tr (x : V d) : Gamma d := ⟨x.1,x.2,0⟩

def coordinates (g : Gamma d) : V d := (g.m, g.u)

lemma tr_add (x y : V d) : tr (x+y) = tr x * tr y := by
  apply ext <;> simp [tr, mul_formula, product, sign_zero]

lemma tr_inj : Function.Injective (tr (d := d)) := by
  intro x y h
  exact congrArg coordinates h

lemma reversible (g : Gamma d) : (∃ h, g * h * g = h) ↔ g.n = 0 := by
  constructor
  · rintro ⟨h, he⟩
    have hu := congrArg Gamma.n he
    simp only [mul_formula, product] at hu
    omega
  · intro hn
    refine ⟨reflection 0, ?_⟩
    have h1 : ε 1 = -1 := rfl
    apply ext <;> simp [mul_formula, product, reflection, hn, h1, sign_zero]

variable {e : ℕ}

lemma maps_lattice (F : Gamma d ≃* Gamma e) (x : V d) :
    tr (coordinates (F (tr x))) = F (tr x) := by
  have hn : (F (tr x)).n = 0 := by
    obtain ⟨h, hh⟩ := (reversible (tr x)).mpr rfl
    exact (reversible _).mp ⟨F h, by rw [← map_mul, ← map_mul, hh]⟩
  exact ext rfl (fun _ => rfl) hn.symm

def restrict (F : Gamma d ≃* Gamma e) : V d ≃+ V e where
  toFun x := coordinates (F (tr x))
  invFun y := coordinates (F.symm (tr y))
  left_inv x := by
    dsimp only
    rw [maps_lattice, F.symm_apply_apply]
    rfl
  right_inv y := by
    dsimp only
    rw [maps_lattice, F.apply_symm_apply]
    rfl
  map_add' x y := by
    apply tr_inj
    rw [maps_lattice, tr_add, map_mul, tr_add, maps_lattice, maps_lattice]

lemma distinct (d e : ℕ) (F : Gamma d ≃ Gamma e)
    (hF : ∀ g h, F (product g h) = product (F g) (F h)) : d = e := by
  let E : Gamma d ≃* Gamma e := { F with map_mul' := hF }
  have h := (restrict E).toIntLinearEquiv.finrank_eq
  simpa [V, Module.finrank_pi] using h

noncomputable section

/-- Distance to the even lattice, expressed in the rescaled coordinate. -/
def foldLine (x : ℝ) : ℝ :=
  2 * Metric.infDist (x/2) (Set.range (fun z : ℤ => (z : ℝ)))

lemma fold_round (x : ℝ) :
    foldLine x = 2 * |x/2 - (round (x/2) : ℝ)| := by
  unfold foldLine
  congr 1
  apply le_antisymm
  · rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨_, rfl⟩
  · apply (Metric.le_infDist (Set.range_nonempty _)).mpr
    rintro y ⟨z, rfl⟩
    rw [Real.dist_eq]
    exact round_le _ _

lemma fold_mem (x : ℝ) : foldLine x ∈ W := by
  rw [fold_round]
  exact ⟨by positivity, by linarith [abs_sub_round (x/2)]⟩

lemma fold_cont : Continuous foldLine :=
  continuous_const.mul ((Metric.continuous_infDist_pt _).comp
    (continuous_id.div_const (2:ℝ)))

lemma reachable (d : ℕ) (x : ℝ) : ∃ g : Gamma d, act g x = foldLine x := by
  rw [fold_round]
  by_cases h : 0 ≤ x/2 - (round (x/2) : ℝ)
  · refine ⟨⟨-round (x/2),0,0⟩, ?_⟩
    rw [act_plus _ (show (0 : ℤ) % 2 = 0 by decide), abs_of_nonneg h]
    simp only [Int.cast_neg]
    ring
  · refine ⟨⟨round (x/2),0,1⟩, ?_⟩
    rw [act_minus _ (show (1 : ℤ) % 2 ≠ 0 by decide), abs_of_neg (lt_of_not_ge h)]
    ring

lemma unique_rep {x y : ℝ} (hx : x ∈ W) (hy : y ∈ W)
    (g : Gamma d) (h : act g x = y) : x = y := by
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  by_cases he : g.n % 2 = 0
  · rw [act_plus g he] at h
    have hl : (-1 : ℤ) < g.m := by exact_mod_cast (show (-1 : ℝ) < g.m by linarith)
    have hr : g.m < 1 := by exact_mod_cast (show (g.m : ℝ) < 1 by linarith)
    have h0 : g.m = 0 := by omega
    simpa [h0] using h
  · rw [act_minus g he] at h
    have hl : 0 ≤ g.m := by exact_mod_cast (show (0 : ℝ) ≤ g.m by linarith)
    have hr : g.m ≤ 1 := by exact_mod_cast (show (g.m : ℝ) ≤ 1 by linarith)
    rcases (show g.m = 0 ∨ g.m = 1 by omega) with h0 | h1
    · rw [h0, Int.cast_zero] at h
      linarith
    · rw [h1, Int.cast_one] at h
      linarith

def proj (x : ℝ) : W := ⟨foldLine x, fold_mem x⟩

lemma section_proj (x : W) : proj x = x := by
  obtain ⟨g, hg⟩ := reachable 0 x
  exact Subtype.ext (unique_rep x.property (fold_mem x) g hg).symm

lemma quotient_proj : Topology.IsQuotientMap proj := by
  have hc : Continuous proj := fold_cont.subtype_mk _
  refine Topology.isQuotientMap_iff_isClosed.mpr ⟨fun y => ⟨y, section_proj y⟩, fun s =>
    ⟨fun h => h.preimage hc, fun h => ?_⟩⟩
  have hpre : (Subtype.val : W → ℝ) ⁻¹' (proj ⁻¹' s) = s := by
    ext x
    simp only [mem_preimage, section_proj]
  rw [← hpre]
  exact h.preimage continuous_subtype_val

lemma fibers (d : ℕ) (x y : ℝ) :
    proj x = proj y ↔ ∃ g : Gamma d, act g x = y := by
  obtain ⟨g, hg⟩ := reachable d x
  obtain ⟨h, hh⟩ := reachable d y
  have cancel (u : Gamma d) (z : ℝ) : act u⁻¹ (act u z) = z := by
    rw [← act_mul, inv_mul_cancel, act_one]
  constructor
  · intro hxy
    have he : foldLine x = foldLine y := congrArg Subtype.val hxy
    exact ⟨h⁻¹ * g, by rw [act_mul, hg, he, ← hh, cancel]⟩
  · rintro ⟨k, hk⟩
    apply Subtype.ext
    apply unique_rep (fold_mem x) (fold_mem y) (h * (k * g⁻¹))
    rw [act_mul, act_mul, ← hg, cancel, hk, hh]

end

end KleinAction

theorem OMA.solution : type_of% @OMA.S_mo_508345.main := by
  refine ⟨?_, KleinAction.distinct⟩
  intro d
  refine ⟨KleinAction.gammaGroup, KleinAction.mul_formula,
    ⟨KleinAction.character, KleinAction.char_onto⟩, KleinAction.act_one, KleinAction.act_mul,
    fun g => ?_, KleinAction.cellular, KleinAction.cells, inferInstance, ?_, isCompact_Icc,
    ?_, KleinAction.proj, KleinAction.quotient_proj, KleinAction.section_proj,
    KleinAction.fibers d⟩
  · exact continuous_const.add (continuous_const.mul continuous_id)
  · simp [W, edge]
  · exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
