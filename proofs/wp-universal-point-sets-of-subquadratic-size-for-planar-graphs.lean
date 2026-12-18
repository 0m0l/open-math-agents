import OMAStatements.S_wp_universal_point_sets_of_subquadratic_size_for_planar_graphs

/-!
# Subquadratic universal point sets for planar graphs

A self-contained proof of
`OMA.S_wp_universal_point_sets_of_subquadratic_size_for_planar_graphs.main`, showing that
for every `n`, there is a universal point set `P ⊆ ℝ²` of size `f n = o(n²)` on which every
`n`-vertex planar graph admits a straight-line plane drawing.

Architecture of the proof:
1. **Layered interval embedding of ordered rooted trees** (adapted from Taylor Gordon,
   arXiv:2609.10916, using the simplified polynomial layer radius `R t = ⌊16 t √t⌋` which
   yields `O(n^(3/2) log n) = o(n²)` intervals): every ordered rooted tree on `n` vertices
   embeds into a fixed universal family `I_n` of nested integer intervals so that left
   endpoints match preorder and reversed right endpoints match reverse-postorder.
2. **Exponential vertical stretching** (Bannister–Cheng–Devanny–Eppstein, 2014): assigning
   each interval `I ∈ I_n` the point `(x(I), B^(y(I)))` produces a universal point set `P_n`
   of size at most `|I_n|` in general position whose crossing criterion reduces straight-line
   planarity to the canonical-order obstruction property.
3. **Canonical ordering of straight-line triangulations** (de Fraysseix–Pach–Pollack, 1990):
   every straight-line plane drawing on `n ≥ 3` vertices perturbs into general position,
   extends to a maximal straight-line triangulation, decomposes into empty triangles covering
   the convex hull, and admits a canonical ordering via mod-2 ray-crossing parity and
   non-interleaving chords.
-/

namespace UniversalPointSets
abbrev Pt := EuclideanSpace ℝ (Fin 2)
abbrev VSet (n : ℕ) := Finset (Fin n)
abbrev ESet (n : ℕ) := Finset (Sym2 (Fin n))
open Filter Asymptotics
open OMA.S_wp_universal_point_sets_of_subquadratic_size_for_planar_graphs
inductive OTree (α : Type*) where
 | node : α → List (OTree α) → OTree α
namespace OTree
variable {α : Type*}
def root : OTree α → α
 | .node v _ => v
def children : OTree α → List (OTree α)
 | .node _ cs => cs
def size : OTree α → ℕ
 | .node _ cs => 1 + (cs.map size).sum
lemma size_pos (t : OTree α) : 0 < t.size := by
 cases t with
 | node v cs => simp [size]
lemma size_lt_of_mem {v : α} {cs : List (OTree α)} {c : OTree α} (hc : c ∈ cs) :
 c.size < (OTree.node v cs).size := by
 simp only [size]; have hle : c.size ≤ (cs.map size).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hc)
 omega
def preorder : OTree α → List α
 | .node v cs => v :: (cs.map preorder).flatten
def revPostorder : OTree α → List α
 | .node v cs => v :: (cs.reverse.map revPostorder).flatten
lemma preorder_length (t : OTree α) : t.preorder.length = t.size := by
 cases t with
 | node v cs =>
  simp only [preorder, size, List.length_cons, List.length_flatten, List.map_map]; have h : cs.map (List.length ∘ preorder) = cs.map size := by
   refine List.map_congr_left ?_
   intro c hc; exact preorder_length c
  rw [h]; omega
termination_by t.size
decreasing_by exact size_lt_of_mem hc
lemma revPostorder_length (t : OTree α) : t.revPostorder.length = t.size := by
 cases t with
 | node v cs =>
  simp only [revPostorder, size, List.length_cons, List.length_flatten, List.map_map]; have h : cs.reverse.map (List.length ∘ revPostorder) = cs.reverse.map size := by
   refine List.map_congr_left ?_
   intro c hc; have hc' : c ∈ cs := List.mem_reverse.mp hc; exact revPostorder_length c
  rw [h, List.map_reverse, List.sum_reverse]; omega
termination_by t.size
decreasing_by exact size_lt_of_mem hc'
lemma mem_preorder_iff_mem_revPostorder (t : OTree α) (x : α) :
 x ∈ t.preorder ↔ x ∈ t.revPostorder := by
 cases t with
 | node v cs =>
  simp only [preorder, revPostorder, List.mem_cons, List.mem_flatten, List.mem_map]; constructor
  · rintro (rfl | ⟨l, ⟨c, hc, rfl⟩, hx⟩)
    · exact Or.inl rfl
    · right; refine ⟨c.revPostorder, ⟨c, List.mem_reverse.mpr hc, rfl⟩, ?_⟩
      exact (mem_preorder_iff_mem_revPostorder c x).mp hx
  · rintro (rfl | ⟨l, ⟨c, hc, rfl⟩, hx⟩)
    · exact Or.inl rfl
    · right; have hc' : c ∈ cs := List.mem_reverse.mp hc; refine ⟨c.preorder, ⟨c, hc', rfl⟩, ?_⟩
      exact (mem_preorder_iff_mem_revPostorder c x).mpr hx
termination_by t.size
decreasing_by
 · exact size_lt_of_mem hc
 · exact size_lt_of_mem hc'
lemma root_mem_preorder (t : OTree α) : t.root ∈ t.preorder := by
 cases t with
 | node v cs => simp [root, preorder]
end OTree
def gridC (i : ℕ) : ℕ := 2 ^ Nat.clog 2 i
lemma gridC_pos (i : ℕ) : 0 < gridC i := by
 unfold gridC; positivity
lemma le_gridC (i : ℕ) : i ≤ gridC i := by
 unfold gridC; exact Nat.le_pow_clog (by norm_num) i
lemma gridC_lt_two_mul {i : ℕ} (hi : 1 ≤ i) : gridC i < 2 * i := by
 unfold gridC
 by_cases h1 : i = 1
 · subst h1; norm_num
 · have hi2 : 2 ≤ i := by omega
   have hlt : Nat.clog 2 i - 1 < Nat.clog 2 i := by
    have hpos : 0 < Nat.clog 2 i := Nat.clog_pos (by norm_num) (by omega); omega
   have hle : 2 ^ (Nat.clog 2 i - 1) < i := by
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
   have hpos : 1 ≤ Nat.clog 2 i := Nat.clog_pos (by norm_num) (by omega); have hpow : 2 ^ Nat.clog 2 i = 2 * 2 ^ (Nat.clog 2 i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
   omega
lemma gridC_dvd_of_le {i j : ℕ} (hij : i ≤ j) : gridC i ∣ gridC j := by
 unfold gridC; exact pow_dvd_pow 2 (Nat.clog_mono_right 2 hij)
lemma gridC_le_of_le {i j : ℕ} (hij : i ≤ j) : gridC i ≤ gridC j :=
 Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 hij)
noncomputable def layerF (x : ℝ) : ℝ := 16 * x * Real.sqrt x
noncomputable def layerR (t : ℕ) : ℕ := Nat.floor (layerF (t : ℝ))
lemma layerF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ layerF x := by
 unfold layerF; positivity
lemma layerR_le_layerF (t : ℕ) : (layerR t : ℝ) ≤ layerF (t : ℝ) :=
 Nat.floor_le (layerF_nonneg (Nat.cast_nonneg t))
lemma layerF_sub_one_lt_layerR (t : ℕ) : layerF (t : ℝ) - 1 < (layerR t : ℝ) := by
 unfold layerR; have := Nat.lt_floor_add_one (layerF (t : ℝ)); linarith
lemma layerR_one : layerR 1 = 16 := by
 unfold layerR layerF; norm_num
lemma layerR_pos {t : ℕ} (ht : 1 ≤ t) : 16 ≤ layerR t := by
 have h1 : (16 : ℝ) ≤ layerF (t : ℝ) := by
  unfold layerF; have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsq : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
   rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
  nlinarith
 exact Nat.le_floor h1
lemma layerR_mono {a b : ℕ} (hab : a ≤ b) : layerR a ≤ layerR b := by
 apply Nat.floor_mono
 unfold layerF; have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
 have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a; have hsq : Real.sqrt (a : ℝ) ≤ Real.sqrt (b : ℝ) := Real.sqrt_le_sqrt hab'; have hsq0 : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _; nlinarith
lemma capacity_no_dominant {t : ℕ} (ht : 2 ≤ t) (as : List ℕ)
 (hpos : ∀ a ∈ as, 1 ≤ a)
 (hsum : as.sum = t - 1)
 (hsmall : ∀ a ∈ as, 4 * a ≤ 3 * t) :
 (as.map fun a => 2 * layerR a + gridC a).sum + 1 ≤ 2 * layerR t := by
 suffices hreal : ((as.map fun a => 2 * layerR a + gridC a).sum : ℝ) + 1 ≤ 2 * (layerR t : ℝ) by
  exact_mod_cast hreal
 have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
 have hsqrt_t_ge1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
 have hterm : ∀ a ∈ as, (2 * layerR a + gridC a : ℝ) ≤ (28 * Real.sqrt (t : ℝ) + 2) * (a : ℝ) := by
  intro a ha; have ha1 : 1 ≤ a := hpos a ha; have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a; have hRa : (layerR a : ℝ) ≤ 16 * (a : ℝ) * Real.sqrt (a : ℝ) := layerR_le_layerF a
  have hca : (gridC a : ℝ) ≤ 2 * (a : ℝ) := by
   have := gridC_lt_two_mul ha1
   exact_mod_cast le_of_lt this
  have h4a : (a : ℝ) ≤ (3 / 4 : ℝ) * (t : ℝ) := by
   have := hsmall a ha; have : (4 * a : ℝ) ≤ (3 * t : ℝ) := by exact_mod_cast this
   linarith
  have hsq_a : Real.sqrt (a : ℝ) ≤ (7 / 8 : ℝ) * Real.sqrt (t : ℝ) := by
   have h34 : (3 / 4 : ℝ) * (t : ℝ) ≤ ((7 / 8 : ℝ) * Real.sqrt (t : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
   calc Real.sqrt (a : ℝ)
    ≤ Real.sqrt (((7 / 8 : ℝ) * Real.sqrt (t : ℝ)) ^ 2) :=
     Real.sqrt_le_sqrt (le_trans h4a h34)
    _ = (7 / 8 : ℝ) * Real.sqrt (t : ℝ) :=
     Real.sqrt_sq (by positivity)
  nlinarith
 have hsum_bound :
  ((as.map fun a => 2 * layerR a + gridC a).sum : ℝ) ≤
   (28 * Real.sqrt (t : ℝ) + 2) * (as.sum : ℝ) := by
  clear hsum hsmall hpos
  induction as with
  | nil => simp
  | cons a l ih =>
   simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; have h1 := hterm a (List.mem_cons_self ..); have h2 := ih (fun x hx => hterm x (List.mem_cons_of_mem a hx)); linarith
 have hsum_eq : (as.sum : ℝ) = (t : ℝ) - 1 := by
  rw [hsum, Nat.cast_sub (by omega : 1 ≤ t)]; simp
 have hRt : 16 * (t : ℝ) * Real.sqrt (t : ℝ) - 1 < (layerR t : ℝ) := layerF_sub_one_lt_layerR t; rw [hsum_eq] at hsum_bound; nlinarith
lemma capacity_with_dominant {t m : ℕ} (ht : 2 ≤ t) (hdom : 3 * t < 4 * m) (hmt : m ≤ t - 1)
 (as : List ℕ) (hpos : ∀ a ∈ as, 1 ≤ a) (hsum : as.sum = t - 1 - m) :
 (as.map fun a => 2 * layerR a + gridC a).sum + 1 ≤ layerR t - layerR m := by
 have hRm_le : layerR m ≤ layerR t := layerR_mono (by omega)
 suffices hreal :
  ((as.map fun a => 2 * layerR a + gridC a).sum : ℝ) + 1 + (layerR m : ℝ) ≤ (layerR t : ℝ) by
  have hnat : (as.map fun a => 2 * layerR a + gridC a).sum + 1 + layerR m ≤ layerR t := by
   exact_mod_cast hreal
  omega
 set k := t - 1 - m with hk_def; have h4k : 4 * k < t := by omega
 have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
 have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; have h3t_lt_4m : (3 : ℝ) * (t : ℝ) < 4 * (m : ℝ) := by exact_mod_cast hdom
 have hsqrt_t_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by linarith); have hsqrt_t_ge1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
 have hterm : ∀ a ∈ as, (2 * layerR a + gridC a : ℝ) ≤ (16 * Real.sqrt (t : ℝ) + 2) * (a : ℝ) := by
  intro a ha; have ha1 : 1 ≤ a := hpos a ha; have ha_le_k : a ≤ k := by
   have := List.le_sum_of_mem ha; omega
  have ha_le_t4 : (a : ℝ) ≤ (t : ℝ) / 4 := by
   have : 4 * a ≤ t := by omega
   have : (4 * a : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
   linarith
  have hsq_a : Real.sqrt (a : ℝ) ≤ Real.sqrt (t : ℝ) / 2 := by
   have hsq4 : (t : ℝ) / 4 = (Real.sqrt (t : ℝ) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
   calc Real.sqrt (a : ℝ)
    ≤ Real.sqrt ((Real.sqrt (t : ℝ) / 2) ^ 2) := by rw [← hsq4]; exact Real.sqrt_le_sqrt ha_le_t4
    _ = Real.sqrt (t : ℝ) / 2 := Real.sqrt_sq (by positivity)
  have hRa : (layerR a : ℝ) ≤ 16 * (a : ℝ) * Real.sqrt (a : ℝ) := layerR_le_layerF a; have hca : (gridC a : ℝ) ≤ 2 * (a : ℝ) := by
   exact_mod_cast le_of_lt (gridC_lt_two_mul ha1)
  have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a; nlinarith
 have hsum_bound :
  ((as.map fun a => 2 * layerR a + gridC a).sum : ℝ) ≤
   (16 * Real.sqrt (t : ℝ) + 2) * (as.sum : ℝ) := by
  clear hsum hpos
  induction as with
  | nil => simp
  | cons a l ih =>
   simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; have h1 := hterm a (List.mem_cons_self ..); have h2 := ih (fun x hx => hterm x (List.mem_cons_of_mem a hx)); linarith
 have hsum_eq : (as.sum : ℝ) = (k : ℝ) := by exact_mod_cast hsum
 have htm_eq : (t : ℝ) - (m : ℝ) = (k : ℝ) + 1 := by
  have : t = m + k + 1 := by omega
  have : (t : ℝ) = (m : ℝ) + (k : ℝ) + 1 := by exact_mod_cast this
  linarith
 have hsq_m_ge : (3 / 4 : ℝ) * Real.sqrt (t : ℝ) ≤ Real.sqrt (m : ℝ) := by
  have h1 : ((3 / 4 : ℝ) * Real.sqrt (t : ℝ)) ^ 2 ≤ (m : ℝ) := by
   rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  calc (3 / 4 : ℝ) * Real.sqrt (t : ℝ)
   = Real.sqrt (((3 / 4 : ℝ) * Real.sqrt (t : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
   _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt h1
 have hsq_m_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (t : ℝ) :=
  Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ t))
 have hident :
  (Real.sqrt (t : ℝ) + Real.sqrt (m : ℝ)) *
   ((t : ℝ) * Real.sqrt (t : ℝ) - (m : ℝ) * Real.sqrt (m : ℝ)) =
  ((t : ℝ) - (m : ℝ)) * ((t : ℝ) + Real.sqrt (t : ℝ) * Real.sqrt (m : ℝ) + (m : ℝ)) := by
  have hst2 : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt (by linarith); have hsm2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmR; nlinarith
 have hdiff_cube :
  (5 / 4 : ℝ) * ((k : ℝ) + 1) * Real.sqrt (t : ℝ) ≤
   (t : ℝ) * Real.sqrt (t : ℝ) - (m : ℝ) * Real.sqrt (m : ℝ) := by
  have hden_pos : 0 < Real.sqrt (t : ℝ) + Real.sqrt (m : ℝ) := by positivity
  have hden_le : Real.sqrt (t : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by linarith
  have hfac_ge : (5 / 2 : ℝ) * (t : ℝ) ≤ (t : ℝ) + Real.sqrt (t : ℝ) * Real.sqrt (m : ℝ) + (m : ℝ) := by
   have hprod : (3 / 4 : ℝ) * (t : ℝ) ≤ Real.sqrt (t : ℝ) * Real.sqrt (m : ℝ) := by
    have hst2 : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt (by linarith); nlinarith
   linarith
  have hmul :
   (Real.sqrt (t : ℝ) + Real.sqrt (m : ℝ)) * ((5 / 4 : ℝ) * ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ≤
   (Real.sqrt (t : ℝ) + Real.sqrt (m : ℝ)) *
    ((t : ℝ) * Real.sqrt (t : ℝ) - (m : ℝ) * Real.sqrt (m : ℝ)) := by
   rw [hident, htm_eq]; have hst2 : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt (by linarith); have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
   nlinarith
  exact le_of_mul_le_mul_left hmul hden_pos
 have hRt : 16 * (t : ℝ) * Real.sqrt (t : ℝ) - 1 < (layerR t : ℝ) := layerF_sub_one_lt_layerR t; have hRm : (layerR m : ℝ) ≤ 16 * (m : ℝ) * Real.sqrt (m : ℝ) := layerR_le_layerF m
 have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; rw [hsum_eq] at hsum_bound; nlinarith
inductive ITree (α : Type*) where
 | node : α → ℤ → List (ITree α) → ITree α
namespace ITree
variable {α : Type*}
def forget : ITree α → OTree α
 | .node v _ cs => .node v (cs.map forget)
@[simp] lemma forget_node (v : α) (u : ℤ) (cs : List (ITree α)) :
 (ITree.node v u cs).forget = OTree.node v (cs.map forget) := by
 rw [forget]
lemma rootSize_lt_of_mem {v : α} {u : ℤ} {cs : List (ITree α)} {c : ITree α} (hc : c ∈ cs) :
 c.forget.size < (ITree.node v u cs).forget.size := by
 rw [forget_node]; exact OTree.size_lt_of_mem (List.mem_map_of_mem hc)
def rootMid : ITree α → ℤ
 | .node _ u _ => u
def rootSize (T : ITree α) : ℕ := T.forget.size
noncomputable def rootLeft (T : ITree α) : ℤ := T.rootMid - (layerR T.rootSize : ℤ)
noncomputable def rootRight (T : ITree α) : ℤ := T.rootMid + (layerR T.rootSize : ℤ)
def shift (d : ℤ) : ITree α → ITree α
 | .node v u cs => .node v (u + d) (cs.map (shift d))
@[simp] lemma shift_node (d : ℤ) (v : α) (u : ℤ) (cs : List (ITree α)) :
 (ITree.node v u cs).shift d = ITree.node v (u + d) (cs.map (shift d)) := by
 rw [shift]
lemma forget_shift (d : ℤ) (T : ITree α) : (T.shift d).forget = T.forget := by
 cases T with
 | node v u cs =>
  rw [shift_node, forget_node, forget_node, List.map_map]; congr 1; refine List.map_congr_left ?_
  intro c hc; exact forget_shift d c
termination_by T.forget.size
decreasing_by exact rootSize_lt_of_mem hc
lemma rootMid_shift (d : ℤ) (T : ITree α) : (T.shift d).rootMid = T.rootMid + d := by
 cases T; simp [rootMid]
lemma rootSize_shift (d : ℤ) (T : ITree α) : (T.shift d).rootSize = T.rootSize := by
 simp [rootSize, forget_shift]
lemma rootLeft_shift (d : ℤ) (T : ITree α) : (T.shift d).rootLeft = T.rootLeft + d := by
 simp only [rootLeft, rootMid_shift, rootSize_shift]; ring
lemma rootRight_shift (d : ℤ) (T : ITree α) : (T.shift d).rootRight = T.rootRight + d := by
 simp only [rootRight, rootMid_shift, rootSize_shift]; ring
def IsValid : ITree α → Prop
 | T@(.node _ u cs) =>
  ((gridC T.rootSize : ℤ) ∣ u) ∧
  (∀ c ∈ cs, IsValid c ∧ T.rootLeft < c.rootLeft ∧ c.rootRight < T.rootRight) ∧
  (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
   (cs[i]'hi).rootRight < (cs[j]'hj).rootLeft)
lemma isValid_shift : ∀ {T : ITree α} {d : ℤ}, T.IsValid →
 ((gridC T.rootSize : ℤ) ∣ d) → (T.shift d).IsValid
 | .node v u cs, d, hT, hd => by
  rw [IsValid] at hT; rcases hT with ⟨hdiv, hch, hsep⟩
  rw [shift_node, IsValid]; refine ⟨?_, ?_, ?_⟩
  · rw [← shift_node, rootSize_shift]; exact dvd_add hdiv hd
  · intro c' hc'; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
    rcases hch c hc with ⟨hcV, hL, hR⟩
    have hsz : c.rootSize ≤ (ITree.node v u cs).rootSize := le_of_lt (rootSize_lt_of_mem hc); have hdvd_c : (gridC c.rootSize : ℤ) ∣ d :=
     dvd_trans (Int.ofNat_dvd.mpr (gridC_dvd_of_le hsz)) hd
    refine ⟨isValid_shift hcV hdvd_c, ?_, ?_⟩
    · rw [← shift_node, rootLeft_shift, rootLeft_shift]; omega
    · rw [← shift_node, rootRight_shift, rootRight_shift]; omega
  · intro i j hi hj hij; simp only [List.length_map] at hi hj ⊢; rw [List.getElem_map, List.getElem_map, rootRight_shift, rootLeft_shift]; have := hsep i j hi hj hij; omega
termination_by T => T.forget.size
decreasing_by exact rootSize_lt_of_mem hc
lemma pack_right (Ts : List (ITree α))
 (hvalid : ∀ T ∈ Ts, T.IsValid ∧ T.rootMid = 0) (z : ℤ) :
 ∃ Ts' : List (ITree α),
  Ts'.map forget = Ts.map forget ∧
  (∀ T' ∈ Ts', T'.IsValid ∧ z + 1 ≤ T'.rootLeft ∧
   T'.rootRight ≤ z + ((Ts.map fun T => 2 * layerR T.rootSize + gridC T.rootSize).sum : ℤ)) ∧
  (∀ i j (hi : i < Ts'.length) (hj : j < Ts'.length), i < j →
   (Ts'[i]'hi).rootRight < (Ts'[j]'hj).rootLeft) := by
 induction Ts generalizing z with
 | nil =>
  exact ⟨[], rfl, by simp, by simp⟩
 | cons T rest ih =>
  have hT := hvalid T (List.mem_cons_self ..); have hrest : ∀ S ∈ rest, S.IsValid ∧ S.rootMid = 0 :=
   fun S hS => hvalid S (List.mem_cons_of_mem T hS)
  set R := (layerR T.rootSize : ℤ); set C := (gridC T.rootSize : ℤ); have hCpos : 0 < C := Nat.cast_pos.mpr (gridC_pos T.rootSize); set a := z + R + C; set u := C * (a / C); have hu_lo : z + 1 + R ≤ u := by
   have hmod : a % C < C := Int.emod_lt_of_pos a hCpos; have hdiv : C * (a / C) + a % C = a := Int.mul_ediv_add_emod a C; omega
  have hu_hi : u ≤ z + R + C := by
   have hmod : 0 ≤ a % C := Int.emod_nonneg a (ne_of_gt hCpos); have hdiv : C * (a / C) + a % C = a := Int.mul_ediv_add_emod a C; omega
  set T' := T.shift u; have hT'_valid : T'.IsValid := isValid_shift hT.1 ⟨a / C, rfl⟩; have hT'_L : T'.rootLeft = u - R := by
   rw [rootLeft_shift]; unfold rootLeft; rw [hT.2]; ring
  have hT'_R : T'.rootRight = u + R := by
   rw [rootRight_shift]; unfold rootRight; rw [hT.2]; ring
  have hR_pos : 0 ≤ R := Nat.cast_nonneg _; have hT'_z1 : z + 1 ≤ T'.rootLeft := by omega
  have hT'_ub : T'.rootRight ≤ z + (2 * R + C) := by omega
  obtain ⟨rest', hmap', hrestV, hrestSep⟩ := ih hrest T'.rootRight; refine ⟨T' :: rest', ?_, ?_, ?_⟩
  · simp [T', forget_shift, hmap']
  · intro S hS; simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rcases List.mem_cons.mp hS with rfl | hSrest
    · refine ⟨hT'_valid, hT'_z1, ?_⟩
      have hnn : (0 : ℤ) ≤ ((rest.map fun X => 2 * layerR X.rootSize + gridC X.rootSize).sum : ℤ) :=
       Nat.cast_nonneg _
      omega
    · rcases hrestV S hSrest with ⟨hSV, hSL, hSR⟩
      refine ⟨hSV, ?_, ?_⟩
      · omega
      · omega
  · intro i j hi hj hij
    cases i with
    | zero =>
     cases j with
     | zero => omega
     | succ j' =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]; have hmem : rest'[j']'(by simp at hj; omega) ∈ rest' := List.getElem_mem _; have hL := (hrestV _ hmem).2.1; omega
    | succ i' =>
     cases j with
     | zero => omega
     | succ j' =>
      simp only [List.getElem_cons_succ]; exact hrestSep i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
lemma pack_left (Ts : List (ITree α))
 (hvalid : ∀ T ∈ Ts, T.IsValid ∧ T.rootMid = 0) (z : ℤ) :
 ∃ Ts' : List (ITree α),
  Ts'.map forget = Ts.map forget ∧
  (∀ T' ∈ Ts', T'.IsValid ∧
   z - ((Ts.map fun T => 2 * layerR T.rootSize + gridC T.rootSize).sum : ℤ) ≤ T'.rootLeft ∧
   T'.rootRight ≤ z - 1) ∧
  (∀ i j (hi : i < Ts'.length) (hj : j < Ts'.length), i < j →
   (Ts'[i]'hi).rootRight < (Ts'[j]'hj).rootLeft) := by
 set B := ((Ts.map fun T => 2 * layerR T.rootSize + gridC T.rootSize).sum : ℤ); obtain ⟨Ts', hmap, hV, hSep⟩ := pack_right Ts hvalid (z - B - 1); refine ⟨Ts', hmap, ?_, hSep⟩
 intro T' hT'; rcases hV T' hT' with ⟨hv, hL, hR⟩
 exact ⟨hv, by omega, by omega⟩
private lemma getElem_cons_sub {β : Type*} (a : β) (l : List β) {k : ℕ}
 (hk : k < (a :: l).length) (hk0 : 0 < k) :
 (a :: l)[k]'hk = l[k - 1]'(by simp at hk; omega) := by
 cases k with
 | zero => omega
 | succ k' => rfl
theorem exists_zero_centered_rep (t : OTree α) :
 ∃ T : ITree α, T.forget = t ∧ T.IsValid ∧ T.rootMid = 0 := by
 cases t with
 | node v cs =>
  set n := (OTree.node v cs).size with hn_def
  by_cases hcs : cs = []
  · subst hcs; refine ⟨.node v 0 [], by simp, ?_, rfl⟩
    rw [IsValid]; exact ⟨dvd_zero _, by simp, by simp⟩
  · have hn2 : 2 ≤ n := by
     cases cs with
     | nil => exact absurd rfl hcs
     | cons c rest =>
      have := c.size_pos; simp only [hn_def, OTree.size, List.map_cons, List.sum_cons]; omega
    have hchild : ∀ c ∈ cs, ∃ T : ITree α, T.forget = c ∧ T.IsValid ∧ T.rootMid = 0 := by
     intro c hc; exact exists_zero_centered_rep c
    choose rep hrep using hchild
    let Ts : List (ITree α) := cs.attach.map fun ⟨c, hc⟩ => rep c hc
    have hTs_forget : Ts.map ITree.forget = cs := by
     simp only [Ts, List.map_map]; have h1 : cs.attach.map (ITree.forget ∘ fun x => rep x.1 x.2) =
      cs.attach.map (fun x => x.1) := by
      refine List.map_congr_left ?_
      intro x _; exact (hrep x.1 x.2).1
     rw [h1]; simp
    have hTs_valid : ∀ T ∈ Ts, T.IsValid ∧ T.rootMid = 0 := by
     intro T hT; rcases List.mem_map.mp hT with ⟨⟨c, hc⟩, _, rfl⟩
     exact (hrep c hc).2
    have hTs_sizes : Ts.map ITree.rootSize = cs.map OTree.size := by
     rw [← hTs_forget]; simp only [List.map_map]
     rfl
    have hsum_sizes : (cs.map OTree.size).sum = n - 1 := by
     simp only [hn_def, OTree.size]; omega
    by_cases hdom : ∃ c ∈ cs, 3 * n < 4 * c.size
    ·
     have hdomT : ∃ (i : ℕ) (hi : i < Ts.length), 3 * n < 4 * (Ts[i]'hi).rootSize := by
      rcases hdom with ⟨c, hc, hlt⟩
      have hc' : c ∈ Ts.map ITree.forget := by rw [hTs_forget]; exact hc
      rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, heq⟩
      rw [List.length_map] at hi; refine ⟨i, hi, ?_⟩
      rw [List.getElem_map] at heq; simpa [ITree.rootSize, heq] using hlt
     rcases hdomT with ⟨idx, hidx, hdom_idx⟩
     set Tdom := Ts[idx]'hidx; set LTs := Ts.take idx; set RTs := Ts.drop (idx + 1); have hTs_eq : Ts = LTs ++ Tdom :: RTs := by
      have h1 := List.take_append_drop idx Ts; have h2 : Ts.drop idx = Tdom :: RTs := List.drop_eq_getElem_cons hidx; rw [← h2, h1]
     have hLvalid : ∀ T ∈ LTs, T.IsValid ∧ T.rootMid = 0 :=
      fun T hT => hTs_valid T (List.mem_of_mem_take hT)
     have hRvalid : ∀ T ∈ RTs, T.IsValid ∧ T.rootMid = 0 :=
      fun T hT => hTs_valid T (List.mem_of_mem_drop hT)
     have hTdomV : Tdom.IsValid ∧ Tdom.rootMid = 0 := hTs_valid Tdom (List.getElem_mem hidx); obtain ⟨LTs', hLmap, hLV, hLSep⟩ := pack_left LTs hLvalid (-(layerR Tdom.rootSize : ℤ))
     obtain ⟨RTs', hRmap, hRV, hRSep⟩ := pack_right RTs hRvalid (layerR Tdom.rootSize : ℤ); set m := Tdom.rootSize; have hmt : m ≤ n - 1 := by
      have hmem : m ∈ cs.map OTree.size := by
       rw [← hTs_sizes]; exact List.mem_map_of_mem (List.getElem_mem hidx)
      have := List.le_sum_of_mem hmem; omega
     set restSizes := (LTs ++ RTs).map ITree.rootSize; have hrest_pos : ∀ a ∈ restSizes, 1 ≤ a := by
      intro a ha; rcases List.mem_map.mp ha with ⟨T, _, rfl⟩
      exact T.forget.size_pos
     have hrest_sum : restSizes.sum = n - 1 - m := by
      have h1 : (Ts.map ITree.rootSize).sum = n - 1 := by rw [hTs_sizes]; exact hsum_sizes
      have h2 : Ts.map ITree.rootSize = LTs.map ITree.rootSize ++ m :: RTs.map ITree.rootSize := by
       conv_lhs => rw [hTs_eq]
       simp [m]
      rw [h2, List.sum_append, List.sum_cons] at h1; simp only [restSizes, List.map_append, List.sum_append]; omega
     have hcap := capacity_with_dominant hn2 hdom_idx hmt restSizes hrest_pos hrest_sum; have hcap_split :
      (LTs.map fun T => 2 * layerR T.rootSize + gridC T.rootSize).sum +
      (RTs.map fun T => 2 * layerR T.rootSize + gridC T.rootSize).sum + 1 ≤
       layerR n - layerR m := by
      simp only [restSizes, List.map_append, List.sum_append, List.map_map] at hcap; exact hcap
     have hRm_le_Rn : layerR m ≤ layerR n := layerR_mono (by omega); set Ts' := LTs' ++ Tdom :: RTs'; have hTs'_forget : Ts'.map ITree.forget = cs := by
      rw [← hTs_forget, hTs_eq]; simp [Ts', hLmap, hRmap]
     refine ⟨.node v 0 Ts', ?_, ?_, rfl⟩
     · simp [hTs'_forget]
     · rw [IsValid]; refine ⟨dvd_zero _, ?_, ?_⟩
       · intro c hc; have hrootL : (ITree.node v 0 Ts').rootLeft = -(layerR n : ℤ) := by
          simp [ITree.rootLeft, ITree.rootMid, ITree.rootSize, hTs'_forget, hn_def]
         have hrootR : (ITree.node v 0 Ts').rootRight = (layerR n : ℤ) := by
          simp [ITree.rootRight, ITree.rootMid, ITree.rootSize, hTs'_forget, hn_def]
         rw [hrootL, hrootR]; simp only [Ts', List.mem_append, List.mem_cons] at hc; rcases hc with hL | rfl | hR
         · rcases hLV c hL with ⟨hcV, hcL, hcR⟩
           refine ⟨hcV, ?_, ?_⟩ <;> omega
         · refine ⟨hTdomV.1, ?_, ?_⟩
           · have h1 : Tdom.rootLeft = -(layerR m : ℤ) := by
              unfold ITree.rootLeft; rw [hTdomV.2]; simp [m]
             rw [h1]; omega
           · have h1 : Tdom.rootRight = (layerR m : ℤ) := by
              unfold ITree.rootRight; rw [hTdomV.2]; simp [m]
             rw [h1]; omega
         · rcases hRV c hR with ⟨hcV, hcL, hcR⟩
           refine ⟨hcV, ?_, ?_⟩ <;> omega
       · intro i j hi hj hij; have hTdomL : Tdom.rootLeft = -(layerR m : ℤ) := by
          unfold ITree.rootLeft; rw [hTdomV.2]; simp [m]
         have hTdomR : Tdom.rootRight = (layerR m : ℤ) := by
          unfold ITree.rootRight; rw [hTdomV.2]; simp [m]
         by_cases hiL : i < LTs'.length
         · by_cases hjL : j < LTs'.length
           · simp only [Ts', List.getElem_append_left hiL, List.getElem_append_left hjL]; exact hLSep i j hiL hjL hij
           · rw [List.getElem_append_left hiL]; have hciR : (LTs'[i]'hiL).rootRight ≤ -(layerR m : ℤ) - 1 :=
              (hLV _ (List.getElem_mem hiL)).2.2
             by_cases hjEq : j = LTs'.length
             · subst hjEq; simp [Ts', hTdomL]; omega
             · have hjR : j - LTs'.length - 1 < RTs'.length := by
                simp only [Ts', List.length_append, List.length_cons] at hj; omega
               have hge : Ts'[j]'hj = RTs'[j - LTs'.length - 1]'hjR := by
                simp only [Ts']; rw [List.getElem_append_right (by omega), getElem_cons_sub _ _ _ (by omega)]
               rw [hge]; have hcjL : (layerR m : ℤ) + 1 ≤ (RTs'[j - LTs'.length - 1]'hjR).rootLeft :=
                (hRV _ (List.getElem_mem hjR)).2.1
               omega
         · by_cases hiEq : i = LTs'.length
           · subst hiEq; have hjR : j - LTs'.length - 1 < RTs'.length := by
              simp only [Ts', List.length_append, List.length_cons] at hj; omega
             have hi_eq : Ts'[LTs'.length]'hi = Tdom := by simp [Ts']
             have hj_eq : Ts'[j]'hj = RTs'[j - LTs'.length - 1]'hjR := by
              simp only [Ts']; rw [List.getElem_append_right (by omega), getElem_cons_sub _ _ _ (by omega)]
             rw [hi_eq, hj_eq, hTdomR]; have hcjL := (hRV _ (List.getElem_mem hjR)).2.1; omega
           · have hiR : i - LTs'.length - 1 < RTs'.length := by
              simp only [Ts', List.length_append, List.length_cons] at hi; omega
             have hjR : j - LTs'.length - 1 < RTs'.length := by
              simp only [Ts', List.length_append, List.length_cons] at hj; omega
             have hi_eq : Ts'[i]'hi = RTs'[i - LTs'.length - 1]'hiR := by
              simp only [Ts']; rw [List.getElem_append_right (by omega), getElem_cons_sub _ _ _ (by omega)]
             have hj_eq : Ts'[j]'hj = RTs'[j - LTs'.length - 1]'hjR := by
              simp only [Ts']; rw [List.getElem_append_right (by omega), getElem_cons_sub _ _ _ (by omega)]
             rw [hi_eq, hj_eq]; exact hRSep _ _ hiR hjR (by omega)
    ·
     push Not at hdom; obtain ⟨Ts', hmap, hV, hSep⟩ := pack_right Ts hTs_valid (-(layerR n : ℤ)); have hpos_sz : ∀ a ∈ cs.map OTree.size, 1 ≤ a := by
      intro a ha; rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
      exact c.size_pos
     have hsmall_sz : ∀ a ∈ cs.map OTree.size, 4 * a ≤ 3 * n := by
      intro a ha; rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
      exact hdom c hc
     have hcap := capacity_no_dominant hn2 (cs.map OTree.size) hpos_sz hsum_sizes hsmall_sz; have hcap' : (Ts.map fun T => 2 * layerR T.rootSize + gridC T.rootSize).sum + 1 ≤ 2 * layerR n := by
      have hmap_eq : (Ts.map fun T => 2 * layerR T.rootSize + gridC T.rootSize) =
       (cs.map OTree.size).map (fun a => 2 * layerR a + gridC a) := by
       rw [← hTs_sizes]; exact (List.map_map (g := fun a => 2 * layerR a + gridC a)
        (f := ITree.rootSize) (l := Ts)).symm
      rw [hmap_eq]; exact hcap
     have hTs'_forget : Ts'.map ITree.forget = cs := by rw [hmap, hTs_forget]
     refine ⟨.node v 0 Ts', ?_, ?_, rfl⟩
     · simp [hTs'_forget]
     · rw [IsValid]; refine ⟨dvd_zero _, ?_, hSep⟩
       intro c hc; have hrootL : (ITree.node v 0 Ts').rootLeft = -(layerR n : ℤ) := by
        simp [ITree.rootLeft, ITree.rootMid, ITree.rootSize, hTs'_forget, hn_def]
       have hrootR : (ITree.node v 0 Ts').rootRight = (layerR n : ℤ) := by
        simp [ITree.rootRight, ITree.rootMid, ITree.rootSize, hTs'_forget, hn_def]
       rw [hrootL, hrootR]; rcases hV c hc with ⟨hcV, hcL, hcR⟩
       exact ⟨hcV, by omega, by omega⟩
termination_by t.size
decreasing_by exact OTree.size_lt_of_mem hc
noncomputable def toIntervals : ITree α → List (α × (ℤ × ℤ))
 | T@(.node v _ cs) => (v, (T.rootLeft, T.rootRight)) :: (cs.map toIntervals).flatten
lemma toIntervals_map_fst (T : ITree α) :
 T.toIntervals.map Prod.fst = T.forget.preorder := by
 cases T with
 | node v u cs =>
  simp only [toIntervals, forget, OTree.preorder, List.map_cons, List.map_flatten, List.map_map]; congr 1; congr 1; refine List.map_congr_left ?_
  intro c hc; exact toIntervals_map_fst c
termination_by T.forget.size
decreasing_by exact rootSize_lt_of_mem hc
lemma mem_toIntervals_bounds : ∀ {T : ITree α} (_ : T.IsValid) {x : α} {I : ℤ × ℤ},
 (x, I) ∈ T.toIntervals →
 T.rootLeft ≤ I.1 ∧ I.2 ≤ T.rootRight ∧ I.1 < I.2
 | .node v u cs, hT, x, I, hmem => by
  rw [IsValid] at hT; rcases hT with ⟨_, hch, _⟩
  simp only [toIntervals, List.mem_cons, List.mem_flatten, List.mem_map] at hmem; rcases hmem with hhead | ⟨l, ⟨c, hc, rfl⟩, hx⟩
  · rcases Prod.mk.inj hhead with ⟨_, rfl⟩
    have hR : 16 ≤ layerR (ITree.node v u cs).rootSize :=
     layerR_pos (OTree.size_pos _)
    unfold rootLeft rootRight; omega
  · rcases hch c hc with ⟨hcV, hL, hR⟩
    have hb := mem_toIntervals_bounds hcV hx; omega
termination_by T => T.forget.size
decreasing_by exact rootSize_lt_of_mem hc
lemma mem_toIntervals_layer : ∀ {T : ITree α} (_ : T.IsValid) {x : α} {I : ℤ × ℤ},
 (x, I) ∈ T.toIntervals →
 ∃ s : ℕ, 1 ≤ s ∧ s ≤ T.rootSize ∧ ∃ u : ℤ,
  ((gridC s : ℤ) ∣ u) ∧ I = (u - (layerR s : ℤ), u + (layerR s : ℤ)) ∧
  T.rootLeft ≤ u - (layerR s : ℤ) ∧ u + (layerR s : ℤ) ≤ T.rootRight
 | .node v u cs, hT, x, I, hmem => by
  rw [IsValid] at hT; rcases hT with ⟨hdiv, hch, _⟩
  simp only [toIntervals, List.mem_cons, List.mem_flatten, List.mem_map] at hmem; rcases hmem with hhead | ⟨l, ⟨c, hc, rfl⟩, hx⟩
  · rcases Prod.mk.inj hhead with ⟨_, rfl⟩
    exact ⟨(ITree.node v u cs).rootSize, OTree.size_pos _, le_rfl, u, hdiv, rfl, le_rfl, le_rfl⟩
  · rcases hch c hc with ⟨hcV, hL, hR⟩
    obtain ⟨s, hs1, hsle, u', hdvd, hI, hIL, hIR⟩ := mem_toIntervals_layer hcV hx; have hcs : c.rootSize ≤ (ITree.node v u cs).rootSize := le_of_lt (rootSize_lt_of_mem hc)
    exact ⟨s, hs1, le_trans hsle hcs, u', hdvd, hI, by omega, by omega⟩
termination_by T => T.forget.size
decreasing_by exact rootSize_lt_of_mem hc
lemma toIntervals_left_strictMono : ∀ {T : ITree α} (_ : T.IsValid),
 (T.toIntervals.map (fun p => p.2.1)).Pairwise (· < ·)
 | .node v u cs, hT => by
  rw [IsValid] at hT; rcases hT with ⟨_, hch, hsep⟩
  simp only [toIntervals, List.map_cons, List.pairwise_cons]; refine ⟨?_, ?_⟩
  · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨⟨a, I⟩, hmem, rfl⟩
    rw [List.mem_flatten] at hmem; rcases hmem with ⟨l, hl, ha⟩
    rw [List.mem_map] at hl; rcases hl with ⟨c, hc, rfl⟩
    rcases hch c hc with ⟨hcV, hL, _⟩
    have hb := mem_toIntervals_bounds hcV ha; dsimp only; omega
  · rw [List.map_flatten, List.map_map, List.pairwise_flatten]; refine ⟨?_, ?_⟩
    · intro l hl; rw [List.mem_map] at hl; rcases hl with ⟨c, hc, rfl⟩
      exact toIntervals_left_strictMono (hch c hc).1
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp only [List.length_map] at hi hj; rw [List.getElem_map, List.getElem_map]; intro a ha b hb; simp only [Function.comp_apply, List.mem_map] at ha hb
      rcases ha with ⟨⟨va, Ia⟩, ha', rfl⟩
      rcases hb with ⟨⟨vb, Ib⟩, hb', rfl⟩
      have hba := mem_toIntervals_bounds (hch _ (List.getElem_mem hi)).1 ha'; have hbb := mem_toIntervals_bounds (hch _ (List.getElem_mem hj)).1 hb'; have hs := hsep i j hi hj hij; dsimp only; omega
termination_by T => T.forget.size
decreasing_by exact rootSize_lt_of_mem hc
noncomputable def toIntervalsRevPost : ITree α → List (α × (ℤ × ℤ))
 | T@(.node v _ cs) =>
  (v, (T.rootLeft, T.rootRight)) :: (cs.reverse.map toIntervalsRevPost).flatten
lemma toIntervalsRevPost_map_fst (T : ITree α) :
 T.toIntervalsRevPost.map Prod.fst = T.forget.revPostorder := by
 cases T with
 | node v u cs =>
  simp only [toIntervalsRevPost, forget_node, OTree.revPostorder, List.map_cons,
   List.map_flatten, List.map_map, ← List.map_reverse]
  congr 1; congr 1; refine List.map_congr_left ?_
  intro c hc; have hc' : c ∈ cs := List.mem_reverse.mp hc; exact toIntervalsRevPost_map_fst c
termination_by T.forget.size
decreasing_by exact rootSize_lt_of_mem hc'
lemma mem_toIntervalsRevPost_iff (T : ITree α) (p : α × (ℤ × ℤ)) :
 p ∈ T.toIntervalsRevPost ↔ p ∈ T.toIntervals := by
 cases T with
 | node v u cs =>
  simp only [toIntervalsRevPost, toIntervals, List.mem_cons, List.mem_flatten, List.mem_map]; constructor
  · rintro (rfl | ⟨l, ⟨c, hc, rfl⟩, hp⟩)
    · exact Or.inl rfl
    · right; have hc' : c ∈ cs := List.mem_reverse.mp hc; exact ⟨c.toIntervals, ⟨c, hc', rfl⟩, (mem_toIntervalsRevPost_iff c p).mp hp⟩
  · rintro (rfl | ⟨l, ⟨c, hc, rfl⟩, hp⟩)
    · exact Or.inl rfl
    · right; exact ⟨c.toIntervalsRevPost, ⟨c, List.mem_reverse.mpr hc, rfl⟩,
       (mem_toIntervalsRevPost_iff c p).mpr hp⟩
termination_by T.forget.size
decreasing_by
 · exact rootSize_lt_of_mem hc'
 · exact rootSize_lt_of_mem hc
lemma toIntervalsRevPost_right_strictAnti : ∀ {T : ITree α} (_ : T.IsValid),
 (T.toIntervalsRevPost.map (fun p => p.2.2)).Pairwise (· > ·)
 | .node v u cs, hT => by
  rw [IsValid] at hT; rcases hT with ⟨_, hch, hsep⟩
  simp only [toIntervalsRevPost, List.map_cons, List.pairwise_cons]; refine ⟨?_, ?_⟩
  · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨⟨a, I⟩, hmem, rfl⟩
    rw [List.mem_flatten] at hmem; rcases hmem with ⟨l, hl, ha⟩
    rw [List.mem_map] at hl; rcases hl with ⟨c, hc, rfl⟩
    have hc' : c ∈ cs := List.mem_reverse.mp hc; have ha' := (mem_toIntervalsRevPost_iff c (a, I)).mp ha; rcases hch c hc' with ⟨hcV, _, hR⟩
    have hb := mem_toIntervals_bounds hcV ha'; dsimp only; omega
  · rw [List.map_flatten, List.map_map, List.pairwise_flatten]; refine ⟨?_, ?_⟩
    · intro l hl; rw [List.mem_map] at hl; rcases hl with ⟨c, hc, rfl⟩
      have hc' : c ∈ cs := List.mem_reverse.mp hc; exact toIntervalsRevPost_right_strictAnti (hch c hc').1
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp only [List.length_map, List.length_reverse] at hi hj; rw [List.getElem_map, List.getElem_map]; intro a ha b hb
      simp only [Function.comp_apply, List.mem_map] at ha hb; rcases ha with ⟨⟨va, Ia⟩, ha', rfl⟩
      rcases hb with ⟨⟨vb, Ib⟩, hb', rfl⟩
      rw [List.getElem_reverse] at ha' hb'; set i' := cs.length - 1 - i; set j' := cs.length - 1 - j; have hi' : i' < cs.length := by omega
      have hj' : j' < cs.length := by omega
      have hji' : j' < i' := by omega
      have ha'' := (mem_toIntervalsRevPost_iff _ _).mp ha'; have hb'' := (mem_toIntervalsRevPost_iff _ _).mp hb'; have hba := mem_toIntervals_bounds (hch _ (List.getElem_mem hi')).1 ha''
      have hbb := mem_toIntervals_bounds (hch _ (List.getElem_mem hj')).1 hb''; have hs := hsep j' i' hj' hi' hji'; dsimp only; omega
termination_by T => T.forget.size
decreasing_by exact rootSize_lt_of_mem hc'
end ITree
noncomputable def univW (n : ℕ) : ℕ := gridC (layerR n + 1)
lemma layerR_lt_univW (n : ℕ) : layerR n < univW n := by
 have := le_gridC (layerR n + 1); unfold univW; omega
lemma gridC_dvd_univW {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : gridC i ∣ univW n := by
 apply gridC_dvd_of_le
 have h1 : i ≤ layerR n := by
  have hRn : (16 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) - 1 < (layerR n : ℝ) :=
   layerF_sub_one_lt_layerR n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hi hin)
  have hsq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
   rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hlt : (n : ℝ) < (layerR n : ℝ) := by nlinarith
  have hltN : n < layerR n := by exact_mod_cast hlt
  omega
 omega
noncomputable def univIntervals (n : ℕ) : Finset (ℤ × ℤ) :=
 (Finset.Icc 1 n).biUnion fun i =>
  (Finset.range (2 * univW n / gridC i + 1)).image fun j =>
   ((j * gridC i : ℕ) - (layerR i : ℤ), (j * gridC i : ℕ) + (layerR i : ℤ))
lemma shifted_intervals_subset_univ {α : Type*} {T : ITree α} (hT : T.IsValid)
 (hmid : T.rootMid = 0) (hn : 1 ≤ T.rootSize) :
 ∀ p ∈ (T.shift (univW T.rootSize : ℤ)).toIntervals, p.2 ∈ univIntervals T.rootSize := by
 set n := T.rootSize; have hW_dvd : (gridC n : ℤ) ∣ (univW n : ℤ) :=
  Int.ofNat_dvd.mpr (gridC_dvd_univW hn le_rfl)
 have hTsV : (T.shift (univW n : ℤ)).IsValid := ITree.isValid_shift hT hW_dvd; intro ⟨x, I⟩ hmem; obtain ⟨s, hs1, hsn, u, hdvd, hI, hIL, hIR⟩ := ITree.mem_toIntervals_layer hTsV hmem
 have hsz : (T.shift (univW n : ℤ)).rootSize = n := ITree.rootSize_shift _ _; rw [hsz] at hsn; have hL : (T.shift (univW n : ℤ)).rootLeft = (univW n : ℤ) - (layerR n : ℤ) := by
  rw [ITree.rootLeft_shift]; unfold ITree.rootLeft; rw [hmid]; ring
 have hR : (T.shift (univW n : ℤ)).rootRight = (univW n : ℤ) + (layerR n : ℤ) := by
  rw [ITree.rootRight_shift]; unfold ITree.rootRight; rw [hmid]; ring
 rw [hL] at hIL; rw [hR] at hIR; have hRnW : layerR n < univW n := layerR_lt_univW n; have hRs_nn : (0 : ℤ) ≤ (layerR s : ℤ) := Nat.cast_nonneg _; have hu_nn : 0 ≤ u := by omega
 have hu_le : u ≤ 2 * (univW n : ℤ) := by omega
 rcases hdvd with ⟨q, hq⟩
 have hcs_pos : (0 : ℤ) < (gridC s : ℤ) := by exact_mod_cast gridC_pos s
 have hq_nn : 0 ≤ q := by nlinarith
 set j : ℕ := q.toNat; have hj_eq : (j : ℤ) = q := Int.toNat_of_nonneg hq_nn; have hu_eq : u = ((j * gridC s : ℕ) : ℤ) := by
  rw [hq, ← hj_eq]; push_cast; ring
 have hj_le : j ≤ 2 * univW n / gridC s := by
  rw [Nat.le_div_iff_mul_le (gridC_pos s)]; have : ((j * gridC s : ℕ) : ℤ) ≤ ((2 * univW n : ℕ) : ℤ) := by
   rw [← hu_eq]; push_cast; exact hu_le
  exact_mod_cast this
 unfold univIntervals; rw [Finset.mem_biUnion]; refine ⟨s, Finset.mem_Icc.mpr ⟨hs1, hsn⟩, ?_⟩
 rw [Finset.mem_image]; refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
 rw [hI, hu_eq]
lemma dyadic_gridC_sum (k : ℕ) :
 ∑ i ∈ Finset.Icc 1 (2 ^ k), (2 ^ k / gridC i) ≤ (k + 1) * 2 ^ k := by
 induction k with
 | zero =>
  norm_num [gridC]
 | succ k ih =>
  have hsplit : Finset.Icc 1 (2 ^ (k + 1)) =
   Finset.Icc 1 (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
   ext x; simp only [Finset.mem_Icc, Finset.mem_union]; have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
   rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]; have hfirst : ∑ i ∈ Finset.Icc 1 (2 ^ k), (2 ^ (k + 1) / gridC i) =
   2 * ∑ i ∈ Finset.Icc 1 (2 ^ k), (2 ^ k / gridC i) := by
   rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_
   intro i hi; simp only [Finset.mem_Icc] at hi; have hdvd : gridC i ∣ 2 ^ k := by
    have := gridC_dvd_of_le hi.2; simpa [gridC, Nat.clog_pow 2 k (by norm_num)] using this
   rw [pow_succ', Nat.mul_div_assoc 2 hdvd]
  have hsecond : ∑ i ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)), (2 ^ (k + 1) / gridC i) ≤ 2 ^ k := by
   have hterm : ∀ i ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)), 2 ^ (k + 1) / gridC i = 1 := by
    intro i hi; simp only [Finset.mem_Icc] at hi; have hclog : Nat.clog 2 i = k + 1 := by
     apply le_antisymm
     · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr hi.2
     · have : k < Nat.clog 2 i := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega); omega
    simp [gridC, hclog]
   rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]; simp only [smul_eq_mul, mul_one]; have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
   omega
  rw [hfirst]; have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  calc 2 * ∑ i ∈ Finset.Icc 1 (2 ^ k), (2 ^ k / gridC i) +
   ∑ i ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)), (2 ^ (k + 1) / gridC i)
   ≤ 2 * ((k + 1) * 2 ^ k) + 2 ^ k := by gcongr
   _ ≤ (k + 1 + 1) * 2 ^ (k + 1) := by rw [hpow]; ring_nf; omega
lemma univIntervals_card_le (n : ℕ) :
 (univIntervals n).card ≤ n + 2 * univW n * (Nat.clog 2 n + 1) := by
 by_cases hn : n = 0
 · subst hn; simp [univIntervals]
 have hn1 : 1 ≤ n := by omega
 unfold univIntervals
 calc ((Finset.Icc 1 n).biUnion fun i =>
  (Finset.range (2 * univW n / gridC i + 1)).image fun j =>
   ((j * gridC i : ℕ) - (layerR i : ℤ), (j * gridC i : ℕ) + (layerR i : ℤ))).card
  ≤ ∑ i ∈ Finset.Icc 1 n,
   ((Finset.range (2 * univW n / gridC i + 1)).image fun j =>
    ((j * gridC i : ℕ) - (layerR i : ℤ), (j * gridC i : ℕ) + (layerR i : ℤ))).card :=
   Finset.card_biUnion_le
  _ ≤ ∑ i ∈ Finset.Icc 1 n, (2 * univW n / gridC i + 1) := by
   refine Finset.sum_le_sum fun i _ => ?_
   exact le_trans Finset.card_image_le (by simp)
  _ = (∑ i ∈ Finset.Icc 1 n, (2 * univW n / gridC i)) + n := by
   rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]; simp only [smul_eq_mul, mul_one]; omega
  _ ≤ 2 * univW n * (Nat.clog 2 n + 1) + n := by
   gcongr
   set k := Nat.clog 2 n; have hnk : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n; have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (2 ^ k) :=
    Finset.Icc_subset_Icc_right hnk
   have hdvd_kn : 2 ^ k ∣ univW n := by
    have := gridC_dvd_univW hn1 le_rfl; simpa [gridC, k] using this
   rcases hdvd_kn with ⟨q, hq⟩
   calc ∑ i ∈ Finset.Icc 1 n, (2 * univW n / gridC i)
    ≤ ∑ i ∈ Finset.Icc 1 (2 ^ k), (2 * univW n / gridC i) :=
     Finset.sum_le_sum_of_subset hsub
    _ = 2 * q * ∑ i ∈ Finset.Icc 1 (2 ^ k), (2 ^ k / gridC i) := by
     rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
     simp only [Finset.mem_Icc] at hi; have hdvd : gridC i ∣ 2 ^ k := by
      have := gridC_dvd_of_le hi.2; simpa [gridC, Nat.clog_pow 2 k (by norm_num)] using this
     rw [hq, show 2 * (2 ^ k * q) = (2 * q) * 2 ^ k by ring,
      Nat.mul_div_assoc (2 * q) hdvd]
    _ ≤ 2 * q * ((k + 1) * 2 ^ k) := Nat.mul_le_mul_left _ (dyadic_gridC_sum k)
    _ = 2 * univW n * (k + 1) := by rw [hq]; ring
  _ = n + 2 * univW n * (Nat.clog 2 n + 1) := Nat.add_comm ..
lemma pow_four_le_two_pow (m : ℕ) : m ^ 4 ≤ 256 * 2 ^ m := by
 induction m with
 | zero => norm_num
 | succ m ih =>
  by_cases hm : m ≤ 5
  · interval_cases m <;> norm_num
  · have hm6 : 6 ≤ m := by omega
    have hstep : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
     have h1 : m ^ 3 * 6 ≤ m ^ 4 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hm6
     have h2 : m ^ 2 * 6 ≤ m ^ 3 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hm6
     have h3 : m * 6 ≤ m ^ 2 := by rw [pow_succ, pow_one]; exact Nat.mul_le_mul_left _ hm6
     have h4 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
     omega
    calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := hstep
     _ ≤ 2 * (256 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
     _ = 256 * 2 ^ (m + 1) := by rw [pow_succ']; ring
noncomputable def univBound (n : ℕ) : ℕ :=
 max 3 (n + 2 * univW n * (Nat.clog 2 n + 1))
lemma univBound_isLittleO :
 (fun n : ℕ => (univBound n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
 rw [Asymptotics.isLittleO_iff]; intro c hc; have hN : ∃ N : ℕ, 1 ≤ N ∧ (500 : ℝ) < c * Real.sqrt (Real.sqrt (N : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((500 / c) ^ 4); refine ⟨max 1 M, le_max_left _ _, ?_⟩
  have hM' : (500 / c) ^ 4 < (max 1 M : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_right 1 M); have hpos : 0 < 500 / c := div_pos (by norm_num) hc; have h1 : (500 / c) ^ 2 < Real.sqrt (max 1 M : ℝ) := by
   rw [← Real.sqrt_sq (sq_nonneg (500 / c))]; apply Real.sqrt_lt_sqrt (by positivity)
   linarith [show ((500 / c) ^ 2) ^ 2 = (500 / c) ^ 4 by ring]
  have h2 : 500 / c < Real.sqrt (Real.sqrt (max 1 M : ℝ)) := by
   rw [← Real.sqrt_sq (le_of_lt hpos)]; exact Real.sqrt_lt_sqrt (by positivity) h1
  have h3 : 500 < Real.sqrt (Real.sqrt (max 1 M : ℝ)) * c := (div_lt_iff₀ hc).mp h2; have hcast : ((max 1 M : ℕ) : ℝ) = max (1 : ℝ) (M : ℝ) := by push_cast; rfl
  rw [hcast]; linarith
 rcases hN with ⟨N, hN1, hNc⟩
 rw [Filter.eventually_atTop]; refine ⟨N, fun n hn => ?_⟩
 have hn1 : 1 ≤ n := le_trans hN1 hn; have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
 have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnR
 have hsq2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsq1
 have hW : (univW n : ℝ) ≤ 34 * (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hlt : univW n < 2 * (layerR n + 1) := gridC_lt_two_mul (by omega); have hltR : (univW n : ℝ) ≤ 2 * ((layerR n : ℝ) + 1) := by exact_mod_cast le_of_lt hlt
  have hRn : (layerR n : ℝ) ≤ 16 * (n : ℝ) * Real.sqrt (n : ℝ) := layerR_le_layerF n; nlinarith
 have hclog : (Nat.clog 2 n : ℝ) ≤ 5 * Real.sqrt (Real.sqrt (n : ℝ)) := by
  have h1 : (Nat.clog 2 n) ^ 4 ≤ 256 * gridC n := pow_four_le_two_pow (Nat.clog 2 n); have h2 : gridC n < 2 * n := gridC_lt_two_mul hn1; have h3 : ((Nat.clog 2 n : ℝ)) ^ 4 ≤ 512 * (n : ℝ) := by
   have : (Nat.clog 2 n) ^ 4 ≤ 512 * n := by omega
   exact_mod_cast this
  have h4 : (5 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 = 625 * (n : ℝ) := by
   have hsq_sq : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 = (n : ℝ) := by
    calc (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4
     = ((Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) ^ 2 := by ring
     _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
     _ = (n : ℝ) := Real.sq_sqrt (by linarith)
   rw [mul_pow, hsq_sq]; norm_num
  by_contra hlt
  push Not at hlt; have hpow : (5 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 < ((Nat.clog 2 n : ℝ)) ^ 4 :=
   pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith
 have hbound : (univBound n : ℝ) ≤ 500 * (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hmain : (n : ℝ) + 2 * (univW n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ≤
   500 * (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
   have h1 : (Nat.clog 2 n : ℝ) + 1 ≤ 6 * Real.sqrt (Real.sqrt (n : ℝ)) := by linarith
   have h2 : 2 * (univW n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ≤
    2 * (34 * (n : ℝ) * Real.sqrt (n : ℝ)) * (6 * Real.sqrt (Real.sqrt (n : ℝ))) := by
    have hWnn : 0 ≤ (univW n : ℝ) := Nat.cast_nonneg _; have hcnn : 0 ≤ (Nat.clog 2 n : ℝ) + 1 := by positivity
    nlinarith
   nlinarith
  unfold univBound; have hmax : ((max 3 (n + 2 * univW n * (Nat.clog 2 n + 1)) : ℕ) : ℝ) =
   max (3 : ℝ) ((n : ℝ) + 2 * (univW n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) := by
   push_cast; rfl
  rw [hmax]; exact max_le (by nlinarith) hmain
 rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]; have hN_le_n : Real.sqrt (Real.sqrt (N : ℝ)) ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hn))
 have hc_ge : (500 : ℝ) ≤ c * Real.sqrt (Real.sqrt (n : ℝ)) := by
  have := mul_le_mul_of_nonneg_left hN_le_n (le_of_lt hc); linarith
 have hprod : Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) := by
  rw [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (by linarith)]
 calc (univBound n : ℝ)
  ≤ 500 * (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := hbound
  _ ≤ (c * Real.sqrt (Real.sqrt (n : ℝ))) * (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
   gcongr
  _ = c * ((n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)))) := by
   ring
  _ = c * (n : ℝ) ^ 2 := by rw [hprod]; ring
def ltX (a b : ℤ × ℤ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
def ltY (a b : ℤ × ℤ) : Prop := b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 < b.1)
instance : DecidableRel ltX := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableRel ltY := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
lemma ltX_irrefl (a : ℤ × ℤ) : ¬ ltX a a := by unfold ltX; omega
lemma ltX_trans {a b c : ℤ × ℤ} (h1 : ltX a b) (h2 : ltX b c) : ltX a c := by
 unfold ltX at *; omega
lemma ltX_trichotomy (a b : ℤ × ℤ) : ltX a b ∨ a = b ∨ ltX b a := by
 unfold ltX; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
 rcases lt_trichotomy a1 b1 with h | rfl | h
 · exact Or.inl (Or.inl h)
 · rcases lt_trichotomy a2 b2 with h2 | rfl | h2
   · exact Or.inl (Or.inr ⟨rfl, h2⟩)
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
 · exact Or.inr (Or.inr (Or.inl h))
lemma ltY_irrefl (a : ℤ × ℤ) : ¬ ltY a a := by unfold ltY; omega
lemma ltY_trans {a b c : ℤ × ℤ} (h1 : ltY a b) (h2 : ltY b c) : ltY a c := by
 unfold ltY at *; omega
lemma ltY_trichotomy (a b : ℤ × ℤ) : ltY a b ∨ a = b ∨ ltY b a := by
 unfold ltY; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
 rcases lt_trichotomy b2 a2 with h | heq | h
 · exact Or.inl (Or.inl h)
 · subst heq; rcases lt_trichotomy a1 b1 with h1 | rfl | h1
   · exact Or.inl (Or.inr ⟨rfl, h1⟩)
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩))
 · exact Or.inr (Or.inr (Or.inl h))
noncomputable def rankX (n : ℕ) (I : ℤ × ℤ) : ℕ :=
 ((univIntervals n).filter fun J => ltX J I).card
noncomputable def rankY (n : ℕ) (I : ℤ × ℤ) : ℕ :=
 ((univIntervals n).filter fun J => ltY J I).card
lemma rankX_lt {n : ℕ} {I : ℤ × ℤ} (hI : I ∈ univIntervals n) :
 rankX n I < (univIntervals n).card := by
 unfold rankX; apply Finset.card_lt_card
 rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨I, hI, by simp [ltX_irrefl]⟩
lemma rankY_lt {n : ℕ} {I : ℤ × ℤ} (hI : I ∈ univIntervals n) :
 rankY n I < (univIntervals n).card := by
 unfold rankY; apply Finset.card_lt_card
 rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨I, hI, by simp [ltY_irrefl]⟩
lemma rankX_strictMono {n : ℕ} {I₁ I₂ : ℤ × ℤ} (h1 : I₁ ∈ univIntervals n)
 (_ : I₂ ∈ univIntervals n) (hlt : ltX I₁ I₂) : rankX n I₁ < rankX n I₂ := by
 unfold rankX; apply Finset.card_lt_card
 rw [Finset.ssubset_iff_subset_ne]; refine ⟨?_, ?_⟩
 · intro J hJ; simp only [Finset.mem_filter] at hJ ⊢; exact ⟨hJ.1, ltX_trans hJ.2 hlt⟩
 · intro heq; have hmem : I₁ ∈ (univIntervals n).filter (fun J => ltX J I₂) :=
    Finset.mem_filter.mpr ⟨h1, hlt⟩
   rw [← heq, Finset.mem_filter] at hmem; exact ltX_irrefl I₁ hmem.2
lemma rankY_strictMono {n : ℕ} {I₁ I₂ : ℤ × ℤ} (h1 : I₁ ∈ univIntervals n)
 (_ : I₂ ∈ univIntervals n) (hlt : ltY I₁ I₂) : rankY n I₁ < rankY n I₂ := by
 unfold rankY; apply Finset.card_lt_card
 rw [Finset.ssubset_iff_subset_ne]; refine ⟨?_, ?_⟩
 · intro J hJ; simp only [Finset.mem_filter] at hJ ⊢; exact ⟨hJ.1, ltY_trans hJ.2 hlt⟩
 · intro heq; have hmem : I₁ ∈ (univIntervals n).filter (fun J => ltY J I₂) :=
    Finset.mem_filter.mpr ⟨h1, hlt⟩
   rw [← heq, Finset.mem_filter] at hmem; exact ltY_irrefl I₁ hmem.2
lemma rankX_lt_iff {n : ℕ} {I₁ I₂ : ℤ × ℤ} (h1 : I₁ ∈ univIntervals n)
 (h2 : I₂ ∈ univIntervals n) : rankX n I₁ < rankX n I₂ ↔ ltX I₁ I₂ := by
 constructor
 · intro hlt; rcases ltX_trichotomy I₁ I₂ with h | rfl | h
   · exact h
   · omega
   · have := rankX_strictMono h2 h1 h; omega
 · exact rankX_strictMono h1 h2
lemma rankY_lt_iff {n : ℕ} {I₁ I₂ : ℤ × ℤ} (h1 : I₁ ∈ univIntervals n)
 (h2 : I₂ ∈ univIntervals n) : rankY n I₁ < rankY n I₂ ↔ ltY I₁ I₂ := by
 constructor
 · intro hlt; rcases ltY_trichotomy I₁ I₂ with h | rfl | h
   · exact h
   · omega
   · have := rankY_strictMono h2 h1 h; omega
 · exact rankY_strictMono h1 h2
lemma rankX_inj {n : ℕ} {I₁ I₂ : ℤ × ℤ} (h1 : I₁ ∈ univIntervals n)
 (h2 : I₂ ∈ univIntervals n) (heq : rankX n I₁ = rankX n I₂) : I₁ = I₂ := by
 rcases ltX_trichotomy I₁ I₂ with h | h | h
 · have := rankX_strictMono h1 h2 h; omega
 · exact h
 · have := rankX_strictMono h2 h1 h; omega
lemma rankY_inj {n : ℕ} {I₁ I₂ : ℤ × ℤ} (h1 : I₁ ∈ univIntervals n)
 (h2 : I₂ ∈ univIntervals n) (heq : rankY n I₁ = rankY n I₂) : I₁ = I₂ := by
 rcases ltY_trichotomy I₁ I₂ with h | h | h
 · have := rankY_strictMono h1 h2 h; omega
 · exact h
 · have := rankY_strictMono h2 h1 h; omega
def mkPt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]
def ptX (p : Pt) : ℝ := p.ofLp 0
def ptY (p : Pt) : ℝ := p.ofLp 1
@[simp] lemma ptX_mkPt (x y : ℝ) : ptX (mkPt x y) = x := rfl
@[simp] lemma ptY_mkPt (x y : ℝ) : ptY (mkPt x y) = y := rfl
lemma pt_ext {p q : Pt} (hx : ptX p = ptX q) (hy : ptY p = ptY q) :
 p = q := by
 ext i
 fin_cases i
 · exact hx
 · exact hy
lemma ptX_add (p q : Pt) : ptX (p + q) = ptX p + ptX q := rfl
lemma ptY_add (p q : Pt) : ptY (p + q) = ptY p + ptY q := rfl
lemma ptX_smul (c : ℝ) (p : Pt) : ptX (c • p) = c * ptX p := rfl
lemma ptY_smul (c : ℝ) (p : Pt) : ptY (c • p) = c * ptY p := rfl
def det2 (a b c : Pt) : ℝ :=
 (ptX b - ptX a) * (ptY c - ptY a) - (ptY b - ptY a) * (ptX c - ptX a)
lemma det2_swap23 (a b c : Pt) : det2 a c b = - det2 a b c := by
 unfold det2; ring
lemma det2_swap12 (a b c : Pt) : det2 b a c = - det2 a b c := by
 unfold det2; ring
lemma det2_cyclic (a b c : Pt) : det2 b c a = det2 a b c := by
 unfold det2; ring
lemma det2_self_left (a b : Pt) : det2 a b a = 0 := by
 unfold det2; ring
lemma det2_self_right (a b : Pt) : det2 a b b = 0 := by
 unfold det2; ring
lemma det2_affine (a b p q : Pt) (s t : ℝ) (hst : s + t = 1) :
 det2 a b (s • p + t • q) = s * det2 a b p + t * det2 a b q := by
 unfold det2; rw [ptX_add, ptY_add, ptX_smul, ptY_smul, ptX_smul, ptY_smul]; have hs : s = 1 - t := by linarith
 subst hs; ring
lemma det2_eq_zero_of_mem_segment {a b p : Pt} (hp : p ∈ segment ℝ a b) :
 det2 a b p = 0 := by
 rcases hp with ⟨s, t, _, _, hst, rfl⟩
 rw [det2_affine a b a b s t hst, det2_self_left, det2_self_right]; ring
lemma segment_inter_incident_of_det2_ne_zero {a b c : Pt}
 (hdet : det2 a b c ≠ 0) :
 segment ℝ a b ∩ segment ℝ a c ⊆ {a} := by
 intro p ⟨hp1, hp2⟩; rcases hp2 with ⟨s, t, _, _, hst, rfl⟩
 have hz : det2 a b (s • a + t • c) = 0 := det2_eq_zero_of_mem_segment hp1; rw [det2_affine a b a c s t hst, det2_self_left, mul_zero, zero_add] at hz; have ht0 : t = 0 := (mul_eq_zero.mp hz).resolve_right hdet
 have hs1 : s = 1 := by linarith
 simp [hs1, ht0]
noncomputable def stretchBase (n : ℕ) : ℝ := ((univIntervals n).card + 1 : ℕ)
noncomputable def intervalPt (n : ℕ) (I : ℤ × ℤ) : Pt :=
 mkPt (rankX n I : ℝ) ((stretchBase n) ^ (rankY n I))
noncomputable def univPoints (n : ℕ) : Finset (Pt) :=
 (univIntervals n).image (intervalPt n)
lemma univPoints_card_le (n : ℕ) : (univPoints n).card ≤ univBound n := by
 calc (univPoints n).card
  ≤ (univIntervals n).card := Finset.card_image_le
  _ ≤ n + 2 * univW n * (Nat.clog 2 n + 1) := univIntervals_card_le n
  _ ≤ univBound n := le_max_right _ _
lemma intervalPt_det2_pos {n : ℕ} {I₁ I₂ I₃ : ℤ × ℤ}
 (h1 : I₁ ∈ univIntervals n) (h2 : I₂ ∈ univIntervals n) (h3 : I₃ ∈ univIntervals n)
 (hx : rankX n I₁ < rankX n I₂)
 (hy1 : rankY n I₁ < rankY n I₃) (hy2 : rankY n I₂ < rankY n I₃) :
 0 < det2 (intervalPt n I₁) (intervalPt n I₂) (intervalPt n I₃) := by
 set M := (univIntervals n).card; set B : ℝ := stretchBase n; have hBM : B = (M : ℝ) + 1 := by unfold B stretchBase; push_cast; rfl
 have hB1 : 1 < B := by
  have : 1 ≤ M := Finset.card_pos.mpr ⟨I₁, h1⟩; have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
  linarith
 have hBpos : 0 < B := by linarith
 set x1 := rankX n I₁; set x2 := rankX n I₂; set x3 := rankX n I₃; set y1 := rankY n I₁; set y2 := rankY n I₂; set y3 := rankY n I₃; have hx1M : x1 < M := rankX_lt h1; have hx2M : x2 < M := rankX_lt h2
 have hx3M : x3 < M := rankX_lt h3; have hy3_pos : 1 ≤ y3 := by omega
 have hpow1 : B ^ y1 ≤ B ^ (y3 - 1) := pow_le_pow_right₀ (le_of_lt hB1) (by omega); have hpow2 : B ^ y2 ≤ B ^ (y3 - 1) := pow_le_pow_right₀ (le_of_lt hB1) (by omega); have hpow3 : B ^ y3 = B * B ^ (y3 - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hy3_pos, pow_succ']
 have hpow_pos : 0 < B ^ (y3 - 1) := pow_pos hBpos _; have hdet_eq :
  det2 (intervalPt n I₁) (intervalPt n I₂) (intervalPt n I₃) =
   ((x2 : ℝ) - (x1 : ℝ)) * B ^ y3 +
   ((x3 : ℝ) - (x2 : ℝ)) * B ^ y1 +
   ((x1 : ℝ) - (x3 : ℝ)) * B ^ y2 := by
  unfold det2 intervalPt; simp only [ptX_mkPt, ptY_mkPt]; ring
 rw [hdet_eq]; have hx12 : (1 : ℝ) ≤ (x2 : ℝ) - (x1 : ℝ) := by
  have : x1 + 1 ≤ x2 := by omega
  have : (x1 : ℝ) + 1 ≤ (x2 : ℝ) := by exact_mod_cast this
  linarith
 by_cases hmid : x1 ≤ x3 ∧ x3 ≤ x2
 · have h13 : (0 : ℝ) ≤ (x3 : ℝ) - (x1 : ℝ) := by
    have : (x1 : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast hmid.1
    linarith
   have h32 : (0 : ℝ) ≤ (x2 : ℝ) - (x3 : ℝ) := by
    have : (x3 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast hmid.2
    linarith
   have hsplit :
    ((x2 : ℝ) - (x1 : ℝ)) * B ^ y3 +
    ((x3 : ℝ) - (x2 : ℝ)) * B ^ y1 +
    ((x1 : ℝ) - (x3 : ℝ)) * B ^ y2 =
    ((x2 : ℝ) - (x3 : ℝ)) * (B ^ y3 - B ^ y1) +
    ((x3 : ℝ) - (x1 : ℝ)) * (B ^ y3 - B ^ y2) := by ring
   rw [hsplit]; have hgap1 : (B - 1) * B ^ (y3 - 1) ≤ B ^ y3 - B ^ y1 := by rw [hpow3]; nlinarith
   have hgap2 : (B - 1) * B ^ (y3 - 1) ≤ B ^ y3 - B ^ y2 := by rw [hpow3]; nlinarith
   have hsum : ((x2 : ℝ) - (x3 : ℝ)) * ((B - 1) * B ^ (y3 - 1)) +
    ((x3 : ℝ) - (x1 : ℝ)) * ((B - 1) * B ^ (y3 - 1)) =
    ((x2 : ℝ) - (x1 : ℝ)) * ((B - 1) * B ^ (y3 - 1)) := by ring
   have hpos_rhs : 0 < ((x2 : ℝ) - (x1 : ℝ)) * ((B - 1) * B ^ (y3 - 1)) := by
    have hBm1 : 0 < B - 1 := by linarith
    positivity
   nlinarith
 ·
  by_cases hlt : x3 < x1
  · have hterm2_nn : 0 ≤ ((x1 : ℝ) - (x3 : ℝ)) * B ^ y2 := by
     have : (x3 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast le_of_lt hlt
     have : 0 ≤ B ^ y2 := pow_nonneg (le_of_lt hBpos) _; nlinarith
    have hdiff_le : (x2 : ℝ) - (x3 : ℝ) ≤ (M : ℝ) - 1 := by
     have : x2 ≤ M - 1 := by omega
     have : (x2 : ℝ) ≤ (M : ℝ) - 1 := by
      have hM1 : 1 ≤ M := Finset.card_pos.mpr ⟨I₁, h1⟩; have : (x2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hM1] at this; simpa using this
     have hx3_nn : (0 : ℝ) ≤ (x3 : ℝ) := Nat.cast_nonneg _; linarith
    have hterm1 : - ((M : ℝ) - 1) * B ^ (y3 - 1) ≤ ((x3 : ℝ) - (x2 : ℝ)) * B ^ y1 := by
     have hx32_neg : (x3 : ℝ) - (x2 : ℝ) ≤ 0 := by
      have : (x3 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast (by omega : x3 ≤ x2)
      linarith
     nlinarith
    have hmain1 : B * B ^ (y3 - 1) ≤ ((x2 : ℝ) - (x1 : ℝ)) * B ^ y3 := by
     rw [hpow3]; exact le_mul_of_one_le_left (mul_nonneg hBpos.le hpow_pos.le) hx12
    rw [hpow3] at hmain1 ⊢; nlinarith
  · have hgt : x2 < x3 := by omega
    have hterm1_nn : 0 ≤ ((x3 : ℝ) - (x2 : ℝ)) * B ^ y1 := by
     have : (x2 : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast le_of_lt hgt
     have : 0 ≤ B ^ y1 := pow_nonneg (le_of_lt hBpos) _; nlinarith
    have hdiff_le : (x3 : ℝ) - (x1 : ℝ) ≤ (M : ℝ) - 1 := by
     have : x3 ≤ M - 1 := by omega
     have : (x3 : ℝ) ≤ (M : ℝ) - 1 := by
      have hM1 : 1 ≤ M := Finset.card_pos.mpr ⟨I₁, h1⟩; have : (x3 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hM1] at this; simpa using this
     have hx1_nn : (0 : ℝ) ≤ (x1 : ℝ) := Nat.cast_nonneg _; linarith
    have hterm2 : - ((M : ℝ) - 1) * B ^ (y3 - 1) ≤ ((x1 : ℝ) - (x3 : ℝ)) * B ^ y2 := by
     have hx13_neg : (x1 : ℝ) - (x3 : ℝ) ≤ 0 := by
      have : (x1 : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast (by omega : x1 ≤ x3)
      linarith
     nlinarith
    have hmain2 : B * B ^ (y3 - 1) ≤ ((x2 : ℝ) - (x1 : ℝ)) * B ^ y3 := by
     rw [hpow3]; exact le_mul_of_one_le_left (mul_nonneg hBpos.le hpow_pos.le) hx12
    rw [hpow3] at hmain2 ⊢; nlinarith
lemma intervalPt_det2_ne_zero {n : ℕ} {I₁ I₂ I₃ : ℤ × ℤ}
 (h1 : I₁ ∈ univIntervals n) (h2 : I₂ ∈ univIntervals n) (h3 : I₃ ∈ univIntervals n)
 (h12 : I₁ ≠ I₂) (h13 : I₁ ≠ I₃) (h23 : I₂ ≠ I₃) :
 det2 (intervalPt n I₁) (intervalPt n I₂) (intervalPt n I₃) ≠ 0 := by
 have hy12 : rankY n I₁ ≠ rankY n I₂ := fun h => h12 (rankY_inj h1 h2 h)
 have hy13 : rankY n I₁ ≠ rankY n I₃ := fun h => h13 (rankY_inj h1 h3 h)
 have hy23 : rankY n I₂ ≠ rankY n I₃ := fun h => h23 (rankY_inj h2 h3 h)
 have hx12 : rankX n I₁ ≠ rankX n I₂ := fun h => h12 (rankX_inj h1 h2 h)
 have hx13 : rankX n I₁ ≠ rankX n I₃ := fun h => h13 (rankX_inj h1 h3 h)
 have hx23 : rankX n I₂ ≠ rankX n I₃ := fun h => h23 (rankX_inj h2 h3 h)
 by_cases h3max : rankY n I₁ < rankY n I₃ ∧ rankY n I₂ < rankY n I₃
 · rcases lt_or_gt_of_ne hx12 with hlt | hgt
   · exact ne_of_gt (intervalPt_det2_pos h1 h2 h3 hlt h3max.1 h3max.2)
   · rw [← neg_ne_zero, ← det2_swap12]; exact ne_of_gt (intervalPt_det2_pos h2 h1 h3 hgt h3max.2 h3max.1)
 · by_cases h2max : rankY n I₁ < rankY n I₂ ∧ rankY n I₃ < rankY n I₂
   · rw [← neg_ne_zero, ← det2_swap23]; rcases lt_or_gt_of_ne hx13 with hlt | hgt
     · exact ne_of_gt (intervalPt_det2_pos h1 h3 h2 hlt h2max.1 h2max.2)
     · rw [← neg_ne_zero, ← det2_swap12]; exact ne_of_gt (intervalPt_det2_pos h3 h1 h2 hgt h2max.2 h2max.1)
   · have h1max : rankY n I₂ < rankY n I₁ ∧ rankY n I₃ < rankY n I₁ := by omega
     rw [← det2_cyclic]; rcases lt_or_gt_of_ne hx23 with hlt | hgt
     · exact ne_of_gt (intervalPt_det2_pos h2 h3 h1 hlt h1max.1 h1max.2)
     · rw [← neg_ne_zero, ← det2_swap12]; exact ne_of_gt (intervalPt_det2_pos h3 h2 h1 hgt h1max.2 h1max.1)
lemma intervalPt_disjoint_crossing_cond {n : ℕ} {Iu Iv Iw Iz : ℤ × ℤ}
 (hu : Iu ∈ univIntervals n) (hv : Iv ∈ univIntervals n)
 (hw : Iw ∈ univIntervals n) (hz : Iz ∈ univIntervals n)
 (_huv : Iu ≠ Iv) (huw : Iu ≠ Iw) (_huz : Iu ≠ Iz)
 (hvw : Iv ≠ Iw) (_hvz : Iv ≠ Iz) (_hwz : Iw ≠ Iz)
 (hxu_lt_v : rankX n Iu < rankX n Iv)
 (hyu_z : rankY n Iu < rankY n Iz)
 (hyv_z : rankY n Iv < rankY n Iz)
 (hyw_z : rankY n Iw < rankY n Iz)
 (hinter : (segment ℝ (intervalPt n Iu) (intervalPt n Iv) ∩
  segment ℝ (intervalPt n Iw) (intervalPt n Iz)).Nonempty) :
 rankX n Iu < rankX n Iw ∧ rankX n Iw < rankX n Iv ∧
  rankY n Iw < max (rankY n Iu) (rankY n Iv) := by
 rcases hinter with ⟨p, hpuv, hpwz⟩
 have hdwzu : det2 (intervalPt n Iw) (intervalPt n Iz) (intervalPt n Iu) =
  - det2 (intervalPt n Iw) (intervalPt n Iu) (intervalPt n Iz) :=
  det2_swap23 _ _ _
 have hdwzv : det2 (intervalPt n Iw) (intervalPt n Iz) (intervalPt n Iv) =
  - det2 (intervalPt n Iw) (intervalPt n Iv) (intervalPt n Iz) :=
  det2_swap23 _ _ _
 have hcomb_uv : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
  s * det2 (intervalPt n Iw) (intervalPt n Iz) (intervalPt n Iu) +
  t * det2 (intervalPt n Iw) (intervalPt n Iz) (intervalPt n Iv) = 0 := by
  rcases hpuv with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨s, t, hs, ht, hst, ?_⟩
  rw [← det2_affine _ _ _ _ s t hst]; exact det2_eq_zero_of_mem_segment hpwz
 rcases hcomb_uv with ⟨s, t, hs, ht, hst, hzero_uv⟩
 have hxu_ne_w : rankX n Iu ≠ rankX n Iw := fun h => huw (rankX_inj hu hw h)
 have hxv_ne_w : rankX n Iv ≠ rankX n Iw := fun h => hvw (rankX_inj hv hw h)
 have hxu_lt_w : rankX n Iu < rankX n Iw := by
  by_contra hge
  have hwu : rankX n Iw < rankX n Iu := by omega
  have hwv : rankX n Iw < rankX n Iv := lt_trans hwu hxu_lt_v; have h1 : 0 < det2 (intervalPt n Iw) (intervalPt n Iu) (intervalPt n Iz) :=
   intervalPt_det2_pos hw hu hz hwu hyw_z hyu_z
  have h2 : 0 < det2 (intervalPt n Iw) (intervalPt n Iv) (intervalPt n Iz) :=
   intervalPt_det2_pos hw hv hz hwv hyw_z hyv_z
  rw [hdwzu, hdwzv] at hzero_uv; rcases lt_or_eq_of_le hs with hs_pos | rfl
  · nlinarith
  · have ht1 : t = 1 := by linarith
    rw [ht1] at hzero_uv; linarith
 have hxw_lt_v : rankX n Iw < rankX n Iv := by
  by_contra hge
  have hvw_x : rankX n Iv < rankX n Iw := by omega
  have huw_x : rankX n Iu < rankX n Iw := lt_trans hxu_lt_v hvw_x; have h1 : 0 < det2 (intervalPt n Iu) (intervalPt n Iw) (intervalPt n Iz) :=
   intervalPt_det2_pos hu hw hz huw_x hyu_z hyw_z
  have h2 : 0 < det2 (intervalPt n Iv) (intervalPt n Iw) (intervalPt n Iz) :=
   intervalPt_det2_pos hv hw hz hvw_x hyv_z hyw_z
  rw [det2_swap12] at h1 h2; rw [hdwzu, hdwzv] at hzero_uv; rcases lt_or_eq_of_le hs with hs_pos | rfl
  · nlinarith
  · have ht1 : t = 1 := by linarith
    rw [ht1] at hzero_uv; linarith
 have hyw_lt : rankY n Iw < max (rankY n Iu) (rankY n Iv) := by
  by_contra hge
  have hyu_ne_w : rankY n Iu ≠ rankY n Iw := fun h => huw (rankY_inj hu hw h)
  have hyv_ne_w : rankY n Iv ≠ rankY n Iw := fun h => hvw (rankY_inj hv hw h)
  have hyu_w : rankY n Iu < rankY n Iw := by omega
  have hyv_w : rankY n Iv < rankY n Iw := by omega
  have h1 : 0 < det2 (intervalPt n Iu) (intervalPt n Iv) (intervalPt n Iw) :=
   intervalPt_det2_pos hu hv hw hxu_lt_v hyu_w hyv_w
  have h2 : 0 < det2 (intervalPt n Iu) (intervalPt n Iv) (intervalPt n Iz) :=
   intervalPt_det2_pos hu hv hz hxu_lt_v hyu_z hyv_z
  rcases hpwz with ⟨s', t', hs', ht', hst', hp_eq⟩
  have hz0 : det2 (intervalPt n Iu) (intervalPt n Iv) (s' • intervalPt n Iw + t' • intervalPt n Iz) = 0 := by
   rw [hp_eq]; exact det2_eq_zero_of_mem_segment hpuv
  rw [det2_affine _ _ _ _ s' t' hst'] at hz0; rcases lt_or_eq_of_le hs' with hs'_pos | rfl
  · nlinarith
  · have ht'1 : t' = 1 := by linarith
    rw [ht'1] at hz0; linarith
 exact ⟨hxu_lt_w, hxw_lt_v, hyw_lt⟩
lemma nodup_of_same_elems {β : Type*} [DecidableEq β] {l₁ l₂ : List β}
 (hnd : l₁.Nodup) (hlen : l₂.length = l₁.length) (hmem : ∀ x, x ∈ l₂ ↔ x ∈ l₁) :
 l₂.Nodup := by
 have hfeq : l₂.dedup.toFinset = l₁.toFinset := by
  ext x; simp [hmem]
 have hlen_dedup : l₂.dedup.length = l₂.length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup l₂), hfeq,
   List.toFinset_card_of_nodup hnd, hlen]
 have heq : l₂.dedup = l₂ :=
  List.Sublist.eq_of_length (List.dedup_sublist l₂) hlen_dedup
 rw [← heq]; exact List.nodup_dedup l₂
lemma idxOf_lt_of_append {β : Type*} [DecidableEq β] {l₁ l₂ : List β} {a b : β}
 (hnd : (l₁ ++ l₂).Nodup) (ha : a ∈ l₁) (hb : b ∈ l₂) :
 (l₁ ++ l₂).idxOf a < (l₁ ++ l₂).idxOf b := by
 have h1 : (l₁ ++ l₂).idxOf a = l₁.idxOf a := List.idxOf_append_of_mem ha; have hnot : b ∉ l₁ := fun hb1 => (List.nodup_append.mp hnd).2.2 b hb1 b hb rfl
 have h2 : (l₁ ++ l₂).idxOf b = l₁.length + l₂.idxOf b := List.idxOf_append_of_notMem hnot; have h3 : l₁.idxOf a < l₁.length := List.idxOf_lt_length_of_mem ha; omega
lemma idxOf_lt_of_sublist {β : Type*} [DecidableEq β] {l₁ l₂ : List β} {a b : β}
 (hsub : l₁.Sublist l₂) (hnd : l₂.Nodup) (ha : a ∈ l₁) (hb : b ∈ l₁)
 (hlt : l₁.idxOf a < l₁.idxOf b) : l₂.idxOf a < l₂.idxOf b := by
 induction hsub with
 | slnil => simp at ha
 | cons c hsub' ih =>
  have hnd' := (List.nodup_cons.mp hnd).2; have hca : a ≠ c := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hsub'.subset ha)
  have hcb : b ≠ c := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hsub'.subset hb)
  rw [List.idxOf_cons_ne _ hca.symm, List.idxOf_cons_ne _ hcb.symm]; have := ih hnd' ha hb hlt; omega
 | cons_cons c hsub' ih =>
  have hnd' := (List.nodup_cons.mp hnd).2
  by_cases hca : c = a
  · subst hca; have hcb : c ≠ b := fun h => by subst h; omega
    rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hcb]; omega
  · by_cases hcb : c = b
    · subst hcb; rw [List.idxOf_cons_self] at hlt; omega
    · rw [List.idxOf_cons_ne _ hca, List.idxOf_cons_ne _ hcb] at hlt ⊢; have ha' := (List.mem_cons.mp ha).resolve_left (Ne.symm hca); have hb' := (List.mem_cons.mp hb).resolve_left (Ne.symm hcb)
      have := ih hnd' ha' hb' (by omega); omega
def OTree.insertFirstChild {α : Type*} [DecidableEq α] (u x : α) : OTree α → OTree α
 | .node v cs =>
  if v = u then .node v (.node x [] :: cs)
  else .node v (cs.map (insertFirstChild u x))
namespace OTree
variable {α : Type*} [DecidableEq α]
@[simp] lemma insertFirstChild_node (u x v : α) (cs : List (OTree α)) :
 (OTree.node v cs).insertFirstChild u x =
  if v = u then .node v (.node x [] :: cs)
  else .node v (cs.map (insertFirstChild u x)) := by
 rw [insertFirstChild]
lemma insertFirstChild_root (u x : α) : ∀ (t : OTree α), (t.insertFirstChild u x).root = t.root
 | .node v cs => by
  rw [insertFirstChild_node]; split_ifs <;> rfl
def IsAnc (a b : α) : OTree α → Prop
 | .node v cs =>
  (v = a ∧ ∃ c ∈ cs, b ∈ c.preorder) ∨ (∃ c, ∃ _ : c ∈ cs, IsAnc a b c)
termination_by t => t.size
decreasing_by exact size_lt_of_mem ‹_›
omit [DecidableEq α] in
@[simp] lemma isAnc_node (a b v : α) (cs : List (OTree α)) :
 IsAnc a b (.node v cs) ↔
  (v = a ∧ ∃ c ∈ cs, b ∈ c.preorder) ∨ (∃ c ∈ cs, IsAnc a b c) := by
 rw [IsAnc]; simp only [exists_prop]
omit [DecidableEq α] in
lemma isAnc_mem {a b : α} : ∀ {t : OTree α}, IsAnc a b t → a ∈ t.preorder ∧ b ∈ t.preorder
 | .node v cs, h => by
  rw [isAnc_node] at h; rw [preorder]; rcases h with ⟨rfl, c, hc, hb⟩ | ⟨c, hc, h'⟩
  · exact ⟨List.mem_cons_self ..,
     List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc, hb⟩)⟩
  · obtain ⟨ha, hb⟩ := isAnc_mem h'; exact ⟨List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc, ha⟩),
     List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc, hb⟩)⟩
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
omit [DecidableEq α] in
lemma child_nodup_of_nodup {v : α} {cs : List (OTree α)} {c : OTree α}
 (hnd : (OTree.node v cs).preorder.Nodup) (hc : c ∈ cs) : c.preorder.Nodup := by
 rw [preorder] at hnd; have hsub := (List.nodup_cons.mp hnd).2; rcases List.append_of_mem hc with ⟨L, R, rfl⟩
 simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hsub; exact ((List.nodup_append.mp hsub).2.1 |> List.nodup_append.mp).1
omit [DecidableEq α] in
lemma eq_child_of_mem_preorder {v : α} {cs : List (OTree α)} {c₁ c₂ : OTree α} {x : α}
 (hnd : (OTree.node v cs).preorder.Nodup) (h1 : c₁ ∈ cs) (h2 : c₂ ∈ cs)
 (hx1 : x ∈ c₁.preorder) (hx2 : x ∈ c₂.preorder) : c₁ = c₂ := by
 rw [preorder] at hnd; have hsub := (List.nodup_cons.mp hnd).2; rcases List.append_of_mem h1 with ⟨L, R, rfl⟩
 simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hsub; simp only [List.mem_append, List.mem_cons] at h2; rcases h2 with hL | rfl | hR
 · exfalso; exact (List.nodup_append.mp hsub).2.2 x
    (List.mem_flatten.mpr ⟨c₂.preorder, List.mem_map_of_mem hL, hx2⟩) x
    (List.mem_append_left _ hx1) rfl
 · rfl
 · exfalso; exact ((List.nodup_append.mp hsub).2.1 |> List.nodup_append.mp).2.2 x hx1 x
    (List.mem_flatten.mpr ⟨c₂.preorder, List.mem_map_of_mem hR, hx2⟩) rfl
omit [DecidableEq α] in
lemma isAnc_not_self {a : α} : ∀ {t : OTree α}, t.preorder.Nodup → ¬ IsAnc a a t
 | .node v cs, hnd, h => by
  rw [isAnc_node] at h; rcases h with ⟨rfl, c, hc, ha⟩ | ⟨c, hc, h'⟩
  · rw [preorder] at hnd; exact (List.nodup_cons.mp hnd).1
     (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc, ha⟩)
  · exact isAnc_not_self (child_nodup_of_nodup hnd hc) h'
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
omit [DecidableEq α] in
lemma isAnc_trans {a b c : α} : ∀ {t : OTree α}, t.preorder.Nodup →
 IsAnc a b t → IsAnc b c t → IsAnc a c t
 | .node v cs, hnd, hab, hbc => by
  rw [isAnc_node] at hab hbc ⊢; rcases hab with ⟨rfl, ch1, hch1, hb1⟩ | ⟨ch1, hch1, hab1⟩
  · rcases hbc with ⟨rfl, ch2, hch2, hc2⟩ | ⟨ch2, hch2, hbc2⟩
    · exact Or.inl ⟨rfl, ch2, hch2, hc2⟩
    · exact Or.inl ⟨rfl, ch2, hch2, (isAnc_mem hbc2).2⟩
  · rcases hbc with ⟨rfl, _, _, _⟩ | ⟨ch2, hch2, hbc2⟩
    · rw [preorder] at hnd; exact absurd (List.mem_flatten.mpr ⟨ch1.preorder, List.mem_map_of_mem hch1,
       (isAnc_mem hab1).2⟩) (List.nodup_cons.mp hnd).1
    · have heq := eq_child_of_mem_preorder hnd hch1 hch2 (isAnc_mem hab1).2 (isAnc_mem hbc2).1; subst heq; exact Or.inr ⟨ch1, hch1, isAnc_trans (child_nodup_of_nodup hnd hch1) hab1 hbc2⟩
termination_by t => t.size
decreasing_by exact size_lt_of_mem hch1
lemma insertFirstChild_not_mem (u x : α) : ∀ (t : OTree α), u ∉ t.preorder →
 t.insertFirstChild u x = t
 | .node v cs, hu => by
  simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hu; push Not at hu; rw [insertFirstChild_node, if_neg (Ne.symm hu.1)]; congr 1
  calc cs.map (insertFirstChild u x)
   = cs.map id := List.map_congr_left (fun c hc =>
    insertFirstChild_not_mem u x c (fun h => hu.2 c.preorder ⟨c, hc, rfl⟩ h))
   _ = cs := List.map_id cs
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
lemma mem_preorder_insertFirstChild_of_ne (u x b : α) (hbx : b ≠ x) :
 ∀ {t : OTree α}, b ∈ (t.insertFirstChild u x).preorder → b ∈ t.preorder
 | .node v cs, hm => by
  rw [insertFirstChild_node] at hm
  split_ifs at hm
  · simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hm ⊢; rcases hm with rfl | ⟨_, ⟨c, hc, rfl⟩, hbc⟩
    · exact Or.inl rfl
    · rcases hc with rfl | hc'
      · simp only [preorder, List.mem_cons, List.map_nil, List.flatten_nil,
         List.not_mem_nil, or_false] at hbc
        exact absurd hbc hbx
      · exact Or.inr ⟨c.preorder, ⟨c, hc', rfl⟩, hbc⟩
  · simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hm ⊢; rcases hm with rfl | ⟨_, ⟨c, hc, rfl⟩, hbc⟩
    · exact Or.inl rfl
    · rcases hc with ⟨c', hc', rfl⟩
      exact Or.inr ⟨c'.preorder, ⟨c', hc', rfl⟩, mem_preorder_insertFirstChild_of_ne u x b hbx hbc⟩
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc'
lemma insertFirstChild_preorder (u x : α) : ∀ (t : OTree α),
 t.preorder.Nodup → u ∈ t.preorder →
 ∃ pre suf : List α, t.preorder = pre ++ [u] ++ suf ∧
  (t.insertFirstChild u x).preorder = pre ++ [u, x] ++ suf
 | .node v cs, hnodup, hu => by
  by_cases hvu : v = u
  · subst hvu; refine ⟨[], (cs.map preorder).flatten, by simp [preorder], ?_⟩
    simp [preorder]
  · simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hu; rcases hu with rfl | ⟨_, ⟨c, hc, rfl⟩, huc⟩
    · exact absurd rfl hvu
    rcases List.append_of_mem hc with ⟨csL, csR, hcs_eq⟩
    have hsub_nodup : (cs.map preorder).flatten.Nodup := by
     rw [preorder] at hnodup; exact (List.nodup_cons.mp hnodup).2
    rw [hcs_eq, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hsub_nodup; have hc_nodup : c.preorder.Nodup := child_nodup_of_nodup hnodup hc
    have hL_not : ∀ c' ∈ csL, u ∉ c'.preorder := fun c' hc' hu' =>
     (List.nodup_append.mp hsub_nodup).2.2 u
      (List.mem_flatten.mpr ⟨c'.preorder, List.mem_map_of_mem hc', hu'⟩) u
      (List.mem_append_left _ huc) rfl
    have hR_not : ∀ c' ∈ csR, u ∉ c'.preorder := fun c' hc' hu' =>
     ((List.nodup_append.mp hsub_nodup).2.1 |> List.nodup_append.mp).2.2 u huc u
      (List.mem_flatten.mpr ⟨c'.preorder, List.mem_map_of_mem hc', hu'⟩) rfl
    obtain ⟨pre, suf, hpre_eq, hins_eq⟩ := insertFirstChild_preorder u x c hc_nodup huc; have hmapL : csL.map (insertFirstChild u x) = csL :=
     (List.map_congr_left fun c' hc' => insertFirstChild_not_mem u x c' (hL_not c' hc')).trans (List.map_id csL)
    have hmapR : csR.map (insertFirstChild u x) = csR :=
     (List.map_congr_left fun c' hc' => insertFirstChild_not_mem u x c' (hR_not c' hc')).trans (List.map_id csR)
    refine ⟨v :: ((csL.map preorder).flatten ++ pre), suf ++ (csR.map preorder).flatten, ?_, ?_⟩
    · simp only [preorder, hcs_eq, List.map_append, List.map_cons, List.flatten_append,
       List.flatten_cons, hpre_eq, List.cons_append, List.append_assoc]
    · rw [insertFirstChild_node, if_neg hvu]; simp only [preorder, hcs_eq, List.map_append, List.map_cons, hmapL, hmapR,
       List.flatten_append, List.flatten_cons, hins_eq, List.cons_append, List.append_assoc]
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
lemma insertFirstChild_revPostorder (u x : α) : ∀ (t : OTree α),
 t.preorder.Nodup → u ∈ t.preorder →
 ∃ pre mid suf : List α,
  t.revPostorder = pre ++ [u] ++ mid ++ suf ∧
  (t.insertFirstChild u x).revPostorder = pre ++ [u] ++ mid ++ [x] ++ suf ∧
  (∀ w, w ∈ mid ↔ IsAnc u w t)
 | .node v cs, hnodup, hu => by
  by_cases hvu : v = u
  · subst hvu; refine ⟨[], (cs.reverse.map revPostorder).flatten, [], by simp [revPostorder], ?_, ?_⟩
    · simp [revPostorder, List.reverse_cons]
    · intro w; rw [isAnc_node]; simp only [List.mem_flatten, List.mem_map, List.mem_reverse]; constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hw⟩; exact Or.inl ⟨trivial, c, hc, (mem_preorder_iff_mem_revPostorder c w).mpr hw⟩
      · rintro (⟨_, c, hc, hw⟩ | ⟨c, hc, hanc⟩)
        · exact ⟨c.revPostorder, ⟨c, hc, rfl⟩, (mem_preorder_iff_mem_revPostorder c w).mp hw⟩
        · rw [preorder] at hnodup; exact absurd (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc,
           (isAnc_mem hanc).1⟩) (List.nodup_cons.mp hnodup).1
  · simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hu; rcases hu with rfl | ⟨_, ⟨c, hc, rfl⟩, huc⟩
    · exact absurd rfl hvu
    rcases List.append_of_mem hc with ⟨csL, csR, hcs_eq⟩
    have hsub_nodup : (cs.map preorder).flatten.Nodup := by
     rw [preorder] at hnodup; exact (List.nodup_cons.mp hnodup).2
    rw [hcs_eq, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hsub_nodup; have hc_nodup : c.preorder.Nodup := child_nodup_of_nodup hnodup hc
    have hL_not : ∀ c' ∈ csL, u ∉ c'.preorder := fun c' hc' hu' =>
     (List.nodup_append.mp hsub_nodup).2.2 u
      (List.mem_flatten.mpr ⟨c'.preorder, List.mem_map_of_mem hc', hu'⟩) u
      (List.mem_append_left _ huc) rfl
    have hR_not : ∀ c' ∈ csR, u ∉ c'.preorder := fun c' hc' hu' =>
     ((List.nodup_append.mp hsub_nodup).2.1 |> List.nodup_append.mp).2.2 u huc u
      (List.mem_flatten.mpr ⟨c'.preorder, List.mem_map_of_mem hc', hu'⟩) rfl
    obtain ⟨pre, mid, suf, hrev_eq, hins_eq, hmid_iff⟩ :=
     insertFirstChild_revPostorder u x c hc_nodup huc
    have hmapL : csL.map (insertFirstChild u x) = csL :=
     (List.map_congr_left fun c' hc' => insertFirstChild_not_mem u x c' (hL_not c' hc')).trans (List.map_id csL)
    have hmapR : csR.map (insertFirstChild u x) = csR :=
     (List.map_congr_left fun c' hc' => insertFirstChild_not_mem u x c' (hR_not c' hc')).trans (List.map_id csR)
    refine ⟨v :: ((csR.reverse.map revPostorder).flatten ++ pre), mid,
     suf ++ (csL.reverse.map revPostorder).flatten, ?_, ?_, ?_⟩
    · simp only [revPostorder, hcs_eq, List.reverse_append, List.reverse_cons,
       List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
       List.nil_append, hrev_eq, List.cons_append, List.append_assoc]
    · rw [insertFirstChild_node, if_neg hvu]; simp only [revPostorder, hcs_eq, List.map_append, List.map_cons, hmapL, hmapR,
       List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_cons,
       List.nil_append, hins_eq, List.cons_append, List.append_assoc]
    · intro w; rw [hmid_iff, isAnc_node]; constructor
      · intro h; exact Or.inr ⟨c, hc, h⟩
      · rintro (⟨h1, _⟩ | ⟨c', hc', hanc⟩)
        · exact absurd h1 hvu
        · have heq := eq_child_of_mem_preorder hnodup hc hc' huc (isAnc_mem hanc).1; subst heq; exact hanc
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
lemma isAnc_insert_new (u x : α) : ∀ {t : OTree α}, u ∈ t.preorder →
 IsAnc u x (t.insertFirstChild u x)
 | .node v cs, hu => by
  rw [insertFirstChild_node]
  split_ifs with hvu
  · subst hvu; rw [isAnc_node]; exact Or.inl ⟨rfl, .node x [], List.mem_cons_self .., by simp [preorder]⟩
  · simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hu; rcases hu with rfl | ⟨_, ⟨c, hc, rfl⟩, huc⟩
    · exact absurd rfl hvu
    rw [isAnc_node]; exact Or.inr ⟨c.insertFirstChild u x, List.mem_map_of_mem hc, isAnc_insert_new u x huc⟩
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
lemma isAnc_insert_mono (u x a b : α) : ∀ {t : OTree α}, t.preorder.Nodup → u ∈ t.preorder →
 IsAnc a b t → IsAnc a b (t.insertFirstChild u x)
 | .node v cs, hnd, hu, hab => by
  rw [insertFirstChild_node]
  split_ifs with hvu
  · rw [isAnc_node] at hab ⊢; rcases hab with ⟨rfl, c, hc, hbc⟩ | ⟨c, hc, h'⟩
    · exact Or.inl ⟨rfl, c, List.mem_cons_of_mem _ hc, hbc⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, h'⟩
  · rw [isAnc_node] at hab ⊢; rcases hab with ⟨rfl, c, hc, hbc⟩ | ⟨c, hc, h'⟩
    · refine Or.inl ⟨rfl, c.insertFirstChild u x, List.mem_map_of_mem hc, ?_⟩
      by_cases huc : u ∈ c.preorder
      · obtain ⟨pre, suf, hp1, hp2⟩ :=
         insertFirstChild_preorder u x c (child_nodup_of_nodup hnd hc) huc
        rw [hp1] at hbc; rw [hp2]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbc ⊢; rcases hbc with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h2))
        · exact Or.inr h3
      · rw [insertFirstChild_not_mem u x c huc]; exact hbc
    · refine Or.inr ⟨c.insertFirstChild u x, List.mem_map_of_mem hc, ?_⟩
      by_cases huc : u ∈ c.preorder
      · exact isAnc_insert_mono u x a b (child_nodup_of_nodup hnd hc) huc h'
      · rw [insertFirstChild_not_mem u x c huc]; exact h'
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
lemma not_isAnc_leaf_insert (u x a : α) : ∀ {t : OTree α}, x ∉ t.preorder →
 ¬ IsAnc x a (t.insertFirstChild u x)
 | .node v cs, hx, hanc => by
  have hvx : v ≠ x := fun h => hx (by simp [preorder, h])
  rw [insertFirstChild_node] at hanc
  split_ifs at hanc with hvu
  · rw [isAnc_node] at hanc; rcases hanc with ⟨rfl, _⟩ | ⟨c, hc, h'⟩
    · exact hvx rfl
    · rcases List.mem_cons.mp hc with rfl | hc'
      · simp [isAnc_node] at h'
      · exact hx (by
         rw [preorder]; exact List.mem_cons_of_mem _
          (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc', (isAnc_mem h').1⟩))
  · rw [isAnc_node] at hanc; rcases hanc with ⟨rfl, _⟩ | ⟨c, hc, h'⟩
    · exact hvx rfl
    · rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
      have hxc' : x ∉ c'.preorder := fun h =>
       hx (by
        rw [preorder]; exact List.mem_cons_of_mem _
         (List.mem_flatten.mpr ⟨c'.preorder, List.mem_map_of_mem hc', h⟩))
      exact not_isAnc_leaf_insert u x a hxc' h'
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc'
lemma isAnc_insert_split (u x a b : α) : ∀ {t : OTree α}, x ∉ t.preorder →
 IsAnc a b (t.insertFirstChild u x) → IsAnc a b t ∨ (b = x ∧ a ∈ t.preorder)
 | .node v cs, hx, h => by
  rw [insertFirstChild_node] at h
  split_ifs at h with hvu
  · rw [isAnc_node] at h; rcases h with ⟨rfl, ch, hch, hb⟩ | ⟨ch, hch, h'⟩
    · rcases List.mem_cons.mp hch with rfl | hch'
      · simp only [preorder, List.mem_cons, List.map_nil, List.flatten_nil,
         List.not_mem_nil, or_false] at hb
        exact Or.inr ⟨hb, by simp [preorder]⟩
      · exact Or.inl ((isAnc_node ..).mpr (Or.inl ⟨rfl, ch, hch', hb⟩))
    · rcases List.mem_cons.mp hch with rfl | hch'
      · simp [isAnc_node] at h'
      · exact Or.inl ((isAnc_node ..).mpr (Or.inr ⟨ch, hch', h'⟩))
  · rw [isAnc_node] at h; rcases h with ⟨rfl, ch, hch, hb⟩ | ⟨ch, hch, h'⟩
    · rcases List.mem_map.mp hch with ⟨c, hc, rfl⟩
      by_cases hbx : b = x
      · exact Or.inr ⟨hbx, by simp [preorder]⟩
      · exact Or.inl ((isAnc_node ..).mpr (Or.inl ⟨rfl, c, hc,
         mem_preorder_insertFirstChild_of_ne u x b hbx hb⟩))
    · rcases List.mem_map.mp hch with ⟨c, hc, rfl⟩
      have hxc : x ∉ c.preorder := fun h1 =>
       hx (by
        rw [preorder]; exact List.mem_cons_of_mem _
         (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc, h1⟩))
      rcases isAnc_insert_split u x a b hxc h' with h1 | ⟨h2, h3⟩
      · exact Or.inl ((isAnc_node ..).mpr (Or.inr ⟨c, hc, h1⟩))
      · exact Or.inr ⟨h2, by
         rw [preorder]; exact List.mem_cons_of_mem _
          (List.mem_flatten.mpr ⟨c.preorder, List.mem_map_of_mem hc, h3⟩)⟩
termination_by t => t.size
decreasing_by exact size_lt_of_mem hc
lemma preorder_revPostorder_trichotomy : ∀ (t : OTree α), t.preorder.Nodup →
 ∀ (a b : α), a ∈ t.preorder → b ∈ t.preorder → a ≠ b →
 (IsAnc a b t ∧ t.preorder.idxOf a < t.preorder.idxOf b ∧ t.revPostorder.idxOf a < t.revPostorder.idxOf b) ∨
 (IsAnc b a t ∧ t.preorder.idxOf b < t.preorder.idxOf a ∧ t.revPostorder.idxOf b < t.revPostorder.idxOf a) ∨
 (¬ IsAnc a b t ∧ ¬ IsAnc b a t ∧
  ((t.preorder.idxOf a < t.preorder.idxOf b ∧ t.revPostorder.idxOf b < t.revPostorder.idxOf a) ∨
   (t.preorder.idxOf b < t.preorder.idxOf a ∧ t.revPostorder.idxOf a < t.revPostorder.idxOf b)))
 | .node v cs, hnd, a, b, ha, hb, hab => by
  have hnd_rev : (OTree.node v cs).revPostorder.Nodup :=
   nodup_of_same_elems hnd (by rw [revPostorder_length, preorder_length])
    (fun x => (mem_preorder_iff_mem_revPostorder _ x).symm)
  by_cases hav : a = v
  · subst hav; left; simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hb; rcases hb with rfl | ⟨_, ⟨c, hc, rfl⟩, hbc⟩
    · exact absurd rfl hab
    refine ⟨(isAnc_node ..).mpr (Or.inl ⟨rfl, c, hc, hbc⟩), ?_, ?_⟩
    · rw [preorder, List.idxOf_cons_self, List.idxOf_cons_ne _ hab]; omega
    · rw [revPostorder, List.idxOf_cons_self, List.idxOf_cons_ne _ hab]; omega
  · by_cases hbv : b = v
    · subst hbv
      right; left
      simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at ha; rcases ha with rfl | ⟨_, ⟨c, hc, rfl⟩, hac⟩
      · exact absurd rfl hab
      refine ⟨(isAnc_node ..).mpr (Or.inl ⟨rfl, c, hc, hac⟩), ?_, ?_⟩
      · rw [preorder, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hab)]; omega
      · rw [revPostorder, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hab)]; omega
    · simp only [preorder, List.mem_cons, List.mem_flatten, List.mem_map] at ha hb; rcases ha with rfl | ⟨_, ⟨ca, hca, rfl⟩, haca⟩
      · exact absurd rfl hav
      rcases hb with rfl | ⟨_, ⟨cb, hcb, rfl⟩, hbcc⟩
      · exact absurd rfl hbv
      have hsub_nd : (cs.map preorder).flatten.Nodup := by
       have hnd' := hnd; rw [preorder] at hnd'; exact (List.nodup_cons.mp hnd').2
      have hsub_rev_nd : (cs.reverse.map revPostorder).flatten.Nodup := by
       have hnd' := hnd_rev; rw [revPostorder] at hnd'; exact (List.nodup_cons.mp hnd').2
      rcases List.mem_iff_getElem.mp hca with ⟨ia, hia, hca_eq⟩
      rcases List.mem_iff_getElem.mp hcb with ⟨ib, hib, hcb_eq⟩
      have hp_shift : ∀ x, x ≠ v →
       (OTree.node v cs).preorder.idxOf x = (cs.map preorder).flatten.idxOf x + 1 :=
       fun x hx => by simp [preorder, List.idxOf_cons_ne _ hx.symm]
      have hr_shift : ∀ x, x ≠ v →
       (OTree.node v cs).revPostorder.idxOf x = (cs.reverse.map revPostorder).flatten.idxOf x + 1 :=
       fun x hx => by simp [revPostorder, List.idxOf_cons_ne _ hx.symm]
      by_cases hiab : ia = ib
      · subst hiab; have hcab : ca = cb := by rw [← hca_eq, ← hcb_eq]
        subst hcab; rcases List.append_of_mem hca with ⟨csL, csR, hcs_eq⟩
        have hflat_nd := hsub_nd; rw [hcs_eq, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hflat_nd; have hpre_idx : ∀ x ∈ ca.preorder,
         (cs.map preorder).flatten.idxOf x = (csL.map preorder).flatten.length + ca.preorder.idxOf x := by
         intro x hx; have hnotL : x ∉ (csL.map preorder).flatten := fun hxL =>
          (List.nodup_append.mp hflat_nd).2.2 x hxL x (List.mem_append_left _ hx) rfl
         rw [hcs_eq, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          List.idxOf_append_of_notMem hnotL, List.idxOf_append_of_mem hx]
        have hrev_idx : ∀ x ∈ ca.revPostorder,
         (cs.reverse.map revPostorder).flatten.idxOf x =
          (csR.reverse.map revPostorder).flatten.length + ca.revPostorder.idxOf x := by
         intro x hx; have hflat_r := hsub_rev_nd; rw [hcs_eq, List.reverse_append, List.reverse_cons, List.map_append, List.map_append,
          List.map_singleton, List.flatten_append, List.flatten_append, List.flatten_singleton] at hflat_r
         have hnotR : x ∉ (csR.reverse.map revPostorder).flatten := fun hxR =>
          ((List.nodup_append.mp hflat_r).1 |> List.nodup_append.mp).2.2 x hxR x hx rfl
         rw [hcs_eq, List.reverse_append, List.reverse_cons, List.map_append, List.map_append,
          List.map_singleton, List.flatten_append, List.flatten_append, List.flatten_singleton,
          List.idxOf_append_of_mem (List.mem_append_right _ hx),
          List.idxOf_append_of_notMem hnotR]
        have hih := preorder_revPostorder_trichotomy ca (child_nodup_of_nodup hnd hca) a b haca hbcc hab; have ha_rev := (mem_preorder_iff_mem_revPostorder ca a).mp haca
        have hb_rev := (mem_preorder_iff_mem_revPostorder ca b).mp hbcc; rw [hp_shift a hav, hp_shift b hbv, hr_shift a hav, hr_shift b hbv,
         hpre_idx a haca, hpre_idx b hbcc, hrev_idx a ha_rev, hrev_idx b hb_rev]
        rcases hih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨(isAnc_node ..).mpr (Or.inr ⟨ca, hca, h1⟩), by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨(isAnc_node ..).mpr (Or.inr ⟨ca, hca, h1⟩), by omega, by omega⟩)
        · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
          · intro hanc; rw [isAnc_node] at hanc; rcases hanc with ⟨rfl, _⟩ | ⟨c', hc', h'⟩
            · exact hav rfl
            · have heq := eq_child_of_mem_preorder hnd hca hc' haca (isAnc_mem h').1; subst heq; exact h1 h'
          · intro hanc; rw [isAnc_node] at hanc; rcases hanc with ⟨rfl, _⟩ | ⟨c', hc', h'⟩
            · exact hbv rfl
            · have heq := eq_child_of_mem_preorder hnd hca hc' hbcc (isAnc_mem h').1; subst heq; exact h2 h'
          · rcases h3 with ⟨hp, hr⟩ | ⟨hp, hr⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
      · right; right
        have hsplit_pair : ∀ (x y : α) (ix iy : ℕ) (hix : ix < cs.length) (hiy : iy < cs.length),
         ix < iy → x ∈ (cs[ix]'hix).preorder → y ∈ (cs[iy]'hiy).preorder →
         (cs.map preorder).flatten.idxOf x < (cs.map preorder).flatten.idxOf y ∧
         (cs.reverse.map revPostorder).flatten.idxOf y < (cs.reverse.map revPostorder).flatten.idxOf x := by
         intro x y ix iy hix hiy hlt hx hy; have hcs_split : cs = cs.take (ix + 1) ++ cs.drop (ix + 1) := (List.take_append_drop _ _).symm; have hx_take : x ∈ ((cs.take (ix + 1)).map preorder).flatten :=
          List.mem_flatten.mpr ⟨(cs[ix]'hix).preorder, List.mem_map_of_mem
           (List.mem_iff_getElem.mpr ⟨ix, by simp; omega, by simp⟩), hx⟩
         have hy_drop : y ∈ ((cs.drop (ix + 1)).map preorder).flatten :=
          List.mem_flatten.mpr ⟨(cs[iy]'hiy).preorder, List.mem_map_of_mem
           (List.mem_iff_getElem.mpr ⟨iy - (ix + 1), by simp; omega,
            by simp [Nat.add_sub_cancel' (by omega : ix + 1 ≤ iy)]⟩), hy⟩
         have hpre_lt : (cs.map preorder).flatten.idxOf x < (cs.map preorder).flatten.idxOf y := by
          have hnd' := hsub_nd; rw [hcs_split, List.map_append, List.flatten_append] at hnd' ⊢; exact idxOf_lt_of_append hnd' hx_take hy_drop
         have hy_rev : y ∈ (((cs.drop (ix + 1)).reverse).map revPostorder).flatten :=
          List.mem_flatten.mpr ⟨(cs[iy]'hiy).revPostorder,
           List.mem_map_of_mem (List.mem_reverse.mpr
            (List.mem_iff_getElem.mpr ⟨iy - (ix + 1), by simp; omega,
             by simp [Nat.add_sub_cancel' (by omega : ix + 1 ≤ iy)]⟩)),
           (mem_preorder_iff_mem_revPostorder _ _).mp hy⟩
         have hx_rev : x ∈ (((cs.take (ix + 1)).reverse).map revPostorder).flatten :=
          List.mem_flatten.mpr ⟨(cs[ix]'hix).revPostorder,
           List.mem_map_of_mem (List.mem_reverse.mpr
            (List.mem_iff_getElem.mpr ⟨ix, by simp; omega, by simp⟩)),
           (mem_preorder_iff_mem_revPostorder _ _).mp hx⟩
         have hrev_lt : (cs.reverse.map revPostorder).flatten.idxOf y <
          (cs.reverse.map revPostorder).flatten.idxOf x := by
          have hnd' := hsub_rev_nd; rw [hcs_split, List.reverse_append, List.map_append, List.flatten_append] at hnd' ⊢; exact idxOf_lt_of_append hnd' hy_rev hx_rev
         exact ⟨hpre_lt, hrev_lt⟩
        have hnot_anc : ∀ (x y : α) (ix iy : ℕ) (hix : ix < cs.length) (hiy : iy < cs.length),
         ix ≠ iy → x ∈ (cs[ix]'hix).preorder → y ∈ (cs[iy]'hiy).preorder →
         ¬ IsAnc x y (OTree.node v cs) := by
         intro x y ix iy hix hiy hne hx hy hanc; rw [isAnc_node] at hanc; rcases hanc with ⟨rfl, _⟩ | ⟨c', hc', h'⟩
         · have hnd' := hnd; rw [preorder] at hnd'; exact (List.nodup_cons.mp hnd').1
            (List.mem_flatten.mpr ⟨(cs[ix]'hix).preorder, List.mem_map_of_mem (List.getElem_mem hix), hx⟩)
         · obtain ⟨hx', hy'⟩ := isAnc_mem h'; rcases List.mem_iff_getElem.mp hc' with ⟨ic, hic, hc'_eq⟩
           have hsame : ∀ (z : α) (i1 i2 : ℕ) (hi1 : i1 < cs.length) (hi2 : i2 < cs.length),
            z ∈ (cs[i1]'hi1).preorder → z ∈ (cs[i2]'hi2).preorder → i1 = i2 := by
            intro z i1 i2 hi1 hi2 hz1 hz2
            by_contra h12
            rcases lt_or_gt_of_ne h12 with hlt | hgt
            · have := (hsplit_pair z z i1 i2 hi1 hi2 hlt hz1 hz2).1; omega
            · have := (hsplit_pair z z i2 i1 hi2 hi1 hgt hz2 hz1).1; omega
           have h1 := hsame x ix ic hix hic hx (by rwa [hc'_eq]); have h2 := hsame y iy ic hiy hic hy (by rwa [hc'_eq]); omega
        have ha_i : a ∈ (cs[ia]'hia).preorder := by rwa [hca_eq]
        have hb_i : b ∈ (cs[ib]'hib).preorder := by rwa [hcb_eq]
        refine ⟨hnot_anc a b ia ib hia hib hiab ha_i hb_i,
         hnot_anc b a ib ia hib hia (Ne.symm hiab) hb_i ha_i, ?_⟩
        rw [hp_shift a hav, hp_shift b hbv, hr_shift a hav, hr_shift b hbv]; rcases lt_or_gt_of_ne hiab with hlt | hgt
        · have hsp := hsplit_pair a b ia ib hia hib hlt ha_i hb_i; exact Or.inl ⟨by omega, by omega⟩
        · have hsp := hsplit_pair b a ib ia hib hia hgt hb_i ha_i; exact Or.inr ⟨by omega, by omega⟩
termination_by t => t.size
decreasing_by exact size_lt_of_mem hca
end OTree
structure CanonicalOrder {n : ℕ} (G : SimpleGraph (Fin n)) where
 hn : 3 ≤ n
 v : Fin n ≃ Fin n
 P : (k : ℕ) → 2 ≤ k → k ≤ n → List (Fin n)
 P_two : P 2 le_rfl (by omega) = [v ⟨0, by omega⟩, v ⟨1, by omega⟩]
 P_nodup : ∀ k hk1 hk2, (P k hk1 hk2).Nodup
 P_idx_lt : ∀ k hk1 hk2 u, u ∈ P k hk1 hk2 → (v.symm u).val < k
 step : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < n),
  ∃ (L M R : List (Fin n)) (uL uR : Fin n),
   P k hk1 (le_of_lt hk2) = L ++ [uL] ++ M ++ [uR] ++ R ∧
   P (k + 1) (by omega) hk2 = L ++ [uL, v ⟨k, hk2⟩, uR] ++ R ∧
   (∀ u : Fin n, (v.symm u).val < k → G.Adj u (v ⟨k, hk2⟩) →
    u ∈ [uL] ++ M ++ [uR])
def buildCanonTree {n : ℕ} (hn : 3 ≤ n) (v : Fin n ≃ Fin n)
 (uL : ∀ k, 2 ≤ k → k < n → Fin n) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n) : OTree (Fin n) :=
 if h2 : k = 2 then
  .node (v ⟨0, by omega⟩) [.node (v ⟨1, by omega⟩) []]
 else
  have hkm1_ge : 2 ≤ k - 1 := by omega
  have hkm1_lt : k - 1 < n := by omega
  (buildCanonTree hn v uL (k - 1) hkm1_ge (le_of_lt hkm1_lt)).insertFirstChild
   (uL (k - 1) hkm1_ge hkm1_lt) (v ⟨k - 1, hkm1_lt⟩)
termination_by k
lemma buildCanonTree_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n ≃ Fin n)
 (uL : ∀ k, 2 ≤ k → k < n → Fin n) (hk1 : 2 ≤ 2) (hk2 : 2 ≤ n) :
 buildCanonTree hn v uL 2 hk1 hk2 =
  .node (v ⟨0, by omega⟩) [.node (v ⟨1, by omega⟩) []] := by
 rw [buildCanonTree, dif_pos rfl]
lemma buildCanonTree_succ {n : ℕ} (hn : 3 ≤ n) (v : Fin n ≃ Fin n)
 (uL : ∀ k, 2 ≤ k → k < n → Fin n) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < n) :
 buildCanonTree hn v uL (k + 1) (by omega) hk2 =
  (buildCanonTree hn v uL k hk1 (le_of_lt hk2)).insertFirstChild
   (uL k hk1 hk2) (v ⟨k, hk2⟩) := by
 rw [buildCanonTree, dif_neg (by omega)]
 rfl
lemma buildCanonTree_root {n : ℕ} (hn : 3 ≤ n) (v : Fin n ≃ Fin n)
 (uL : ∀ k, 2 ≤ k → k < n → Fin n) : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n),
 (buildCanonTree hn v uL k hk1 hk2).root = v ⟨0, by omega⟩
 | k, hk1, hk2 => by
  by_cases h2 : k = 2
  · subst h2; rw [buildCanonTree_two]; rfl
  · have hk_eq : k = (k - 1) + 1 := by omega
    have hkm1_ge : 2 ≤ k - 1 := by omega
    have hkm1_lt : k - 1 < n := by omega
    have hstep : buildCanonTree hn v uL k hk1 hk2 =
     (buildCanonTree hn v uL (k - 1) hkm1_ge (le_of_lt hkm1_lt)).insertFirstChild
      (uL (k - 1) hkm1_ge hkm1_lt) (v ⟨k - 1, hkm1_lt⟩) := by
     conv_lhs => rw [buildCanonTree, dif_neg h2]
    rw [hstep, OTree.insertFirstChild_root]; exact buildCanonTree_root hn v uL (k - 1) hkm1_ge (le_of_lt hkm1_lt)
termination_by k => k
lemma sublist_split_unique {β : Type*} {l₁ l₂ m₁ m₂ : List β} {a : β}
 (hs : (l₁ ++ a :: l₂).Sublist (m₁ ++ a :: m₂)) (ha1 : a ∉ m₁) (ha2 : a ∉ m₂) :
 l₁.Sublist m₁ ∧ l₂.Sublist m₂ := by
 induction m₁ generalizing l₁ with
 | nil =>
  cases l₁ with
  | nil =>
   simp only [List.nil_append] at hs
   cases hs with
   | cons _ hrest => exact absurd (List.mem_cons_self ..) (fun h => ha2 (hrest.subset h))
   | cons_cons _ hrest => exact ⟨List.Sublist.slnil, hrest⟩
  | cons b l₁' =>
   simp only [List.nil_append, List.cons_append] at hs
   cases hs with
   | cons _ hrest => exact absurd (hrest.subset (by simp)) ha2
   | cons_cons _ hrest => exact absurd (hrest.subset (by simp)) ha2
 | cons c m₁' ih =>
  have hca : c ≠ a := fun h => ha1 (by simp [h])
  have ha1' : a ∉ m₁' := fun h => ha1 (List.mem_cons_of_mem c h)
  cases l₁ with
  | nil =>
   simp only [List.nil_append, List.cons_append] at hs
   cases hs with
   | cons _ hrest => exact ⟨List.nil_sublist _, (ih (l₁ := []) (by simpa using hrest) ha1').2⟩
   | cons_cons _ _ => exact absurd rfl hca
  | cons b l₁' =>
   simp only [List.cons_append] at hs
   cases hs with
   | cons _ hrest =>
    obtain ⟨h1, h2⟩ := ih (l₁ := b :: l₁') (by simpa [List.cons_append] using hrest) ha1'; exact ⟨List.Sublist.cons c h1, h2⟩
   | cons_cons _ hrest =>
    obtain ⟨h1, h2⟩ := ih hrest ha1'; exact ⟨List.Sublist.cons_cons c h1, h2⟩
theorem exists_drawing_of_canonicalOrder {n : ℕ} {G : SimpleGraph (Fin n)}
 (co : CanonicalOrder G) :
 ∃ pos : Fin n → Pt,
  IsStraightLineDrawing G pos ∧ ∀ w, pos w ∈ univPoints n := by
 have hn3 : 3 ≤ n := co.hn
 choose stepL stepM stepR stepUL stepUR hstep using co.step
 let BT := buildCanonTree hn3 co.v stepUL; have hbuild_props : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n),
  let T := BT k hk1 hk2
  T.preorder.Nodup ∧
  (∀ u, u ∈ T.preorder ↔ (co.v.symm u).val < k) ∧
  (co.P k hk1 hk2).Sublist T.preorder ∧
  (∃ tail, T.revPostorder = co.v ⟨0, by omega⟩ :: co.v ⟨1, by omega⟩ :: tail) := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k ih =>
   intro hk1 hk2
   by_cases hk2_eq : k + 1 = 2
   · have hk_eq : k = 1 := by omega
     subst hk_eq; have hT : BT 2 hk1 hk2 = .node (co.v ⟨0, by omega⟩) [.node (co.v ⟨1, by omega⟩) []] :=
      buildCanonTree_two hn3 co.v stepUL hk1 hk2
     rw [hT]; have h01 : co.v ⟨0, by omega⟩ ≠ co.v ⟨1, by omega⟩ := fun h => by
      have := co.v.injective h; simp at this
     have hpre2 : (OTree.node (co.v ⟨0, by omega⟩) [.node (co.v ⟨1, by omega⟩) []]).preorder =
      [co.v ⟨0, by omega⟩, co.v ⟨1, by omega⟩] := by simp [OTree.preorder]
     refine ⟨by simp [hpre2, h01], ?_, ?_, ⟨[], by simp [OTree.revPostorder]⟩⟩
     · intro u; rw [hpre2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
       · rintro (rfl | rfl) <;> simp
       · intro hlt; rcases (by omega : (co.v.symm u).val = 0 ∨ (co.v.symm u).val = 1) with h0 | h1
         · left; have : co.v.symm u = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [← this, co.v.apply_symm_apply]
         · right; have : co.v.symm u = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [← this, co.v.apply_symm_apply]
     · rw [co.P_two, hpre2]
   · have hk_ge : 2 ≤ k := by omega
     have hk_lt : k < n := by omega
     have hT_eq : BT (k + 1) hk1 hk2 =
      (BT k hk_ge (le_of_lt hk_lt)).insertFirstChild (stepUL k hk_ge hk_lt) (co.v ⟨k, hk_lt⟩) :=
      buildCanonTree_succ hn3 co.v stepUL k hk_ge hk_lt
     rw [hT_eq]; obtain ⟨hnd_k, hmem_k, hsub_k, ⟨tail_k, hrev_k⟩⟩ := ih hk_ge (le_of_lt hk_lt); set Tk := BT k hk_ge (le_of_lt hk_lt); set x := co.v ⟨k, hk_lt⟩; set uL := stepUL k hk_ge hk_lt; set uR := stepUR k hk_ge hk_lt
     set L := stepL k hk_ge hk_lt; set M := stepM k hk_ge hk_lt; set R := stepR k hk_ge hk_lt; obtain ⟨hPk_eq, hPk1_eq, _⟩ := hstep k hk_ge hk_lt
     have huL_mem_Tk : uL ∈ Tk.preorder := hsub_k.subset (by rw [hPk_eq]; simp [uL]); have hx_not_Tk : x ∉ Tk.preorder := by rw [hmem_k]; simp [x]
     obtain ⟨pre, suf, hpre_eq, hins_eq⟩ := OTree.insertFirstChild_preorder uL x Tk hnd_k huL_mem_Tk; refine ⟨?_, ?_, ?_, ?_⟩
     · rw [hins_eq]; rw [hpre_eq] at hnd_k hx_not_Tk; simp only [List.append_assoc, List.cons_append, List.nil_append] at hnd_k hx_not_Tk ⊢; rw [List.nodup_append] at hnd_k ⊢; rcases hnd_k with ⟨hnd_pre, hnd_us, hdisj⟩
       rw [List.nodup_cons] at hnd_us; refine ⟨hnd_pre, ?_, ?_⟩
       · rw [List.nodup_cons, List.nodup_cons]; exact ⟨by simp only [List.mem_cons, not_or]; exact ⟨fun h => hx_not_Tk (by simp [h]), hnd_us.1⟩,
          fun hx_suf => hx_not_Tk (by simp [hx_suf]), hnd_us.2⟩
       · intro a ha b hb; simp only [List.mem_cons] at hb; rcases hb with rfl | rfl | hb'
         · exact hdisj a ha uL (List.mem_cons_self ..)
         · intro hax; subst hax; exact hx_not_Tk (by simp [ha])
         · exact hdisj a ha b (List.mem_cons_of_mem _ hb')
     · intro u; rw [hins_eq]; have hmem_pre : u ∈ pre ++ [uL] ++ suf ↔ (co.v.symm u).val < k := by
        rw [← hpre_eq]; exact hmem_k u
       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_pre ⊢; constructor
       · rintro ((h1 | h2 | rfl) | h3)
         · have := hmem_pre.mp (Or.inl (Or.inl h1)); omega
         · have := hmem_pre.mp (Or.inl (Or.inr h2)); omega
         · simp [x]
         · have := hmem_pre.mp (Or.inr h3); omega
       · intro hlt
         by_cases hlt' : (co.v.symm u).val < k
         · rcases hmem_pre.mpr hlt' with (h1 | h2) | h3
           · exact Or.inl (Or.inl h1)
           · exact Or.inl (Or.inr (Or.inl h2))
           · exact Or.inr h3
         · have heq : co.v.symm u = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega); have hux : u = x := by rw [← co.v.apply_symm_apply u, heq]
           exact Or.inl (Or.inr (Or.inr hux))
     · rw [hPk1_eq, hins_eq]; rw [hPk_eq, hpre_eq] at hsub_k; have hnd_ps : (pre ++ uL :: suf).Nodup := by simpa [hpre_eq] using hnd_k
       have hLR := sublist_split_unique
        (by simpa [List.append_assoc] using hsub_k : (L ++ uL :: (M ++ [uR] ++ R)).Sublist (pre ++ uL :: suf))
        (fun h => (List.nodup_append.mp hnd_ps).2.2 uL h uL (List.mem_cons_self ..) rfl)
        (List.nodup_cons.mp (List.nodup_append.mp hnd_ps).2.1).1
       have huR_sub : ([uR] ++ R).Sublist suf :=
        (List.sublist_append_right M ([uR] ++ R)).trans (by simpa [List.append_assoc] using hLR.2)
       simpa [List.append_assoc] using
        (hLR.1.append (List.Sublist.refl [uL, x])).append huR_sub
     · obtain ⟨preR, midR, sufR, hrev_eq, hinsR_eq, hmid_iff⟩ :=
        OTree.insertFirstChild_revPostorder uL x Tk hnd_k huL_mem_Tk
       have hlen2 : 2 ≤ (preR ++ [uL] ++ midR).length := by
        by_contra hlt2
        have h1 : (preR ++ [uL] ++ midR).length = 1 := by simp at hlt2 ⊢; omega
        have hpre_nil : preR = [] := by cases preR <;> simp_all
        have hmid_nil : midR = [] := by cases midR <;> simp_all
        subst hpre_nil; subst hmid_nil; rw [hrev_k] at hrev_eq; simp only [List.nil_append, List.append_nil, List.singleton_append, List.cons.injEq] at hrev_eq; have huL0 : uL = co.v ⟨0, by omega⟩ := hrev_eq.1.symm
        have hTk_root : Tk.root = co.v ⟨0, by omega⟩ :=
         buildCanonTree_root hn3 co.v stepUL k hk_ge (le_of_lt hk_lt)
        have hv1_anc : OTree.IsAnc uL (co.v ⟨1, by omega⟩) Tk := by
         cases hTk_eq' : Tk with
         | node w cs' =>
          rw [hTk_eq'] at hTk_root hmem_k; have hw0 : w = uL := by simpa [OTree.root, huL0] using hTk_root
          have hv1_in : co.v ⟨1, by omega⟩ ∈ (OTree.node w cs').preorder := by
           rw [hmem_k]; simp; omega
          simp only [OTree.preorder, List.mem_cons, List.mem_flatten, List.mem_map] at hv1_in
          rcases hv1_in with h01 | ⟨_, ⟨c, hc, rfl⟩, hv1c⟩
          · have := co.v.injective (h01.trans (hw0.trans huL0)); simp at this
          · exact (OTree.isAnc_node ..).mpr (Or.inl ⟨hw0, c, hc, hv1c⟩)
        exact List.not_mem_nil ((hmid_iff (co.v ⟨1, by omega⟩)).mpr hv1_anc)
       match hpm : preR ++ [uL] ++ midR with
       | [] => simp [hpm] at hlen2
       | [_] => simp [hpm] at hlen2
       | a :: b :: rest =>
        rw [hpm] at hrev_eq hinsR_eq; rw [hrev_k] at hrev_eq; simp only [List.cons_append, List.cons.injEq] at hrev_eq; rcases hrev_eq with ⟨rfl, rfl, _⟩
        exact ⟨rest ++ [x] ++ sufR, by simpa [List.cons_append, List.append_assoc] using hinsR_eq⟩
 set T := BT n (by omega) le_rfl; obtain ⟨hT_nd, hT_mem, _, ⟨tail_n, hT_rev_head⟩⟩ := hbuild_props n (by omega) le_rfl; have hT_all : ∀ u : Fin n, u ∈ T.preorder := fun u => (hT_mem u).mpr (co.v.symm u).isLt
 have hT_rev_nd : T.revPostorder.Nodup :=
  nodup_of_same_elems hT_nd (by rw [OTree.revPostorder_length, OTree.preorder_length])
   (fun x => (OTree.mem_preorder_iff_mem_revPostorder T x).symm)
 have hT_size : T.size = n := by
  rw [← T.preorder_length]; have hfeq : T.preorder.toFinset = Finset.univ := by ext u; simp [hT_all u]
  rw [← List.toFinset_card_of_nodup hT_nd, hfeq, Finset.card_univ, Fintype.card_fin]
 obtain ⟨IT, hIT_forget, hIT_valid, hIT_mid⟩ := ITree.exists_zero_centered_rep T; have hIT_sz : IT.rootSize = n := by unfold ITree.rootSize; rw [hIT_forget, hT_size]
 set ITs := IT.shift (univW IT.rootSize : ℤ); have hITs_forget : ITs.forget = T := by rw [ITree.forget_shift, hIT_forget]
 have hITs_valid : ITs.IsValid :=
  ITree.isValid_shift hIT_valid (Int.ofNat_dvd.mpr (gridC_dvd_univW (by omega) le_rfl))
 have hITs_sub : ∀ p ∈ ITs.toIntervals, p.2 ∈ univIntervals n := fun p hp => by
  have := shifted_intervals_subset_univ hIT_valid hIT_mid (by omega) p hp; rwa [hIT_sz] at this
 have hex_I : ∀ u : Fin n, ∃ I : ℤ × ℤ, (u, I) ∈ ITs.toIntervals := fun u => by
  have hu : u ∈ ITs.toIntervals.map Prod.fst := by
   rw [ITree.toIntervals_map_fst, hITs_forget]; exact hT_all u
  rcases List.mem_map.mp hu with ⟨⟨_, I⟩, hmem, rfl⟩
  exact ⟨I, hmem⟩
 choose Iv hIv using hex_I
 have hIv_univ : ∀ u, Iv u ∈ univIntervals n := fun u => hITs_sub _ (hIv u)
 have hidx_get : ∀ {l : List (Fin n)}, l.Nodup →
  ∀ (i : ℕ) (hi : i < l.length), l.idxOf (l[i]'hi) = i := fun hnd i hi => by
  have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hi); exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)
 have hrankX_iff : ∀ u w : Fin n,
  rankX n (Iv u) < rankX n (Iv w) ↔ T.preorder.idxOf u < T.preorder.idxOf w := by
  intro u w; have hmap : ITs.toIntervals.map Prod.fst = T.preorder := by
   rw [ITree.toIntervals_map_fst, hITs_forget]
  have hpair := List.pairwise_iff_getElem.mp (ITree.toIntervals_left_strictMono hITs_valid); have hget : ∀ a : Fin n, ∃ (i : ℕ) (hi : i < ITs.toIntervals.length),
   i = T.preorder.idxOf a ∧ ITs.toIntervals[i]'hi = (a, Iv a) := by
   intro a; rcases List.mem_iff_getElem.mp (hIv a) with ⟨i, hi, heq⟩
   have hidx : T.preorder.idxOf a = i := by
    rw [← hmap]; have hi' : i < (ITs.toIntervals.map Prod.fst).length := by simpa using hi
    have heq' : (ITs.toIntervals.map Prod.fst)[i]'hi' = a := by simp [heq]
    rw [← heq']; exact hidx_get (hmap.symm ▸ hT_nd) i hi'
   exact ⟨i, hi, hidx.symm, heq⟩
  obtain ⟨iu, hiu, hiu_eq, hu_eq⟩ := hget u; obtain ⟨iw, hiw, hiw_eq, hw_eq⟩ := hget w; have hlt_dir : ∀ (a b : Fin n) (ia ib : ℕ) (hia : ia < ITs.toIntervals.length)
   (hib : ib < ITs.toIntervals.length),
   ITs.toIntervals[ia]'hia = (a, Iv a) → ITs.toIntervals[ib]'hib = (b, Iv b) →
   ia < ib → rankX n (Iv a) < rankX n (Iv b) := fun a b ia ib hia hib hae hbe hlt =>
   (rankX_lt_iff (hIv_univ a) (hIv_univ b)).mpr (Or.inl (by
    have hp := hpair ia ib (by simpa using hia) (by simpa using hib) hlt; simpa [List.getElem_map, hae, hbe] using hp))
  rw [← hiu_eq, ← hiw_eq]; constructor
  · intro hlt; rcases lt_trichotomy iu iw with h | h | h
    · exact h
    · subst h; have : u = w := (Prod.mk.inj (hu_eq.symm.trans hw_eq)).1; subst this; omega
    · have := hlt_dir w u iw iu hiw hiu hw_eq hu_eq h; omega
  · exact hlt_dir u w iu iw hiu hiw hu_eq hw_eq
 have hrankY_iff : ∀ u w : Fin n,
  rankY n (Iv u) < rankY n (Iv w) ↔ T.revPostorder.idxOf u < T.revPostorder.idxOf w := by
  intro u w; have hmap : ITs.toIntervalsRevPost.map Prod.fst = T.revPostorder := by
   rw [ITree.toIntervalsRevPost_map_fst, hITs_forget]
  have hpair := List.pairwise_iff_getElem.mp (ITree.toIntervalsRevPost_right_strictAnti hITs_valid); have hget : ∀ a : Fin n, ∃ (i : ℕ) (hi : i < ITs.toIntervalsRevPost.length),
   i = T.revPostorder.idxOf a ∧ ITs.toIntervalsRevPost[i]'hi = (a, Iv a) := by
   intro a; have ha_mem := (ITree.mem_toIntervalsRevPost_iff ITs (a, Iv a)).mpr (hIv a); rcases List.mem_iff_getElem.mp ha_mem with ⟨i, hi, heq⟩
   have hidx : T.revPostorder.idxOf a = i := by
    rw [← hmap]; have hi' : i < (ITs.toIntervalsRevPost.map Prod.fst).length := by simpa using hi
    have heq' : (ITs.toIntervalsRevPost.map Prod.fst)[i]'hi' = a := by simp [heq]
    rw [← heq']; exact hidx_get (hmap.symm ▸ hT_rev_nd) i hi'
   exact ⟨i, hi, hidx.symm, heq⟩
  obtain ⟨iu, hiu, hiu_eq, hu_eq⟩ := hget u; obtain ⟨iw, hiw, hiw_eq, hw_eq⟩ := hget w; have hlt_dir : ∀ (a b : Fin n) (ia ib : ℕ) (hia : ia < ITs.toIntervalsRevPost.length)
   (hib : ib < ITs.toIntervalsRevPost.length),
   ITs.toIntervalsRevPost[ia]'hia = (a, Iv a) → ITs.toIntervalsRevPost[ib]'hib = (b, Iv b) →
   ia < ib → rankY n (Iv a) < rankY n (Iv b) := fun a b ia ib hia hib hae hbe hlt =>
   (rankY_lt_iff (hIv_univ a) (hIv_univ b)).mpr (Or.inl (by
    have hp := hpair ia ib (by simpa using hia) (by simpa using hib) hlt; simpa [List.getElem_map, hae, hbe] using hp))
  rw [← hiu_eq, ← hiw_eq]; constructor
  · intro hlt; rcases lt_trichotomy iu iw with h | h | h
    · exact h
    · subst h; have : u = w := (Prod.mk.inj (hu_eq.symm.trans hw_eq)).1; subst this; omega
    · have := hlt_dir w u iw iu hiw hiu hw_eq hu_eq h; omega
  · exact hlt_dir u w iu iw hiu hiw hu_eq hw_eq
 set pos : Fin n → Pt := fun w => intervalPt n (Iv w)
 have hpre_inj : ∀ a b : Fin n, T.preorder.idxOf a = T.preorder.idxOf b → a = b := fun a b h => by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hT_all a)); have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hT_all b)); simp only [h] at h1; exact h1.symm.trans h2
 have hIv_inj : Function.Injective Iv := fun a b hab => by
  by_contra hne
  have : T.preorder.idxOf a ≠ T.preorder.idxOf b := fun h => hne (hpre_inj a b h)
  rcases lt_or_gt_of_ne this with hlt | hgt
  · have := (hrankX_iff a b).mpr hlt; rw [hab] at this; omega
  · have := (hrankX_iff b a).mpr hgt; rw [hab] at this; omega
 have hpos_inj : Function.Injective pos := fun a b hab => hIv_inj (by
  have hx : (rankX n (Iv a) : ℝ) = (rankX n (Iv b) : ℝ) := by
   have := congrArg ptX hab; simpa [pos, intervalPt] using this
  exact rankX_inj (hIv_univ a) (hIv_univ b) (by exact_mod_cast hx))
 have hsub_mono : ∀ (k₁ k₂ : ℕ) (h1 : 2 ≤ k₁) (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ n),
  (BT k₁ h1 (le_trans h12 h2)).preorder.Sublist (BT k₂ (le_trans h1 h12) h2).preorder ∧
  (BT k₁ h1 (le_trans h12 h2)).revPostorder.Sublist (BT k₂ (le_trans h1 h12) h2).revPostorder := by
  intro k₁ k₂ h1 h12 h2
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
   by_cases heq : k₁ = k₂ + 1
   · subst heq; exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
   · have hk1_le : k₁ ≤ k₂ := by omega
     have hk2_ge : 2 ≤ k₂ := le_trans h1 hk1_le; obtain ⟨hpre_ih, hrev_ih⟩ := ih hk1_le (le_of_lt h2); have hstep_eq : BT (k₂ + 1) (le_trans h1 h12) h2 =
      (BT k₂ hk2_ge (le_of_lt h2)).insertFirstChild (stepUL k₂ hk2_ge h2) (co.v ⟨k₂, h2⟩) :=
      buildCanonTree_succ hn3 co.v stepUL k₂ hk2_ge h2
     rw [hstep_eq]; obtain ⟨hnd_k2, _, hsub_k2, _⟩ := hbuild_props k₂ hk2_ge (le_of_lt h2); obtain ⟨hPk2_eq, _, _⟩ := hstep k₂ hk2_ge h2; have huL_mem : stepUL k₂ hk2_ge h2 ∈ (BT k₂ hk2_ge (le_of_lt h2)).preorder :=
      hsub_k2.subset (by rw [hPk2_eq]; simp)
     obtain ⟨pre, suf, hpre_eq, hins_pre⟩ := OTree.insertFirstChild_preorder _ _ _ hnd_k2 huL_mem; obtain ⟨preR, midR, sufR, hrev_eq, hins_rev, _⟩ :=
      OTree.insertFirstChild_revPostorder _ _ _ hnd_k2 huL_mem
     refine ⟨hpre_ih.trans ?_, hrev_ih.trans ?_⟩
     · rw [hpre_eq, hins_pre]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _
     · rw [hrev_eq, hins_rev]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact List.Sublist.append_left (List.Sublist.cons_cons _
        (List.Sublist.append_left (List.Sublist.cons _ (List.Sublist.refl _)) _)) _
 have hanc_build_mono : ∀ (k₁ k₂ : ℕ) (h1 : 2 ≤ k₁) (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ n) (a b : Fin n),
  OTree.IsAnc a b (BT k₁ h1 (le_trans h12 h2)) →
  OTree.IsAnc a b (BT k₂ (le_trans h1 h12) h2) := by
  intro k₁ k₂ h1 h12 h2 a b hab
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
   by_cases heq : k₁ = k₂ + 1
   · subst heq; exact hab
   · have hk1_le : k₁ ≤ k₂ := by omega
     have hk2_ge : 2 ≤ k₂ := le_trans h1 hk1_le; have hstep_eq : BT (k₂ + 1) (le_trans h1 h12) h2 =
      (BT k₂ hk2_ge (le_of_lt h2)).insertFirstChild (stepUL k₂ hk2_ge h2) (co.v ⟨k₂, h2⟩) :=
      buildCanonTree_succ hn3 co.v stepUL k₂ hk2_ge h2
     rw [hstep_eq]; obtain ⟨hnd_k2, _, hsub_k2, _⟩ := hbuild_props k₂ hk2_ge (le_of_lt h2); obtain ⟨hPk2_eq, _, _⟩ := hstep k₂ hk2_ge h2; exact OTree.isAnc_insert_mono _ _ a b hnd_k2 (hsub_k2.subset (by rw [hPk2_eq]; simp))
      (ih hk1_le (le_of_lt h2) hab)
 have hparent_anc : ∀ (s : ℕ) (hs1 : 2 ≤ s) (hs2 : s < n),
  OTree.IsAnc (stepUL s hs1 hs2) (co.v ⟨s, hs2⟩) T := fun s hs1 hs2 => by
  apply hanc_build_mono (s + 1) n (by omega) hs2 le_rfl
  rw [show BT (s + 1) (by omega) hs2 =
   (BT s hs1 (le_of_lt hs2)).insertFirstChild (stepUL s hs1 hs2) (co.v ⟨s, hs2⟩) from
   buildCanonTree_succ hn3 co.v stepUL s hs1 hs2]
  obtain ⟨_, _, hsub_s, _⟩ := hbuild_props s hs1 (le_of_lt hs2); obtain ⟨hPs_eq, _, _⟩ := hstep s hs1 hs2; exact OTree.isAnc_insert_new _ _ (hsub_s.subset (by rw [hPs_eq]; simp))
 have hanc_idx_lt : ∀ (a' b' : Fin n), OTree.IsAnc a' b' T →
  (co.v.symm a').val < (co.v.symm b').val := by
  intro a' b' hab'; have hgen : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n),
   OTree.IsAnc a' b' (BT k hk1 hk2) → (co.v.symm a').val < (co.v.symm b').val := by
   intro k
   induction k with
   | zero => intro h; omega
   | succ k ih =>
    intro hk1 hk2 hanc
    by_cases hk2eq : k + 1 = 2
    · have hk1_eq : k = 1 := by omega
      subst hk1_eq; dsimp only [BT] at hanc; rw [buildCanonTree_two hn3 co.v stepUL hk1 hk2, OTree.isAnc_node] at hanc; rcases hanc with ⟨rfl, ch, hch, hb'⟩ | ⟨ch, hch, h'⟩
      · simp only [List.mem_singleton] at hch; subst hch; simp only [OTree.preorder, List.mem_cons, List.map_nil, List.flatten_nil,
         List.not_mem_nil, or_false] at hb'
        subst hb'; simp
      · simp only [List.mem_singleton] at hch; subst hch; simp [OTree.isAnc_node] at h'
    · have hk_ge : 2 ≤ k := by omega
      dsimp only [BT] at hanc; rw [buildCanonTree_succ hn3 co.v stepUL k hk_ge hk2] at hanc; obtain ⟨_, hmem_k, _, _⟩ := hbuild_props k hk_ge (le_of_lt hk2)
      have hxk_not : co.v ⟨k, hk2⟩ ∉ (BT k hk_ge (le_of_lt hk2)).preorder := by
       rw [hmem_k]; simp
      rcases OTree.isAnc_insert_split _ _ a' b' hxk_not hanc with h1 | ⟨rfl, ha'⟩
      · exact ih hk_ge (le_of_lt hk2) h1
      · have := (hmem_k a').mp ha'; simpa using this
  exact hgen n (by omega) le_rfl hab'
 have hP_sub_T : ∀ k hk1 hk2, (co.P k hk1 hk2).Sublist T.preorder := fun k hk1 hk2 =>
  (hbuild_props k hk1 hk2).2.2.1.trans (hsub_mono k n hk1 hk2 le_rfl).1
 have hP_stay : ∀ (k s : ℕ) (hk1 : 2 ≤ k) (hks : k ≤ s) (hs : s ≤ n) (u : Fin n),
  (co.v.symm u).val < k → u ∈ co.P s (le_trans hk1 hks) hs →
  u ∈ co.P k hk1 (le_trans hks hs) := by
  intro k s hk1 hks hs u hu_lt hu_s
  induction s with
  | zero => omega
  | succ s ih =>
   by_cases heq : k = s + 1
   · subst heq; exact hu_s
   · have hks' : k ≤ s := by omega
     have hs_ge : 2 ≤ s := le_trans hk1 hks'; obtain ⟨hPs_eq, hPs1_eq, _⟩ := hstep s hs_ge hs; rw [hPs1_eq] at hu_s; have hu_ne : u ≠ co.v ⟨s, hs⟩ := fun h => by
      have : (co.v.symm u).val = s := by rw [h]; simp
      omega
     have hu_in_s : u ∈ co.P s hs_ge (le_of_lt hs) := by
      rw [hPs_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu_s ⊢; rcases hu_s with (h1 | h2 | h3 | h4) | h5
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact absurd h3 hu_ne
      · exact Or.inl (Or.inr h4)
      · exact Or.inr h5
     exact ih hks' (le_of_lt hs) hu_in_s
 have hnot_between_Pk1 : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < n) (a : Fin n),
  a ∈ co.P (k + 1) (by omega) hk2 → a ≠ co.v ⟨k, hk2⟩ →
  ¬ (T.preorder.idxOf (stepUL k hk1 hk2) < T.preorder.idxOf a ∧
   T.preorder.idxOf a < T.preorder.idxOf (stepUR k hk1 hk2)) := by
  intro k hk1 hk2 a ha hax ⟨h1, h2⟩; obtain ⟨_, hPk1_eq, _⟩ := hstep k hk1 hk2; have hnd_Pk1 := co.P_nodup (k + 1) (by omega) hk2; have hsub_Pk1 := hP_sub_T (k + 1) (by omega) hk2; rw [hPk1_eq] at ha hnd_Pk1 hsub_Pk1
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with (hL | rfl | rfl | rfl) | hR
  · have hlt := idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pk1)
     hL (by simp : stepUL k hk1 hk2 ∈ [stepUL k hk1 hk2, co.v ⟨k, hk2⟩, stepUR k hk1 hk2] ++ stepR k hk1 hk2)
    have := idxOf_lt_of_sublist (a := a) (b := stepUL k hk1 hk2) hsub_Pk1 hT_nd (by simp [hL]) (by simp)
     (by simpa [List.append_assoc] using hlt)
    omega
  · omega
  · exact hax rfl
  · omega
  · have hlt := idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pk1)
     (by simp : stepUR k hk1 hk2 ∈ stepL k hk1 hk2 ++ [stepUL k hk1 hk2, co.v ⟨k, hk2⟩, stepUR k hk1 hk2]) hR
    have := idxOf_lt_of_sublist (a := stepUR k hk1 hk2) (b := a) hsub_Pk1 hT_nd (by simp) (by simp [hR])
     (by simpa [List.append_assoc] using hlt)
    omega
 have hedge_rev : ∀ a b : Fin n, G.Adj a b → (co.v.symm a).val < (co.v.symm b).val →
  T.revPostorder.idxOf a < T.revPostorder.idxOf b := by
  intro a b hadj hlt; set kb := (co.v.symm b).val
  by_cases hkb2 : kb < 2
  · have ha0 : a = co.v ⟨0, by omega⟩ := by
     have : co.v.symm a = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [← this, co.v.apply_symm_apply]
    have hb1 : b = co.v ⟨1, by omega⟩ := by
     have : co.v.symm b = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [← this, co.v.apply_symm_apply]
    have h01 : co.v ⟨0, by omega⟩ ≠ co.v ⟨1, by omega⟩ := fun h => by
     have := co.v.injective h; simp at this
    rw [ha0, hb1, hT_rev_head, List.idxOf_cons_self, List.idxOf_cons_ne _ h01, List.idxOf_cons_self]; omega
  · have hkb_ge : 2 ≤ kb := by omega
    have hkb_lt : kb < n := (co.v.symm b).isLt; have hb_eq : b = co.v ⟨kb, hkb_lt⟩ := by
     have : co.v.symm b = ⟨kb, hkb_lt⟩ := Fin.ext rfl; rw [← this, co.v.apply_symm_apply]
    obtain ⟨hPk_eq, _, hadj_mem⟩ := hstep kb hkb_ge hkb_lt; have ha_blk := hadj_mem a hlt (by rwa [← hb_eq]); set uL := stepUL kb hkb_ge hkb_lt; set Tk := BT kb hkb_ge (le_of_lt hkb_lt)
    obtain ⟨hnd_k, hmem_k, hsub_k, _⟩ := hbuild_props kb hkb_ge (le_of_lt hkb_lt); have huL_mem_Tk : uL ∈ Tk.preorder := hsub_k.subset (by rw [hPk_eq]; simp [uL]); have ha_mem_Tk : a ∈ Tk.preorder := (hmem_k a).mpr hlt
    have hTk1_eq : BT (kb + 1) (by omega) hkb_lt = Tk.insertFirstChild uL b := by
     conv_rhs => rw [hb_eq]
     exact buildCanonTree_succ hn3 co.v stepUL kb hkb_ge hkb_lt
    obtain ⟨preR, midR, sufR, hrev_k, hrev_k1, _⟩ :=
     OTree.insertFirstChild_revPostorder uL b Tk hnd_k huL_mem_Tk
    have hsub_rev := (hsub_mono (kb + 1) n (by omega) hkb_lt le_rfl).2; apply idxOf_lt_of_sublist hsub_rev hT_rev_nd
    · exact (OTree.mem_preorder_iff_mem_revPostorder _ a).mp
       (((hbuild_props (kb + 1) (by omega) hkb_lt).2.1 a).mpr (by omega))
    · exact (OTree.mem_preorder_iff_mem_revPostorder _ b).mp
       (((hbuild_props (kb + 1) (by omega) hkb_lt).2.1 b).mpr (by omega))
    · have hnd_k1 := (hbuild_props (kb + 1) (by omega) hkb_lt).1; have ha_k1 := ((hbuild_props (kb + 1) (by omega) hkb_lt).2.1 a).mpr (by omega); have hb_k1 := ((hbuild_props (kb + 1) (by omega) hkb_lt).2.1 b).mpr (by omega)
      have hab : a ≠ b := fun h => by rw [h] at hlt; omega
      by_cases hauL : a = uL
      · subst hauL; rw [hTk1_eq, hrev_k1]; have hnd_r1 : ((preR ++ [uL] ++ midR) ++ ([b] ++ sufR)).Nodup := by
         have := hT_rev_nd.sublist hsub_rev; rw [hTk1_eq, hrev_k1] at this; simpa [List.append_assoc] using this
        simpa [List.append_assoc] using
         idxOf_lt_of_append hnd_r1 (by simp : uL ∈ preR ++ [uL] ++ midR) (by simp : b ∈ [b] ++ sufR)
      · have ha_after_uL : Tk.preorder.idxOf uL < Tk.preorder.idxOf a := by
         apply idxOf_lt_of_sublist hsub_k hnd_k (by rw [hPk_eq]; simp [uL]) (by
          rw [hPk_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha_blk ⊢; rcases ha_blk with (h1 | h2) | h3
          · exact absurd h1 hauL
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inr h3))
         have hnd_Pk := co.P_nodup kb hkb_ge (le_of_lt hkb_lt); rw [hPk_eq] at hnd_Pk ⊢; have ha_right : a ∈ stepM kb hkb_ge hkb_lt ++ [stepUR kb hkb_ge hkb_lt] ++ stepR kb hkb_ge hkb_lt := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha_blk ⊢; rcases ha_blk with (h1 | h2) | h3
          · exact absurd h1 hauL
          · exact Or.inl (Or.inl h2)
          · exact Or.inl (Or.inr h3)
         simpa [List.append_assoc] using
          idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pk)
           (by simp [uL] : uL ∈ stepL kb hkb_ge hkb_lt ++ [uL]) ha_right
        obtain ⟨pre, suf, hpre_k, hpre_k1⟩ := OTree.insertFirstChild_preorder uL b Tk hnd_k huL_mem_Tk; have ha_in_suf : a ∈ suf := by
         rw [hpre_k] at ha_mem_Tk ha_after_uL hnd_k; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha_mem_Tk; rcases ha_mem_Tk with (hpre | rfl) | hsuf
         · have := idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_k)
            hpre (by simp : uL ∈ [uL] ++ suf)
           simp only [List.append_assoc] at ha_after_uL; omega
         · exact absurd rfl hauL
         · exact hsuf
        have hb_lt_a_pre : (BT (kb + 1) (by omega) hkb_lt).preorder.idxOf b <
         (BT (kb + 1) (by omega) hkb_lt).preorder.idxOf a := by
         rw [hTk1_eq, hpre_k1]; have hnd' : ((pre ++ [uL, b]) ++ suf).Nodup := by
          rw [hTk1_eq, hpre_k1] at hnd_k1; simpa [List.append_assoc] using hnd_k1
         simpa [List.append_assoc] using
          idxOf_lt_of_append hnd' (by simp : b ∈ pre ++ [uL, b]) ha_in_suf
        have hnot_anc_ba : ¬ OTree.IsAnc b a (BT (kb + 1) (by omega) hkb_lt) := by
         rw [hTk1_eq]; exact OTree.not_isAnc_leaf_insert uL b a (fun h => by have := (hmem_k b).mp h; simp [kb] at this)
        rcases OTree.preorder_revPostorder_trichotomy _ hnd_k1 a b ha_k1 hb_k1 hab with
         ⟨_, _, hr⟩ | ⟨hba, _, _⟩ | ⟨_, _, ⟨hp, _⟩ | ⟨_, hr⟩⟩
        · exact hr
        · exact absurd hba hnot_anc_ba
        · omega
        · exact hr
 have hno_earlier_between : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < n) (w : Fin n),
  (co.v.symm w).val < k →
  ¬ (T.preorder.idxOf (stepUL k hk1 hk2) < T.preorder.idxOf w ∧
   T.preorder.idxOf w < T.preorder.idxOf (co.v ⟨k, hk2⟩)) := by
  intro k hk1 hk2 w hw_lt ⟨h1, h2⟩; set uL := stepUL k hk1 hk2; set x := co.v ⟨k, hk2⟩; set Tk := BT k hk1 (le_of_lt hk2); obtain ⟨hnd_k, hmem_k, hsub_k, _⟩ := hbuild_props k hk1 (le_of_lt hk2)
  obtain ⟨hPk_eq, _, _⟩ := hstep k hk1 hk2; have huL_mem : uL ∈ Tk.preorder := hsub_k.subset (by rw [hPk_eq]; simp [uL]); have hw_mem : w ∈ Tk.preorder := (hmem_k w).mpr hw_lt
  obtain ⟨pre, suf, hpre_k, hpre_k1⟩ := OTree.insertFirstChild_preorder uL x Tk hnd_k huL_mem; have hTk1_eq : BT (k + 1) (by omega) hk2 = Tk.insertFirstChild uL x :=
   buildCanonTree_succ hn3 co.v stepUL k hk1 hk2
  have hsub_T := (hsub_mono (k + 1) n (by omega) hk2 le_rfl).1; have hnd_k1 : (pre ++ [uL, x] ++ suf).Nodup := by
   have := hT_nd.sublist hsub_T; rwa [hTk1_eq, hpre_k1] at this
  rw [hpre_k] at hw_mem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw_mem; rcases hw_mem with (hpre | rfl) | hsuf
  · have hlt_k1 : (BT (k + 1) (by omega) hk2).preorder.idxOf w <
     (BT (k + 1) (by omega) hk2).preorder.idxOf uL := by
     rw [hTk1_eq, hpre_k1]; simpa [List.append_assoc] using
      idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_k1) hpre (by simp)
    have := idxOf_lt_of_sublist hsub_T hT_nd (by rw [hTk1_eq, hpre_k1]; simp [hpre])
     (by rw [hTk1_eq, hpre_k1]; simp) hlt_k1
    dsimp only [T, uL] at h1 this; omega
  · omega
  · have hlt_k1 : (BT (k + 1) (by omega) hk2).preorder.idxOf x <
     (BT (k + 1) (by omega) hk2).preorder.idxOf w := by
     rw [hTk1_eq, hpre_k1]; simpa [List.append_assoc] using
      idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_k1)
       (by simp : x ∈ pre ++ [uL, x]) hsuf
    have := idxOf_lt_of_sublist hsub_T hT_nd (by rw [hTk1_eq, hpre_k1]; simp)
     (by rw [hTk1_eq, hpre_k1]; simp [hsuf]) hlt_k1
    dsimp only [T, x] at h2 this; omega
 have hsibling_order : ∀ (k s : ℕ) (hk1 : 2 ≤ k) (hks : k < s) (hs2 : s < n),
  stepUL s (by omega) hs2 = stepUL k hk1 (lt_trans hks hs2) →
  T.preorder.idxOf (co.v ⟨s, hs2⟩) < T.preorder.idxOf (co.v ⟨k, lt_trans hks hs2⟩) ∧
  T.revPostorder.idxOf (co.v ⟨k, lt_trans hks hs2⟩) < T.revPostorder.idxOf (co.v ⟨s, hs2⟩) := by
  intro k s hk1 hks hs2 hsame_uL; set uL := stepUL k hk1 (lt_trans hks hs2); set x := co.v ⟨k, lt_trans hks hs2⟩; set w := co.v ⟨s, hs2⟩; set Ts := BT s (by omega) (le_of_lt hs2)
  obtain ⟨hnd_s, hmem_s, hsub_s, _⟩ := hbuild_props s (by omega) (le_of_lt hs2); obtain ⟨hPs_eq, _, _⟩ := hstep s (by omega) hs2; have huL_mem_Ts : uL ∈ Ts.preorder := by
   rw [← hsame_uL]; exact hsub_s.subset (by rw [hPs_eq]; simp)
  have hx_anc_Ts : OTree.IsAnc uL x Ts := by
   apply hanc_build_mono (k + 1) s (by omega) hks (le_of_lt hs2)
   rw [show BT (k + 1) (by omega) (lt_trans hks hs2) =
    (BT k hk1 (le_of_lt (lt_trans hks hs2))).insertFirstChild uL x from
    buildCanonTree_succ hn3 co.v stepUL k hk1 (lt_trans hks hs2)]
   obtain ⟨_, _, hsub_k, _⟩ := hbuild_props k hk1 (le_of_lt (lt_trans hks hs2)); obtain ⟨hPk_eq, _, _⟩ := hstep k hk1 (lt_trans hks hs2); exact OTree.isAnc_insert_new uL x (hsub_k.subset (by rw [hPk_eq]; simp [uL]))
  have hTs1_eq : BT (s + 1) (by omega) hs2 = Ts.insertFirstChild uL w := by
   rw [← hsame_uL]; exact buildCanonTree_succ hn3 co.v stepUL s (by omega) hs2
  obtain ⟨pre, suf, hpre_s, hpre_s1⟩ := OTree.insertFirstChild_preorder uL w Ts hnd_s huL_mem_Ts; obtain ⟨preR, midR, sufR, hrev_s, hrev_s1, hmid_iff⟩ :=
   OTree.insertFirstChild_revPostorder uL w Ts hnd_s huL_mem_Ts
  have hsub_T := hsub_mono (s + 1) n (by omega) hs2 le_rfl; have hnd_pre1 : (pre ++ [uL, w] ++ suf).Nodup := by
   have := hT_nd.sublist hsub_T.1; rwa [hTs1_eq, hpre_s1] at this
  have hnd_rev1 : (preR ++ [uL] ++ midR ++ [w] ++ sufR).Nodup := by
   have := hT_rev_nd.sublist hsub_T.2; rwa [hTs1_eq, hrev_s1] at this
  have hx_mem_Ts : x ∈ Ts.preorder := (hmem_s x).mpr (by simp [x]; omega); have huL_ne_x : uL ≠ x := fun h => by
   have h1 : (co.v.symm uL).val < k := co.P_idx_lt k hk1 (le_of_lt (lt_trans hks hs2)) uL (by
    obtain ⟨hPk_eq, _, _⟩ := hstep k hk1 (lt_trans hks hs2); rw [hPk_eq]; simp [uL])
   rw [h] at h1; simp [x] at h1
  have huL_lt_x : Ts.preorder.idxOf uL < Ts.preorder.idxOf x := by
   rcases OTree.preorder_revPostorder_trichotomy Ts hnd_s uL x huL_mem_Ts hx_mem_Ts huL_ne_x with
    ⟨_, hp, _⟩ | ⟨hxu, _, _⟩ | ⟨hnot, _, _⟩
   · exact hp
   · exact absurd (OTree.isAnc_trans hnd_s hx_anc_Ts hxu) (OTree.isAnc_not_self hnd_s)
   · exact absurd hx_anc_Ts hnot
  have hx_suf : x ∈ suf := by
   rw [hpre_s] at hx_mem_Ts huL_lt_x hnd_s; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx_mem_Ts; rcases hx_mem_Ts with (h1 | hx_eq) | h2
   · have := idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_s) h1 (by simp : uL ∈ [uL] ++ suf); simp only [List.append_assoc] at huL_lt_x; omega
   · exact absurd hx_eq huL_ne_x.symm
   · exact h2
  refine ⟨?_, ?_⟩
  · apply idxOf_lt_of_sublist hsub_T.1 hT_nd (by rw [hTs1_eq, hpre_s1]; simp)
     (by rw [hTs1_eq, hpre_s1]; simp [hx_suf])
    rw [hTs1_eq, hpre_s1]; simpa [List.append_assoc] using
     idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_pre1) (by simp : w ∈ pre ++ [uL, w]) hx_suf
  · have hx_mid : x ∈ midR := (hmid_iff x).mpr hx_anc_Ts; apply idxOf_lt_of_sublist hsub_T.2 hT_rev_nd (by rw [hTs1_eq, hrev_s1]; simp [hx_mid])
     (by rw [hTs1_eq, hrev_s1]; simp)
    rw [hTs1_eq, hrev_s1]; simpa [List.append_assoc] using
     idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_rev1)
      (by simp [hx_mid] : x ∈ preR ++ [uL] ++ midR) (by simp : w ∈ [w] ++ sufR)
 have hbarrier : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < n) (s : ℕ) (hks : k < s) (hs : s < n),
  let w := co.v ⟨s, hs⟩; let x := co.v ⟨k, hk2⟩; let uL := stepUL k hk1 hk2; let uR := stepUR k hk1 hk2
  T.preorder.idxOf uL < T.preorder.idxOf w →
  T.preorder.idxOf w < T.preorder.idxOf uR →
  OTree.IsAnc x w T ∨
   (OTree.IsAnc uL w T ∧ T.preorder.idxOf w < T.preorder.idxOf x ∧
    T.revPostorder.idxOf x < T.revPostorder.idxOf w) := by
  intro k hk1 hk2 s
  induction s using Nat.strong_induction_on with
  | h s ih =>
   intro hks hs w x uL uR hLw hwR; set a := stepUL s (by omega) hs; have ha_anc_w : OTree.IsAnc a w T := hparent_anc s (by omega) hs; have ha_in_Ps : a ∈ co.P s (by omega) (le_of_lt hs) := by
    obtain ⟨hPs_eq, _, _⟩ := hstep s (by omega) hs; rw [hPs_eq]; simp [a]
   have ha_lt_s : (co.v.symm a).val < s := co.P_idx_lt s (by omega) (le_of_lt hs) a ha_in_Ps; have ha_ne_w : a ≠ w := fun h => by rw [h] at ha_lt_s; simp [w] at ha_lt_s
   have ha_pre_rev : T.preorder.idxOf a < T.preorder.idxOf w ∧
    T.revPostorder.idxOf a < T.revPostorder.idxOf w := by
    rcases OTree.preorder_revPostorder_trichotomy T hT_nd a w (hT_all a) (hT_all w) ha_ne_w with
     ⟨_, hp, hr⟩ | ⟨hwa, _, _⟩ | ⟨hnot, _, _⟩
    · exact ⟨hp, hr⟩
    · exact absurd (OTree.isAnc_trans hT_nd ha_anc_w hwa) (OTree.isAnc_not_self hT_nd)
    · exact absurd ha_anc_w hnot
   have huL_lt_k : (co.v.symm uL).val < k := co.P_idx_lt k hk1 (le_of_lt hk2) uL (by
    obtain ⟨hPk_eq, _, _⟩ := hstep k hk1 hk2; rw [hPk_eq]; simp [uL])
   have huL_le_a : T.preorder.idxOf uL ≤ T.preorder.idxOf a := by
    by_contra hlt; push Not at hlt
    exact hno_earlier_between s (by omega) hs uL (by omega) ⟨hlt, hLw⟩
   by_cases hauL : a = uL
   · right; have hsib := hsibling_order k s hk1 hks hs hauL; exact ⟨hauL ▸ ha_anc_w, hsib.1, hsib.2⟩
   · by_cases hax : a = x
     · left; exact hax ▸ ha_anc_w
     · have huL_lt_a : T.preorder.idxOf uL < T.preorder.idxOf a := by
        have : T.preorder.idxOf uL ≠ T.preorder.idxOf a := fun h => hauL (hpre_inj uL a h).symm
        omega
       have ha_lt_uR : T.preorder.idxOf a < T.preorder.idxOf uR := lt_trans ha_pre_rev.1 hwR; have hk_lt_a : k < (co.v.symm a).val := by
        by_contra hle
        have ha_in_Pk1 := hP_stay (k + 1) s (by omega) hks (le_of_lt hs) a (by omega) ha_in_Ps; exact hnot_between_Pk1 k hk1 hk2 a ha_in_Pk1 hax ⟨huL_lt_a, ha_lt_uR⟩
       set sa := (co.v.symm a).val; have hsa_eq : co.v ⟨sa, (co.v.symm a).isLt⟩ = a := by
        have : ⟨sa, (co.v.symm a).isLt⟩ = co.v.symm a := Fin.ext rfl; rw [this, co.v.apply_symm_apply]
       have hih_a := ih sa ha_lt_s hk_lt_a (co.v.symm a).isLt; rw [hsa_eq] at hih_a; rcases hih_a huL_lt_a ha_lt_uR with hxa | ⟨huLa, hapx, hxra⟩
       · left; exact OTree.isAnc_trans hT_nd hxa ha_anc_w
       · right; have hwx : T.preorder.idxOf w < T.preorder.idxOf x := by
          have hne : T.preorder.idxOf w ≠ T.preorder.idxOf x := fun h => by
           have := co.v.injective (hpre_inj w x h); simp at this; omega
          by_contra hge
          exact hno_earlier_between s (by omega) hs x (by simp [x]; omega)
           ⟨hapx, by dsimp only [w] at hge hne; omega⟩
         exact ⟨OTree.isAnc_trans hT_nd huLa ha_anc_w, hwx, lt_trans hxra ha_pre_rev.2⟩
 refine ⟨pos, ⟨hpos_inj, ?_⟩, fun w => Finset.mem_image_of_mem _ (hIv_univ w)⟩
 intro u v w z huv hwz hne_edge
 by_cases hshare : (({u, v} : Set (Fin n)) ∩ {w, z}).Nonempty
 · have hinc : ∀ (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
    segment ℝ (pos a) (pos b) ∩ segment ℝ (pos a) (pos c) ⊆ {pos a} := fun a b c hab hac hbc =>
    segment_inter_incident_of_det2_ne_zero
     (intervalPt_det2_ne_zero (hIv_univ a) (hIv_univ b) (hIv_univ c)
      (fun h => hab (hIv_inj h)) (fun h => hac (hIv_inj h)) (fun h => hbc (hIv_inj h)))
   have huv_ne : u ≠ v := G.ne_of_adj huv; have hwz_ne : w ≠ z := G.ne_of_adj hwz; rcases hshare with ⟨c, hc1, hc2⟩
   simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2; have hsub_one : ∀ a : Fin n, a ∈ ({u, v} : Set (Fin n)) ∩ {w, z} →
    {pos a} ⊆ pos '' (({u, v} : Set (Fin n)) ∩ {w, z}) := fun a ha p hp => by
    rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨a, ha, rfl⟩
   rcases hc1 with hcu | hcv <;> rcases hc2 with hcw | hcz
   · subst hcu; subst hcw; exact (hinc c v z huv_ne hwz_ne (fun h => hne_edge (by rw [h]))).trans (hsub_one c (by simp))
   · subst hcu; subst hcz; rw [segment_symm ℝ (pos w) (pos c)]; exact (hinc c v w huv_ne hwz_ne.symm (fun h => hne_edge (by rw [h, Sym2.eq_swap]))).trans (hsub_one c (by simp))
   · subst hcv; subst hcw; rw [segment_symm ℝ (pos u) (pos c)]; exact (hinc c u z huv_ne.symm hwz_ne (fun h => hne_edge (by rw [h, Sym2.eq_swap]))).trans (hsub_one c (by simp))
   · subst hcv; subst hcz; rw [segment_symm ℝ (pos u) (pos c), segment_symm ℝ (pos w) (pos c)]; exact (hinc c u w huv_ne.symm hwz_ne.symm (fun h => hne_edge (by rw [h]))).trans (hsub_one c (by simp))
 · rw [Set.not_nonempty_iff_eq_empty] at hshare; rw [hshare, Set.image_empty, Set.subset_empty_iff]
   by_contra hne_empty
   have hinter : (segment ℝ (pos u) (pos v) ∩ segment ℝ (pos w) (pos z)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne_empty
   have huv_ne : u ≠ v := G.ne_of_adj huv; have hwz_ne : w ≠ z := G.ne_of_adj hwz; have hdisj : u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z := by
    have hm : ∀ a, ¬ (a ∈ ({u, v} : Set (Fin n)) ∧ a ∈ ({w, z} : Set (Fin n))) := fun a ha => by
     have : a ∈ ({u, v} : Set (Fin n)) ∩ {w, z} := ha; rw [hshare] at this; exact this
    exact ⟨fun h => hm u ⟨by simp, by simp [h]⟩, fun h => hm u ⟨by simp, by simp [h]⟩,
     fun h => hm v ⟨by simp, by simp [h]⟩, fun h => hm v ⟨by simp, by simp [h]⟩⟩
   have hno_cross : ∀ (a b c d : Fin n),
    G.Adj a b → G.Adj c d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rankX n (Iv a) < rankX n (Iv b) →
    rankY n (Iv a) < rankY n (Iv d) →
    rankY n (Iv b) < rankY n (Iv d) →
    rankY n (Iv c) < rankY n (Iv d) →
    ¬ (segment ℝ (pos a) (pos b) ∩ segment ℝ (pos c) (pos d)).Nonempty := by
    intro a b c d hab hcd h_ab h_ac h_ad h_bc h_bd h_cd hxa_b hya_d hyb_d hyc_d hint; obtain ⟨hxa_c, hxc_b, hyc_ab⟩ := intervalPt_disjoint_crossing_cond
     (hIv_univ a) (hIv_univ b) (hIv_univ c) (hIv_univ d)
     (fun h => h_ab (hIv_inj h)) (fun h => h_ac (hIv_inj h)) (fun h => h_ad (hIv_inj h))
     (fun h => h_bc (hIv_inj h)) (fun h => h_bd (hIv_inj h)) (fun h => h_cd (hIv_inj h))
     hxa_b hya_d hyb_d hyc_d hint
    have hpa_c := (hrankX_iff a c).mp hxa_c; have hpc_b := (hrankX_iff c b).mp hxc_b; have hrc_d := (hrankY_iff c d).mp hyc_d; have hra_d := (hrankY_iff a d).mp hya_d; have hrb_d := (hrankY_iff b d).mp hyb_d
    have hrc_ab : T.revPostorder.idxOf c < max (T.revPostorder.idxOf a) (T.revPostorder.idxOf b) := by
     rcases lt_max_iff.mp hyc_ab with h1 | h2
     · exact lt_max_of_lt_left ((hrankY_iff c a).mp h1)
     · exact lt_max_of_lt_right ((hrankY_iff c b).mp h2)
    have hidx_ab_ne : (co.v.symm a).val ≠ (co.v.symm b).val :=
     fun h => h_ab (co.v.symm.injective (Fin.ext h))
    have hcore : ∀ (x y : Fin n), G.Adj y x → (co.v.symm y).val < (co.v.symm x).val →
     ((T.preorder.idxOf x < T.preorder.idxOf c ∧ T.preorder.idxOf c < T.preorder.idxOf y) ∨
      (T.preorder.idxOf y < T.preorder.idxOf c ∧ T.preorder.idxOf c < T.preorder.idxOf x)) →
     T.revPostorder.idxOf c < T.revPostorder.idxOf x →
     T.revPostorder.idxOf x < T.revPostorder.idxOf d →
     x ≠ c → x ≠ d → y ≠ c → y ≠ d → False := by
     intro x y hyx hy_lt_x hpc_between hrc_x hrx_d hxc hxd hyc _; set kx := (co.v.symm x).val
     by_cases hkx2 : kx < 2
     · have hy0 : y = co.v ⟨0, by omega⟩ := by
        have : co.v.symm y = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [← this, co.v.apply_symm_apply]
       have hx1 : x = co.v ⟨1, by omega⟩ := by
        have : co.v.symm x = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [← this, co.v.apply_symm_apply]
       have h01 : co.v ⟨0, by omega⟩ ≠ co.v ⟨1, by omega⟩ := fun h => by
        have := co.v.injective h; simp at this
       have hrx1 : T.revPostorder.idxOf x = 1 := by
        rw [hx1, hT_rev_head, List.idxOf_cons_ne _ h01, List.idxOf_cons_self]
       have hrc0 : T.revPostorder.idxOf c = 0 := by omega
       have hc0 : c = co.v ⟨0, by omega⟩ := by
        have h1 : T.revPostorder[0]'(by rw [hT_rev_head]; simp) = c := by
         simpa [hrc0] using List.getElem_idxOf (List.idxOf_lt_length_of_mem
          ((OTree.mem_preorder_iff_mem_revPostorder T c).mp (hT_all c)))
        have h2 : T.revPostorder[0]'(by rw [hT_rev_head]; simp) = co.v ⟨0, by omega⟩ := by
         dsimp only [T]; simp [hT_rev_head]
        exact h1.symm.trans h2
       exact hyc (hy0.trans hc0.symm)
     · have hkx_ge : 2 ≤ kx := by omega
       have hkx_lt : kx < n := (co.v.symm x).isLt; have hx_eq : x = co.v ⟨kx, hkx_lt⟩ := by
        have : co.v.symm x = ⟨kx, hkx_lt⟩ := Fin.ext rfl; rw [← this, co.v.apply_symm_apply]
       set uLx := stepUL kx hkx_ge hkx_lt; set uRx := stepUR kx hkx_ge hkx_lt; obtain ⟨hPkx_eq, hPkx1_eq, hadj_x⟩ := hstep kx hkx_ge hkx_lt; have hy_blk := hadj_x y hy_lt_x (by rwa [← hx_eq])
       have hnd_Pkx := co.P_nodup kx hkx_ge (le_of_lt hkx_lt); have hsub_Pkx := hP_sub_T kx hkx_ge (le_of_lt hkx_lt); have hnd_Pkx1 := co.P_nodup (kx + 1) (by omega) hkx_lt; have hsub_Pkx1 := hP_sub_T (kx + 1) (by omega) hkx_lt
       have huLx_le_y : T.preorder.idxOf uLx ≤ T.preorder.idxOf y := by
        by_cases heq : uLx = y
        · rw [heq]
        · apply le_of_lt
          apply idxOf_lt_of_sublist hsub_Pkx hT_nd (by rw [hPkx_eq]; simp [uLx]) (by
           rw [hPkx_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_blk ⊢; rcases hy_blk with (h1 | h2) | h3
           · exact absurd h1.symm heq
           · exact Or.inl (Or.inl (Or.inr h2))
           · exact Or.inl (Or.inr h3))
          rw [hPkx_eq] at hnd_Pkx ⊢; have hy_r : y ∈ stepM kx hkx_ge hkx_lt ++ [uRx] ++ stepR kx hkx_ge hkx_lt := by
           simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_blk ⊢; rcases hy_blk with (h1 | h2) | h3
           · exact absurd h1.symm heq
           · exact Or.inl (Or.inl h2)
           · exact Or.inl (Or.inr h3)
          simpa [List.append_assoc] using
           idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pkx)
            (by simp [uLx] : uLx ∈ stepL kx hkx_ge hkx_lt ++ [uLx]) hy_r
       have hy_le_uRx : T.preorder.idxOf y ≤ T.preorder.idxOf uRx := by
        by_cases heq : y = uRx
        · rw [heq]
        · apply le_of_lt
          apply idxOf_lt_of_sublist hsub_Pkx hT_nd (by
           rw [hPkx_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_blk ⊢; rcases hy_blk with (h1 | h2) | h3
           · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
           · exact Or.inl (Or.inl (Or.inr h2))
           · exact absurd h3 heq) (by rw [hPkx_eq]; simp [uRx])
          rw [hPkx_eq] at hnd_Pkx ⊢; have hy_l : y ∈ stepL kx hkx_ge hkx_lt ++ [uLx] ++ stepM kx hkx_ge hkx_lt := by
           simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_blk ⊢; rcases hy_blk with (h1 | h2) | h3
           · exact Or.inl (Or.inr h1)
           · exact Or.inr h2
           · exact absurd h3 heq
          simpa [List.append_assoc] using
           idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pkx)
            hy_l (by simp [uRx] : uRx ∈ [uRx] ++ stepR kx hkx_ge hkx_lt)
       have huLx_lt_x : T.preorder.idxOf uLx < T.preorder.idxOf x := by
        apply idxOf_lt_of_sublist hsub_Pkx1 hT_nd (by rw [hPkx1_eq]; simp [uLx]) (by rw [hPkx1_eq, hx_eq]; simp)
        rw [hPkx1_eq] at hnd_Pkx1 ⊢; rw [hx_eq]; simpa [List.append_assoc] using
         idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pkx1)
          (by simp [uLx] : uLx ∈ stepL kx hkx_ge hkx_lt ++ [uLx])
          (by simp : co.v ⟨kx, hkx_lt⟩ ∈ [co.v ⟨kx, hkx_lt⟩, uRx] ++ stepR kx hkx_ge hkx_lt)
       have hx_lt_uRx : T.preorder.idxOf x < T.preorder.idxOf uRx := by
        apply idxOf_lt_of_sublist hsub_Pkx1 hT_nd (by rw [hPkx1_eq, hx_eq]; simp) (by rw [hPkx1_eq]; simp [uRx])
        rw [hPkx1_eq] at hnd_Pkx1 ⊢; rw [hx_eq]; simpa [List.append_assoc] using
         idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pkx1)
          (by simp : co.v ⟨kx, hkx_lt⟩ ∈ stepL kx hkx_ge hkx_lt ++ [uLx, co.v ⟨kx, hkx_lt⟩])
          (by simp [uRx] : uRx ∈ [uRx] ++ stepR kx hkx_ge hkx_lt)
       have hpc_in : T.preorder.idxOf uLx < T.preorder.idxOf c ∧
        T.preorder.idxOf c < T.preorder.idxOf uRx := by
        rcases hpc_between with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
       have hc_lt_kx : (co.v.symm c).val < kx := by
        by_contra hge
        have hkc : kx < (co.v.symm c).val := by
         have hne : (co.v.symm c).val ≠ kx := fun h => hxc (co.v.symm.injective (Fin.ext h.symm))
         omega
        have hc_eq : co.v ⟨(co.v.symm c).val, (co.v.symm c).isLt⟩ = c := by
         have : ⟨(co.v.symm c).val, (co.v.symm c).isLt⟩ = co.v.symm c := Fin.ext rfl; rw [this, co.v.apply_symm_apply]
        have hbar := hbarrier kx hkx_ge hkx_lt (co.v.symm c).val hkc (co.v.symm c).isLt; rw [hc_eq, ← hx_eq] at hbar; rcases hbar hpc_in.1 hpc_in.2 with hx_anc_c | ⟨_, _, _⟩
        · rcases OTree.preorder_revPostorder_trichotomy T hT_nd x c (hT_all x) (hT_all c) hxc with
           ⟨_, _, hr⟩ | ⟨hcx, _, _⟩ | ⟨hnot, _, _⟩
          · omega
          · exact OTree.isAnc_not_self hT_nd (OTree.isAnc_trans hT_nd hx_anc_c hcx)
          · exact absurd hx_anc_c hnot
        · omega
       have hc_not_Pkx1 : c ∉ co.P (kx + 1) (by omega) hkx_lt := fun hc_in =>
        hnot_between_Pk1 kx hkx_ge hkx_lt c hc_in (by rwa [← hx_eq, ne_comm]) hpc_in
       have hd_lt_kx : (co.v.symm d).val < kx := by
        by_contra hge
        have hkd : kx < (co.v.symm d).val := by
         have hne : (co.v.symm d).val ≠ kx := fun h => hxd (co.v.symm.injective (Fin.ext h.symm))
         omega
        set kd := (co.v.symm d).val; have hd_eq : d = co.v ⟨kd, (co.v.symm d).isLt⟩ := by
         have : co.v.symm d = ⟨kd, (co.v.symm d).isLt⟩ := Fin.ext rfl; rw [← this, co.v.apply_symm_apply]
        obtain ⟨hPkd_eq, _, hadj_d⟩ := hstep kd (by omega) (co.v.symm d).isLt; have hc_blk := hadj_d c (by omega) (by rwa [← hd_eq]); have hc_in_Pkd : c ∈ co.P kd (by omega) (le_of_lt (co.v.symm d).isLt) := by
         rw [hPkd_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc_blk ⊢; rcases hc_blk with (h1 | h2) | h3
         · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
         · exact Or.inl (Or.inl (Or.inr h2))
         · exact Or.inl (Or.inr h3)
        exact hc_not_Pkx1 (hP_stay (kx + 1) kd (by omega) hkd (le_of_lt (co.v.symm d).isLt) c
         (by omega) hc_in_Pkd)
       have huLx_anc_x : OTree.IsAnc uLx x T := by rw [hx_eq]; exact hparent_anc kx hkx_ge hkx_lt
       have hnot_d_anc_x : ¬ OTree.IsAnc d x T := fun hdx => by
        rcases OTree.preorder_revPostorder_trichotomy T hT_nd d x (hT_all d) (hT_all x) hxd.symm with
         ⟨_, _, hr⟩ | ⟨hxd_a, _, _⟩ | ⟨hnot, _, _⟩
        · omega
        · exact OTree.isAnc_not_self hT_nd (OTree.isAnc_trans hT_nd hdx hxd_a)
        · exact absurd hdx hnot
       have hnot_d_anc_uLx : ¬ OTree.IsAnc d uLx T := fun hdu =>
        hnot_d_anc_x (OTree.isAnc_trans hT_nd hdu huLx_anc_x)
       have hd_ne_uLx : d ≠ uLx := fun h => hnot_d_anc_x (h ▸ huLx_anc_x)
       have hpd_lt_x : T.preorder.idxOf d < T.preorder.idxOf x := by
        rcases OTree.preorder_revPostorder_trichotomy T hT_nd d x (hT_all d) (hT_all x) hxd.symm with
         ⟨_, _, hr⟩ | ⟨hxd_a, _, _⟩ | ⟨_, _, ⟨hp, _⟩ | ⟨_, hr⟩⟩
        · omega
        · have := hanc_idx_lt x d hxd_a; omega
        · exact hp
        · omega
       have hpd_lt_uLx : T.preorder.idxOf d < T.preorder.idxOf uLx := by
        by_contra hge
        have hne : T.preorder.idxOf d ≠ T.preorder.idxOf uLx := fun h => hd_ne_uLx (hpre_inj d uLx h)
        exact hno_earlier_between kx hkx_ge hkx_lt d hd_lt_kx
         ⟨by dsimp only [uLx] at hge hne; omega, hx_eq ▸ hpd_lt_x⟩
       have hc_lt_d : (co.v.symm c).val < (co.v.symm d).val := by
        by_contra hge
        have hne : (co.v.symm d).val ≠ (co.v.symm c).val :=
         fun h => h_cd (co.v.symm.injective (Fin.ext h.symm))
        have := hedge_rev d c hcd.symm (by omega); omega
       set kd := (co.v.symm d).val; have hkd2 : 2 ≤ kd := by
        by_contra hlt2
        have hc0 : c = co.v ⟨0, by omega⟩ := by
         have : co.v.symm c = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [← this, co.v.apply_symm_apply]
        have hroot0 : T.root = co.v ⟨0, by omega⟩ := buildCanonTree_root hn3 co.v stepUL n (by omega) le_rfl
        cases hTeq : T with
        | node w cs' =>
         rw [hTeq] at hroot0 hpd_lt_uLx hpc_in
         have hwc : w = c := by simpa [OTree.root, hc0] using hroot0
         have hpc0 : (OTree.node w cs').preorder.idxOf c = 0 := by simp [OTree.preorder, hwc]
         omega
       have hkd_lt : kd < n := (co.v.symm d).isLt; have hd_eq : d = co.v ⟨kd, hkd_lt⟩ := by
        have : co.v.symm d = ⟨kd, hkd_lt⟩ := Fin.ext rfl; rw [← this, co.v.apply_symm_apply]
       set uLd := stepUL kd hkd2 hkd_lt; set uRd := stepUR kd hkd2 hkd_lt; obtain ⟨hPkd_eq, hPkd1_eq, hadj_d⟩ := hstep kd hkd2 hkd_lt; have hc_blk := hadj_d c hc_lt_d (by rwa [← hd_eq])
       have hnd_Pkd := co.P_nodup kd hkd2 (le_of_lt hkd_lt); have hsub_Pkd := hP_sub_T kd hkd2 (le_of_lt hkd_lt); have hnd_Pkd1 := co.P_nodup (kd + 1) (by omega) hkd_lt; have hsub_Pkd1 := hP_sub_T (kd + 1) (by omega) hkd_lt
       have huLd_lt_d : T.preorder.idxOf uLd < T.preorder.idxOf d := by
        apply idxOf_lt_of_sublist hsub_Pkd1 hT_nd (by rw [hPkd1_eq]; simp [uLd]) (by rw [hPkd1_eq, hd_eq]; simp)
        rw [hPkd1_eq] at hnd_Pkd1 ⊢; rw [hd_eq]; simpa [List.append_assoc] using
         idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pkd1)
          (by simp [uLd] : uLd ∈ stepL kd hkd2 hkd_lt ++ [uLd])
          (by simp : co.v ⟨kd, hkd_lt⟩ ∈ [co.v ⟨kd, hkd_lt⟩, uRd] ++ stepR kd hkd2 hkd_lt)
       have hc_le_uRd : T.preorder.idxOf c ≤ T.preorder.idxOf uRd := by
        by_cases heq : c = uRd
        · rw [heq]
        · apply le_of_lt
          apply idxOf_lt_of_sublist hsub_Pkd hT_nd (by
           rw [hPkd_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc_blk ⊢; rcases hc_blk with (h1 | h2) | h3
           · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
           · exact Or.inl (Or.inl (Or.inr h2))
           · exact absurd h3 heq) (by rw [hPkd_eq]; simp [uRd])
          rw [hPkd_eq] at hnd_Pkd ⊢; have hc_l : c ∈ stepL kd hkd2 hkd_lt ++ [uLd] ++ stepM kd hkd2 hkd_lt := by
           simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc_blk ⊢; rcases hc_blk with (h1 | h2) | h3
           · exact Or.inl (Or.inr h1)
           · exact Or.inr h2
           · exact absurd h3 heq
          simpa [List.append_assoc] using
           idxOf_lt_of_append (by simpa [List.append_assoc] using hnd_Pkd)
            hc_l (by simp [uRd] : uRd ∈ [uRd] ++ stepR kd hkd2 hkd_lt)
       by_cases huLx_lt_kd : (co.v.symm uLx).val < kd
       · have huLx_in_Pkx : uLx ∈ co.P kx hkx_ge (le_of_lt hkx_lt) := by rw [hPkx_eq]; simp [uLx]
         have huLx_in_Pkd1 := hP_stay (kd + 1) kx (by omega) hd_lt_kx (le_of_lt hkx_lt) uLx (by omega) huLx_in_Pkx; exact hnot_between_Pk1 kd hkd2 hkd_lt uLx huLx_in_Pkd1 (by rwa [← hd_eq, ne_comm])
          ⟨lt_trans huLd_lt_d hpd_lt_uLx, lt_of_lt_of_le hpc_in.1 hc_le_uRd⟩
       · have hkd_lt_uLx : kd < (co.v.symm uLx).val := by
          have hne : (co.v.symm uLx).val ≠ kd := fun h => hd_ne_uLx (co.v.symm.injective (Fin.ext h.symm))
          omega
         have huLx_eq : co.v ⟨(co.v.symm uLx).val, (co.v.symm uLx).isLt⟩ = uLx := by
          have : ⟨(co.v.symm uLx).val, (co.v.symm uLx).isLt⟩ = co.v.symm uLx := Fin.ext rfl; rw [this, co.v.apply_symm_apply]
         have hbar := hbarrier kd hkd2 hkd_lt (co.v.symm uLx).val hkd_lt_uLx (co.v.symm uLx).isLt; rw [huLx_eq, ← hd_eq] at hbar; rcases hbar (lt_trans huLd_lt_d hpd_lt_uLx) (lt_of_lt_of_le hpc_in.1 hc_le_uRd) with
          hd_anc_uLx | ⟨_, hp_uLx_d, _⟩
         · exact hnot_d_anc_uLx hd_anc_uLx
         · omega
    rcases lt_or_gt_of_ne hidx_ab_ne with hlt | hgt
    · have hrab := hedge_rev a b hab hlt; exact hcore b a hab hlt (Or.inr ⟨hpa_c, hpc_b⟩) (by omega) hrb_d h_bc h_bd h_ac h_ad
    · have hrba := hedge_rev b a hab.symm hgt; exact hcore a b hab.symm hgt (Or.inl ⟨hpa_c, hpc_b⟩) (by omega) hra_d h_ac h_ad h_bc h_bd
   have h4_ne : ∀ p q : Fin n, p ≠ q → rankY n (Iv p) ≠ rankY n (Iv q) :=
    fun p q hne h => hne (hIv_inj (rankY_inj (hIv_univ p) (hIv_univ q) h))
   have h4x_ne : ∀ p q : Fin n, p ≠ q → rankX n (Iv p) ≠ rankX n (Iv q) :=
    fun p q hne h => hne (hIv_inj (rankX_inj (hIv_univ p) (hIv_univ q) h))
   have hno_cross_sym : ∀ (a b c d : Fin n),
    G.Adj a b → G.Adj c d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rankY n (Iv a) < rankY n (Iv d) →
    rankY n (Iv b) < rankY n (Iv d) →
    rankY n (Iv c) < rankY n (Iv d) →
    ¬ (segment ℝ (pos a) (pos b) ∩ segment ℝ (pos c) (pos d)).Nonempty := by
    intro a b c d hab hcd h_ab h_ac h_ad h_bc h_bd h_cd hy1 hy2 hy3; rcases lt_or_gt_of_ne (h4x_ne a b h_ab) with hlt | hgt
    · exact hno_cross a b c d hab hcd h_ab h_ac h_ad h_bc h_bd h_cd hlt hy1 hy2 hy3
    · rw [segment_symm ℝ (pos a) (pos b)]; exact hno_cross b a c d hab.symm hcd h_ab.symm h_bc h_bd h_ac h_ad h_cd hgt hy2 hy1 hy3
   by_cases hzmax : rankY n (Iv u) < rankY n (Iv z) ∧ rankY n (Iv v) < rankY n (Iv z) ∧ rankY n (Iv w) < rankY n (Iv z)
   · exact hno_cross_sym u v w z huv hwz huv_ne hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2 hwz_ne
      hzmax.1 hzmax.2.1 hzmax.2.2 hinter
   · by_cases hwmax : rankY n (Iv u) < rankY n (Iv w) ∧ rankY n (Iv v) < rankY n (Iv w) ∧ rankY n (Iv z) < rankY n (Iv w)
     · rw [segment_symm ℝ (pos w) (pos z)] at hinter; exact hno_cross_sym u v z w huv hwz.symm huv_ne hdisj.2.1 hdisj.1 hdisj.2.2.2 hdisj.2.2.1 hwz_ne.symm
        hwmax.1 hwmax.2.1 hwmax.2.2 hinter
     · by_cases hvmax : rankY n (Iv w) < rankY n (Iv v) ∧ rankY n (Iv z) < rankY n (Iv v) ∧ rankY n (Iv u) < rankY n (Iv v)
       · rw [Set.inter_comm] at hinter; exact hno_cross_sym w z u v hwz huv hwz_ne hdisj.1.symm hdisj.2.2.1.symm hdisj.2.1.symm hdisj.2.2.2.symm huv_ne
          hvmax.1 hvmax.2.1 hvmax.2.2 hinter
       · have humax : rankY n (Iv w) < rankY n (Iv u) ∧ rankY n (Iv z) < rankY n (Iv u) ∧ rankY n (Iv v) < rankY n (Iv u) := by
          have := h4_ne u v huv_ne; have := h4_ne u w hdisj.1; have := h4_ne u z hdisj.2.1; have := h4_ne v w hdisj.2.2.1; have := h4_ne v z hdisj.2.2.2; have := h4_ne w z hwz_ne; omega
         rw [Set.inter_comm, segment_symm ℝ (pos u) (pos v)] at hinter; exact hno_cross_sym w z v u hwz huv.symm hwz_ne hdisj.2.2.1.symm hdisj.1.symm hdisj.2.2.2.symm hdisj.2.1.symm huv_ne.symm
          humax.1 humax.2.1 humax.2.2 hinter
def InGeneralPosition {n : ℕ} (pos : Fin n → Pt) : Prop :=
 ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → det2 (pos a) (pos b) (pos c) ≠ 0
def dot2 (u v : Pt) : ℝ :=
 ptX u * ptX v + ptY u * ptY v
@[simp] lemma ptX_sub (u v : Pt) : ptX (u - v) = ptX u - ptX v := rfl
@[simp] lemma ptY_sub (u v : Pt) : ptY (u - v) = ptY u - ptY v := rfl
lemma pt_eq_iff (p q : Pt) :
 p = q ↔ ptX p = ptX q ∧ ptY p = ptY q := by
 constructor
 · intro h; subst h; exact ⟨rfl, rfl⟩
 · rintro ⟨hx, hy⟩; ext i
   fin_cases i
   · exact hx
   · exact hy
lemma norm_sq_eq_ptX_ptY (v : Pt) :
 ‖v‖ ^ 2 = (ptX v) ^ 2 + (ptY v) ^ 2 := by
 rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
  Fin.sum_univ_two]
 simp only [Real.norm_eq_abs, sq_abs, ptX, ptY]
lemma dist_sq_eq (p q : Pt) :
 dist p q ^ 2 = (ptX p - ptX q) ^ 2 + (ptY p - ptY q) ^ 2 := by
 rw [dist_eq_norm, norm_sq_eq_ptX_ptY, ptX_sub, ptY_sub]
lemma abs_ptX_sub_le_dist (p q : Pt) :
 |ptX p - ptX q| ≤ dist p q := by
 have hsq : |ptX p - ptX q| ^ 2 ≤ dist p q ^ 2 := by
  rw [sq_abs, dist_sq_eq]; nlinarith [sq_nonneg (ptY p - ptY q)]
 nlinarith [abs_nonneg (ptX p - ptX q), dist_nonneg (x := p) (y := q)]
lemma abs_ptY_sub_le_dist (p q : Pt) :
 |ptY p - ptY q| ≤ dist p q := by
 have hsq : |ptY p - ptY q| ^ 2 ≤ dist p q ^ 2 := by
  rw [sq_abs, dist_sq_eq]; nlinarith [sq_nonneg (ptX p - ptX q)]
 nlinarith [abs_nonneg (ptY p - ptY q), dist_nonneg (x := p) (y := q)]
lemma continuous_ptX : Continuous ptX := by
 rw [Metric.continuous_iff]; intro p ε hε; exact ⟨ε, hε, fun q hq => lt_of_le_of_lt (by simpa [Real.dist_eq] using abs_ptX_sub_le_dist q p) hq⟩
lemma continuous_ptY : Continuous ptY := by
 rw [Metric.continuous_iff]; intro p ε hε; exact ⟨ε, hε, fun q hq => lt_of_le_of_lt (by simpa [Real.dist_eq] using abs_ptY_sub_le_dist q p) hq⟩
lemma cDetR (a b : Pt) : Continuous (fun q => det2 a b q) :=
 (continuous_const.mul (continuous_ptY.sub continuous_const)).sub (continuous_const.mul (continuous_ptX.sub continuous_const))
lemma cDetL (b c : Pt) : Continuous (fun q => det2 q b c) :=
 ((continuous_const.sub continuous_ptX).mul (continuous_const.sub continuous_ptY)).sub ((continuous_const.sub continuous_ptY).mul (continuous_const.sub continuous_ptX))
lemma cDetM (a c : Pt) : Continuous (fun q => det2 a q c) :=
 ((continuous_ptX.sub continuous_const).mul continuous_const).sub ((continuous_ptY.sub continuous_const).mul continuous_const)
lemma cDetMR (a : Pt) : Continuous (fun rp : Pt × Pt => det2 a rp.1 rp.2) :=
 (((continuous_ptX.comp continuous_fst).sub continuous_const).mul ((continuous_ptY.comp continuous_snd).sub continuous_const)).sub (((continuous_ptY.comp continuous_fst).sub continuous_const).mul ((continuous_ptX.comp continuous_snd).sub continuous_const))
lemma cDetLR (b : Pt) : Continuous (fun rp : Pt × Pt => det2 rp.1 b rp.2) :=
 ((continuous_const.sub (continuous_ptX.comp continuous_fst)).mul ((continuous_ptY.comp continuous_snd).sub (continuous_ptY.comp continuous_fst))).sub ((continuous_const.sub (continuous_ptY.comp continuous_fst)).mul ((continuous_ptX.comp continuous_snd).sub (continuous_ptX.comp continuous_fst)))
lemma cSeg (p q : Pt) : Continuous (fun t : ℝ => (1 - t) • p + t • q) :=
 ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
lemma cDetSeg (a b p q : Pt) : Continuous (fun t : ℝ => det2 a b ((1 - t) • p + t • q)) :=
 (cDetR a b).comp (cSeg p q)
lemma cDot2 : Continuous (fun pq : Pt × Pt => dot2 pq.1 pq.2) :=
 ((continuous_ptX.comp continuous_fst).mul (continuous_ptX.comp continuous_snd)).add ((continuous_ptY.comp continuous_fst).mul (continuous_ptY.comp continuous_snd))
lemma det2_combo_right (a b p q : Pt) (t : ℝ) :
 det2 a b ((1 - t) • p + t • q) = (1 - t) * det2 a b p + t * det2 a b q := by
 unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
lemma det2_combo_mid (a p q c : Pt) (t : ℝ) :
 det2 a ((1 - t) • p + t • q) c = (1 - t) * det2 a p c + t * det2 a q c := by
 unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
lemma det2_combo_left (p q b c : Pt) (t : ℝ) :
 det2 ((1 - t) • p + t • q) b c = (1 - t) * det2 p b c + t * det2 q b c := by
 unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
lemma det2_barycentric_sum (a b c q : Pt) :
 det2 a b q + det2 b c q + det2 c a q = det2 a b c := by
 unfold det2; ring
lemma det2_barycentric_vec (a b c q : Pt) :
 (det2 a b c) • q = (det2 b c q) • a + (det2 c a q) • b + (det2 a b q) • c := by
 rw [pt_eq_iff]; simp only [ptX_smul, ptY_smul, ptX_add, ptY_add]; unfold det2
 constructor <;> ring
lemma det2_self_mid (a b : Pt) : det2 a a b = 0 := by unfold det2; ring
lemma incident_seg_inter_iff {q a b : Pt} (ha : a ≠ q) (hb : b ≠ q) :
 (segment ℝ q a ∩ segment ℝ q b ⊆ {q}) ↔
  ¬ (det2 q a b = 0 ∧ 0 ≤ dot2 (a - q) (b - q)) := by
 constructor
 · intro hsub ⟨hdet, hdot⟩; set u := a - q; set v := b - q; have hu : u ≠ 0 := sub_ne_zero.mpr ha; have hv : v ≠ 0 := sub_ne_zero.mpr hb; have huu : 0 < dot2 u u := by
    have : ptX u ≠ 0 ∨ ptY u ≠ 0 := by
     by_contra h; push Not at h
     apply hu; rw [pt_eq_iff]; exact ⟨h.1, h.2⟩
    unfold dot2; rcases this with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (ptY u)]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (ptX u)]
   set c : ℝ := dot2 u v / dot2 u u; have hc_nn : 0 ≤ c := div_nonneg hdot (le_of_lt huu); have hv_eq : v = c • u := by
    rw [pt_eq_iff]; have hdet' : ptX u * ptY v - ptY u * ptX v = 0 := by
     simpa [u, v, det2] using hdet
    have huu_ne : dot2 u u ≠ 0 := ne_of_gt huu; constructor
    · simp only [ptX_smul, c]; field_simp [huu_ne]; unfold dot2; have hmul : ptX v * (ptX u * ptX u + ptY u * ptY u) - (ptX u * ptX v + ptY u * ptY v) * ptX u =
       - ptY u * (ptX u * ptY v - ptY u * ptX v) := by ring
      rw [hdet', mul_zero] at hmul; linarith
    · simp only [ptY_smul, c]; field_simp [huu_ne]; unfold dot2; have hmul : ptY v * (ptX u * ptX u + ptY u * ptY u) - (ptX u * ptX v + ptY u * ptY v) * ptY u =
       ptX u * (ptX u * ptY v - ptY u * ptX v) := by ring
      rw [hdet', mul_zero] at hmul; linarith
   have hc_pos : 0 < c := by
    rcases lt_or_eq_of_le hc_nn with h | h
    · exact h
    · exfalso; apply hv; rw [hv_eq, ← h, zero_smul]
   set r : ℝ := min 1 c; have hr_pos : 0 < r := lt_min zero_lt_one hc_pos; have hr_le1 : r ≤ 1 := min_le_left _ _; have hrc_le1 : r / c ≤ 1 := (div_le_one hc_pos).mpr (min_le_right _ _)
   have hrc_nn : 0 ≤ r / c := div_nonneg (le_of_lt hr_pos) (le_of_lt hc_pos); set p : Pt := (1 - r) • q + r • a; have hp_a : p ∈ segment ℝ q a := ⟨1 - r, r, by linarith, le_of_lt hr_pos, by ring, rfl⟩
   have hp_b : p ∈ segment ℝ q b := by
    refine ⟨1 - r / c, r / c, by linarith, hrc_nn, by ring, ?_⟩
    have h1 : (1 - r / c) • q + (r / c) • b = q + (r / c) • v := by
     rw [pt_eq_iff]; simp only [v, ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]
     constructor <;> ring
    have h2 : p = q + r • u := by
     rw [pt_eq_iff]; simp only [p, u, ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]
     constructor <;> ring
    rw [h1, h2, hv_eq, smul_smul, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
   have hp_eq : p = q := Set.mem_singleton_iff.mp (hsub ⟨hp_a, hp_b⟩); apply hu
   have hru : r • u = 0 := by
    have : q + r • u = q := by
     calc q + r • u = p := by rw [pt_eq_iff]; simp only [p, u, ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; constructor <;> ring
      _ = q := hp_eq
    simpa using this
   exact (smul_eq_zero.mp hru).resolve_left (ne_of_gt hr_pos)
 · intro hnot p ⟨hp_a, hp_b⟩; rw [Set.mem_singleton_iff]
   by_contra hpq
   rcases hp_a with ⟨s1, s2, hs1, hs2, hsum_s, hpeq_s⟩
   rcases hp_b with ⟨t1, t2, ht1, ht2, hsum_t, hpeq_t⟩
   have hs2_pos : 0 < s2 := by
    rcases lt_or_eq_of_le hs2 with h | h
    · exact h
    · exfalso; apply hpq; rw [← hpeq_s, ← h]; simp [show s1 = 1 by linarith]
   have ht2_pos : 0 < t2 := by
    rcases lt_or_eq_of_le ht2 with h | h
    · exact h
    · exfalso; apply hpq; rw [← hpeq_t, ← h]; simp [show t1 = 1 by linarith]
   have hvec : s2 • (a - q) = t2 • (b - q) := by
    have hs1' : s1 = 1 - s2 := by linarith
    have ht1' : t1 = 1 - t2 := by linarith
    have h1 : p - q = s2 • (a - q) := by
     rw [← hpeq_s, hs1', pt_eq_iff]; simp only [ptX_sub, ptY_sub, ptX_add, ptY_add, ptX_smul, ptY_smul]
     constructor <;> ring
    have h2 : p - q = t2 • (b - q) := by
     rw [← hpeq_t, ht1', pt_eq_iff]; simp only [ptX_sub, ptY_sub, ptX_add, ptY_add, ptX_smul, ptY_smul]
     constructor <;> ring
    exact h1.symm.trans h2
   have hx := congrArg ptX hvec; have hy := congrArg ptY hvec; simp only [ptX_smul, ptY_smul, ptX_sub, ptY_sub] at hx hy; apply hnot
   refine ⟨?_, ?_⟩
   · have hst : s2 * det2 q a b = 0 := by
      unfold det2; have : s2 * ((ptX a - ptX q) * (ptY b - ptY q) - (ptY a - ptY q) * (ptX b - ptX q)) =
       (s2 * (ptX a - ptX q)) * (ptY b - ptY q) - (s2 * (ptY a - ptY q)) * (ptX b - ptX q) := by ring
      rw [this, hx, hy]; ring
     exact (mul_eq_zero.mp hst).resolve_left (ne_of_gt hs2_pos)
   · have hst : s2 * t2 * dot2 (a - q) (b - q) =
      (t2 * (ptX b - ptX q)) ^ 2 + (t2 * (ptY b - ptY q)) ^ 2 := by
      unfold dot2; simp only [ptX_sub, ptY_sub]; have : s2 * t2 * ((ptX a - ptX q) * (ptX b - ptX q) + (ptY a - ptY q) * (ptY b - ptY q)) =
       (s2 * (ptX a - ptX q)) * (t2 * (ptX b - ptX q)) + (s2 * (ptY a - ptY q)) * (t2 * (ptY b - ptY q)) := by ring
      rw [this, hx, hy]; ring
     have hnn : 0 ≤ s2 * t2 * dot2 (a - q) (b - q) := by
      rw [hst]; positivity
     exact nonneg_of_mul_nonneg_right hnn (mul_pos hs2_pos ht2_pos)
lemma disjoint_seg_open {q₀ a b c : Pt}
 (hdisj : segment ℝ q₀ a ∩ segment ℝ b c = ∅) :
 ∃ δ > 0, ∀ q, dist q q₀ < δ → segment ℝ q a ∩ segment ℝ b c = ∅ := by
 let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1; have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc; have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩; let f : ℝ × ℝ → ℝ := fun st =>
  dist ((1 - st.1) • q₀ + st.1 • a) ((1 - st.2) • b + st.2 • c)
 have hf_cont : Continuous f := by
  unfold f
  fun_prop
 obtain ⟨st₀, hst₀_mem, hst₀_min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn; have hδ_pos : 0 < f st₀ := by
  have hne : (1 - st₀.1) • q₀ + st₀.1 • a ≠ (1 - st₀.2) • b + st₀.2 • c := by
   intro heq; have hmem : (1 - st₀.1) • q₀ + st₀.1 • a ∈ segment ℝ q₀ a ∩ segment ℝ b c := by
    refine ⟨⟨1 - st₀.1, st₀.1, by linarith [hst₀_mem.1.2], hst₀_mem.1.1, by ring, rfl⟩,
     ⟨1 - st₀.2, st₀.2, by linarith [hst₀_mem.2.2], hst₀_mem.2.1, by ring, heq.symm⟩⟩
   rw [hdisj] at hmem; exact hmem
  exact dist_pos.mpr hne
 refine ⟨f st₀, hδ_pos, fun q hq => ?_⟩
 ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro hp1 hp2; rcases hp1 with ⟨s1, s2, hs1, hs2, hsum_s, hpeq_s⟩
 rcases hp2 with ⟨t1, t2, ht1, ht2, hsum_t, hpeq_t⟩
 have hst_mem : (s2, t2) ∈ K := ⟨⟨hs2, by linarith⟩, ⟨ht2, by linarith⟩⟩; have hle : f st₀ ≤ f (s2, t2) := hst₀_min hst_mem; have hp_eq1 : (1 - s2) • q + s2 • a = p := by
  rwa [show 1 - s2 = s1 by linarith]
 have hp_eq2 : (1 - t2) • b + t2 • c = p := by
  rwa [show 1 - t2 = t1 by linarith]
 have hdist_eq : f (s2, t2) = |1 - s2| * dist q₀ q := by
  dsimp only [f]; rw [hp_eq2, ← hp_eq1, dist_eq_norm]; have hsub : (1 - s2) • q₀ + s2 • a - ((1 - s2) • q + s2 • a) = (1 - s2) • (q₀ - q) := by
   rw [pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]
   constructor <;> ring
  rw [hsub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
 have habs_le : |1 - s2| ≤ 1 := by
  rw [abs_of_nonneg (by linarith)]; linarith
 have hle2 : |1 - s2| * dist q₀ q ≤ dist q₀ q :=
  mul_le_of_le_one_left dist_nonneg habs_le
 rw [dist_comm] at hq; linarith
lemma straightLineDrawing_update_open {n : ℕ} {G : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hdraw : IsStraightLineDrawing G pos) (i : Fin n) :
 ∃ δ > 0, ∀ q, dist q (pos i) < δ → IsStraightLineDrawing G (Function.update pos i q) := by
 have h1 : ∀ j : Fin n, ∃ δ > 0, j ≠ i → ∀ q, dist q (pos i) < δ → q ≠ pos j := fun j => by
  by_cases hji : j = i
  · exact ⟨1, zero_lt_one, fun h => absurd hji h⟩
  · refine ⟨dist (pos i) (pos j), dist_pos.mpr (fun h => hji (hdraw.1 h).symm), fun _ q hq heq => ?_⟩
    rw [heq, dist_comm] at hq; linarith
 have h2 : ∀ p : Fin n × Fin n, ∃ δ > 0,
  G.Adj i p.1 → G.Adj i p.2 → p.1 ≠ p.2 →
  ∀ q, dist q (pos i) < δ → ¬ (det2 q (pos p.1) (pos p.2) = 0 ∧ 0 ≤ dot2 (pos p.1 - q) (pos p.2 - q)) := by
  intro ⟨u, v⟩
  by_cases hcond : G.Adj i u ∧ G.Adj i v ∧ u ≠ v
  · rcases hcond with ⟨hiu, hiv, huv⟩
    have hiu_ne : i ≠ u := G.ne_of_adj hiu; have hiv_ne : i ≠ v := G.ne_of_adj hiv; have hinter : segment ℝ (pos i) (pos u) ∩ segment ℝ (pos i) (pos v) ⊆ {pos i} := by
     have hs := hdraw.2 i u i v hiu hiv (by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact huv h2
      · exact hiv_ne h1)
     have hcap : ({i, u} : Set (Fin n)) ∩ {i, v} = {i} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
      · rintro ⟨hx1 | hx1, hx2 | hx2⟩
        · exact hx1
        · exact hx1
        · exact hx2
        · exact absurd (hx1.symm.trans hx2) huv
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
     simpa [hcap] using hs
    have hnot0 := (incident_seg_inter_iff (fun h => hiu_ne (hdraw.1 h).symm)
     (fun h => hiv_ne (hdraw.1 h).symm)).mp hinter
    let S : Set (Pt) :=
     { q | det2 q (pos u) (pos v) = 0 ∧ 0 ≤ dot2 (pos u - q) (pos v - q) }
    have hS_closed : IsClosed S := by
     refine IsClosed.inter (isClosed_eq (cDetL (pos u) (pos v)) continuous_const) ?_
     exact isClosed_le (continuous_const : Continuous (fun _ : Pt => (0 : ℝ)))
      (cDot2.comp ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id)))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl (pos i) hnot0; exact ⟨δ, hδ, fun _ _ _ q hq => hball (by simpa [Metric.mem_ball] using hq)⟩
  · exact ⟨1, zero_lt_one, fun a b c => absurd ⟨a, b, c⟩ hcond⟩
 have h3 : ∀ p : Fin n × Fin n, ∃ δ > 0,
  G.Adj p.1 i → G.Adj p.1 p.2 → p.2 ≠ i →
  ∀ q, dist q (pos i) < δ → ¬ (det2 (pos p.1) (pos p.2) q = 0 ∧ 0 ≤ dot2 (pos p.2 - pos p.1) (q - pos p.1)) := by
  intro ⟨u, v⟩
  by_cases hcond : G.Adj u i ∧ G.Adj u v ∧ v ≠ i
  · rcases hcond with ⟨hui, huv, hvi⟩
    have hui_ne : u ≠ i := G.ne_of_adj hui; have huv_ne : u ≠ v := G.ne_of_adj huv; have hinter : segment ℝ (pos u) (pos v) ∩ segment ℝ (pos u) (pos i) ⊆ {pos u} := by
     have hs := hdraw.2 u v u i huv hui (by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvi h2
      · exact hui_ne h1)
     have hcap : ({u, v} : Set (Fin n)) ∩ {u, i} = {u} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
      · rintro ⟨hx1 | hx1, hx2 | hx2⟩
        · exact hx1
        · exact hx1
        · exact hx2
        · exact absurd (hx1.symm.trans hx2) hvi
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
     simpa [hcap] using hs
    have hnot0 := (incident_seg_inter_iff (fun h => huv_ne (hdraw.1 h).symm)
     (fun h => hui_ne (hdraw.1 h).symm)).mp hinter
    let S : Set (Pt) :=
     { q | det2 (pos u) (pos v) q = 0 ∧ 0 ≤ dot2 (pos v - pos u) (q - pos u) }
    have hS_closed : IsClosed S := by
     refine IsClosed.inter (isClosed_eq (cDetR (pos u) (pos v)) continuous_const) ?_
     exact isClosed_le (continuous_const : Continuous (fun _ : Pt => (0 : ℝ)))
      (cDot2.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl (pos i) hnot0; exact ⟨δ, hδ, fun _ _ _ q hq => hball (by simpa [Metric.mem_ball] using hq)⟩
  · exact ⟨1, zero_lt_one, fun a b c => absurd ⟨a, b, c⟩ hcond⟩
 have h4 : ∀ p : Fin n × Fin n × Fin n, ∃ δ > 0,
  G.Adj i p.1 → G.Adj p.2.1 p.2.2 → i ≠ p.2.1 → i ≠ p.2.2 → p.1 ≠ p.2.1 → p.1 ≠ p.2.2 →
  ∀ q, dist q (pos i) < δ → segment ℝ q (pos p.1) ∩ segment ℝ (pos p.2.1) (pos p.2.2) = ∅ := by
  intro ⟨u, v, w⟩
  by_cases hcond : G.Adj i u ∧ G.Adj v w ∧ i ≠ v ∧ i ≠ w ∧ u ≠ v ∧ u ≠ w
  · rcases hcond with ⟨hiu, hvw, hiv, hiw, huv, huw⟩
    have hdisj : segment ℝ (pos i) (pos u) ∩ segment ℝ (pos v) (pos w) = ∅ := by
     have hs := hdraw.2 i u v w hiu hvw (by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hiv h1
      · exact hiw h1)
     have hcap : ({i, u} : Set (Fin n)) ∩ {v, w} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
       Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) (rfl | rfl)
      · exact hiv rfl
      · exact hiw rfl
      · exact huv rfl
      · exact huw rfl
     rw [hcap, Set.image_empty, Set.subset_empty_iff] at hs; exact hs
    obtain ⟨δ, hδ, hq⟩ := disjoint_seg_open hdisj; exact ⟨δ, hδ, fun _ _ _ _ _ _ => hq⟩
  · exact ⟨1, zero_lt_one, fun a b c d e f => absurd ⟨a, b, c, d, e, f⟩ hcond⟩
 choose δ1 hδ1_pos hδ1 using h1
 choose δ2 hδ2_pos hδ2 using h2
 choose δ3 hδ3_pos hδ3 using h3
 choose δ4 hδ4_pos hδ4 using h4
 let D : Finset ℝ :=
  {1} ∪ Finset.univ.image δ1 ∪ Finset.univ.image δ2 ∪ Finset.univ.image δ3 ∪ Finset.univ.image δ4
 have hD_ne : D.Nonempty := ⟨1, by simp [D]⟩; let δ := D.min' hD_ne; have hδ_pos : 0 < δ := by
  have hmem := Finset.min'_mem D hD_ne; simp only [D, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hmem; dsimp only [δ, D]
  rcases hmem with ((((h | ⟨j, h⟩) | ⟨p, h⟩) | ⟨p, h⟩) | ⟨p, h⟩)
  · rw [h]; exact zero_lt_one
  · rw [← h]; exact hδ1_pos j
  · rw [← h]; exact hδ2_pos p
  · rw [← h]; exact hδ3_pos p
  · rw [← h]; exact hδ4_pos p
 have hle1 : ∀ j, δ ≤ δ1 j := fun j => Finset.min'_le D _ (by simp [D])
 have hle2 : ∀ p, δ ≤ δ2 p := fun p => Finset.min'_le D _ (by simp [D])
 have hle3 : ∀ p, δ ≤ δ3 p := fun p => Finset.min'_le D _ (by simp [D])
 have hle4 : ∀ p, δ ≤ δ4 p := fun p => Finset.min'_le D _ (by simp [D])
 refine ⟨δ, hδ_pos, fun q hq => ?_⟩
 set pos' := Function.update pos i q; have hinj : Function.Injective pos' := by
  intro a b hab
  by_cases ha : a = i
  · by_cases hb : b = i
    · exact ha.trans hb.symm
    · exfalso; have hposa : pos' a = q := by simp [pos', ha]
      have hposb : pos' b = pos b := by simp [pos', hb]
      rw [hposa, hposb] at hab; exact hδ1 b hb q (lt_of_lt_of_le hq (hle1 b)) hab
  · by_cases hb : b = i
    · exfalso; have hposa : pos' a = pos a := by simp [pos', ha]
      have hposb : pos' b = q := by simp [pos', hb]
      rw [hposa, hposb] at hab; exact hδ1 a ha q (lt_of_lt_of_le hq (hle1 a)) hab.symm
    · simp only [pos', Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hdraw.1 hab
 refine ⟨hinj, ?_⟩
 intro u v w z huv hwz hne_edge; have hsub_one : ∀ a : Fin n, a ∈ ({u, v} : Set (Fin n)) ∩ {w, z} →
  {pos' a} ⊆ pos' '' (({u, v} : Set (Fin n)) ∩ {w, z}) := fun a ha p hp => by
  rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨a, ha, rfl⟩
 by_cases hi_in : i = u ∨ i = v ∨ i = w ∨ i = z
 · by_cases hshare : (({u, v} : Set (Fin n)) ∩ {w, z}).Nonempty
   · rcases hshare with ⟨c, hc1, hc2⟩
     simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2; have hinc : ∀ a b₁ b₂ : Fin n, G.Adj a b₁ → G.Adj a b₂ → b₁ ≠ b₂ →
      segment ℝ (pos' a) (pos' b₁) ∩ segment ℝ (pos' a) (pos' b₂) ⊆ {pos' a} := by
      intro a b₁ b₂ ha1 ha2 h12; have hne1 : pos' b₁ ≠ pos' a := fun h => G.ne_of_adj ha1 (hinj h).symm
      have hne2 : pos' b₂ ≠ pos' a := fun h => G.ne_of_adj ha2 (hinj h).symm
      rw [incident_seg_inter_iff hne1 hne2]
      by_cases hai : a = i
      · subst hai; have hb1i : b₁ ≠ a := (G.ne_of_adj ha1).symm; have hb2i : b₂ ≠ a := (G.ne_of_adj ha2).symm; simp only [pos', Function.update_self, Function.update_of_ne hb1i, Function.update_of_ne hb2i]
        exact hδ2 (b₁, b₂) ha1 ha2 h12 q (lt_of_lt_of_le hq (hle2 (b₁, b₂)))
      · by_cases hb1 : b₁ = i
        · subst hb1; have hb2i : b₂ ≠ b₁ := h12.symm; simp only [pos', Function.update_of_ne hai, Function.update_self, Function.update_of_ne hb2i]; intro ⟨hd, hdt⟩
          apply hδ3 (a, b₂) ha1 ha2 hb2i q (lt_of_lt_of_le hq (hle3 (a, b₂)))
          exact ⟨by rw [det2_swap23, hd, neg_zero], by simpa [dot2, mul_comm] using hdt⟩
        · by_cases hb2 : b₂ = i
          · subst hb2; simp only [pos', Function.update_of_ne hai, Function.update_of_ne hb1, Function.update_self]; exact hδ3 (a, b₁) ha2 ha1 hb1 q (lt_of_lt_of_le hq (hle3 (a, b₁)))
          · simp only [pos', Function.update_of_ne hai, Function.update_of_ne hb1, Function.update_of_ne hb2]; rw [← incident_seg_inter_iff (fun h => G.ne_of_adj ha1 (hdraw.1 h).symm)
             (fun h => G.ne_of_adj ha2 (hdraw.1 h).symm)]
            have hs := hdraw.2 a b₁ a b₂ ha1 ha2 (by
             intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
             · exact h12 h2
             · exact G.ne_of_adj ha2 h1)
            have hcap : ({a, b₁} : Set (Fin n)) ∩ {a, b₂} = {a} := by
             ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
             · rintro ⟨hx1 | hx1, hx2 | hx2⟩
               · exact hx1
               · exact hx1
               · exact hx2
               · exact absurd (hx1.symm.trans hx2) h12
             · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
            simpa [hcap] using hs
     rcases hc1 with hcu | hcv <;> rcases hc2 with hcw | hcz
     · subst hcu; subst hcw; exact (hinc c v z huv hwz (fun h => hne_edge (by rw [h]))).trans (hsub_one c (by simp))
     · subst hcu; subst hcz; rw [segment_symm ℝ (pos' w) (pos' c)]; exact (hinc c v w huv hwz.symm (fun h => hne_edge (by rw [h, Sym2.eq_swap]))).trans (hsub_one c (by simp))
     · subst hcv; subst hcw; rw [segment_symm ℝ (pos' u) (pos' c)]; exact (hinc c u z huv.symm hwz (fun h => hne_edge (by rw [h, Sym2.eq_swap]))).trans (hsub_one c (by simp))
     · subst hcv; subst hcz; rw [segment_symm ℝ (pos' u) (pos' c), segment_symm ℝ (pos' w) (pos' c)]; exact (hinc c u w huv.symm hwz.symm (fun h => hne_edge (by rw [h]))).trans (hsub_one c (by simp))
   · rw [Set.not_nonempty_iff_eq_empty] at hshare; rw [hshare, Set.image_empty, Set.subset_empty_iff]; have hdisj : u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z := by
      have hm : ∀ a, ¬ (a ∈ ({u, v} : Set (Fin n)) ∧ a ∈ ({w, z} : Set (Fin n))) := fun a ha => by
       have : a ∈ ({u, v} : Set (Fin n)) ∩ {w, z} := ha; rw [hshare] at this; exact this
      exact ⟨fun h => hm u ⟨by simp, by simp [h]⟩, fun h => hm u ⟨by simp, by simp [h]⟩,
       fun h => hm v ⟨by simp, by simp [h]⟩, fun h => hm v ⟨by simp, by simp [h]⟩⟩
     rcases hi_in with hiu | hiv | hiw | hiz
     · subst hiu; simp only [pos', Function.update_self, Function.update_of_ne (G.ne_of_adj huv).symm,
        Function.update_of_ne hdisj.1.symm, Function.update_of_ne hdisj.2.1.symm]
       exact hδ4 (v, w, z) huv hwz hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2 q (lt_of_lt_of_le hq (hle4 (v, w, z)))
     · subst hiv; rw [segment_symm ℝ (pos' u) (pos' i)]; simp only [pos', Function.update_self, Function.update_of_ne (G.ne_of_adj huv),
        Function.update_of_ne hdisj.2.2.1.symm, Function.update_of_ne hdisj.2.2.2.symm]
       exact hδ4 (u, w, z) huv.symm hwz hdisj.2.2.1 hdisj.2.2.2 hdisj.1 hdisj.2.1 q (lt_of_lt_of_le hq (hle4 (u, w, z)))
     · subst hiw; rw [Set.inter_comm]; simp only [pos', Function.update_self, Function.update_of_ne (G.ne_of_adj hwz).symm,
        Function.update_of_ne hdisj.1, Function.update_of_ne hdisj.2.2.1]
       exact hδ4 (z, u, v) hwz huv hdisj.1.symm hdisj.2.2.1.symm hdisj.2.1.symm hdisj.2.2.2.symm q
        (lt_of_lt_of_le hq (hle4 (z, u, v)))
     · subst hiz; rw [Set.inter_comm, segment_symm ℝ (pos' w) (pos' i)]; simp only [pos', Function.update_self, Function.update_of_ne (G.ne_of_adj hwz),
        Function.update_of_ne hdisj.2.1, Function.update_of_ne hdisj.2.2.2]
       exact hδ4 (w, u, v) hwz.symm huv hdisj.2.1.symm hdisj.2.2.2.symm hdisj.1.symm hdisj.2.2.1.symm q
        (lt_of_lt_of_le hq (hle4 (w, u, v)))
 · push Not at hi_in
   rcases hi_in with ⟨h1', h2', h3', h4'⟩
   have hpu : pos' u = pos u := Function.update_of_ne (Ne.symm h1') _ _; have hpv : pos' v = pos v := Function.update_of_ne (Ne.symm h2') _ _; have hpw : pos' w = pos w := Function.update_of_ne (Ne.symm h3') _ _
   have hpz : pos' z = pos z := Function.update_of_ne (Ne.symm h4') _ _; rw [hpu, hpv, hpw, hpz]; have hs := hdraw.2 u v w z huv hwz hne_edge; refine hs.trans ?_
   rintro _ ⟨a, ha, rfl⟩; refine ⟨a, ha, ?_⟩
   rcases ha.1 with rfl | rfl
   · exact hpu
   · exact hpv
lemma finite_quadratic_roots (c₀ c₁ c₂ : ℝ) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) :
 { t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0 }.Finite := by
 by_contra hinf
 have h1 : { t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0 }.Infinite := hinf; obtain ⟨t₁, ht₁⟩ := h1.nonempty; obtain ⟨t₂, ht₂, h12⟩ := (h1.sdiff (Set.finite_singleton t₁)).nonempty; simp only [Set.mem_singleton_iff] at h12
 obtain ⟨t₃, ht₃, h3⟩ := (h1.sdiff (Set.toFinite ({t₁, t₂} : Set ℝ))).nonempty; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h3; rcases h3 with ⟨h13, h23⟩
 simp only [Set.mem_ofPred_eq] at ht₁ ht₂ ht₃; have hd12 : (t₂ - t₁) * (c₁ + c₂ * (t₁ + t₂)) = 0 := by linarith
 have hd13 : (t₃ - t₁) * (c₁ + c₂ * (t₁ + t₃)) = 0 := by linarith
 have he12 : c₁ + c₂ * (t₁ + t₂) = 0 :=
  (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
 have he13 : c₁ + c₂ * (t₁ + t₃) = 0 :=
  (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
 have hc2_mul : c₂ * (t₃ - t₂) = 0 := by linarith
 have hc2 : c₂ = 0 := (mul_eq_zero.mp hc2_mul).resolve_right (sub_ne_zero.mpr h23); have hc1 : c₁ = 0 := by rw [hc2, zero_mul, add_zero] at he12; exact he12
 rcases hne with h | h
 · exact h hc1
 · exact h hc2
theorem exists_general_position_drawing {n : ℕ} {G : SimpleGraph (Fin n)}
 {pos₀ : Fin n → Pt} (hdraw₀ : IsStraightLineDrawing G pos₀) :
 ∃ pos : Fin n → Pt,
  IsStraightLineDrawing G pos ∧ InGeneralPosition pos := by
 have hind : ∀ m : ℕ, m ≤ n →
  ∃ pos : Fin n → Pt,
   IsStraightLineDrawing G pos ∧
   ∀ a b c : Fin n, a.val < m → b.val < m → c.val < m →
    a ≠ b → a ≠ c → b ≠ c → det2 (pos a) (pos b) (pos c) ≠ 0 := by
  intro m
  induction m with
  | zero =>
   intro _; exact ⟨pos₀, hdraw₀, fun a _ _ ha => by omega⟩
  | succ m ih =>
   intro hm; obtain ⟨pos, hdraw, hgp⟩ := ih (Nat.le_of_succ_le hm); set i : Fin n := ⟨m, hm⟩; obtain ⟨δ, hδ, hopen⟩ := straightLineDrawing_update_open hdraw i; let pairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1.val < m ∧ p.2.val < m ∧ p.1 ≠ p.2
   let bad : Fin n × Fin n → Set ℝ := fun p =>
    { t : ℝ | det2 (pos p.1) (pos p.2) (pos i + mkPt t (t ^ 2)) = 0 }
   have hbad_fin : ∀ p ∈ pairs, (bad p).Finite := by
    intro ⟨a, b⟩ hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; have hab_pt : pos a ≠ pos b := fun h => hp.2.2 (hdraw.1 h)
    have hne : -(ptY (pos b) - ptY (pos a)) ≠ 0 ∨ (ptX (pos b) - ptX (pos a)) ≠ 0 := by
     by_contra h; push Not at h
     apply hab_pt; rw [pt_eq_iff]; constructor <;> linarith
    have heq : bad (a, b) =
     { t : ℝ | det2 (pos a) (pos b) (pos i) +
      (-(ptY (pos b) - ptY (pos a))) * t + (ptX (pos b) - ptX (pos a)) * t ^ 2 = 0 } := by
     ext t; simp only [bad, Set.mem_ofPred_eq, det2, ptX_add, ptY_add, ptX_mkPt, ptY_mkPt]
     constructor <;> intro h <;> linarith
    rw [heq]; exact finite_quadratic_roots _ _ _ hne
   have hU_fin : (⋃ p ∈ pairs, bad p).Finite := pairs.finite_toSet.biUnion hbad_fin
   set ε : ℝ := min 1 (δ / 2); have hε_pos : 0 < ε := lt_min zero_lt_one (by linarith); obtain ⟨t, ht_ioo, ht_good⟩ := ((Set.Ioo_infinite hε_pos).sdiff hU_fin).nonempty; set q : Pt := pos i + mkPt t (t ^ 2)
   have hdist_lt : dist q (pos i) < δ := by
    have ht0 : 0 < t := ht_ioo.1; have ht1 : t < 1 := lt_of_lt_of_le ht_ioo.2 (min_le_left _ _); have htd : t < δ / 2 := lt_of_lt_of_le ht_ioo.2 (min_le_right _ _); have hsq : dist q (pos i) ^ 2 < (2 * t) ^ 2 := by
     rw [dist_sq_eq]; simp only [q, ptX_add, ptY_add, ptX_mkPt, ptY_mkPt, add_sub_cancel_left]; have ht2 : t ^ 2 ≤ 1 := by nlinarith
     have : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
     nlinarith [sq_pos_of_pos ht0]
    have hlt2t : dist q (pos i) < 2 * t := by
     nlinarith [dist_nonneg (x := q) (y := pos i)]
    linarith
   refine ⟨Function.update pos i q, hopen q hdist_lt, ?_⟩
   intro a b c ha hb hc hab hac hbc; have hnot_bad : ∀ x y : Fin n, x.val < m → y.val < m → x ≠ y →
    det2 (pos x) (pos y) q ≠ 0 := by
    intro x y hx hy hxy heq; apply ht_good
    exact Set.mem_iUnion₂.mpr ⟨(x, y), by simp [pairs, hx, hy, hxy], heq⟩
   by_cases hai : a = i
   · subst hai; have hbm : b.val < m := by have : b ≠ i := hab.symm; have : b.val ≠ m := fun h => this (Fin.ext h); omega
     have hcm : c.val < m := by have : c ≠ i := hac.symm; have : c.val ≠ m := fun h => this (Fin.ext h); omega
     simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm]; have hcyc : det2 q (pos b) (pos c) = det2 (pos b) (pos c) q := by unfold det2; ring
     rw [hcyc]; exact hnot_bad b c hbm hcm hbc
   · by_cases hbi : b = i
     · subst hbi; have ham : a.val < m := by have : a.val ≠ m := fun h => hai (Fin.ext h); omega
       have hcm : c.val < m := by have : c ≠ i := hbc.symm; have : c.val ≠ m := fun h => this (Fin.ext h); omega
       simp only [Function.update_self, Function.update_of_ne hai, Function.update_of_ne hbc.symm]; rw [det2_swap23]; exact neg_ne_zero.mpr (hnot_bad a c ham hcm hac)
     · by_cases hci : c = i
       · subst hci; have ham : a.val < m := by have : a.val ≠ m := fun h => hai (Fin.ext h); omega
         have hbm : b.val < m := by have : b.val ≠ m := fun h => hbi (Fin.ext h); omega
         simp only [Function.update_self, Function.update_of_ne hai, Function.update_of_ne hbi]; exact hnot_bad a b ham hbm hab
       · have ham : a.val < m := by have : a.val ≠ m := fun h => hai (Fin.ext h); omega
         have hbm : b.val < m := by have : b.val ≠ m := fun h => hbi (Fin.ext h); omega
         have hcm : c.val < m := by have : c.val ≠ m := fun h => hci (Fin.ext h); omega
         simp only [Function.update_of_ne hai, Function.update_of_ne hbi, Function.update_of_ne hci]; exact hgp a b c ham hbm hcm hab hac hbc
 obtain ⟨pos, hdraw, hgp⟩ := hind n le_rfl; exact ⟨pos, hdraw, fun a b c => hgp a b c a.isLt b.isLt c.isLt⟩
def inTri (a b c q : Pt) : Prop :=
 0 ≤ det2 a b q ∧ 0 ≤ det2 b c q ∧ 0 ≤ det2 c a q
def inIntTri (a b c q : Pt) : Prop :=
 0 < det2 a b q ∧ 0 < det2 b c q ∧ 0 < det2 c a q
lemma inIntTri_imp_inTri {a b c q : Pt} (h : inIntTri a b c q) :
 inTri a b c q :=
 ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2⟩
lemma inIntTri_det2_pos {a b c q : Pt} (h : inIntTri a b c q) :
 0 < det2 a b c := by
 have := det2_barycentric_sum a b c q; linarith [h.1, h.2.1, h.2.2]
lemma inTri_cyclic {a b c q : Pt} :
 inTri a b c q ↔ inTri b c a q := by
 unfold inTri; tauto
lemma inIntTri_cyclic {a b c q : Pt} :
 inIntTri a b c q ↔ inIntTri b c a q := by
 unfold inIntTri; tauto
lemma inTri_combo {a b c p q : Pt} {t : ℝ}
 (hp : inTri a b c p) (hq : inTri a b c q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
 inTri a b c ((1 - t) • p + t • q) := by
 refine ⟨?_, ?_, ?_⟩
 · rw [det2_combo_right]; nlinarith [hp.1, hq.1]
 · rw [det2_combo_right]; nlinarith [hp.2.1, hq.2.1]
 · rw [det2_combo_right]; nlinarith [hp.2.2, hq.2.2]
lemma inIntTri_combo_left {a b c p q : Pt} {t : ℝ}
 (hp : inIntTri a b c p) (hq : inTri a b c q) (ht0 : 0 ≤ t) (ht1 : t < 1) :
 inIntTri a b c ((1 - t) • p + t • q) := by
 refine ⟨?_, ?_, ?_⟩
 · rw [det2_combo_right]; nlinarith [hp.1, hq.1]
 · rw [det2_combo_right]; nlinarith [hp.2.1, hq.2.1]
 · rw [det2_combo_right]; nlinarith [hp.2.2, hq.2.2]
lemma inTri_vertices {a b c : Pt} (hpos : 0 < det2 a b c) :
 inTri a b c a ∧ inTri a b c b ∧ inTri a b c c := by
 refine ⟨⟨by rw [det2_self_left], by unfold det2 at hpos ⊢; linarith, by rw [det2_self_right]⟩,
  ⟨by rw [det2_self_right], by rw [det2_self_left], by unfold det2 at hpos ⊢; linarith⟩,
  ⟨le_of_lt hpos, by rw [det2_self_right], by rw [det2_self_left]⟩⟩
lemma inIntTri_mono_apex {a b c d p : Pt}
 (hd_tri : inTri a b c d) (hp : inIntTri a b d p) : inIntTri a b c p := by
 have hdet_abd : 0 < det2 a b d := inIntTri_det2_pos hp; have hdet_abc : 0 < det2 a b c := by
  have := det2_barycentric_sum a b c d; linarith [hd_tri.2.1, hd_tri.2.2]
 have hlin : ∀ f1 f2 : Pt,
  det2 a b d * det2 f1 f2 p =
   det2 b d p * det2 f1 f2 a + det2 d a p * det2 f1 f2 b + det2 a b p * det2 f1 f2 d := by
  intro f1 f2; have hv := det2_barycentric_vec a b d p; have hx := congrArg ptX hv; have hy := congrArg ptY hv; simp only [ptX_smul, ptY_smul, ptX_add, ptY_add] at hx hy; have hsum := det2_barycentric_sum a b d p
  unfold det2 at hx hy hsum ⊢; nlinarith
 refine ⟨hp.1, ?_, ?_⟩
 · have hmul := hlin b c; have hbc_b : det2 b c b = 0 := by unfold det2; ring
   have hbc_a : det2 b c a = det2 a b c := by unfold det2; ring
   rw [hbc_b, hbc_a] at hmul; have hpos : 0 < det2 a b d * det2 b c p := by
    rw [hmul]; nlinarith [hp.1, hp.2.1, hp.2.2, hd_tri.2.1]
   exact pos_of_mul_pos_right hpos (le_of_lt hdet_abd)
 · have hmul := hlin c a; have hca_a : det2 c a a = 0 := by unfold det2; ring
   have hca_b : det2 c a b = det2 a b c := by unfold det2; ring
   rw [hca_a, hca_b] at hmul; have hpos : 0 < det2 a b d * det2 c a p := by
    rw [hmul]; nlinarith [hp.1, hp.2.1, hp.2.2, hd_tri.2.2]
   exact pos_of_mul_pos_right hpos (le_of_lt hdet_abd)
lemma tri_exit_edge {a b c p q : Pt}
 (hp : inIntTri a b c p) (hq : ¬ inIntTri a b c q) :
 ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
  let x := (1 - t) • p + t • q
  inTri a b c x ∧
  (x ∈ segment ℝ a b ∨ x ∈ segment ℝ b c ∨ x ∈ segment ℝ c a) := by
 have hdet_pos : 0 < det2 a b c := inIntTri_det2_pos hp; have hmem_seg : ∀ u v w x : Pt,
  0 < det2 u v w → det2 u v x = 0 → 0 ≤ det2 v w x → 0 ≤ det2 w u x → x ∈ segment ℝ u v := by
  intro u v w x hpos h0 h1 h2; have hsum : det2 v w x + det2 w u x = det2 u v w := by
   have := det2_barycentric_sum u v w x; linarith
  refine ⟨det2 v w x / det2 u v w, det2 w u x / det2 u v w,
   div_nonneg h1 (le_of_lt hpos), div_nonneg h2 (le_of_lt hpos),
   by rw [← add_div, hsum, div_self (ne_of_gt hpos)], ?_⟩
  have hv := det2_barycentric_vec u v w x; rw [h0, zero_smul, add_zero] at hv; have hpos_ne : det2 u v w ≠ 0 := ne_of_gt hpos; rw [pt_eq_iff]; have hx := congrArg ptX hv; have hy := congrArg ptY hv
  simp only [ptX_smul, ptY_smul, ptX_add, ptY_add] at hx hy ⊢
  constructor <;> field_simp [hpos_ne] <;> linarith
 let r1 : ℝ := if det2 a b q ≤ 0 then det2 a b p / (det2 a b p - det2 a b q) else 2
 let r2 : ℝ := if det2 b c q ≤ 0 then det2 b c p / (det2 b c p - det2 b c q) else 2
 let r3 : ℝ := if det2 c a q ≤ 0 then det2 c a p / (det2 c a p - det2 c a q) else 2
 have hr_pos : ∀ u v : Pt, 0 < det2 u v p →
  0 < (if det2 u v q ≤ 0 then det2 u v p / (det2 u v p - det2 u v q) else 2) := by
  intro u v hup
  split_ifs with hq'
  · exact div_pos hup (by linarith)
  · norm_num
 have hr_sign : ∀ u v : Pt, 0 < det2 u v p → ∀ t : ℝ, 0 ≤ t →
  t ≤ (if det2 u v q ≤ 0 then det2 u v p / (det2 u v p - det2 u v q) else 2) →
  t ≤ 1 → 0 ≤ det2 u v ((1 - t) • p + t • q) := by
  intro u v hup t ht0 htr ht1; rw [det2_combo_right]
  split_ifs at htr with hq'
  · have hden : 0 < det2 u v p - det2 u v q := by linarith
    have hmul : t * (det2 u v p - det2 u v q) ≤ det2 u v p := (le_div_iff₀ hden).mp htr; linarith
  · push Not at hq'; nlinarith
 have hr_zero : ∀ u v : Pt, 0 < det2 u v p → det2 u v q ≤ 0 →
  det2 u v ((1 - det2 u v p / (det2 u v p - det2 u v q)) • p +
   (det2 u v p / (det2 u v p - det2 u v q)) • q) = 0 := by
  intro u v hup hq'; rw [det2_combo_right]; have hden : det2 u v p - det2 u v q ≠ 0 := by linarith
  field_simp [hden]; ring
 have hex_le1 : r1 ≤ 1 ∨ r2 ≤ 1 ∨ r3 ≤ 1 := by
  unfold inIntTri at hq; push Not at hq
  by_cases h1 : det2 a b q ≤ 0
  · left; simp only [r1, if_pos h1]
    exact (div_le_one (by linarith [hp.1])).mpr (by linarith)
  · push Not at h1
    by_cases h2 : det2 b c q ≤ 0
    · right; left; simp only [r2, if_pos h2]
      exact (div_le_one (by linarith [hp.2.1])).mpr (by linarith)
    · push Not at h2; have h3 : det2 c a q ≤ 0 := hq h1 h2
      right; right; simp only [r3, if_pos h3]
      exact (div_le_one (by linarith [hp.2.2])).mpr (by linarith)
 set t : ℝ := min r1 (min r2 r3); have ht_pos : 0 < t := lt_min (hr_pos a b hp.1) (lt_min (hr_pos b c hp.2.1) (hr_pos c a hp.2.2)); have ht_le1 : t ≤ 1 := by
  rcases hex_le1 with h | h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h)
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h)
 have hx_tri : inTri a b c ((1 - t) • p + t • q) :=
  ⟨hr_sign a b hp.1 t (le_of_lt ht_pos) (min_le_left _ _) ht_le1,
   hr_sign b c hp.2.1 t (le_of_lt ht_pos) (le_trans (min_le_right _ _) (min_le_left _ _)) ht_le1,
   hr_sign c a hp.2.2 t (le_of_lt ht_pos) (le_trans (min_le_right _ _) (min_le_right _ _)) ht_le1⟩
 refine ⟨t, ht_pos, ht_le1, hx_tri, ?_⟩
 rcases min_cases r1 (min r2 r3) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
 · have hr1_le1 : r1 ≤ 1 := ht_eq ▸ ht_le1; have h1 : det2 a b q ≤ 0 := by by_contra h; simp only [r1, if_neg h] at hr1_le1; linarith
   have ht_val : t = det2 a b p / (det2 a b p - det2 a b q) := by
    dsimp only [t]; rw [ht_eq]; simp [r1, if_pos h1]
   left; exact hmem_seg a b c _ hdet_pos (by rw [ht_val]; exact hr_zero a b hp.1 h1) hx_tri.2.1 hx_tri.2.2
 · rcases min_cases r2 r3 with ⟨h23, _⟩ | ⟨h23, _⟩
   · have ht_eq' : t = r2 := ht_eq.trans h23; have hr2_le1 : r2 ≤ 1 := ht_eq' ▸ ht_le1; have h2 : det2 b c q ≤ 0 := by by_contra h; simp only [r2, if_neg h] at hr2_le1; linarith
     have ht_val : t = det2 b c p / (det2 b c p - det2 b c q) := by
      rw [ht_eq']; simp [r2, if_pos h2]
     right; left
     exact hmem_seg b c a _ (by unfold det2 at hdet_pos ⊢; linarith)
      (by rw [ht_val]; exact hr_zero b c hp.2.1 h2) hx_tri.2.2 hx_tri.1
   · have ht_eq' : t = r3 := ht_eq.trans h23; have hr3_le1 : r3 ≤ 1 := ht_eq' ▸ ht_le1; have h3 : det2 c a q ≤ 0 := by by_contra h; simp only [r3, if_neg h] at hr3_le1; linarith
     have ht_val : t = det2 c a p / (det2 c a p - det2 c a q) := by
      rw [ht_eq']; simp [r3, if_pos h3]
     right; right
     exact hmem_seg c a b _ (by unfold det2 at hdet_pos ⊢; linarith)
      (by rw [ht_val]; exact hr_zero c a hp.2.2 h3) hx_tri.1 hx_tri.2.1
def IsMaximalTriangulation {n : ℕ} (T : SimpleGraph (Fin n))
 (pos : Fin n → Pt) : Prop :=
 IsStraightLineDrawing T pos ∧
 InGeneralPosition pos ∧
 ∀ u v : Fin n, u ≠ v → ¬ T.Adj u v →
  ∃ a b : Fin n, T.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧
   (segment ℝ (pos u) (pos v) ∩ segment ℝ (pos a) (pos b)).Nonempty
lemma exists_maximal_triangulation {n : ℕ} {G : SimpleGraph (Fin n)}
 {pos : Fin n → Pt}
 (hdraw : IsStraightLineDrawing G pos) (hgp : InGeneralPosition pos) :
 ∃ T : SimpleGraph (Fin n), G ≤ T ∧ IsMaximalTriangulation T pos := by
 classical
 let S : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun H => G ≤ H ∧ IsStraightLineDrawing H pos
 have hS_ne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hdraw⟩⟩; obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image S (fun H => H.edgeFinset.card) hS_ne
 obtain ⟨hGT, hT_draw⟩ := (Finset.mem_filter.mp hT_mem).2; refine ⟨T, hGT, hT_draw, hgp, ?_⟩
 intro u v huv hnot_adj; let T' : SimpleGraph (Fin n) := T ⊔ SimpleGraph.fromEdgeSet {s(u, v)}; have hTT' : T ≤ T' := le_sup_left; have hT'_adj : T'.Adj u v := Or.inr ⟨Set.mem_singleton _, huv⟩
 have hcard_lt : T.edgeFinset.card < T'.edgeFinset.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hTT' he
  · intro heq; have hmem : s(u, v) ∈ T'.edgeFinset := by
     rw [SimpleGraph.mem_edgeFinset]; exact hT'_adj
    rw [← heq, SimpleGraph.mem_edgeFinset] at hmem; exact hnot_adj hmem
 have hnot_draw : ¬ IsStraightLineDrawing T' pos := by
  intro hd'; have hmem' : T' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGT.trans hTT', hd'⟩; have hle : T'.edgeFinset.card ≤ T.edgeFinset.card := by
   have hm := hT_max T' hmem'; have h1 : ∀ (I1 I2 : Fintype T'.edgeSet),
    (@SimpleGraph.edgeFinset (Fin n) T' I1).card = (@SimpleGraph.edgeFinset (Fin n) T' I2).card := fun I1 I2 => by
    congr 1; ext e; simp only [SimpleGraph.mem_edgeFinset]
   have h2 : ∀ (I1 I2 : Fintype T.edgeSet),
    (@SimpleGraph.edgeFinset (Fin n) T I1).card = (@SimpleGraph.edgeFinset (Fin n) T I2).card := fun I1 I2 => by
    congr 1; ext e; simp only [SimpleGraph.mem_edgeFinset]
   exact (h1 _ _).le.trans (hm.trans (h2 _ _).le)
  omega
 by_contra hno_cross
 push Not at hno_cross; apply hnot_draw
 refine ⟨hT_draw.1, ?_⟩
 intro x y w z hxy hwz hne_edge; have h_case : ∀ a b : Fin n, T.Adj a b → s(u, v) ≠ s(a, b) →
  segment ℝ (pos u) (pos v) ∩ segment ℝ (pos a) (pos b) ⊆
   pos '' (({u, v} : Set (Fin n)) ∩ {a, b}) := by
  intro a b hab hne
  by_cases hshare : (({u, v} : Set (Fin n)) ∩ {a, b}).Nonempty
  · rcases hshare with ⟨c, hc1, hc2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2; have hsub_one : ∀ d : Fin n, d ∈ ({u, v} : Set (Fin n)) ∩ {a, b} →
     {pos d} ⊆ pos '' (({u, v} : Set (Fin n)) ∩ {a, b}) := fun d hd p hp => by
     rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨d, hd, rfl⟩
    have hab_ne : a ≠ b := T.ne_of_adj hab; rcases hc1 with hcu | hcv <;> rcases hc2 with hca | hcb
    · subst hcu; subst hca; exact (segment_inter_incident_of_det2_ne_zero (hgp c v b huv hab_ne
       (fun h => hne (by rw [h])))).trans (hsub_one c (by simp))
    · subst hcu; subst hcb; rw [segment_symm ℝ (pos a) (pos c)]; exact (segment_inter_incident_of_det2_ne_zero (hgp c v a huv hab_ne.symm
       (fun h => hne (by rw [h, Sym2.eq_swap])))).trans (hsub_one c (by simp))
    · subst hcv; subst hca; rw [segment_symm ℝ (pos u) (pos c)]; exact (segment_inter_incident_of_det2_ne_zero (hgp c u b huv.symm hab_ne
       (fun h => hne (by rw [h, Sym2.eq_swap])))).trans (hsub_one c (by simp))
    · subst hcv; subst hcb; rw [segment_symm ℝ (pos u) (pos c), segment_symm ℝ (pos a) (pos c)]; exact (segment_inter_incident_of_det2_ne_zero (hgp c u a huv.symm hab_ne.symm
       (fun h => hne (by rw [h])))).trans (hsub_one c (by simp))
  · rw [Set.not_nonempty_iff_eq_empty] at hshare; rw [hshare, Set.image_empty, Set.subset_empty_iff]; have hdisj : a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
     have hm : ∀ d, ¬ (d ∈ ({u, v} : Set (Fin n)) ∧ d ∈ ({a, b} : Set (Fin n))) := fun d hd => by
      have : d ∈ ({u, v} : Set (Fin n)) ∩ {a, b} := hd; rw [hshare] at this; exact this
     exact ⟨fun h => hm a ⟨by simp [h], by simp⟩, fun h => hm a ⟨by simp [h], by simp⟩,
      fun h => hm b ⟨by simp [h], by simp⟩, fun h => hm b ⟨by simp [h], by simp⟩⟩
    exact hno_cross a b hab hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2
 rcases hxy with hxyT | ⟨hxy_eq, _⟩ <;> rcases hwz with hwzT | ⟨hwz_eq, _⟩
 · exact hT_draw.2 x y w z hxyT hwzT hne_edge
 · rcases Sym2.eq_iff.mp hwz_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · subst h1; subst h2; rw [Set.inter_comm, Set.inter_comm ({x, y} : Set (Fin n))]; exact h_case x y hxyT hne_edge.symm
   · subst h1; subst h2; rw [Set.inter_comm, segment_symm ℝ (pos w) (pos z), Set.inter_comm ({x, y} : Set (Fin n)),
      Set.pair_comm w z]
     exact h_case x y hxyT (by simpa [Sym2.eq_swap] using hne_edge.symm)
 · rcases Sym2.eq_iff.mp hxy_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · subst h1; subst h2; exact h_case w z hwzT hne_edge
   · subst h1; subst h2; rw [segment_symm ℝ (pos x) (pos y), Set.pair_comm x y]; exact h_case w z hwzT (by simpa [Sym2.eq_swap] using hne_edge)
 · exact absurd (hxy_eq.trans hwz_eq.symm) hne_edge
def IsEmptyTri {n : ℕ} (T : SimpleGraph (Fin n)) (pos : Fin n → Pt)
 (a b c : Fin n) : Prop :=
 T.Adj a b ∧ T.Adj b c ∧ T.Adj c a ∧
 0 < det2 (pos a) (pos b) (pos c) ∧
 ∀ w : Fin n, w ≠ a → w ≠ b → w ≠ c → ¬ inTri (pos a) (pos b) (pos c) (pos w)
lemma isEmptyTri_cyclic {n : ℕ} {T : SimpleGraph (Fin n)} {pos : Fin n → Pt}
 {a b c : Fin n} (h : IsEmptyTri T pos a b c) : IsEmptyTri T pos b c a :=
 ⟨h.2.1, h.2.2.1, h.1, by rw [det2_cyclic]; exact h.2.2.2.1,
  fun w h1 h2 h3 htri => h.2.2.2.2 w h3 h1 h2 (inTri_cyclic.mpr htri)⟩
lemma emptyTri_int_disjoint {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
 (h1 : IsEmptyTri T pos a₁ b₁ c₁) (h2 : IsEmptyTri T pos a₂ b₂ c₂)
 (hne : ({a₁, b₁, c₁} : VSet n) ≠ {a₂, b₂, c₂}) :
 ∀ q, ¬ (inIntTri (pos a₁) (pos b₁) (pos c₁) q ∧ inIntTri (pos a₂) (pos b₂) (pos c₂) q) := by
 have hdir : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : Fin n},
  IsEmptyTri T pos x₁ y₁ z₁ → IsEmptyTri T pos x₂ y₂ z₂ →
  (∃ v, v ∈ ({x₁, y₁, z₁} : VSet n) ∧ v ∉ ({x₂, y₂, z₂} : VSet n)) →
  ∀ q, ¬ (inIntTri (pos x₁) (pos y₁) (pos z₁) q ∧ inIntTri (pos x₂) (pos y₂) (pos z₂) q) := by
  intro x₁ y₁ z₁ x₂ y₂ z₂ he1 he2 ⟨v, hv1, hv2⟩ q ⟨hq1, hq2⟩; have hv_tri1 : inTri (pos x₁) (pos y₁) (pos z₁) (pos v) := by
   have hvs := inTri_vertices he1.2.2.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hv1; rcases hv1 with rfl | rfl | rfl
   · exact hvs.1
   · exact hvs.2.1
   · exact hvs.2.2
  have hv_not_tri2 : ¬ inTri (pos x₂) (pos y₂) (pos z₂) (pos v) := by
   simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv2; exact he2.2.2.2.2 v hv2.1 hv2.2.1 hv2.2.2
  obtain ⟨t, ht0, ht1, hx_tri2, hx_edge⟩ :=
   tri_exit_edge hq2 (fun h => hv_not_tri2 (inIntTri_imp_inTri h))
  set x := (1 - t) • q + t • pos v; have ht_lt1 : t < 1 := by
   rcases lt_or_eq_of_le ht1 with h | rfl
   · exact h
   · exfalso; apply hv_not_tri2; simpa [x] using hx_tri2
  have hx_int1 : inIntTri (pos x₁) (pos y₁) (pos z₁) x :=
   inIntTri_combo_left hq1 hv_tri1 (le_of_lt ht0) ht_lt1
  have hseg_bad : ∀ u w : Fin n, T.Adj u w → x ∈ segment ℝ (pos u) (pos w) → False := by
   intro u w huw hxuw
   by_cases hboth : u ∈ ({x₁, y₁, z₁} : VSet n) ∧ w ∈ ({x₁, y₁, z₁} : VSet n)
   · have hseg_det0 : ∀ p₁ p₂ : Pt,
      x ∈ segment ℝ p₁ p₂ → det2 p₁ p₂ x = 0 := by
      intro p₁ p₂ ⟨s1, s2, _, _, hsum, hpeq⟩; rw [← hpeq, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left, det2_self_right]; ring
     have huw_ne : u ≠ w := T.ne_of_adj huw; simp only [Finset.mem_insert, Finset.mem_singleton] at hboth; rcases hboth.1 with hu1 | hu1 | hu1 <;> rcases hboth.2 with hw1 | hw1 | hw1
     · exact huw_ne (hu1.trans hw1.symm)
     · subst hu1; subst hw1; have := hseg_det0 (pos u) (pos w) hxuw; linarith [hx_int1.1]
     · subst hu1; subst hw1; have := hseg_det0 (pos u) (pos w) hxuw; rw [det2_swap12] at this; linarith [hx_int1.2.2]
     · subst hu1; subst hw1; have := hseg_det0 (pos u) (pos w) hxuw; rw [det2_swap12] at this; linarith [hx_int1.1]
     · exact huw_ne (hu1.trans hw1.symm)
     · subst hu1; subst hw1; have := hseg_det0 (pos u) (pos w) hxuw; linarith [hx_int1.2.1]
     · subst hu1; subst hw1; have := hseg_det0 (pos u) (pos w) hxuw; linarith [hx_int1.2.2]
     · subst hu1; subst hw1; have := hseg_det0 (pos u) (pos w) hxuw; rw [det2_swap12] at this; linarith [hx_int1.2.1]
     · exact huw_ne (hu1.trans hw1.symm)
   · have hex_out : ∃ u' w' : Fin n, T.Adj u' w' ∧ x ∈ segment ℝ (pos u') (pos w') ∧
      u' ∉ ({x₁, y₁, z₁} : VSet n) := by
      by_cases hu_in : u ∈ ({x₁, y₁, z₁} : VSet n)
      · exact ⟨w, u, huw.symm, by rwa [segment_symm], fun hw_in => hboth ⟨hu_in, hw_in⟩⟩
      · exact ⟨u, w, huw, hxuw, hu_in⟩
     rcases hex_out with ⟨u', w', huw', hxuw', hu'_not⟩
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'_not; have hu'_not_tri1 : ¬ inTri (pos x₁) (pos y₁) (pos z₁) (pos u') :=
      he1.2.2.2.2 u' hu'_not.1 hu'_not.2.1 hu'_not.2.2
     obtain ⟨s, hs0, hs1, hy_tri1, hy_edge⟩ :=
      tri_exit_edge hx_int1 (fun h => hu'_not_tri1 (inIntTri_imp_inTri h))
     set y := (1 - s) • x + s • pos u'; have hs_lt1 : s < 1 := by
      rcases lt_or_eq_of_le hs1 with h | rfl
      · exact h
      · exfalso; apply hu'_not_tri1; simpa [y] using hy_tri1
     rcases hxuw' with ⟨α, β, hα, hβ, hαβ, hx_eq⟩
     have hα_lt1 : α < 1 := by
      rcases lt_or_eq_of_le (show α ≤ 1 by linarith) with h | rfl
      · exact h
      · exfalso; apply hu'_not_tri1
        have : x = pos u' := by rw [← hx_eq, show β = 0 by linarith]; simp
        rw [← this]; exact inIntTri_imp_inTri hx_int1
     have hβ_lt1 : β < 1 := by
      rcases lt_or_eq_of_le (show β ≤ 1 by linarith) with h | rfl
      · exact h
      · exfalso; have hx_w' : x = pos w' := by rw [← hx_eq, show α = 0 by linarith]; simp
        by_cases hw'_in : w' ∈ ({x₁, y₁, z₁} : VSet n)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_in
          rcases hw'_in with rfl | rfl | rfl
          · have := hx_int1.1; rw [hx_w', det2_self_left] at this; linarith
          · have := hx_int1.1; rw [hx_w', det2_self_right] at this; linarith
          · have := hx_int1.2.1; rw [hx_w', det2_self_right] at this; linarith
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'_in
          exact he1.2.2.2.2 w' hw'_in.1 hw'_in.2.1 hw'_in.2.2 (hx_w' ▸ inIntTri_imp_inTri hx_int1)
     have hy_uw' : y ∈ segment ℝ (pos u') (pos w') := by
      refine ⟨(1 - s) * α + s, (1 - s) * β, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      dsimp only [y]; rw [← hx_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]
      constructor <;> ring
     have hy_ne_u' : y ≠ pos u' := fun h => by
      have hβ_pos : 0 < β := by linarith
      have hsub : ((1 - s) * β) • (pos w' - pos u') = 0 := by
       have hdiff : y - pos u' = ((1 - s) * β) • (pos w' - pos u') := by
        dsimp only [y]; rw [← hx_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; have hα' : α = 1 - β := by linarith
        rw [hα']; constructor <;> ring
       rw [← hdiff, h, sub_self]
      have hpos : 0 < (1 - s) * β := mul_pos (by linarith) hβ_pos; have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hpos)); exact T.ne_of_adj huw' (hmax.1.1 heq).symm
     have hy_ne_w' : y ≠ pos w' := fun h => by
      have hsub : ((1 - s) * α + s) • (pos u' - pos w') = 0 := by
       have hdiff : y - pos w' = ((1 - s) * α + s) • (pos u' - pos w') := by
        dsimp only [y]; rw [← hx_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; have hβ' : β = 1 - α := by linarith
        rw [hβ']; constructor <;> ring
       rw [← hdiff, h, sub_self]
      have hpos : 0 < (1 - s) * α + s := by nlinarith
      have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hpos)); exact T.ne_of_adj huw' (hmax.1.1 heq)
     have hhit : ∀ p₁ p₂ : Fin n, T.Adj p₁ p₂ → p₁ ∈ ({x₁, y₁, z₁} : VSet n) →
      p₂ ∈ ({x₁, y₁, z₁} : VSet n) → y ∈ segment ℝ (pos p₁) (pos p₂) → False := by
      intro p₁ p₂ hp12 hp1 hp2 hyp; have hne_e : s(u', w') ≠ s(p₁, p₂) := by
       intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
       · simp only [Finset.mem_insert, Finset.mem_singleton] at hp1; rcases hp1 with rfl | rfl | rfl
         · exact hu'_not.1 rfl
         · exact hu'_not.2.1 rfl
         · exact hu'_not.2.2 rfl
       · simp only [Finset.mem_insert, Finset.mem_singleton] at hp2; rcases hp2 with rfl | rfl | rfl
         · exact hu'_not.1 rfl
         · exact hu'_not.2.1 rfl
         · exact hu'_not.2.2 rfl
      have hmem := hmax.1.2 u' w' p₁ p₂ huw' hp12 hne_e ⟨hy_uw', hyp⟩; rcases hmem with ⟨d, hd, hdy⟩
      rcases hd.1 with rfl | rfl
      · exact hy_ne_u' hdy.symm
      · exact hy_ne_w' hdy.symm
     rcases hy_edge with h | h | h
     · exact hhit x₁ y₁ he1.1 (by simp) (by simp) h
     · exact hhit y₁ z₁ he1.2.1 (by simp) (by simp) h
     · exact hhit z₁ x₁ he1.2.2.1 (by simp) (by simp) h
  rcases hx_edge with h | h | h
  · exact hseg_bad x₂ y₂ he2.1 h
  · exact hseg_bad y₂ z₂ he2.2.1 h
  · exact hseg_bad z₂ x₂ he2.2.2.1 h
 intro q ⟨hq1, hq2⟩
 by_cases hsub : ({a₁, b₁, c₁} : VSet n) ⊆ {a₂, b₂, c₂}
 · have hnot_sub : ¬ ({a₂, b₂, c₂} : VSet n) ⊆ {a₁, b₁, c₁} :=
    fun h => hne (Finset.Subset.antisymm hsub h)
   rw [Finset.not_subset] at hnot_sub; exact hdir h2 h1 hnot_sub q ⟨hq2, hq1⟩
 · rw [Finset.not_subset] at hsub; exact hdir h1 h2 hsub q ⟨hq1, hq2⟩
lemma emptyTri_left_unique {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {u v w₁ w₂ : Fin n} (h1 : IsEmptyTri T pos u v w₁) (h2 : IsEmptyTri T pos u v w₂) :
 w₁ = w₂ := by
 by_contra hne
 have huv : u ≠ v := T.ne_of_adj h1.1; have huw1 : u ≠ w₁ := (T.ne_of_adj h1.2.2.1).symm; have hvw1 : v ≠ w₁ := T.ne_of_adj h1.2.1; have huw2 : u ≠ w₂ := (T.ne_of_adj h2.2.2.1).symm
 have hvw2 : v ≠ w₂ := T.ne_of_adj h2.2.1; have hset_ne : ({u, v, w₁} : VSet n) ≠ {u, v, w₂} := by
  intro h; have hw1_in : w₁ ∈ ({u, v, w₂} : VSet n) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
  rcases hw1_in with rfl | rfl | rfl
  · exact huw1 rfl
  · exact hvw1 rfl
  · exact hne rfl
 set m : Pt := ((1 / 2 : ℝ)) • pos u + ((1 / 2 : ℝ)) • pos v; set dL : Pt := mkPt (-(ptY (pos v) - ptY (pos u))) (ptX (pos v) - ptX (pos u))
 have hnorm2 : 0 < (ptX (pos v) - ptX (pos u)) ^ 2 + (ptY (pos v) - ptY (pos u)) ^ 2 := by
  have hne_pt : pos u ≠ pos v := fun h => huv (hmax.1.1 h)
  have hxy : ptX (pos v) - ptX (pos u) ≠ 0 ∨ ptY (pos v) - ptY (pos u) ≠ 0 := by
   by_contra h; push Not at h
   apply hne_pt; rw [pt_eq_iff]; constructor <;> linarith
  rcases hxy with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (ptY (pos v) - ptY (pos u))]
  · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (ptX (pos v) - ptX (pos u))]
 have hopen_side : ∀ w : Fin n, 0 < det2 (pos u) (pos v) (pos w) →
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → inIntTri (pos u) (pos v) (pos w) (m + t • dL) := by
  intro w hw; have hcont1 : Continuous (fun t : ℝ => det2 (pos v) (pos w) (m + t • dL)) := (cDetR _ _).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hcont2 : Continuous (fun t : ℝ => det2 (pos w) (pos u) (m + t • dL)) := (cDetR _ _).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hval1 : 0 < det2 (pos v) (pos w) (m + (0 : ℝ) • dL) := by
   simp only [zero_smul, add_zero, m]; have : det2 (pos v) (pos w) ((1 / 2 : ℝ) • pos u + (1 / 2 : ℝ) • pos v) =
    (1 / 2 : ℝ) * det2 (pos u) (pos v) (pos w) := by
    unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
   linarith
  have hval2 : 0 < det2 (pos w) (pos u) (m + (0 : ℝ) • dL) := by
   simp only [zero_smul, add_zero, m]; have : det2 (pos w) (pos u) ((1 / 2 : ℝ) • pos u + (1 / 2 : ℝ) • pos v) =
    (1 / 2 : ℝ) * det2 (pos u) (pos v) (pos w) := by
    unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
   linarith
  obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont1) 0 hval1; obtain ⟨ε2, hε2, hb2⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont2) 0 hval2
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun t ht0 htε => ?_⟩
  have hdet_uv : det2 (pos u) (pos v) (m + t • dL) =
   t * ((ptX (pos v) - ptX (pos u)) ^ 2 + (ptY (pos v) - ptY (pos u)) ^ 2) := by
   unfold det2; simp only [m, dL, ptX_add, ptY_add, ptX_smul, ptY_smul, ptX_mkPt, ptY_mkPt]; ring
  have ht1 : t ∈ Metric.ball (0 : ℝ) ε1 := by
   rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact lt_of_lt_of_le htε (min_le_left _ _)
  have ht2 : t ∈ Metric.ball (0 : ℝ) ε2 := by
   rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact lt_of_lt_of_le htε (min_le_right _ _)
  exact ⟨by rw [hdet_uv]; exact mul_pos ht0 hnorm2, hb1 ht1, hb2 ht2⟩
 obtain ⟨ε1, hε1, heps1⟩ := hopen_side w₁ h1.2.2.2.1; obtain ⟨ε2, hε2, heps2⟩ := hopen_side w₂ h2.2.2.2.1; set t := min ε1 ε2 / 2; have ht_def : t = min ε1 ε2 / 2 := rfl; have ht0 : 0 < t := by positivity
 exact emptyTri_int_disjoint hmax h1 h2 hset_ne (m + t • dL)
  ⟨heps1 t ht0 (by linarith [min_le_left ε1 ε2]), heps2 t ht0 (by linarith [min_le_right ε1 ε2])⟩
lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
 ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
 obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f; have hinf : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha; have hnext : ∀ n : ℕ, ∃ m > n, f m = a := fun n => by
  obtain ⟨m, hm, hnot⟩ := (hinf.sdiff (Set.finite_le_nat n)).nonempty; exact ⟨m, by simp only [Set.mem_ofPred_eq, not_le] at hnot; omega, hm⟩
 choose g hg_gt hg_eq using hnext
 let φ : ℕ → ℕ := Nat.rec (Classical.choose hinf.nonempty) (fun _ prev => g prev); have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k => hg_gt (φ k)
 have hφ_eq : ∀ k, f (φ k) = a := fun k => by
  cases k with
  | zero => exact Classical.choose_spec hinf.nonempty
  | succ k => exact hg_eq (φ k)
 exact ⟨a, φ, hφ_strict, hφ_eq⟩
def GoodApex {n : ℕ} (T : SimpleGraph (Fin n)) (pos : Fin n → Pt)
 (u v : Fin n) (q : Pt) : Prop :=
 0 < det2 (pos u) (pos v) q ∧
 (∀ w : Fin n, ¬ inIntTri (pos u) (pos v) q (pos w)) ∧
 (∀ a b : Fin n, T.Adj a b → ∀ p ∈ segment ℝ (pos a) (pos b), ¬ inIntTri (pos u) (pos v) q p)
lemma isEmptyTri_of_goodApex {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {u v w : Fin n} (huv : T.Adj u v) (hgood : GoodApex T pos u v (pos w)) :
 IsEmptyTri T pos u v w := by
 have huw_ne : u ≠ w := fun h => by subst h; have := hgood.1; rw [det2_self_left] at this; linarith
 have hvw_ne : v ≠ w := fun h => by subst h; have := hgood.1; rw [det2_self_right] at this; linarith
 have huv_ne : u ≠ v := T.ne_of_adj huv; have hadj_side : ∀ x y : Fin n, (x = u ∧ y = v) ∨ (x = v ∧ y = u) → T.Adj x w := by
  intro x y hxy; have hxw_ne : x ≠ w := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  by_contra hnot
  obtain ⟨a, b, hab, hax, haw, hbx, hbw, ⟨p, hp_xw, hp_ab⟩⟩ := hmax.2.2 x w hxw_ne hnot; have hdet_gp : ∀ r : Fin n, r ≠ x → r ≠ w → det2 (pos x) (pos w) (pos r) ≠ 0 :=
   fun r h1 h2 => hmax.2.1 x w r hxw_ne h1.symm h2.symm
  rcases hp_xw with ⟨s1, s2, hs1, hs2, hsum_s, hp_eq_s⟩
  have hs1_pos : 0 < s1 := by
   rcases lt_or_eq_of_le hs1 with h | rfl
   · exact h
   · exfalso; have hp_w : p = pos w := by rw [← hp_eq_s, show s2 = 1 by linarith]; simp
     rcases hp_ab with ⟨t1, t2, _, _, ht, hp_ab_eq⟩
     have : det2 (pos a) (pos b) (pos w) = 0 := by
      rw [← hp_w, ← hp_ab_eq, show t1 = 1 - t2 by linarith, det2_combo_right, det2_self_left, det2_self_right]; ring
     exact hmax.2.1 a b w (T.ne_of_adj hab) haw hbw this
  have hs2_pos : 0 < s2 := by
   rcases lt_or_eq_of_le hs2 with h | rfl
   · exact h
   · exfalso; have hp_x : p = pos x := by rw [← hp_eq_s, show s1 = 1 by linarith]; simp
     rcases hp_ab with ⟨t1, t2, _, _, ht, hp_ab_eq⟩
     have : det2 (pos a) (pos b) (pos x) = 0 := by
      rw [← hp_x, ← hp_ab_eq, show t1 = 1 - t2 by linarith, det2_combo_right, det2_self_left, det2_self_right]; ring
     exact hmax.2.1 a b x (T.ne_of_adj hab) hax hbx this
  have hp_det_ab : det2 (pos x) (pos w) p = 0 := by
   rw [← hp_eq_s, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left, det2_self_right]; ring
  rcases hp_ab with ⟨t1, t2, ht1, ht2, hsum_t, hp_eq_t⟩
  have ht1_pos : 0 < t1 := by
   rcases lt_or_eq_of_le ht1 with h | rfl
   · exact h
   · exfalso; have hp_b : p = pos b := by rw [← hp_eq_t, show t2 = 1 by linarith]; simp
     rw [hp_b] at hp_det_ab; exact hdet_gp b hbx hbw hp_det_ab
  have ht2_pos : 0 < t2 := by
   rcases lt_or_eq_of_le ht2 with h | rfl
   · exact h
   · exfalso; have hp_a : p = pos a := by rw [← hp_eq_t, show t1 = 1 by linarith]; simp
     rw [hp_a] at hp_det_ab; exact hdet_gp a hax haw hp_det_ab
  have hcombo_zero : t1 * det2 (pos x) (pos w) (pos a) + t2 * det2 (pos x) (pos w) (pos b) = 0 := by
   have ht1_eq : t1 = 1 - t2 := by linarith
   have := hp_det_ab; rw [← hp_eq_t, ht1_eq, det2_combo_right] at this; rw [ht1_eq]; exact this
  have ha_ne : det2 (pos x) (pos w) (pos a) ≠ 0 := hdet_gp a hax haw; rcases hxy with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
  · subst hxu; subst hyv; have hex_side : ∃ e ∈ ({a, b} : Set (Fin n)), 0 < det2 (pos w) (pos x) (pos e) ∧
     ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) • p + ε • pos e ∈ segment ℝ (pos a) (pos b) := by
     by_cases ha_neg : det2 (pos x) (pos w) (pos a) < 0
     · refine ⟨a, by simp, by rw [det2_swap12]; linarith, fun ε hε0 hε1 => ?_⟩
       refine ⟨(1 - ε) * t1 + ε, (1 - ε) * t2, by nlinarith, by nlinarith, by nlinarith, ?_⟩
       rw [← hp_eq_t, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
     · have hb_neg : det2 (pos x) (pos w) (pos b) < 0 := by
        have ha_pos : 0 < det2 (pos x) (pos w) (pos a) := lt_of_le_of_ne (not_lt.mp ha_neg) ha_ne.symm; nlinarith
       refine ⟨b, by simp, by rw [det2_swap12]; linarith, fun ε hε0 hε1 => ?_⟩
       refine ⟨(1 - ε) * t1, (1 - ε) * t2 + ε, by nlinarith, by nlinarith, by nlinarith, ?_⟩
       rw [← hp_eq_t, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
    rcases hex_side with ⟨e, _, he_pos, he_seg⟩
    have hp_d1 : 0 < det2 (pos x) (pos y) p := by
     rw [← hp_eq_s, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left]; nlinarith [hgood.1]
    have hp_d2 : 0 < det2 (pos y) (pos w) p := by
     have hcyc : det2 (pos y) (pos w) (pos x) = det2 (pos x) (pos y) (pos w) := by unfold det2; ring
     rw [← hp_eq_s, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_right, hcyc]; nlinarith [hgood.1]
    have hcont1 : Continuous (fun ε : ℝ => det2 (pos x) (pos y) ((1 - ε) • p + ε • pos e)) := cDetSeg _ _ _ _
    have hcont2 : Continuous (fun ε : ℝ => det2 (pos y) (pos w) ((1 - ε) • p + ε • pos e)) := cDetSeg _ _ _ _
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont1) 0 (by simpa using hp_d1); obtain ⟨δ2, hδ2, hb2⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont2) 0 (by simpa using hp_d2)
    set ε := min 1 (min δ1 δ2) / 2; have hε_def : ε = min 1 (min δ1 δ2) / 2 := rfl; have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by linarith [min_le_left 1 (min δ1 δ2)]
    have hpe_int : inIntTri (pos x) (pos y) (pos w) ((1 - ε) • p + ε • pos e) := by
     refine ⟨hb1 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using lt_of_lt_of_le (show ε < min 1 (min δ1 δ2) by linarith) (le_trans (min_le_right _ _) (min_le_left _ _))),
      hb2 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using lt_of_lt_of_le (show ε < min 1 (min δ1 δ2) by linarith) (le_trans (min_le_right _ _) (min_le_right _ _))), ?_⟩
     have hp_det_wx : det2 (pos w) (pos x) p = 0 := by rw [det2_swap12, hp_det_ab, neg_zero]
     rw [det2_combo_right, hp_det_wx, mul_zero, zero_add]; exact mul_pos hε0 he_pos
    exact hgood.2.2 a b hab _ (he_seg ε hε0 hε1) hpe_int
  · subst hxv; subst hyu; have hex_side : ∃ e ∈ ({a, b} : Set (Fin n)), 0 < det2 (pos x) (pos w) (pos e) ∧
     ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) • p + ε • pos e ∈ segment ℝ (pos a) (pos b) := by
     by_cases ha_pos : 0 < det2 (pos x) (pos w) (pos a)
     · refine ⟨a, by simp, ha_pos, fun ε hε0 hε1 => ?_⟩
       refine ⟨(1 - ε) * t1 + ε, (1 - ε) * t2, by nlinarith, by nlinarith, by nlinarith, ?_⟩
       rw [← hp_eq_t, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
     · have hb_pos : 0 < det2 (pos x) (pos w) (pos b) := by
        have ha_neg : det2 (pos x) (pos w) (pos a) < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha_ne; nlinarith
       refine ⟨b, by simp, hb_pos, fun ε hε0 hε1 => ?_⟩
       refine ⟨(1 - ε) * t1, (1 - ε) * t2 + ε, by nlinarith, by nlinarith, by nlinarith, ?_⟩
       rw [← hp_eq_t, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
    rcases hex_side with ⟨e, _, he_pos, he_seg⟩
    have hp_d1 : 0 < det2 (pos y) (pos x) p := by
     rw [← hp_eq_s, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_right]; nlinarith [hgood.1]
    have hp_d3 : 0 < det2 (pos w) (pos y) p := by
     have hcyc : det2 (pos w) (pos y) (pos x) = det2 (pos y) (pos x) (pos w) := by unfold det2; ring
     rw [← hp_eq_s, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left, hcyc]; nlinarith [hgood.1]
    have hcont1 : Continuous (fun ε : ℝ => det2 (pos y) (pos x) ((1 - ε) • p + ε • pos e)) := cDetSeg _ _ _ _
    have hcont3 : Continuous (fun ε : ℝ => det2 (pos w) (pos y) ((1 - ε) • p + ε • pos e)) := cDetSeg _ _ _ _
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont1) 0 (by simpa using hp_d1); obtain ⟨δ3, hδ3, hb3⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont3) 0 (by simpa using hp_d3)
    set ε := min 1 (min δ1 δ3) / 2; have hε_def : ε = min 1 (min δ1 δ3) / 2 := rfl; have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by linarith [min_le_left 1 (min δ1 δ3)]
    have hpe_int : inIntTri (pos y) (pos x) (pos w) ((1 - ε) • p + ε • pos e) := by
     refine ⟨hb1 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using lt_of_lt_of_le (show ε < min 1 (min δ1 δ3) by linarith) (le_trans (min_le_right _ _) (min_le_left _ _))), ?_,
      hb3 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using lt_of_lt_of_le (show ε < min 1 (min δ1 δ3) by linarith) (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
     rw [det2_combo_right, hp_det_ab, mul_zero, zero_add]; exact mul_pos hε0 he_pos
    exact hgood.2.2 a b hab _ (he_seg ε hε0 hε1) hpe_int
 refine ⟨huv, hadj_side v u (Or.inr ⟨rfl, rfl⟩), (hadj_side u v (Or.inl ⟨rfl, rfl⟩)).symm, hgood.1, ?_⟩
 intro x hxu hxv hxw htri; have h1 : 0 < det2 (pos u) (pos v) (pos x) := lt_of_le_of_ne htri.1 (hmax.2.1 u v x huv_ne hxu.symm hxv.symm).symm
 have h2 : 0 < det2 (pos v) (pos w) (pos x) := lt_of_le_of_ne htri.2.1 (hmax.2.1 v w x hvw_ne hxv.symm hxw.symm).symm
 have h3 : 0 < det2 (pos w) (pos u) (pos x) := lt_of_le_of_ne htri.2.2 (hmax.2.1 w u x huw_ne.symm hxw.symm hxu.symm).symm; exact hgood.2.1 x ⟨h1, h2, h3⟩
lemma goodApex_of_tendsto {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} {u v : Fin n}
 {qs : ℕ → Pt} {q : Pt}
 (htend : Filter.Tendsto qs Filter.atTop (nhds q))
 (hgood : ∀ k, GoodApex T pos u v (qs k))
 (hdet : 0 < det2 (pos u) (pos v) q) :
 GoodApex T pos u v q := by
 have hnot_int : ∀ p : Pt,
  (∀ k, ¬ inIntTri (pos u) (pos v) (qs k) p) → ¬ inIntTri (pos u) (pos v) q p := by
  intro p hall hint; have hcont1 : Continuous (fun r => det2 (pos v) r p) := cDetM _ _
  have hcont2 : Continuous (fun r => det2 r (pos u) p) := cDetL _ _
  have hev1 : ∀ᶠ k in Filter.atTop, 0 < det2 (pos v) (qs k) p :=
   (hcont1.tendsto q |>.comp htend).eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hint.2.1)
  have hev2 : ∀ᶠ k in Filter.atTop, 0 < det2 (qs k) (pos u) p :=
   (hcont2.tendsto q |>.comp htend).eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hint.2.2)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists; exact hall k ⟨hint.1, hk1, hk2⟩
 exact ⟨hdet, fun w => hnot_int (pos w) (fun k => (hgood k).2.1 w),
  fun a b hab p hp => hnot_int p (fun k => (hgood k).2.2 a b hab p hp)⟩
lemma goodApex_limit_dichotomy {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {u v : Fin n} (huv : T.Adj u v)
 {q : Pt} {qs : ℕ → Pt}
 (hq_good : GoodApex T pos u v q)
 (htend : Filter.Tendsto qs Filter.atTop (nhds q))
 (hbad : ∀ k, ¬ GoodApex T pos u v (qs k))
 (hpos_k : ∀ k, 0 < det2 (pos u) (pos v) (qs k)) :
 (∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ inTri (pos u) (pos v) q (pos w)) ∨
 (∃ a b : Fin n, T.Adj a b ∧ q ∈ segment ℝ (pos a) (pos b) ∧
  q ≠ pos a ∧ q ≠ pos b ∧
  0 ≤ det2 (pos a) (pos b) (pos u) * det2 (pos a) (pos b) (pos v) ∧
  ∃ k, ∃ p ∈ segment ℝ (pos a) (pos b), inIntTri (pos u) (pos v) (qs k) p) := by
 by_cases hvtx : ∀ N : ℕ, ∃ k ≥ N, ∃ w : Fin n, inIntTri (pos u) (pos v) (qs k) (pos w)
 ·
  left
  choose idx hidx_ge wfun hwfun using hvtx
  obtain ⟨w, φ, hφ_strict, hφ_eq⟩ := exists_strictMono_const_of_finite wfun; have hsub_tend : Filter.Tendsto (fun m => qs (idx (φ m))) Filter.atTop (nhds q) :=
   htend.comp (Filter.tendsto_atTop_mono (fun m => hidx_ge (φ m)) hφ_strict.tendsto_atTop)
  have htri : inTri (pos u) (pos v) q (pos w) := by
   have hw_int : ∀ m, inIntTri (pos u) (pos v) (qs (idx (φ m))) (pos w) := fun m => by
    rw [← hφ_eq m]; exact hwfun (φ m)
   have h1 : 0 ≤ det2 (pos u) (pos v) (pos w) := le_of_lt (hw_int 0).1; have hcont2 : Continuous (fun r => det2 (pos v) r (pos w)) := cDetM _ _
   have hcont3 : Continuous (fun r => det2 r (pos u) (pos w)) := cDetL _ _
   have h2 : 0 ≤ det2 (pos v) q (pos w) :=
    ge_of_tendsto (hcont2.tendsto q |>.comp hsub_tend) (Filter.Eventually.of_forall fun m => le_of_lt (hw_int m).2.1)
   have h3 : 0 ≤ det2 q (pos u) (pos w) :=
    ge_of_tendsto (hcont3.tendsto q |>.comp hsub_tend) (Filter.Eventually.of_forall fun m => le_of_lt (hw_int m).2.2)
   exact ⟨h1, h2, h3⟩
  have hwu : w ≠ u := fun h => by
   have hw0 := (hwfun (φ 0)).1; rw [hφ_eq 0, h, det2_self_left] at hw0; linarith
  have hwv : w ≠ v := fun h => by
   have hw0 := (hwfun (φ 0)).1; rw [hφ_eq 0, h, det2_self_right] at hw0; linarith
  exact ⟨w, hwu, hwv, htri⟩
 ·
  push Not at hvtx; rcases hvtx with ⟨N, hN⟩
  have hedge : ∀ k : ℕ, ∃ ab : Fin n × Fin n, T.Adj ab.1 ab.2 ∧
   ∃ t ∈ Set.Icc (0 : ℝ) 1,
    inIntTri (pos u) (pos v) (qs (k + N)) ((1 - t) • pos ab.1 + t • pos ab.2) := by
   intro k; have hnb := hbad (k + N); unfold GoodApex at hnb; push Not at hnb; obtain ⟨a, b, hab, p, hp, hp_int⟩ := hnb (hpos_k (k + N)) (hN (k + N) (Nat.le_add_left N k)); rcases hp with ⟨t1, t2, ht1, ht2, ht_sum, hp_eq⟩
   refine ⟨(a, b), hab, t2, ⟨ht2, by linarith⟩, ?_⟩
   rwa [show 1 - t2 = t1 by linarith, hp_eq]
  choose abfun hab_adj tfun htfun_icc htfun_int using hedge
  obtain ⟨⟨a, b⟩, φ, hφ_strict, hφ_eq⟩ := exists_strictMono_const_of_finite abfun; have hab : T.Adj a b := by simpa [hφ_eq 0] using hab_adj (φ 0)
  have htfun_mem : ∀ m, tfun (φ m) ∈ Set.Icc (0 : ℝ) 1 := fun m => htfun_icc (φ m)
  obtain ⟨t₀, ht₀_icc, ψ, hψ_strict, hψ_tend⟩ := isCompact_Icc.tendsto_subseq htfun_mem; let kseq : ℕ → ℕ := fun m => φ (ψ m) + N
  have hkseq_tend : Filter.Tendsto (fun m => qs (kseq m)) Filter.atTop (nhds q) :=
   htend.comp (Filter.tendsto_atTop_mono (fun m => Nat.le_add_right _ N) (hφ_strict.comp hψ_strict).tendsto_atTop)
  let pseq : ℕ → Pt := fun m =>
   (1 - tfun (φ (ψ m))) • pos a + (tfun (φ (ψ m))) • pos b
  set p₀ : Pt := (1 - t₀) • pos a + t₀ • pos b; have hp_tend : Filter.Tendsto pseq Filter.atTop (nhds p₀) := by
   have h1 : Filter.Tendsto (fun m => (1 - tfun (φ (ψ m))) • pos a) Filter.atTop (nhds ((1 - t₀) • pos a)) :=
    (tendsto_const_nhds.sub hψ_tend).smul_const (pos a)
   have h2 : Filter.Tendsto (fun m => (tfun (φ (ψ m))) • pos b) Filter.atTop (nhds (t₀ • pos b)) :=
    hψ_tend.smul_const (pos b)
   exact h1.add h2
  have hp_int : ∀ m, inIntTri (pos u) (pos v) (qs (kseq m)) (pseq m) := fun m => by
   have h := htfun_int (φ (ψ m)); have heq := hφ_eq (ψ m); have h1 : (abfun (φ (ψ m))).1 = a := congrArg Prod.fst heq; have h2 : (abfun (φ (ψ m))).2 = b := congrArg Prod.snd heq; simpa [pseq, kseq, h1, h2] using h
  have hp₀_seg : p₀ ∈ segment ℝ (pos a) (pos b) :=
   ⟨1 - t₀, t₀, by linarith [ht₀_icc.2], ht₀_icc.1, by ring, rfl⟩
  have hp₀_tri : inTri (pos u) (pos v) q p₀ := by
   have h1 : 0 ≤ det2 (pos u) (pos v) p₀ :=
    ge_of_tendsto ((cDetR (pos u) (pos v)).tendsto p₀ |>.comp hp_tend)
     (Filter.Eventually.of_forall fun m => le_of_lt (hp_int m).1)
   have h2 : 0 ≤ det2 (pos v) q p₀ := by
    have hcont : Continuous (fun rp : Pt × Pt => det2 (pos v) rp.1 rp.2) := cDetMR _
    exact ge_of_tendsto (hcont.tendsto (q, p₀) |>.comp (hkseq_tend.prodMk_nhds hp_tend))
     (Filter.Eventually.of_forall fun m => le_of_lt (hp_int m).2.1)
   have h3 : 0 ≤ det2 q (pos u) p₀ := by
    have hcont : Continuous (fun rp : Pt × Pt => det2 rp.1 (pos u) rp.2) := cDetLR _
    exact ge_of_tendsto (hcont.tendsto (q, p₀) |>.comp (hkseq_tend.prodMk_nhds hp_tend))
     (Filter.Eventually.of_forall fun m => le_of_lt (hp_int m).2.2)
   exact ⟨h1, h2, h3⟩
  by_cases ha_in : a ≠ u ∧ a ≠ v ∧ inTri (pos u) (pos v) q (pos a)
  · exact Or.inl ⟨a, ha_in⟩
  by_cases hb_in : b ≠ u ∧ b ≠ v ∧ inTri (pos u) (pos v) q (pos b)
  · exact Or.inl ⟨b, hb_in⟩
  have hne_uv : s(a, b) ≠ s(u, v) := by
   intro h; have h0 : det2 (pos u) (pos v) (pseq 0) = 0 := by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [pseq]; rw [det2_combo_right, det2_self_left, det2_self_right]; ring
    · dsimp only [pseq]; rw [det2_combo_right, det2_self_right, det2_self_left]; ring
   linarith [(hp_int 0).1]
  have hray_u : ∀ y : Fin n, T.Adj u y → y ≠ u → y ≠ v →
   0 < det2 (pos u) (pos v) (pos y) → det2 q (pos u) (pos y) = 0 →
   (∃ k, ∃ p ∈ segment ℝ (pos u) (pos y), inIntTri (pos u) (pos v) (qs k) p) →
   (∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ inTri (pos u) (pos v) q (pos w)) ∨
   (∃ a' b' : Fin n, T.Adj a' b' ∧ q ∈ segment ℝ (pos a') (pos b') ∧
    q ≠ pos a' ∧ q ≠ pos b' ∧
    0 ≤ det2 (pos a') (pos b') (pos u) * det2 (pos a') (pos b') (pos v) ∧
    ∃ k, ∃ p ∈ segment ℝ (pos a') (pos b'), inIntTri (pos u) (pos v) (qs k) p) := by
   intro y hxy hyu hyv hy_uv hy_qu hex_k; have hdet_vy : det2 (pos v) q (pos y) = det2 (pos u) (pos v) q - det2 (pos u) (pos v) (pos y) := by
    have := det2_barycentric_sum (pos u) (pos v) q (pos y); linarith
   by_cases hle : det2 (pos u) (pos v) (pos y) ≤ det2 (pos u) (pos v) q
   · exact Or.inl ⟨y, hyu, hyv, le_of_lt hy_uv, by linarith, by linarith⟩
   · push Not at hle; right; set c : ℝ := det2 (pos u) (pos v) q / det2 (pos u) (pos v) (pos y); have hc0 : 0 < c := div_pos hq_good.1 hy_uv; have hc1 : c < 1 := (div_lt_one hy_uv).mpr hle
     have hq_eq : (1 - c) • pos u + c • pos y = q := by
      have hv := det2_barycentric_vec (pos u) (pos v) (pos y) q; have hby : det2 (pos y) (pos u) q = 0 := by unfold det2 at hy_qu ⊢; linarith
      have hvy : det2 (pos v) (pos y) q = det2 (pos u) (pos v) (pos y) - det2 (pos u) (pos v) q := by
       have := det2_barycentric_sum (pos u) (pos v) (pos y) q; linarith
      rw [hby, zero_smul, add_zero, hvy] at hv; have hy_ne : det2 (pos u) (pos v) (pos y) ≠ 0 := ne_of_gt hy_uv; rw [pt_eq_iff]; have hx' := congrArg ptX hv; have hy' := congrArg ptY hv
      simp only [c, ptX_smul, ptY_smul, ptX_add, ptY_add] at hx' hy' ⊢
      constructor <;> field_simp [hy_ne] <;> linarith
     refine ⟨u, y, hxy, ⟨1 - c, c, by linarith, le_of_lt hc0, by ring, hq_eq⟩, ?_, ?_, ?_, hex_k⟩
     · intro h; have := hq_good.1; rw [h, det2_self_left] at this; linarith
     · intro h; rw [h] at hle; linarith
     · rw [det2_self_left, zero_mul]
  have hray_v : ∀ y : Fin n, T.Adj v y → y ≠ u → y ≠ v →
   0 < det2 (pos u) (pos v) (pos y) → det2 (pos v) q (pos y) = 0 →
   (∃ k, ∃ p ∈ segment ℝ (pos v) (pos y), inIntTri (pos u) (pos v) (qs k) p) →
   (∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ inTri (pos u) (pos v) q (pos w)) ∨
   (∃ a' b' : Fin n, T.Adj a' b' ∧ q ∈ segment ℝ (pos a') (pos b') ∧
    q ≠ pos a' ∧ q ≠ pos b' ∧
    0 ≤ det2 (pos a') (pos b') (pos u) * det2 (pos a') (pos b') (pos v) ∧
    ∃ k, ∃ p ∈ segment ℝ (pos a') (pos b'), inIntTri (pos u) (pos v) (qs k) p) := by
   intro y hxy hyu hyv hy_uv hy_vq hex_k; have hdet_uy : det2 q (pos u) (pos y) = det2 (pos u) (pos v) q - det2 (pos u) (pos v) (pos y) := by
    have := det2_barycentric_sum (pos u) (pos v) q (pos y); linarith
   by_cases hle : det2 (pos u) (pos v) (pos y) ≤ det2 (pos u) (pos v) q
   · exact Or.inl ⟨y, hyu, hyv, le_of_lt hy_uv, by linarith, by linarith⟩
   · push Not at hle; right; set c : ℝ := det2 (pos u) (pos v) q / det2 (pos u) (pos v) (pos y); have hc0 : 0 < c := div_pos hq_good.1 hy_uv; have hc1 : c < 1 := (div_lt_one hy_uv).mpr hle
     have hq_eq : (1 - c) • pos v + c • pos y = q := by
      have hv := det2_barycentric_vec (pos u) (pos v) (pos y) q; have hvy : det2 (pos v) (pos y) q = 0 := by unfold det2 at hy_vq ⊢; linarith
      have huy : det2 (pos y) (pos u) q = det2 (pos u) (pos v) (pos y) - det2 (pos u) (pos v) q := by
       have := det2_barycentric_sum (pos u) (pos v) (pos y) q; linarith
      rw [hvy, zero_smul, zero_add, huy] at hv; have hy_ne : det2 (pos u) (pos v) (pos y) ≠ 0 := ne_of_gt hy_uv; rw [pt_eq_iff]; have hx' := congrArg ptX hv; have hy' := congrArg ptY hv
      simp only [c, ptX_smul, ptY_smul, ptX_add, ptY_add] at hx' hy' ⊢
      constructor <;> field_simp [hy_ne] <;> linarith
     refine ⟨v, y, hxy, ⟨1 - c, c, by linarith, le_of_lt hc0, by ring, hq_eq⟩, ?_, ?_, ?_, hex_k⟩
     · intro h; have := hq_good.1; rw [h, det2_self_right] at this; linarith
     · intro h; rw [h] at hle; linarith
     · rw [det2_self_left, mul_zero]
  have hex_k_ab : ∃ k, ∃ p ∈ segment ℝ (pos a) (pos b), inIntTri (pos u) (pos v) (qs k) p :=
   ⟨kseq 0, pseq 0, ⟨1 - tfun (φ (ψ 0)), tfun (φ (ψ 0)),
    by linarith [(htfun_icc (φ (ψ 0))).2], (htfun_icc (φ (ψ 0))).1, by ring, rfl⟩, hp_int 0⟩
  have hex_k_ba : ∃ k, ∃ p ∈ segment ℝ (pos b) (pos a), inIntTri (pos u) (pos v) (qs k) p := by
   rcases hex_k_ab with ⟨k, p, hp, hint⟩
   exact ⟨k, p, by rwa [segment_symm], hint⟩
  have hcase_p0_u : ∀ y : Fin n, T.Adj u y → s(u, y) ≠ s(u, v) →
   (∀ m, ∃ t ∈ Set.Icc (0 : ℝ) 1, inIntTri (pos u) (pos v) (qs (kseq m)) ((1 - t) • pos u + t • pos y)) →
   (∃ k, ∃ p ∈ segment ℝ (pos u) (pos y), inIntTri (pos u) (pos v) (qs k) p) →
   (∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ inTri (pos u) (pos v) q (pos w)) ∨
   (∃ a' b' : Fin n, T.Adj a' b' ∧ q ∈ segment ℝ (pos a') (pos b') ∧
    q ≠ pos a' ∧ q ≠ pos b' ∧
    0 ≤ det2 (pos a') (pos b') (pos u) * det2 (pos a') (pos b') (pos v) ∧
    ∃ k, ∃ p ∈ segment ℝ (pos a') (pos b'), inIntTri (pos u) (pos v) (qs k) p) := by
   intro y hxy hne' hseq hexk; have hyv : y ≠ v := fun h => by subst h; exact hne' rfl
   have hyu : y ≠ u := (T.ne_of_adj hxy).symm; have hy_uv : 0 < det2 (pos u) (pos v) (pos y) := by
    obtain ⟨t, ht, hint⟩ := hseq 0; have h1 := hint.1; rw [det2_combo_right, det2_self_left, mul_zero, zero_add] at h1; have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h, zero_mul] at h1; linarith)
    exact pos_of_mul_pos_right h1 (le_of_lt ht0)
   have hy_qu : 0 ≤ det2 q (pos u) (pos y) := by
    have hpos_m : ∀ m, 0 < det2 (qs (kseq m)) (pos u) (pos y) := fun m => by
     obtain ⟨t, ht, hint⟩ := hseq m; have h1 := hint.2.2; rw [det2_combo_right, det2_self_right, mul_zero, zero_add] at h1; have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h, zero_mul] at h1; linarith)
     exact pos_of_mul_pos_right h1 (le_of_lt ht0)
    have hcont : Continuous (fun r => det2 r (pos u) (pos y)) := cDetL _ _
    exact ge_of_tendsto (hcont.tendsto q |>.comp hkseq_tend) (Filter.Eventually.of_forall fun m => le_of_lt (hpos_m m))
   rcases lt_or_eq_of_le hy_qu with hy_qu_pos | hy_qu_zero
   · exfalso; have hcont : Continuous (fun ε : ℝ => det2 (pos v) q ((1 - ε) • pos u + ε • pos y)) := cDetSeg _ _ _ _
     have h0 : 0 < det2 (pos v) q ((1 - (0 : ℝ)) • pos u + (0 : ℝ) • pos y) := by
      simp only [sub_zero, one_smul, zero_smul, add_zero]; have : det2 (pos v) q (pos u) = det2 (pos u) (pos v) q := by unfold det2; ring
      rw [this]; exact hq_good.1
     obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) 0 h0; set ε := min 1 δ / 2; have hε_def : ε = min 1 δ / 2 := rfl; have hε0 : 0 < ε := by positivity
     have hε1 : ε ≤ 1 := by linarith [min_le_left 1 δ]
     exact hq_good.2.2 u y hxy _ ⟨1 - ε, ε, by linarith, le_of_lt hε0, by ring, rfl⟩
      ⟨by rw [det2_combo_right, det2_self_left, mul_zero, zero_add]; exact mul_pos hε0 hy_uv,
       hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using
        lt_of_lt_of_le (show ε < min 1 δ by linarith) (min_le_right _ _)),
       by rw [det2_combo_right, det2_self_right, mul_zero, zero_add]; exact mul_pos hε0 hy_qu_pos⟩
   · exact hray_u y hxy hyu hyv hy_uv hy_qu_zero.symm hexk
  have hcase_p0_v : ∀ y : Fin n, T.Adj v y → s(v, y) ≠ s(u, v) →
   (∀ m, ∃ t ∈ Set.Icc (0 : ℝ) 1, inIntTri (pos u) (pos v) (qs (kseq m)) ((1 - t) • pos v + t • pos y)) →
   (∃ k, ∃ p ∈ segment ℝ (pos v) (pos y), inIntTri (pos u) (pos v) (qs k) p) →
   (∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ inTri (pos u) (pos v) q (pos w)) ∨
   (∃ a' b' : Fin n, T.Adj a' b' ∧ q ∈ segment ℝ (pos a') (pos b') ∧
    q ≠ pos a' ∧ q ≠ pos b' ∧
    0 ≤ det2 (pos a') (pos b') (pos u) * det2 (pos a') (pos b') (pos v) ∧
    ∃ k, ∃ p ∈ segment ℝ (pos a') (pos b'), inIntTri (pos u) (pos v) (qs k) p) := by
   intro y hxy hne' hseq hexk; have hyu : y ≠ u := fun h => by subst h; exact hne' Sym2.eq_swap
   have hyv : y ≠ v := (T.ne_of_adj hxy).symm; have hy_uv : 0 < det2 (pos u) (pos v) (pos y) := by
    obtain ⟨t, ht, hint⟩ := hseq 0; have h1 := hint.1; rw [det2_combo_right, det2_self_right, mul_zero, zero_add] at h1; have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h, zero_mul] at h1; linarith)
    exact pos_of_mul_pos_right h1 (le_of_lt ht0)
   have hy_vq : 0 ≤ det2 (pos v) q (pos y) := by
    have hpos_m : ∀ m, 0 < det2 (pos v) (qs (kseq m)) (pos y) := fun m => by
     obtain ⟨t, ht, hint⟩ := hseq m; have h1 := hint.2.1; rw [det2_combo_right, det2_self_left, mul_zero, zero_add] at h1; have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h, zero_mul] at h1; linarith)
     exact pos_of_mul_pos_right h1 (le_of_lt ht0)
    have hcont : Continuous (fun r => det2 (pos v) r (pos y)) := cDetM _ _
    exact ge_of_tendsto (hcont.tendsto q |>.comp hkseq_tend) (Filter.Eventually.of_forall fun m => le_of_lt (hpos_m m))
   rcases lt_or_eq_of_le hy_vq with hy_vq_pos | hy_vq_zero
   · exfalso; have hcont : Continuous (fun ε : ℝ => det2 q (pos u) ((1 - ε) • pos v + ε • pos y)) := cDetSeg _ _ _ _
     have h0 : 0 < det2 q (pos u) ((1 - (0 : ℝ)) • pos v + (0 : ℝ) • pos y) := by
      simp only [sub_zero, one_smul, zero_smul, add_zero]; have : det2 q (pos u) (pos v) = det2 (pos u) (pos v) q := by unfold det2; ring
      rw [this]; exact hq_good.1
     obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) 0 h0; set ε := min 1 δ / 2; have hε_def : ε = min 1 δ / 2 := rfl; have hε0 : 0 < ε := by positivity
     have hε1 : ε ≤ 1 := by linarith [min_le_left 1 δ]
     exact hq_good.2.2 v y hxy _ ⟨1 - ε, ε, by linarith, le_of_lt hε0, by ring, rfl⟩
      ⟨by rw [det2_combo_right, det2_self_right, mul_zero, zero_add]; exact mul_pos hε0 hy_uv,
       by rw [det2_combo_right, det2_self_left, mul_zero, zero_add]; exact mul_pos hε0 hy_vq_pos,
       hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using
        lt_of_lt_of_le (show ε < min 1 δ by linarith) (min_le_right _ _))⟩
   · exact hray_v y hxy hyu hyv hy_uv hy_vq_zero.symm hexk
  have hseq_ab : ∀ m, ∃ t ∈ Set.Icc (0 : ℝ) 1,
   inIntTri (pos u) (pos v) (qs (kseq m)) ((1 - t) • pos a + t • pos b) := fun m =>
   ⟨tfun (φ (ψ m)), htfun_icc (φ (ψ m)), hp_int m⟩
  have hseq_ba : ∀ m, ∃ t ∈ Set.Icc (0 : ℝ) 1,
   inIntTri (pos u) (pos v) (qs (kseq m)) ((1 - t) • pos b + t • pos a) := fun m => by
   refine ⟨1 - tfun (φ (ψ m)), ⟨by linarith [(htfun_icc (φ (ψ m))).2], by linarith [(htfun_icc (φ (ψ m))).1]⟩, ?_⟩
   simpa [pseq, sub_sub_cancel, add_comm] using hp_int m
  rcases eq_or_lt_of_le hp₀_tri.1 with hp₀_uv0 | hp₀_uv_pos
  ·
   have hp₀_seg_uv : p₀ ∈ segment ℝ (pos u) (pos v) := by
    have hsum : det2 (pos v) q p₀ + det2 q (pos u) p₀ = det2 (pos u) (pos v) q := by
     have := det2_barycentric_sum (pos u) (pos v) q p₀; linarith
    refine ⟨det2 (pos v) q p₀ / det2 (pos u) (pos v) q, det2 q (pos u) p₀ / det2 (pos u) (pos v) q,
     div_nonneg hp₀_tri.2.1 (le_of_lt hq_good.1), div_nonneg hp₀_tri.2.2 (le_of_lt hq_good.1),
     by rw [← add_div, hsum, div_self (ne_of_gt hq_good.1)], ?_⟩
    have hv := det2_barycentric_vec (pos u) (pos v) q p₀; rw [← hp₀_uv0, zero_smul, add_zero] at hv; have hne_d : det2 (pos u) (pos v) q ≠ 0 := ne_of_gt hq_good.1; rw [pt_eq_iff]
    have hx' := congrArg ptX hv; have hy' := congrArg ptY hv; simp only [ptX_smul, ptY_smul, ptX_add, ptY_add] at hx' hy' ⊢
    constructor <;> field_simp [hne_d] <;> linarith
   have hmem := hmax.1.2 a b u v hab huv hne_uv ⟨hp₀_seg, hp₀_seg_uv⟩; rcases hmem with ⟨c, hc, _⟩
   rcases hc.1 with hca | hcb <;> rcases hc.2 with hcu | hcv
   · have hau : a = u := hca.symm.trans hcu; subst hau; exact hcase_p0_u b hab hne_uv hseq_ab hex_k_ab
   · have hav : a = v := hca.symm.trans hcv; subst hav; exact hcase_p0_v b hab hne_uv hseq_ab hex_k_ab
   · have hbu : b = u := hcb.symm.trans hcu; subst hbu; exact hcase_p0_u a hab.symm (by simpa [Sym2.eq_swap] using hne_uv) hseq_ba hex_k_ba
   · have hbv : b = v := hcb.symm.trans hcv; subst hbv; exact hcase_p0_v a hab.symm (by simpa [Sym2.eq_swap] using hne_uv) hseq_ba hex_k_ba
  ·
   have hp₀_ne_a : p₀ ≠ pos a := fun h => by
    have ha_uv : 0 < det2 (pos u) (pos v) (pos a) := h ▸ hp₀_uv_pos; have hau : a ≠ u := fun h' => by subst h'; rw [det2_self_left] at ha_uv; linarith
    have hav : a ≠ v := fun h' => by subst h'; rw [det2_self_right] at ha_uv; linarith
    exact ha_in ⟨hau, hav, h ▸ hp₀_tri⟩
   have hp₀_ne_b : p₀ ≠ pos b := fun h => by
    have hb_uv : 0 < det2 (pos u) (pos v) (pos b) := h ▸ hp₀_uv_pos; have hbu : b ≠ u := fun h' => by subst h'; rw [det2_self_left] at hb_uv; linarith
    have hbv : b ≠ v := fun h' => by subst h'; rw [det2_self_right] at hb_uv; linarith
    exact hb_in ⟨hbu, hbv, h ▸ hp₀_tri⟩
   have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_icc.1 (fun h => hp₀_ne_a (by simp [p₀, ← h])); have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_icc.2 (fun h => hp₀_ne_b (by simp [p₀, h]))
   by_cases hp₀_q : p₀ = q
   ·
    right; refine ⟨a, b, hab, hp₀_q ▸ hp₀_seg, hp₀_q ▸ hp₀_ne_a, hp₀_q ▸ hp₀_ne_b, ?_, hex_k_ab⟩
    by_contra hneg; push Not at hneg
    have hdv_ne : det2 (pos a) (pos b) (pos v) ≠ 0 := fun h => by rw [h, mul_zero] at hneg; linarith
    let sgn : ℝ := if 0 < det2 (pos a) (pos b) (pos v) then 1 else -1
    have hsgn_dv : 0 < sgn * det2 (pos a) (pos b) (pos v) := by
     dsimp only [sgn]; split_ifs with h
     · linarith
     · have : det2 (pos a) (pos b) (pos v) < 0 := lt_of_le_of_ne (not_lt.mp h) hdv_ne; linarith
    have hsgn_du : 0 < -(sgn * det2 (pos a) (pos b) (pos u)) := by
     dsimp only [sgn]; split_ifs with h
     · have : det2 (pos a) (pos b) (pos u) < 0 := by nlinarith
       linarith
     · have hdv_neg : det2 (pos a) (pos b) (pos v) < 0 := lt_of_le_of_ne (not_lt.mp h) hdv_ne; have : 0 < det2 (pos a) (pos b) (pos u) := by nlinarith
       linarith
    have hcont : Continuous (fun ε : ℝ => det2 (pos u) (pos v) (q + (ε * sgn) • (pos b - pos a))) := (cDetR _ _).comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) 0 (by simpa using hq_good.1); set ε := min δ (min t₀ (1 - t₀)) / 2; have hε_def : ε = min δ (min t₀ (1 - t₀)) / 2 := rfl
    have hε0 : 0 < ε := by positivity
    have hε_t0 : ε < t₀ := lt_of_lt_of_le (by linarith [min_le_right δ (min t₀ (1 - t₀))]) (min_le_left _ _); have hε_t1 : ε < 1 - t₀ := lt_of_lt_of_le (by linarith [min_le_right δ (min t₀ (1 - t₀))]) (min_le_right _ _)
    set r : Pt := q + (ε * sgn) • (pos b - pos a); have hr_seg : r ∈ segment ℝ (pos a) (pos b) := by
     have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
     have h1 : 0 ≤ t₀ + ε * sgn := by
      have : |ε * sgn| = ε := by rw [abs_mul, abs_of_pos hε0, hsgn_abs, mul_one]
      linarith [neg_abs_le (ε * sgn)]
     have h2 : t₀ + ε * sgn ≤ 1 := by
      have : |ε * sgn| = ε := by rw [abs_mul, abs_of_pos hε0, hsgn_abs, mul_one]
      linarith [le_abs_self (ε * sgn)]
     refine ⟨1 - (t₀ + ε * sgn), t₀ + ε * sgn, by linarith, h1, by ring, ?_⟩
     dsimp only [r]; rw [← hp₀_q, pt_eq_iff]; simp only [p₀, ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]
     constructor <;> ring
    have hr_d2 : det2 (pos v) q r = ε * (sgn * det2 (pos a) (pos b) (pos v)) := by
     dsimp only [r]; rw [← hp₀_q]; unfold det2; simp only [p₀, ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; ring
    have hr_d3 : det2 q (pos u) r = ε * (-(sgn * det2 (pos a) (pos b) (pos u))) := by
     dsimp only [r]; rw [← hp₀_q]; unfold det2; simp only [p₀, ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; ring
    exact hq_good.2.2 a b hab r hr_seg
     ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using
      lt_of_lt_of_le (show ε < min δ (min t₀ (1 - t₀)) by linarith) (min_le_left _ _)),
      by rw [hr_d2]; exact mul_pos hε0 hsgn_dv,
      by rw [hr_d3]; exact mul_pos hε0 hsgn_du⟩
   ·
    have hnot_both0 : ¬ (det2 (pos v) q p₀ = 0 ∧ det2 q (pos u) p₀ = 0) := fun ⟨h1, h2⟩ => by
     apply hp₀_q
     have hv := det2_barycentric_vec (pos u) (pos v) q p₀; have hsum := det2_barycentric_sum (pos u) (pos v) q p₀; rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at hv
     have heq_d : det2 (pos u) (pos v) p₀ = det2 (pos u) (pos v) q := by linarith
     rw [heq_d] at hv; exact smul_right_injective _ (ne_of_gt hq_good.1) hv
    have hnot_both_pos : ¬ (0 < det2 (pos v) q p₀ ∧ 0 < det2 q (pos u) p₀) := fun ⟨h1, h2⟩ =>
     hq_good.2.2 a b hab p₀ hp₀_seg ⟨hp₀_uv_pos, h1, h2⟩
    have hcollinear_edge : ∀ w : Fin n, w = u ∨ w = v →
     det2 q (pos w) (pos a) = 0 → det2 q (pos w) (pos b) = 0 →
     w = a ∨ w = b := by
     intro w hw hqa hqb; have hqw : q ≠ pos w := fun h => by
      have hq1 := hq_good.1; rcases hw with rfl | rfl
      · rw [h, det2_self_left] at hq1; linarith
      · rw [h, det2_self_right] at hq1; linarith
     have hdet0 : det2 (pos w) (pos a) (pos b) = 0 := by
      have hq_ne : ptX (pos w) - ptX q ≠ 0 ∨ ptY (pos w) - ptY q ≠ 0 := by
       by_contra h; push Not at h; apply hqw; rw [pt_eq_iff]; constructor <;> linarith
      unfold det2 at hqa hqb ⊢; rcases hq_ne with hx | hy
      · have hid : (ptX (pos w) - ptX q) * ((ptX (pos a) - ptX (pos w)) * (ptY (pos b) - ptY (pos w)) -
         (ptY (pos a) - ptY (pos w)) * (ptX (pos b) - ptX (pos w))) =
         (ptX (pos a) - ptX (pos w)) * ((ptX (pos w) - ptX q) * (ptY (pos b) - ptY q) -
          (ptY (pos w) - ptY q) * (ptX (pos b) - ptX q)) -
         (ptX (pos b) - ptX (pos w)) * ((ptX (pos w) - ptX q) * (ptY (pos a) - ptY q) -
          (ptY (pos w) - ptY q) * (ptX (pos a) - ptX q)) := by ring
        rw [hqa, hqb, mul_zero, mul_zero, sub_self] at hid; exact (mul_eq_zero.mp hid).resolve_left hx
      · have hid : (ptY (pos w) - ptY q) * ((ptX (pos a) - ptX (pos w)) * (ptY (pos b) - ptY (pos w)) -
         (ptY (pos a) - ptY (pos w)) * (ptX (pos b) - ptX (pos w))) =
         (ptY (pos a) - ptY (pos w)) * ((ptX (pos w) - ptX q) * (ptY (pos b) - ptY q) -
          (ptY (pos w) - ptY q) * (ptX (pos b) - ptX q)) -
         (ptY (pos b) - ptY (pos w)) * ((ptX (pos w) - ptX q) * (ptY (pos a) - ptY q) -
          (ptY (pos w) - ptY q) * (ptX (pos a) - ptX q)) := by ring
        rw [hqa, hqb, mul_zero, mul_zero, sub_self] at hid; exact (mul_eq_zero.mp hid).resolve_left hy
     by_contra hnot; push Not at hnot
     exact hmax.2.1 w a b hnot.1 hnot.2 (T.ne_of_adj hab) hdet0
    by_cases hqu0 : det2 q (pos u) p₀ = 0
    · have hvq_pos : 0 < det2 (pos v) q p₀ :=
       lt_of_le_of_ne hp₀_tri.2.1 (fun h => hnot_both0 ⟨h.symm, hqu0⟩)
      have hlin0 : (1 - t₀) * det2 q (pos u) (pos a) + t₀ * det2 q (pos u) (pos b) = 0 := by
       simpa [p₀, det2_combo_right] using hqu0
      by_cases hqa0 : det2 q (pos u) (pos a) = 0
      · have hqb0 : det2 q (pos u) (pos b) = 0 := by nlinarith
        rcases hcollinear_edge u (Or.inl rfl) hqa0 hqb0 with hua | hub
        · subst hua; have hbv : b ≠ v := fun h => by subst h; exact hne_uv rfl
          have hbu : b ≠ u := (T.ne_of_adj hab).symm; have hb_uv : 0 < det2 (pos u) (pos v) (pos b) := by
           have := hp₀_uv_pos; simp only [p₀, det2_combo_right, det2_self_left, mul_zero, zero_add] at this; exact pos_of_mul_pos_right this (le_of_lt ht₀_pos)
          exact hray_u b hab hbu hbv hb_uv hqb0 hex_k_ab
        · subst hub; have hav : a ≠ v := fun h => by subst h; exact hne_uv Sym2.eq_swap
          have hau : a ≠ u := T.ne_of_adj hab; have ha_uv : 0 < det2 (pos u) (pos v) (pos a) := by
           have := hp₀_uv_pos; simp only [p₀, det2_combo_right, det2_self_left, mul_zero, add_zero] at this; exact pos_of_mul_pos_right this (by linarith)
          exact hray_u a hab.symm hau hav ha_uv hqa0 hex_k_ba
      · exfalso; have hex_end : ∃ e ∈ ({a, b} : Set (Fin n)), 0 < det2 q (pos u) (pos e) ∧
         ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) • p₀ + ε • pos e ∈ segment ℝ (pos a) (pos b) := by
         by_cases ha_pos : 0 < det2 q (pos u) (pos a)
         · refine ⟨a, by simp, ha_pos, fun ε hε0 hε1 => ?_⟩
           refine ⟨(1 - ε) * (1 - t₀) + ε, (1 - ε) * t₀, by nlinarith, by nlinarith, by ring, ?_⟩
           rw [pt_eq_iff]; simp only [p₀, ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
         · have hb_pos : 0 < det2 q (pos u) (pos b) := by
            have ha_neg : det2 q (pos u) (pos a) < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) hqa0; nlinarith
           refine ⟨b, by simp, hb_pos, fun ε hε0 hε1 => ?_⟩
           refine ⟨(1 - ε) * (1 - t₀), (1 - ε) * t₀ + ε, by nlinarith, by nlinarith, by ring, ?_⟩
           rw [pt_eq_iff]; simp only [p₀, ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
        rcases hex_end with ⟨e, _, he_pos, he_seg⟩
        have hcont1 : Continuous (fun ε : ℝ => det2 (pos u) (pos v) ((1 - ε) • p₀ + ε • pos e)) := cDetSeg _ _ _ _
        have hcont2 : Continuous (fun ε : ℝ => det2 (pos v) q ((1 - ε) • p₀ + ε • pos e)) := cDetSeg _ _ _ _
        obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont1) 0 (by simpa using hp₀_uv_pos)
        obtain ⟨δ2, hδ2, hb2⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont2) 0 (by simpa using hvq_pos); set ε := min 1 (min δ1 δ2) / 2; have hε_def : ε = min 1 (min δ1 δ2) / 2 := rfl
        have hε0 : 0 < ε := by positivity
        have hε1 : ε ≤ 1 := by linarith [min_le_left 1 (min δ1 δ2)]
        exact hq_good.2.2 a b hab _ (he_seg ε hε0 hε1)
         ⟨hb1 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using
          lt_of_lt_of_le (show ε < min 1 (min δ1 δ2) by linarith) (le_trans (min_le_right _ _) (min_le_left _ _))),
          hb2 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using
           lt_of_lt_of_le (show ε < min 1 (min δ1 δ2) by linarith) (le_trans (min_le_right _ _) (min_le_right _ _))),
          by rw [det2_combo_right, hqu0, mul_zero, zero_add]; exact mul_pos hε0 he_pos⟩
    · have hqu_pos : 0 < det2 q (pos u) p₀ := lt_of_le_of_ne hp₀_tri.2.2 (Ne.symm hqu0); have hvq0 : det2 (pos v) q p₀ = 0 := by
       rcases eq_or_lt_of_le hp₀_tri.2.1 with h | h
       · exact h.symm
       · exact absurd ⟨h, hqu_pos⟩ hnot_both_pos
      have hlin0 : (1 - t₀) * det2 (pos v) q (pos a) + t₀ * det2 (pos v) q (pos b) = 0 := by
       simpa [p₀, det2_combo_right] using hvq0
      by_cases hqa0 : det2 (pos v) q (pos a) = 0
      · have hqb0 : det2 (pos v) q (pos b) = 0 := by nlinarith
        have hqa0' : det2 q (pos v) (pos a) = 0 := by rw [det2_swap12, hqa0, neg_zero]
        have hqb0' : det2 q (pos v) (pos b) = 0 := by rw [det2_swap12, hqb0, neg_zero]
        rcases hcollinear_edge v (Or.inr rfl) hqa0' hqb0' with hva | hvb
        · subst hva; have hbu : b ≠ u := fun h => by subst h; exact hne_uv Sym2.eq_swap
          have hbv : b ≠ v := (T.ne_of_adj hab).symm; have hb_uv : 0 < det2 (pos u) (pos v) (pos b) := by
           have := hp₀_uv_pos; simp only [p₀, det2_combo_right, det2_self_right, mul_zero, zero_add] at this; exact pos_of_mul_pos_right this (le_of_lt ht₀_pos)
          exact hray_v b hab hbu hbv hb_uv hqb0 hex_k_ab
        · subst hvb; have hau : a ≠ u := fun h => by subst h; exact hne_uv rfl
          have hav : a ≠ v := T.ne_of_adj hab; have ha_uv : 0 < det2 (pos u) (pos v) (pos a) := by
           have := hp₀_uv_pos; simp only [p₀, det2_combo_right, det2_self_right, mul_zero, add_zero] at this; exact pos_of_mul_pos_right this (by linarith)
          exact hray_v a hab.symm hau hav ha_uv hqa0 hex_k_ba
      · exfalso; have hex_end : ∃ e ∈ ({a, b} : Set (Fin n)), 0 < det2 (pos v) q (pos e) ∧
         ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) • p₀ + ε • pos e ∈ segment ℝ (pos a) (pos b) := by
         by_cases ha_pos : 0 < det2 (pos v) q (pos a)
         · refine ⟨a, by simp, ha_pos, fun ε hε0 hε1 => ?_⟩
           refine ⟨(1 - ε) * (1 - t₀) + ε, (1 - ε) * t₀, by nlinarith, by nlinarith, by ring, ?_⟩
           rw [pt_eq_iff]; simp only [p₀, ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
         · have hb_pos : 0 < det2 (pos v) q (pos b) := by
            have ha_neg : det2 (pos v) q (pos a) < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) hqa0; nlinarith
           refine ⟨b, by simp, hb_pos, fun ε hε0 hε1 => ?_⟩
           refine ⟨(1 - ε) * (1 - t₀), (1 - ε) * t₀ + ε, by nlinarith, by nlinarith, by ring, ?_⟩
           rw [pt_eq_iff]; simp only [p₀, ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
        rcases hex_end with ⟨e, _, he_pos, he_seg⟩
        have hcont1 : Continuous (fun ε : ℝ => det2 (pos u) (pos v) ((1 - ε) • p₀ + ε • pos e)) := cDetSeg _ _ _ _
        have hcont3 : Continuous (fun ε : ℝ => det2 q (pos u) ((1 - ε) • p₀ + ε • pos e)) := cDetSeg _ _ _ _
        obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont1) 0 (by simpa using hp₀_uv_pos)
        obtain ⟨δ3, hδ3, hb3⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont3) 0 (by simpa using hqu_pos); set ε := min 1 (min δ1 δ3) / 2; have hε_def : ε = min 1 (min δ1 δ3) / 2 := rfl
        have hε0 : 0 < ε := by positivity
        have hε1 : ε ≤ 1 := by linarith [min_le_left 1 (min δ1 δ3)]
        exact hq_good.2.2 a b hab _ (he_seg ε hε0 hε1)
         ⟨hb1 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using
          lt_of_lt_of_le (show ε < min 1 (min δ1 δ3) by linarith) (le_trans (min_le_right _ _) (min_le_left _ _))),
          by rw [det2_combo_right, hvq0, mul_zero, zero_add]; exact mul_pos hε0 he_pos,
          hb3 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using
           lt_of_lt_of_le (show ε < min 1 (min δ1 δ3) by linarith) (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
lemma exists_emptyTri_left {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {u v : Fin n} (huv : T.Adj u v) (hleft : ∃ z : Fin n, 0 < det2 (pos u) (pos v) (pos z)) :
 ∃ w : Fin n, IsEmptyTri T pos u v w := by
 obtain ⟨z, hz_pos⟩ := hleft; set m : Pt := (1 / 2 : ℝ) • pos u + (1 / 2 : ℝ) • pos v; let qf : ℝ → Pt := fun t => (1 - t) • m + t • pos z
 have hqf_det : ∀ t, det2 (pos u) (pos v) (qf t) = t * det2 (pos u) (pos v) (pos z) := fun t => by
  unfold det2; simp only [qf, m, ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
 have hqf_cont : Continuous qf := by unfold qf; fun_prop
 have hdone_of_inTri : ∀ q : Pt, GoodApex T pos u v q →
  (∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ inTri (pos u) (pos v) q (pos w)) →
  ∃ w : Fin n, IsEmptyTri T pos u v w := by
  rintro q hqg ⟨w, hwu, hwv, hwtri⟩; have hw_det : 0 < det2 (pos u) (pos v) (pos w) :=
   lt_of_le_of_ne hwtri.1 (hmax.2.1 u v w (T.ne_of_adj huv) hwu.symm hwv.symm).symm
  exact ⟨w, isEmptyTri_of_goodApex hmax huv
   ⟨hw_det, fun x hx => hqg.2.1 x (inIntTri_mono_apex hwtri hx),
    fun a b hab p hp hxp => hqg.2.2 a b hab p hp (inIntTri_mono_apex hwtri hxp)⟩⟩
 have hex_small : ∃ t₀ > 0, t₀ ≤ 1 ∧ GoodApex T pos u v (qf t₀) := by
  have hdisj_sep : ∀ ab : Fin n × Fin n, ∃ δ > 0,
   T.Adj ab.1 ab.2 → ab.1 ≠ u → ab.1 ≠ v → ab.2 ≠ u → ab.2 ≠ v →
   ∀ t, 0 < t → t < δ → ∀ p ∈ segment ℝ (pos ab.1) (pos ab.2), ¬ inIntTri (pos u) (pos v) (qf t) p := by
   intro ⟨a, b⟩
   by_cases hcond : T.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v
   · rcases hcond with ⟨hab, hau, hav, hbu, hbv⟩
     have hdisj : segment ℝ (pos u) (pos v) ∩ segment ℝ (pos a) (pos b) = ∅ := by
      have hs := hmax.1.2 u v a b huv hab (by
       intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
       · exact hau rfl
       · exact hbu rfl)
      have hcap : ({u, v} : Set (Fin n)) ∩ {a, b} = ∅ := by
       ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
       rintro (rfl | rfl) (rfl | rfl)
       · exact hau rfl
       · exact hbu rfl
       · exact hav rfl
       · exact hbv rfl
      rw [hcap, Set.image_empty, Set.subset_empty_iff] at hs; exact hs
     have hK_ne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), by simp⟩; let f : ℝ × ℝ → ℝ := fun st => dist ((1 - st.1) • pos u + st.1 • pos v) ((1 - st.2) • pos a + st.2 • pos b)
     have hf_cont : Continuous f := by unfold f; fun_prop
     obtain ⟨st₀, hst₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_ne hf_cont.continuousOn; have hmd_pos : 0 < f st₀ := dist_pos.mpr fun heq => by
      have : (1 - st₀.1) • pos u + st₀.1 • pos v ∈ segment ℝ (pos u) (pos v) ∩ segment ℝ (pos a) (pos b) :=
       ⟨⟨1 - st₀.1, st₀.1, by linarith [hst₀.1.2], hst₀.1.1, by ring, rfl⟩,
        ⟨1 - st₀.2, st₀.2, by linarith [hst₀.2.2], hst₀.2.1, by ring, heq.symm⟩⟩
      rw [hdisj] at this; exact this
     set R : ℝ := dist (pos z) m + 1; have hR_pos : 0 < R := by linarith [dist_nonneg (x := pos z) (y := m)]
     refine ⟨f st₀ / R, div_pos hmd_pos hR_pos, fun _ _ _ _ _ t ht0 htδ p hp hint => ?_⟩
     have hd_pos : 0 < det2 (pos u) (pos v) (qf t) := inIntTri_det2_pos hint; set α := det2 (pos v) (qf t) p / det2 (pos u) (pos v) (qf t); set β := det2 (qf t) (pos u) p / det2 (pos u) (pos v) (qf t)
     set γ := det2 (pos u) (pos v) p / det2 (pos u) (pos v) (qf t); have hsum1 : α + β + γ = 1 := by
      dsimp only [α, β, γ]; rw [← add_div, ← add_div]; have := det2_barycentric_sum (pos u) (pos v) (qf t) p; rw [show det2 (pos v) (qf t) p + det2 (qf t) (pos u) p + det2 (pos u) (pos v) p =
       det2 (pos u) (pos v) (qf t) by linarith, div_self (ne_of_gt hd_pos)]
     have hp_bary : p = α • pos u + β • pos v + γ • qf t := by
      have hv := det2_barycentric_vec (pos u) (pos v) (qf t) p; have hne_d : det2 (pos u) (pos v) (qf t) ≠ 0 := ne_of_gt hd_pos; rw [pt_eq_iff]; have hx' := congrArg ptX hv; have hy' := congrArg ptY hv
      simp only [α, β, γ, ptX_smul, ptY_smul, ptX_add, ptY_add] at hx' hy' ⊢
      constructor <;> field_simp [hne_d] <;> linarith
     set s : ℝ := β + γ / 2; have hs_def : s = β + γ / 2 := rfl; have hγ0 : 0 < γ := div_pos hint.1 hd_pos; have hα0 : 0 < α := div_pos hint.2.1 hd_pos; have hβ0 : 0 < β := div_pos hint.2.2 hd_pos
     have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩; rcases hp with ⟨r1, r2, hr1, hr2, hrsum, hpeq⟩
     have hdist_min : f st₀ ≤ dist ((1 - s) • pos u + s • pos v) p := by
      have hr2_le : r2 ≤ 1 := by linarith
      have hle := hmin (show (s, r2) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 from ⟨hs_icc, hr2, hr2_le⟩); simpa [f, show 1 - r2 = r1 by linarith, hpeq] using hle
     have hdiff_eq : p - ((1 - s) • pos u + s • pos v) = (γ * t) • (pos z - m) := by
      have hα_eq : α = 1 - β - γ := by linarith
      rw [hp_bary, hα_eq, hs_def, pt_eq_iff]; simp only [qf, m, ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]
      constructor <;> ring
     have hdist_le : dist ((1 - s) • pos u + s • pos v) p ≤ t * dist (pos z) m := by
      rw [dist_comm, dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs,
       abs_of_pos (mul_pos hγ0 ht0), ← dist_eq_norm]
      have hγ1 : γ ≤ 1 := by linarith
      have hmul : γ * t ≤ t := mul_le_of_le_one_left (le_of_lt ht0) hγ1; exact mul_le_mul_of_nonneg_right hmul dist_nonneg
     have hlt_f : t * dist (pos z) m < f st₀ := by
      have htR : t * R < f st₀ := (lt_div_iff₀ hR_pos).mp htδ; have hR_def : R = dist (pos z) m + 1 := rfl; nlinarith [ht0]
     linarith
   · exact ⟨1, zero_lt_one, fun a b c d e => absurd ⟨a, b, c, d, e⟩ hcond⟩
  have hvtx_sep : ∀ w : Fin n, ∃ δ > 0, ∀ t, 0 < t → t < δ → ¬ inIntTri (pos u) (pos v) (qf t) (pos w) := by
   intro w
   by_cases hw : 0 < det2 (pos u) (pos v) (pos w)
   · refine ⟨det2 (pos u) (pos v) (pos w) / det2 (pos u) (pos v) (pos z), div_pos hw hz_pos, fun t _ htδ hint => ?_⟩
     have h1 := inIntTri_det2_pos hint; have h2 := det2_barycentric_sum (pos u) (pos v) (qf t) (pos w); have hlt : det2 (pos u) (pos v) (qf t) < det2 (pos u) (pos v) (pos w) := by
      rw [hqf_det]; exact (lt_div_iff₀ hz_pos).mp htδ
     linarith [hint.2.1, hint.2.2]
   · exact ⟨1, zero_lt_one, fun _ _ _ hint => hw hint.1⟩
  have hinc_u : ∀ w : Fin n, ∃ δ > 0, T.Adj u w → w ≠ v →
   ∀ t, 0 < t → t < δ → ∀ p ∈ segment ℝ (pos u) (pos w), ¬ inIntTri (pos u) (pos v) (qf t) p := by
   intro w
   by_cases hw : 0 < det2 (pos u) (pos v) (pos w)
   · have hcont : Continuous (fun t : ℝ => det2 (qf t) (pos u) (pos w)) := (cDetL _ _).comp hqf_cont
     have h0 : det2 (qf 0) (pos u) (pos w) < 0 := by
      have : det2 (qf 0) (pos u) (pos w) = -(1 / 2 : ℝ) * det2 (pos u) (pos v) (pos w) := by
       unfold det2; simp only [qf, m, sub_zero, one_smul, zero_smul, add_zero,
        ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
      linarith
     obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) 0 h0; refine ⟨δ, hδ, fun _ _ t ht0 htδ p hp hint => ?_⟩
     rcases hp with ⟨s1, s2, hs1, hs2, hsum, hpeq⟩
     have h3 := hint.2.2; rw [← hpeq, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_right, mul_zero, zero_add] at h3; have hneg : det2 (qf t) (pos u) (pos w) < 0 :=
      hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht0] using htδ)
     nlinarith
   · exact ⟨1, zero_lt_one, fun _ _ _ _ _ p ⟨s1, s2, _, hs2, hsum, hpeq⟩ hint => by
      have h1 := hint.1; rw [← hpeq, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left, mul_zero, zero_add] at h1; nlinarith⟩
  have hinc_v : ∀ w : Fin n, ∃ δ > 0, T.Adj v w → w ≠ u →
   ∀ t, 0 < t → t < δ → ∀ p ∈ segment ℝ (pos v) (pos w), ¬ inIntTri (pos u) (pos v) (qf t) p := by
   intro w
   by_cases hw : 0 < det2 (pos u) (pos v) (pos w)
   · have hcont : Continuous (fun t : ℝ => det2 (pos v) (qf t) (pos w)) := (cDetM _ _).comp hqf_cont
     have h0 : det2 (pos v) (qf 0) (pos w) < 0 := by
      have : det2 (pos v) (qf 0) (pos w) = -(1 / 2 : ℝ) * det2 (pos u) (pos v) (pos w) := by
       unfold det2; simp only [qf, m, sub_zero, one_smul, zero_smul, add_zero,
        ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
      linarith
     obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) 0 h0; refine ⟨δ, hδ, fun _ _ t ht0 htδ p hp hint => ?_⟩
     rcases hp with ⟨s1, s2, hs1, hs2, hsum, hpeq⟩
     have h2 := hint.2.1; rw [← hpeq, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left, mul_zero, zero_add] at h2; have hneg : det2 (pos v) (qf t) (pos w) < 0 :=
      hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht0] using htδ)
     nlinarith
   · exact ⟨1, zero_lt_one, fun _ _ _ _ _ p ⟨s1, s2, _, hs2, hsum, hpeq⟩ hint => by
      have h1 := hint.1; rw [← hpeq, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_right, mul_zero, zero_add] at h1; nlinarith⟩
  choose δd hδd_pos hδd using hdisj_sep
  choose δv hδv_pos hδv using hvtx_sep
  choose δu hδu_pos hδu using hinc_u
  choose δw hδw_pos hδw using hinc_v
  let D : Finset ℝ := {1} ∪ Finset.univ.image δd ∪ Finset.univ.image δv ∪ Finset.univ.image δu ∪ Finset.univ.image δw; have hD_ne : D.Nonempty := ⟨1, by simp [D]⟩; set δ := D.min' hD_ne; have hδ_pos : 0 < δ := by
   have hm := Finset.min'_mem D hD_ne; simp only [D, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hm; dsimp only [δ, D]
   rcases hm with ((((h | ⟨p, h⟩) | ⟨p, h⟩) | ⟨p, h⟩) | ⟨p, h⟩)
   · rw [h]; exact zero_lt_one
   · rw [← h]; exact hδd_pos p
   · rw [← h]; exact hδv_pos p
   · rw [← h]; exact hδu_pos p
   · rw [← h]; exact hδw_pos p
  set t₀ := δ / 2; have ht₀_def : t₀ = δ / 2 := rfl; have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_lt : t₀ < δ := by linarith
  have ht₀_le1 : t₀ ≤ 1 := by linarith [Finset.min'_le D 1 (by simp [D])]
  refine ⟨t₀, ht₀_pos, ht₀_le1, by rw [hqf_det]; exact mul_pos ht₀_pos hz_pos,
   fun w => hδv w t₀ ht₀_pos (lt_of_lt_of_le ht₀_lt (Finset.min'_le D _ (by simp [D]))), ?_⟩
  intro a b hab p hp hint
  by_cases hau : a = u
  · subst hau
    by_cases hbv : b = v
    · subst hbv; rcases hp with ⟨s1, s2, _, _, hsum, hpeq⟩
      have h1 := hint.1; rw [← hpeq, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left, det2_self_right] at h1; linarith
    · exact hδu b hab hbv t₀ ht₀_pos (lt_of_lt_of_le ht₀_lt (Finset.min'_le D _ (by simp [D]))) p hp hint
  · by_cases hav : a = v
    · subst hav
      by_cases hbu : b = u
      · subst hbu; rcases hp with ⟨s1, s2, _, _, hsum, hpeq⟩
        have h1 := hint.1; rw [← hpeq, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_right, det2_self_left] at h1; linarith
      · exact hδw b hab hbu t₀ ht₀_pos (lt_of_lt_of_le ht₀_lt (Finset.min'_le D _ (by simp [D]))) p hp hint
    · by_cases hbu : b = u
      · subst hbu; exact hδu a hab.symm hav t₀ ht₀_pos (lt_of_lt_of_le ht₀_lt (Finset.min'_le D _ (by simp [D]))) p
         (by rwa [segment_symm]) hint
      · by_cases hbv : b = v
        · subst hbv; exact hδw a hab.symm hau t₀ ht₀_pos (lt_of_lt_of_le ht₀_lt (Finset.min'_le D _ (by simp [D]))) p
           (by rwa [segment_symm]) hint
        · exact hδd (a, b) hab hau hav hbu hbv t₀ ht₀_pos
           (lt_of_lt_of_le ht₀_lt (Finset.min'_le D _ (by simp [D]))) p hp hint
 obtain ⟨t₀, ht₀_pos, ht₀_le1, ht₀_good⟩ := hex_small; let S1 : Set ℝ := { t | t ∈ Set.Icc t₀ 1 ∧ GoodApex T pos u v (qf t) }; have hS1_ne : S1.Nonempty := ⟨t₀, ⟨le_rfl, ht₀_le1⟩, ht₀_good⟩
 have hS1_bdd : BddAbove S1 := ⟨1, fun _ ht => ht.1.2⟩; set tstar := sSup S1; have htstar_ge : t₀ ≤ tstar := le_csSup hS1_bdd ⟨⟨le_rfl, ht₀_le1⟩, ht₀_good⟩
 have htstar_le1 : tstar ≤ 1 := csSup_le hS1_ne fun _ ht => ht.1.2
 have htstar_pos : 0 < tstar := lt_of_lt_of_le ht₀_pos htstar_ge; have htstar_good : GoodApex T pos u v (qf tstar) := by
  have hex_seq : ∀ k : ℕ, ∃ t ∈ S1, tstar - 1 / (k + 1 : ℝ) < t := fun k =>
   exists_lt_of_lt_csSup hS1_ne (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
  choose ts hts_mem hts_lt using hex_seq
  have hts_tend : Filter.Tendsto ts Filter.atTop (nhds tstar) :=
   tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := tstar)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_const_nhds (fun k => le_of_lt (hts_lt k)) (fun k => le_csSup hS1_bdd (hts_mem k))
  exact goodApex_of_tendsto (hqf_cont.tendsto tstar |>.comp hts_tend) (fun k => (hts_mem k).2)
   (by rw [hqf_det]; exact mul_pos htstar_pos hz_pos)
 by_cases ht1 : tstar = 1
 · have hz_good : GoodApex T pos u v (pos z) := by simpa [qf, ht1] using htstar_good
   exact ⟨z, isEmptyTri_of_goodApex hmax huv hz_good⟩
 have ht_lt1 : tstar < 1 := lt_of_le_of_ne htstar_le1 ht1; let tk : ℕ → ℝ := fun k => min 1 (tstar + 1 / (k + 1 : ℝ))
 have htk_gt : ∀ k, tstar < tk k := fun k => lt_min ht_lt1 (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
 have htk_bad : ∀ k, ¬ GoodApex T pos u v (qf (tk k)) := fun k hg => by
  have hmem : tk k ∈ S1 := ⟨⟨le_trans htstar_ge (le_of_lt (htk_gt k)), min_le_left _ _⟩, hg⟩; linarith [le_csSup hS1_bdd hmem, htk_gt k]
 have htk_tend : Filter.Tendsto tk Filter.atTop (nhds tstar) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
   (by simpa only [add_zero] using (tendsto_const_nhds (x := tstar)).add tendsto_one_div_add_atTop_nhds_zero_nat)
   (fun k => le_of_lt (htk_gt k)) (fun k => min_le_right _ _)
 rcases goodApex_limit_dichotomy hmax huv htstar_good (hqf_cont.tendsto tstar |>.comp htk_tend)
  htk_bad (fun k => by dsimp only [Function.comp]; rw [hqf_det]; exact mul_pos (lt_trans htstar_pos (htk_gt k)) hz_pos) with
  hvtx | ⟨a, b, hab, hq_seg, hq_nea, hq_neb, hsame_side, _⟩
 · exact hdone_of_inTri (qf tstar) htstar_good hvtx
 have hex_end : ∃ e1 e2 : Fin n, T.Adj e1 e2 ∧ qf tstar ∈ segment ℝ (pos e1) (pos e2) ∧
  qf tstar ≠ pos e1 ∧ qf tstar ≠ pos e2 ∧
  0 ≤ det2 (pos e1) (pos e2) (pos u) * det2 (pos e1) (pos e2) (pos v) ∧
  0 < det2 (pos u) (pos v) (pos e1) := by
  rcases hq_seg with ⟨α, β, hα, hβ, hαβ, hq_eq⟩
  have hcomb : α * det2 (pos u) (pos v) (pos a) + β * det2 (pos u) (pos v) (pos b) =
   det2 (pos u) (pos v) (qf tstar) := by
   have hα_eq : α = 1 - β := by linarith
   rw [← hq_eq, hα_eq, det2_combo_right]
  by_cases ha_pos : 0 < det2 (pos u) (pos v) (pos a)
  · exact ⟨a, b, hab, ⟨α, β, hα, hβ, hαβ, hq_eq⟩, hq_nea, hq_neb, hsame_side, ha_pos⟩
  · have hb_pos : 0 < det2 (pos u) (pos v) (pos b) := by nlinarith [htstar_good.1]
    have hsw1 : det2 (pos b) (pos a) (pos u) = -det2 (pos a) (pos b) (pos u) := by unfold det2; ring
    have hsw2 : det2 (pos b) (pos a) (pos v) = -det2 (pos a) (pos b) (pos v) := by unfold det2; ring
    exact ⟨b, a, hab.symm, by rw [segment_symm]; exact ⟨α, β, hα, hβ, hαβ, hq_eq⟩, hq_neb, hq_nea,
     by rw [hsw1, hsw2]; linarith, hb_pos⟩
 rcases hex_end with ⟨e1, e2, he12, hq_seg', hq_ne1, hq_ne2, hsame_side', he1_pos⟩
 let sf : ℝ → Pt := fun r => (1 - r) • qf tstar + r • pos e1
 have hsf_cont : Continuous sf := by unfold sf; fun_prop
 have hsf_det : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < det2 (pos u) (pos v) (sf r) := fun r hr => by
  rw [show sf r = (1 - r) • qf tstar + r • pos e1 from rfl, det2_combo_right]; rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simpa using htstar_good.1
  · nlinarith [htstar_good.1, he1_pos, hr.2]
 rcases hq_seg' with ⟨α0, β0, hα0, hβ0, hαβ0, hq_eq'⟩
 have hα0_pos : 0 < α0 := lt_of_le_of_ne hα0 (fun h => hq_ne2 (by rw [← hq_eq', ← h, show β0 = 1 by linarith]; simp))
 have hβ0_pos : 0 < β0 := lt_of_le_of_ne hβ0 (fun h => hq_ne1 (by rw [← hq_eq', ← h, show α0 = 1 by linarith]; simp)); have hsf_seg : ∀ r ∈ Set.Icc (0 : ℝ) 1, sf r ∈ segment ℝ (pos e1) (pos e2) := fun r hr => by
  have hα0_eq : α0 = 1 - β0 := by linarith
  refine ⟨(1 - r) * α0 + r, (1 - r) * β0, by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2],
   by rw [hα0_eq]; ring, ?_⟩
  dsimp only [sf]; rw [← hq_eq', pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
 have hsf_ne_e1 : ∀ r, r < 1 → sf r ≠ pos e1 := fun r hr h => by
  have hsub : ((1 - r) * β0) • (pos e2 - pos e1) = 0 := by
   have : sf r - pos e1 = ((1 - r) * β0) • (pos e2 - pos e1) := by
    have hα0_eq : α0 = 1 - β0 := by linarith
    dsimp only [sf]; rw [← hq_eq', hα0_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]
    constructor <;> ring
   rw [← this, h, sub_self]
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt (mul_pos (by linarith) hβ0_pos))); exact T.ne_of_adj he12 (hmax.1.1 heq).symm
 have hsf_ne_e2 : ∀ r, 0 ≤ r → r ≤ 1 → sf r ≠ pos e2 := fun r hr0 hr1 h => by
  have hsub : ((1 - r) * α0 + r) • (pos e1 - pos e2) = 0 := by
   have : sf r - pos e2 = ((1 - r) * α0 + r) • (pos e1 - pos e2) := by
    have hβ0_eq : β0 = 1 - α0 := by linarith
    dsimp only [sf]; rw [← hq_eq', hβ0_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]
    constructor <;> ring
   rw [← this, h, sub_self]
  have hpos : 0 < (1 - r) * α0 + r := by
   rcases eq_or_lt_of_le hr0 with rfl | hr0'
   · linarith
   · nlinarith
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hpos)); exact T.ne_of_adj he12 (hmax.1.1 heq)
 have hno_self_enter : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ segment ℝ (pos e1) (pos e2),
  ¬ inIntTri (pos u) (pos v) (sf r) p := by
  intro r hr p ⟨s1, s2, _, _, hss, hpeq⟩ hint; set c : ℝ := s2 - (1 - r) * β0; have hd2 : det2 (pos v) (sf r) p = c * det2 (pos e1) (pos e2) (pos v) := by
   dsimp only [sf]; rw [← hpeq, ← hq_eq']; have hs1_eq : s1 = 1 - s2 := by linarith
   have hα_eq : α0 = 1 - β0 := by linarith
   rw [hs1_eq, hα_eq]; unfold det2; simp only [c, ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
  have hd3 : det2 (sf r) (pos u) p = -(c * det2 (pos e1) (pos e2) (pos u)) := by
   dsimp only [sf]; rw [← hpeq, ← hq_eq']; have hs1_eq : s1 = 1 - s2 := by linarith
   have hα_eq : α0 = 1 - β0 := by linarith
   rw [hs1_eq, hα_eq]; unfold det2; simp only [c, ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
  have hprod_pos : 0 < det2 (pos v) (sf r) p * det2 (sf r) (pos u) p := mul_pos hint.2.1 hint.2.2; rw [hd2, hd3] at hprod_pos; have : c * det2 (pos e1) (pos e2) (pos v) * -(c * det2 (pos e1) (pos e2) (pos u)) =
   -(c ^ 2 * (det2 (pos e1) (pos e2) (pos u) * det2 (pos e1) (pos e2) (pos v))) := by ring
  nlinarith [sq_nonneg c]
 let S2 : Set ℝ := { r | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ μ ∈ Set.Icc (0 : ℝ) r, GoodApex T pos u v (sf μ) }; have h0_mem : (0 : ℝ) ∈ S2 := ⟨⟨le_rfl, zero_le_one⟩, fun μ hμ => by
  have : μ = 0 := le_antisymm hμ.2 hμ.1; simpa [sf, this] using htstar_good⟩
 have hS2_ne : S2.Nonempty := ⟨0, h0_mem⟩; have hS2_bdd : BddAbove S2 := ⟨1, fun _ hr => hr.1.2⟩; set rstar := sSup S2; have hrstar_ge0 : 0 ≤ rstar := le_csSup hS2_bdd h0_mem
 have hrstar_le1 : rstar ≤ 1 := csSup_le hS2_ne fun _ hr => hr.1.2
 have hrstar_good : GoodApex T pos u v (sf rstar) := by
  have hex_seq : ∀ k : ℕ, ∃ r ∈ S2, rstar - 1 / (k + 1 : ℝ) < r := fun k =>
   exists_lt_of_lt_csSup hS2_ne (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
  choose rs hrs_mem hrs_lt using hex_seq
  have hrs_tend : Filter.Tendsto rs Filter.atTop (nhds rstar) :=
   tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := rstar)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_const_nhds (fun k => le_of_lt (hrs_lt k)) (fun k => le_csSup hS2_bdd (hrs_mem k))
  exact goodApex_of_tendsto (hsf_cont.tendsto rstar |>.comp hrs_tend)
   (fun k => (hrs_mem k).2 (rs k) ⟨(hrs_mem k).1.1, le_rfl⟩)
   (hsf_det rstar ⟨hrstar_ge0, hrstar_le1⟩)
 by_cases hr1 : rstar = 1
 · have he1_good : GoodApex T pos u v (pos e1) := by simpa [sf, hr1] using hrstar_good
   exact ⟨e1, isEmptyTri_of_goodApex hmax huv he1_good⟩
 have hr_lt1 : rstar < 1 := lt_of_le_of_ne hrstar_le1 hr1; have hex_bad_r : ∀ k : ℕ, ∃ r, rstar < r ∧ r ≤ min 1 (rstar + 1 / (k + 1 : ℝ)) ∧ ¬ GoodApex T pos u v (sf r) := by
  intro k; set up := min 1 (rstar + 1 / (k + 1 : ℝ)); have hup_gt : rstar < up := lt_min hr_lt1 (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
  have hup_not : up ∉ S2 := fun hm => by linarith [le_csSup hS2_bdd hm]
  by_contra hall; push Not at hall
  apply hup_not
  refine ⟨⟨le_trans hrstar_ge0 (le_of_lt hup_gt), min_le_left _ _⟩, fun μ hμ => ?_⟩
  by_cases hμr : μ < rstar
  · obtain ⟨r', hr'_mem, hμ_lt⟩ := exists_lt_of_lt_csSup hS2_ne hμr; exact hr'_mem.2 μ ⟨hμ.1, le_of_lt hμ_lt⟩
  · rcases eq_or_lt_of_le (not_lt.mp hμr) with rfl | hgt
    · exact hrstar_good
    · exact hall μ hgt hμ.2
 choose rk hrk_gt hrk_le hrk_bad using hex_bad_r
 have hrk_tend : Filter.Tendsto rk Filter.atTop (nhds rstar) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
   (by simpa only [add_zero] using (tendsto_const_nhds (x := rstar)).add tendsto_one_div_add_atTop_nhds_zero_nat)
   (fun k => le_of_lt (hrk_gt k)) (fun k => le_trans (hrk_le k) (min_le_right _ _))
 rcases goodApex_limit_dichotomy hmax huv hrstar_good (hsf_cont.tendsto rstar |>.comp hrk_tend)
  hrk_bad (fun k => hsf_det (rk k) ⟨le_trans hrstar_ge0 (le_of_lt (hrk_gt k)),
   le_trans (hrk_le k) (min_le_left _ _)⟩) with
  hvtx | ⟨c, d, hcd, hsf_cd, hsf_nec, hsf_ned, _, ⟨k, p, hp_cd, hp_int⟩⟩
 · exact hdone_of_inTri (sf rstar) hrstar_good hvtx
 · exfalso
   by_cases hsame : s(c, d) = s(e1, e2)
   · have hp_e12 : p ∈ segment ℝ (pos e1) (pos e2) := by
      rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp_cd
      · rwa [segment_symm]
     exact hno_self_enter (rk k)
      ⟨le_trans hrstar_ge0 (le_of_lt (hrk_gt k)), le_trans (hrk_le k) (min_le_left _ _)⟩ p hp_e12 hp_int
   · have hmem := hmax.1.2 c d e1 e2 hcd he12 hsame ⟨hsf_cd, hsf_seg rstar ⟨hrstar_ge0, hrstar_le1⟩⟩; rcases hmem with ⟨x, hx, hxeq⟩
     rcases hx.1 with hxc | hxd
     · exact hsf_nec (hxc ▸ hxeq.symm)
     · exact hsf_ned (hxd ▸ hxeq.symm)
def IsHullEdge {n : ℕ} (pos : Fin n → Pt) (u v : Fin n) : Prop :=
 u ≠ v ∧ ∀ w : Fin n, 0 ≤ det2 (pos u) (pos v) (pos w)
lemma isHullEdge_adj {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {u v : Fin n} (hh : IsHullEdge pos u v) : T.Adj u v := by
 by_contra hnot
 obtain ⟨a, b, hab, hau, hav, hbu, hbv, ⟨p, hp_uv, hp_ab⟩⟩ := hmax.2.2 u v hh.1 hnot; have ha_pos : 0 < det2 (pos u) (pos v) (pos a) :=
  lt_of_le_of_ne (hh.2 a) (hmax.2.1 u v a hh.1 hau.symm hav.symm).symm
 have hb_pos : 0 < det2 (pos u) (pos v) (pos b) :=
  lt_of_le_of_ne (hh.2 b) (hmax.2.1 u v b hh.1 hbu.symm hbv.symm).symm
 rcases hp_uv with ⟨s1, s2, _, _, hss, hp1⟩
 have hdet0 : det2 (pos u) (pos v) p = 0 := by
  rw [← hp1, show s1 = 1 - s2 by linarith, det2_combo_right, det2_self_left, det2_self_right]; ring
 rcases hp_ab with ⟨t1, t2, ht1, ht2, hts, hp2⟩
 have hdet_pos : 0 < det2 (pos u) (pos v) p := by
  have ht1_eq : t1 = 1 - t2 := by linarith
  rw [← hp2, ht1_eq, det2_combo_right]; rcases eq_or_lt_of_le ht2 with rfl | ht2_pos
  · linarith
  · nlinarith
 linarith
lemma exists_cw_extreme_in_halfplane {n : ℕ} {pos : Fin n → Pt}
 (hgp : InGeneralPosition pos) (o : Fin n) (dir : Pt)
 (hdir : ∀ w : Fin n, w ≠ o →
  0 < dir.ofLp 0 * (ptX (pos w) - ptX (pos o)) + dir.ofLp 1 * (ptY (pos w) - ptY (pos o)) ∨
  (dir.ofLp 0 * (ptX (pos w) - ptX (pos o)) + dir.ofLp 1 * (ptY (pos w) - ptY (pos o)) = 0 ∧
   0 < -dir.ofLp 1 * (ptX (pos w) - ptX (pos o)) + dir.ofLp 0 * (ptY (pos w) - ptY (pos o))))
 (hne : (Finset.univ.erase o).Nonempty) :
 ∃ v : Fin n, IsHullEdge pos o v := by
 have htrans : ∀ a b c : Fin n, a ≠ o → b ≠ o → c ≠ o →
  0 < det2 (pos o) (pos a) (pos b) → 0 < det2 (pos o) (pos b) (pos c) →
  0 < det2 (pos o) (pos a) (pos c) := by
  intro a b c hao hbo hco hab hbc; let ux : Fin n → ℝ := fun w => dir.ofLp 0 * (ptX (pos w) - ptX (pos o)) + dir.ofLp 1 * (ptY (pos w) - ptY (pos o))
  let uy : Fin n → ℝ := fun w => -dir.ofLp 1 * (ptX (pos w) - ptX (pos o)) + dir.ofLp 0 * (ptY (pos w) - ptY (pos o))
  have hnorm : 0 < dir.ofLp 0 ^ 2 + dir.ofLp 1 ^ 2 := by
   have ha' := hdir a hao
   by_contra h0
   have hd0 : dir.ofLp 0 = 0 := by nlinarith [sq_nonneg (dir.ofLp 0), sq_nonneg (dir.ofLp 1)]
   have hd1 : dir.ofLp 1 = 0 := by nlinarith [sq_nonneg (dir.ofLp 0), sq_nonneg (dir.ofLp 1)]
   rcases ha' with h | ⟨_, h⟩ <;> simp [hd0, hd1] at h
  have hdet_u : ∀ x y : Fin n, (dir.ofLp 0 ^ 2 + dir.ofLp 1 ^ 2) * det2 (pos o) (pos x) (pos y) =
   ux x * uy y - uy x * ux y := fun x y => by
   dsimp only [ux, uy]; unfold det2; ring
  have h1 : 0 < ux a * uy b - uy a * ux b := by rw [← hdet_u]; exact mul_pos hnorm hab
  have h2 : 0 < ux b * uy c - uy b * ux c := by rw [← hdet_u]; exact mul_pos hnorm hbc
  have h3 : 0 < ux a * uy c - uy a * ux c := by
   rcases hdir b hbo with hbx | ⟨hbx0, hby_pos⟩
   · have hid : ux b * (ux a * uy c - uy a * ux c) =
      ux c * (ux a * uy b - uy a * ux b) + ux a * (ux b * uy c - uy b * ux c) := by ring
     have hax_nn : 0 ≤ ux a := by rcases hdir a hao with h | ⟨h, _⟩ <;> linarith
     have hcx_nn : 0 ≤ ux c := by rcases hdir c hco with h | ⟨h, _⟩ <;> linarith
     rcases eq_or_lt_of_le hax_nn with hax0 | hax_pos
     · rcases eq_or_lt_of_le hcx_nn with hcx0 | hcx_pos
       · exfalso; have hay_pos : 0 < uy a := (hdir a hao).resolve_left (by linarith) |>.2; have hcy_pos : 0 < uy c := (hdir c hco).resolve_left (by linarith) |>.2
         have : ux a * uy b - uy a * ux b < 0 := by rw [← hax0, zero_mul, zero_sub]; nlinarith
         linarith
       · have hpos : 0 < ux b * (ux a * uy c - uy a * ux c) := by rw [hid]; nlinarith
         exact pos_of_mul_pos_right hpos (le_of_lt hbx)
     · have hpos : 0 < ux b * (ux a * uy c - uy a * ux c) := by rw [hid]; nlinarith
       exact pos_of_mul_pos_right hpos (le_of_lt hbx)
   ·
    exfalso; have hcx_nn : 0 ≤ ux c := by rcases hdir c hco with h | ⟨h, _⟩ <;> linarith
    dsimp only [ux] at h2; rw [hbx0, zero_mul, zero_sub] at h2; nlinarith
  exact pos_of_mul_pos_right (by rw [hdet_u]; exact h3) (le_of_lt hnorm)
 have hmin : ∀ S : VSet n, S.Nonempty → (∀ w ∈ S, w ≠ o) →
  ∃ v ∈ S, ∀ w ∈ S, w ≠ v → 0 < det2 (pos o) (pos v) (pos w) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a S ha ih =>
   intro _ hne_o
   by_cases hSe : S.Nonempty
   · obtain ⟨v, hvS, hvmin⟩ := ih hSe (fun w hw => hne_o w (Finset.mem_insert_of_mem hw)); have hao : a ≠ o := hne_o a (Finset.mem_insert_self _ _); have hvo : v ≠ o := hne_o v (Finset.mem_insert_of_mem hvS)
     have hav : a ≠ v := fun h => ha (h ▸ hvS)
     rcases lt_or_gt_of_ne (hgp o a v hao.symm hvo.symm hav) with hlt | hgt
     · refine ⟨v, Finset.mem_insert_of_mem hvS, fun w hw hwv => ?_⟩
       rcases Finset.mem_insert.mp hw with rfl | hwS
       · rw [det2_swap23]; linarith
       · exact hvmin w hwS hwv
     · refine ⟨a, Finset.mem_insert_self _ _, fun w hw hwa => ?_⟩
       rcases Finset.mem_insert.mp hw with rfl | hwS
       · exact absurd rfl hwa
       · by_cases hwv : w = v
         · subst hwv; exact hgt
         · exact htrans a v w hao hvo (hne_o w (Finset.mem_insert_of_mem hwS)) hgt (hvmin w hwS hwv)
   · rw [Finset.not_nonempty_iff_eq_empty] at hSe; subst hSe; exact ⟨a, Finset.mem_singleton_self _, fun w hw hwa => absurd (Finset.mem_singleton.mp hw) hwa⟩
 obtain ⟨v, hv_mem, hv_min⟩ := hmin (Finset.univ.erase o) hne (fun w hw => (Finset.mem_erase.mp hw).1); have hvo : v ≠ o := (Finset.mem_erase.mp hv_mem).1; refine ⟨v, hvo.symm, fun w => ?_⟩
 by_cases hwo : w = o
 · subst hwo; rw [det2_self_left]
 · by_cases hwv : w = v
   · subst hwv; rw [det2_self_right]
   · exact le_of_lt (hv_min w (Finset.mem_erase.mpr ⟨hwo, Finset.mem_univ _⟩) hwv)
lemma hullEdge_next_unique {n : ℕ} {pos : Fin n → Pt}
 (hgp : InGeneralPosition pos) {u v₁ v₂ : Fin n}
 (h1 : IsHullEdge pos u v₁) (h2 : IsHullEdge pos u v₂) : v₁ = v₂ := by
 by_contra hne
 have ha := h1.2 v₂; have hb := h2.2 v₁; rw [det2_swap23] at hb; exact hgp u v₁ v₂ h1.1 h2.1 hne (by linarith)
lemma hullEdge_prev_unique {n : ℕ} {pos : Fin n → Pt}
 (hgp : InGeneralPosition pos) {u₁ u₂ v : Fin n}
 (h1 : IsHullEdge pos u₁ v) (h2 : IsHullEdge pos u₂ v) : u₁ = u₂ := by
 by_contra hne
 have ha := h1.2 u₂; have hb := h2.2 u₁; have h1' : det2 (pos u₁) (pos v) (pos u₂) = - det2 (pos u₂) (pos v) (pos u₁) := by unfold det2; ring
 exact hgp u₁ v u₂ h1.1 hne h2.1.symm (by linarith)
lemma exists_hullEdge_from_incoming {n : ℕ} {pos : Fin n → Pt}
 (hinj : Function.Injective pos) (hgp : InGeneralPosition pos) {p o : Fin n}
 (hpo : IsHullEdge pos p o) :
 ∃ q : Fin n, IsHullEdge pos o q := by
 set dir : Pt := mkPt (-(ptY (pos o) - ptY (pos p))) (ptX (pos o) - ptX (pos p)); apply exists_cw_extreme_in_halfplane hgp o dir _ ⟨p, Finset.mem_erase.mpr ⟨hpo.1, Finset.mem_univ _⟩⟩
 intro w hwo; have hdot : dir.ofLp 0 * (ptX (pos w) - ptX (pos o)) + dir.ofLp 1 * (ptY (pos w) - ptY (pos o)) =
  det2 (pos p) (pos o) (pos w) := by
  have h0 : dir.ofLp 0 = -(ptY (pos o) - ptY (pos p)) := ptX_mkPt _ _; have h1 : dir.ofLp 1 = ptX (pos o) - ptX (pos p) := ptY_mkPt _ _; rw [h0, h1]; unfold det2; ring
 rw [hdot]
 by_cases hwp : w = p
 · subst hwp; right; refine ⟨det2_self_left _ _, ?_⟩
   have h0 : dir.ofLp 0 = -(ptY (pos o) - ptY (pos w)) := ptX_mkPt _ _; have h1 : dir.ofLp 1 = ptX (pos o) - ptX (pos w) := ptY_mkPt _ _; rw [h0, h1]
   have hval : -((ptX (pos o) - ptX (pos w))) * (ptX (pos w) - ptX (pos o)) +
    (-(ptY (pos o) - ptY (pos w))) * (ptY (pos w) - ptY (pos o)) =
    (ptX (pos o) - ptX (pos w)) ^ 2 + (ptY (pos o) - ptY (pos w)) ^ 2 := by ring
   rw [hval]; have hne : pos o ≠ pos w := fun h => hwo (hinj h).symm
   have : ptX (pos o) - ptX (pos w) ≠ 0 ∨ ptY (pos o) - ptY (pos w) ≠ 0 := by
    by_contra h; push Not at h; apply hne; rw [pt_eq_iff]; constructor <;> linarith
   rcases this with hx | hy
   · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (ptY (pos o) - ptY (pos w))]
   · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (ptX (pos o) - ptX (pos w))]
 · left; exact lt_of_le_of_ne (hpo.2 w) (hgp p o w hpo.1 (Ne.symm hwp) (Ne.symm hwo)).symm
lemma exists_hull_cycle {n : ℕ} (hn : 3 ≤ n) {pos : Fin n → Pt}
 (hinj : Function.Injective pos) (hgp : InGeneralPosition pos) :
 ∃ C : List (Fin n),
  3 ≤ C.length ∧
  C.Nodup ∧
  (∀ i : ℕ, (hi : i < C.length) →
   IsHullEdge pos (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ∧
  (∀ u v : Fin n, IsHullEdge pos u v →
   ∃ (i : ℕ) (hi : i < C.length),
    C[i]'hi = u ∧ C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = v) := by
 classical
 have hne_univ : (Finset.univ : VSet n).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩; obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ (fun w => ptX (pos w)) hne_univ
 let Xmin : VSet n := Finset.univ.filter fun w => ptX (pos w) = ptX (pos v₀)
 have hXmin_ne : Xmin.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩; obtain ⟨v₀', hv₀'_mem, hv₀'_min⟩ := Finset.exists_min_image Xmin (fun w => ptY (pos w)) hXmin_ne
 have hv₀'_x : ptX (pos v₀') = ptX (pos v₀) := (Finset.mem_filter.mp hv₀'_mem).2; have hv₀'_ext : ∃ v₁, IsHullEdge pos v₀' v₁ := by
  apply exists_cw_extreme_in_halfplane hgp v₀' (mkPt 1 0) _
   ⟨⟨if v₀'.val = 0 then 1 else 0, by split_ifs <;> omega⟩,
    Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega, Finset.mem_univ _⟩⟩
  intro w hw; have h0 : (mkPt 1 0).ofLp 0 = 1 := ptX_mkPt 1 0; have h1 : (mkPt 1 0).ofLp 1 = 0 := ptY_mkPt 1 0; rw [h0, h1]; simp only [one_mul, zero_mul, add_zero, neg_zero, zero_add]
  have hx_le : ptX (pos v₀') ≤ ptX (pos w) := by rw [hv₀'_x]; exact hv₀_min w (Finset.mem_univ _)
  rcases eq_or_lt_of_le hx_le with hxeq | hxlt
  · right; have hw_in : w ∈ Xmin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxeq.symm.trans hv₀'_x⟩; have hy_le : ptY (pos v₀') ≤ ptY (pos w) := hv₀'_min w hw_in
    have hy_ne : ptY (pos w) ≠ ptY (pos v₀') := fun h => hw (hinj (pt_eq_iff _ _ |>.mpr ⟨hxeq.symm, h⟩))
    exact ⟨by linarith, by linarith [lt_of_le_of_ne hy_le hy_ne.symm]⟩
  · left; linarith
 obtain ⟨v₁, hv01⟩ := hv₀'_ext; let step : { p : Fin n × Fin n // IsHullEdge pos p.1 p.2 } → { p : Fin n × Fin n // IsHullEdge pos p.1 p.2 } :=
  fun ⟨⟨a, b⟩, hab⟩ =>
   ⟨(b, Classical.choose (exists_hullEdge_from_incoming hinj hgp hab)),
    Classical.choose_spec (exists_hullEdge_from_incoming hinj hgp hab)⟩
 let walk : ℕ → { p : Fin n × Fin n // IsHullEdge pos p.1 p.2 } :=
  Nat.rec ⟨(v₀', v₁), hv01⟩ (fun _ prev => step prev)
 let seq : ℕ → Fin n := fun k => (walk k).1.1
 have hseq_step : ∀ k, IsHullEdge pos (seq k) (seq (k + 1)) := fun k => by
  have h1 : (walk (k + 1)).1.1 = (walk k).1.2 := rfl; simpa [seq, h1] using (walk k).2
 have hex_rep : ∃ m : ℕ, 1 ≤ m ∧ ∃ j < m, seq m = seq j := by
  have hnot_inj : ¬ Set.InjOn seq (Finset.range (n + 1) : Set ℕ) := by
   intro hinj_s; have hcard := Finset.card_image_of_injOn hinj_s; have hle : ((Finset.range (n + 1)).image seq).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _; rw [hcard, Finset.card_range, Fintype.card_fin] at hle
   omega
  unfold Set.InjOn at hnot_inj; push Not at hnot_inj; rcases hnot_inj with ⟨a, ha, b, hb, hab_eq, hab_ne⟩
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact ⟨b, by omega, a, hlt, hab_eq.symm⟩
  · exact ⟨a, by omega, b, hgt, hab_eq⟩
 let m := Nat.find hex_rep; have hm_spec : 1 ≤ m ∧ ∃ j < m, seq m = seq j := Nat.find_spec hex_rep; have hm_min : ∀ k < m, ∀ j < k, seq k ≠ seq j := fun k hk j hjk hseq_eq =>
  Nat.find_min hex_rep hk ⟨by omega, j, hjk, hseq_eq⟩
 have hm_eq0 : seq m = seq 0 := by
  rcases hm_spec.2 with ⟨j, hjm, hmj⟩
  by_cases hj0 : j = 0
  · rwa [hj0] at hmj
  · exfalso; have hstep_m : IsHullEdge pos (seq (m - 1)) (seq j) := by
     have := hseq_step (m - 1); rwa [Nat.sub_add_cancel hm_spec.1, hmj] at this
    have hstep_j : IsHullEdge pos (seq (j - 1)) (seq j) := by
     have := hseq_step (j - 1); rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
    have hprev := hullEdge_prev_unique hgp hstep_m hstep_j; exact hm_min (m - 1) (by omega) (j - 1) (by omega) hprev
 have hm3 : 3 ≤ m := by
  have hm_ne1 : m ≠ 1 := fun h => by
   have := hseq_step 0; simp only [zero_add] at this; rw [← h, hm_eq0] at this; exact this.1 rfl
  have hm_ne2 : m ≠ 2 := fun h => by
   have h01 : IsHullEdge pos (seq 0) (seq 1) := by simpa using hseq_step 0
   have h10 : IsHullEdge pos (seq 1) (seq 0) := by
    have := hseq_step 1; rw [show (1 + 1 : ℕ) = m by omega, hm_eq0] at this; exact this
   have hex3 : ∃ w : Fin n, w ≠ seq 0 ∧ w ≠ seq 1 := by
    have hlt : ({seq 0, seq 1} : VSet n).card < (Finset.univ : VSet n).card := by
     rw [Finset.card_univ, Fintype.card_fin]; have := Finset.card_le_two (a := seq 0) (b := seq 1); omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; exact ⟨w, hw.1, hw.2⟩
   rcases hex3 with ⟨w, hw0, hw1⟩
   have ha := h01.2 w; have hb := h10.2 w; rw [det2_swap12] at hb; exact hgp (seq 0) (seq 1) w h01.1 hw0.symm hw1.symm (by linarith)
  omega
 let C : List (Fin n) := (List.range m).map seq; have hC_len : C.length = m := by simp [C]
 have hC_get : ∀ i (hi : i < C.length), C[i]'hi = seq i := fun i hi => by
  simp [C]
 have hC_nd : C.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ hij; simp only [hC_get] at hij
  ext
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij.symm (hm_min j (by omega) i hlt)
  · exact heq
  · exact absurd hij (hm_min i (by omega) j hgt)
 have hC_edges : ∀ i : ℕ, (hi : i < C.length) →
  IsHullEdge pos (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  intro i hi; rw [hC_get i hi, hC_get]
  by_cases hlast : i + 1 = m
  · have hmod : (i + 1) % C.length = 0 := by rw [hC_len, hlast, Nat.mod_self]
    rw [hmod, ← hm_eq0, ← hlast]; exact hseq_step i
  · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega); rw [hmod]; exact hseq_step i
 refine ⟨C, by omega, hC_nd, hC_edges, ?_⟩
 intro u v huv; have hu_in : u ∈ C := by
  by_contra hu_not
  have hpos_edge : ∀ i (hi : i < m),
   0 < det2 (pos (seq i)) (pos (seq ((i + 1) % m))) (pos u) := fun i hi => by
   have hh := hC_edges i (by omega); rw [hC_get i (by omega), hC_get ((i + 1) % C.length) (Nat.mod_lt _ (by omega)), hC_len] at hh
   have hu1 : u ≠ seq i := fun h => hu_not (by rw [h]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
   have hu2 : u ≠ seq ((i + 1) % m) := fun h =>
    hu_not (by rw [h]; exact List.mem_map.mpr ⟨(i + 1) % m, List.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)
   exact lt_of_le_of_ne (hh.2 u) (hgp (seq i) (seq ((i + 1) % m)) u hh.1 hu1.symm hu2.symm).symm
  let J : Finset ℕ := (Finset.range (m - 1)).filter fun j =>
   1 ≤ j ∧ 0 < det2 (pos (seq 0)) (pos (seq j)) (pos u)
  have h1_in : 1 ∈ J := by
   refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, ?_⟩
   simpa [Nat.mod_eq_of_lt (show 1 < m by omega)] using hpos_edge 0 (by omega)
  let j := J.max' ⟨1, h1_in⟩; have hj_mem : j ∈ J := Finset.max'_mem J ⟨1, h1_in⟩; have hj_lt : j < m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1; have hj_ge1 : 1 ≤ j := (Finset.mem_filter.mp hj_mem).2.1
  have hj_pos : 0 < det2 (pos (seq 0)) (pos (seq j)) (pos u) := (Finset.mem_filter.mp hj_mem).2.2; have hjp1_pos : 0 < det2 (pos (seq (j + 1))) (pos (seq 0)) (pos u) := by
   by_cases hlast : j + 1 = m - 1
   · have he := hpos_edge (m - 1) (by omega); have hmod : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
     rw [hmod] at he; rwa [hlast]
   · have hnot : j + 1 ∉ J := fun hm' => by
      have := Finset.le_max' J (j + 1) hm'; omega
     simp only [J, Finset.mem_filter, Finset.mem_range, not_and] at hnot; have hle : det2 (pos (seq 0)) (pos (seq (j + 1))) (pos u) ≤ 0 :=
      not_lt.mp (hnot (by omega) (by omega))
     have hne0 : seq 0 ≠ seq (j + 1) := Ne.symm (hm_min (j + 1) (by omega) 0 (by omega)); have hu0 : u ≠ seq 0 := fun h => hu_not (by rw [h]; exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
     have huj1 : u ≠ seq (j + 1) := fun h => hu_not (by rw [h]; exact List.mem_map.mpr ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩)
     have hlt : det2 (pos (seq 0)) (pos (seq (j + 1))) (pos u) < 0 :=
      lt_of_le_of_ne hle (hgp (seq 0) (seq (j + 1)) u hne0 hu0.symm huj1.symm)
     rw [det2_swap12]; linarith
  have hjj1_pos : 0 < det2 (pos (seq j)) (pos (seq (j + 1))) (pos u) := by
   have he := hpos_edge j (by omega); rwa [Nat.mod_eq_of_lt (show j + 1 < m by omega)] at he
  have hu_int : inIntTri (pos (seq 0)) (pos (seq j)) (pos (seq (j + 1))) (pos u) :=
   ⟨hj_pos, hjj1_pos, hjp1_pos⟩
  have hv_bary := det2_barycentric_vec (pos (seq 0)) (pos (seq j)) (pos (seq (j + 1))) (pos u); have hsum_bary := det2_barycentric_sum (pos (seq 0)) (pos (seq j)) (pos (seq (j + 1))) (pos u)
  have hlin : det2 (pos (seq 0)) (pos (seq j)) (pos (seq (j + 1))) * det2 (pos u) (pos v) (pos u) =
   det2 (pos (seq j)) (pos (seq (j + 1))) (pos u) * det2 (pos u) (pos v) (pos (seq 0)) +
   det2 (pos (seq (j + 1))) (pos (seq 0)) (pos u) * det2 (pos u) (pos v) (pos (seq j)) +
   det2 (pos (seq 0)) (pos (seq j)) (pos u) * det2 (pos u) (pos v) (pos (seq (j + 1))) := by
   have hx' := congrArg ptX hv_bary; have hy' := congrArg ptY hv_bary; simp only [ptX_smul, ptY_smul, ptX_add, ptY_add] at hx' hy'; unfold det2 at hx' hy' hsum_bary ⊢; nlinarith
  rw [det2_self_left, mul_zero] at hlin
  have h0_nn := huv.2 (seq 0); have hj_nn := huv.2 (seq j); have hj1_nn := huv.2 (seq (j + 1)); have h0_eq : det2 (pos u) (pos v) (pos (seq 0)) = 0 := by nlinarith
  have hj_eq : det2 (pos u) (pos v) (pos (seq j)) = 0 := by nlinarith
  have h0j_ne : seq 0 ≠ seq j := Ne.symm (hm_min j (by omega) 0 (by omega)); have hu0 : u ≠ seq 0 := fun h => hu_not (by rw [h]; exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
  have huj : u ≠ seq j := fun h => hu_not (by rw [h]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
  by_cases hv0 : v = seq 0
  · exact hgp u v (seq j) huv.1 huj (hv0 ▸ h0j_ne) hj_eq
  · exact hgp u v (seq 0) huv.1 hu0 hv0 h0_eq
 rcases List.mem_iff_getElem.mp hu_in with ⟨i, hi, hui⟩
 have hedge_i := hC_edges i hi; rw [hui] at hedge_i; exact ⟨i, hi, hui, hullEdge_next_unique hgp hedge_i huv⟩
def cross2 (u v : Pt) : ℝ :=
 ptX u * ptY v - ptY u * ptX v
lemma cCrossR (d : Pt) : Continuous (fun q => cross2 d q) :=
 (continuous_const.mul continuous_ptY).sub (continuous_const.mul continuous_ptX)
@[simp] lemma cross2_neg_right (u v : Pt) :
 cross2 u (-v) = - cross2 u v := by
 unfold cross2; simp [ptX, ptY]; ring
lemma cross2_sub_eq_det2 (a b c : Pt) :
 cross2 (b - a) (c - a) = det2 a b c := by
 unfold cross2 det2; simp only [ptX_sub, ptY_sub]
lemma exists_generic_ray {n : ℕ} {pos : Fin n → Pt}
 (hinj : Function.Injective pos) :
 ∃ d : Pt, ∀ a b : Fin n, a ≠ b → cross2 d (pos b - pos a) ≠ 0 := by
 let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
 let bad : Fin n × Fin n → Set ℝ := fun p =>
  { m : ℝ | cross2 (mkPt 1 m) (pos p.2 - pos p.1) = 0 }
 have hfin : ∀ p ∈ pairs, (bad p).Finite := by
  intro ⟨a, b⟩ hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; have hab : pos b ≠ pos a := fun h => hp (hinj h).symm
  by_cases hx : ptX (pos b) - ptX (pos a) = 0
  · have hy : ptY (pos b) - ptY (pos a) ≠ 0 := fun hy =>
     hab (pt_eq_iff _ _ |>.mpr ⟨by linarith, by linarith⟩)
    have hemp : bad (a, b) = ∅ := by
     ext m; simp only [bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; unfold cross2; simp only [ptX_mkPt, ptY_mkPt, ptX_sub, ptY_sub, hx, mul_zero, sub_zero, one_mul]; exact hy
    rw [hemp]; exact Set.finite_empty
  · have hsub : bad (a, b) ⊆ {(ptY (pos b) - ptY (pos a)) / (ptX (pos b) - ptX (pos a))} := by
     intro m hm; simp only [bad, Set.mem_ofPred_eq, cross2, ptX_mkPt, ptY_mkPt, ptX_sub, ptY_sub, one_mul] at hm; simp only [Set.mem_singleton_iff]
     field_simp [hx]; linarith
    exact (Set.finite_singleton _).subset hsub
 have hU : (⋃ p ∈ pairs, bad p).Finite := pairs.finite_toSet.biUnion hfin
 obtain ⟨m, hm⟩ := (Set.infinite_univ.sdiff hU).nonempty; refine ⟨mkPt 1 m, fun a b hab hzero => hm.2 ?_⟩
 exact Set.mem_iUnion₂.mpr ⟨(a, b), by simp [pairs, hab], hzero⟩
def IsGenericPt {n : ℕ} (pos : Fin n → Pt)
 (d x : Pt) : Prop :=
 (∀ a : Fin n, cross2 d (pos a - x) ≠ 0) ∧
 (∀ a b : Fin n, a ≠ b → det2 (pos a) (pos b) x ≠ 0)
lemma exists_genericPt_in_ball {n : ℕ} {pos : Fin n → Pt}
 (hinj : Function.Injective pos) {d : Pt}
 (hd_ne : d ≠ 0) (c : Pt) {r : ℝ} (hr : 0 < r) :
 ∃ x ∈ Metric.ball c r, IsGenericPt pos d x := by
 let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
 have hlin_fin : ∀ u : Pt, u ≠ 0 →
  { s : ℝ | cross2 (mkPt 1 s) u = 0 }.Finite := by
  intro u hu
  by_cases hx : ptX u = 0
  · have hy : ptY u ≠ 0 := fun hy => hu (pt_eq_iff _ _ |>.mpr ⟨hx, hy⟩)
    have hemp : { s : ℝ | cross2 (mkPt 1 s) u = 0 } = ∅ := by
     ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, cross2,
      ptX_mkPt, ptY_mkPt, hx, mul_zero, sub_zero, one_mul]; exact hy
    rw [hemp]; exact Set.finite_empty
  · have hsub : { s : ℝ | cross2 (mkPt 1 s) u = 0 } ⊆ {ptY u / ptX u} := by
     intro s hs; simp only [Set.mem_ofPred_eq, cross2, ptX_mkPt, ptY_mkPt, one_mul] at hs; simp only [Set.mem_singleton_iff]; field_simp [hx]; linarith
    exact (Set.finite_singleton _).subset hsub
 have hU_dir : ({ s : ℝ | cross2 (mkPt 1 s) d = 0 } ∪
  ⋃ p ∈ pairs, { s : ℝ | cross2 (mkPt 1 s) (pos p.2 - pos p.1) = 0 }).Finite :=
  (hlin_fin d hd_ne).union (pairs.finite_toSet.biUnion fun ⟨a, b⟩ hp => by
   simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hlin_fin _ (sub_ne_zero.mpr fun h => hp (hinj h).symm))
 obtain ⟨s, hs⟩ := (Set.infinite_univ.sdiff hU_dir).nonempty; set v : Pt := mkPt 1 s; have hv_d : cross2 d v ≠ 0 := by
  intro h; apply hs.2; left; simp only [Set.mem_ofPred_eq]; have : cross2 v d = - cross2 d v := by unfold cross2; ring
  linarith
 have hv_ab : ∀ a b : Fin n, a ≠ b → cross2 (pos b - pos a) v ≠ 0 := by
  intro a b hab h; apply hs.2; right; refine Set.mem_iUnion₂.mpr ⟨(a, b), by simp [pairs, hab], ?_⟩
  simp only [Set.mem_ofPred_eq]; have : cross2 v (pos b - pos a) = - cross2 (pos b - pos a) v := by unfold cross2; ring
  linarith
 have hbad1 : (⋃ a : Fin n, { t : ℝ | cross2 d (pos a - (c + t • v)) = 0 }).Finite :=
  Set.finite_iUnion fun a => by
   have hsub : { t : ℝ | cross2 d (pos a - (c + t • v)) = 0 } ⊆ {cross2 d (pos a - c) / cross2 d v} := by
    intro t ht; simp only [Set.mem_ofPred_eq] at ht; have heq : cross2 d (pos a - (c + t • v)) = cross2 d (pos a - c) - t * cross2 d v := by
     unfold cross2; simp only [ptX_sub, ptY_sub, ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
    rw [heq] at ht; simp only [Set.mem_singleton_iff]; field_simp [hv_d]; linarith
   exact (Set.finite_singleton _).subset hsub
 have hbad2 : (⋃ p ∈ pairs, { t : ℝ | det2 (pos p.1) (pos p.2) (c + t • v) = 0 }).Finite :=
  pairs.finite_toSet.biUnion fun ⟨a, b⟩ hp => by
   simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp; have hne := hv_ab a b hp; have hsub : { t : ℝ | det2 (pos a) (pos b) (c + t • v) = 0 } ⊆
    {- det2 (pos a) (pos b) c / cross2 (pos b - pos a) v} := by
    intro t ht; simp only [Set.mem_ofPred_eq] at ht; have heq : det2 (pos a) (pos b) (c + t • v) = det2 (pos a) (pos b) c + t * cross2 (pos b - pos a) v := by
     unfold det2 cross2; simp only [ptX_sub, ptY_sub, ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
    rw [heq] at ht; simp only [Set.mem_singleton_iff]; field_simp [hne]; linarith
   exact (Set.finite_singleton _).subset hsub
 set ε : ℝ := r / (‖v‖ + 1); have hε_pos : 0 < ε := div_pos hr (by linarith [norm_nonneg v]); obtain ⟨t, ht_ioo, ht_ok⟩ := ((Set.Ioo_infinite hε_pos).sdiff (hbad1.union hbad2)).nonempty; refine ⟨c + t • v, ?_, ?_, ?_⟩
 · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_ioo.1]; have hlt : t * (‖v‖ + 1) < r := (lt_div_iff₀ (by linarith [norm_nonneg v])).mp ht_ioo.2; nlinarith [ht_ioo.1]
 · intro a ha; apply ht_ok; left; exact Set.mem_iUnion.mpr ⟨a, ha⟩
 · intro a b hab hdet; apply ht_ok; right; exact Set.mem_iUnion₂.mpr ⟨(a, b), by simp [pairs, hab], hdet⟩
noncomputable def rayBit (d x a b : Pt) : ZMod 2 :=
 if cross2 d (a - x) * cross2 d (b - x) < 0 ∧ 0 < det2 a b x * cross2 d (b - a) then 1 else 0
lemma rayBit_symm (d x a b : Pt) :
 rayBit d x a b = rayBit d x b a := by
 unfold rayBit; have h1 : cross2 d (a - x) * cross2 d (b - x) = cross2 d (b - x) * cross2 d (a - x) := mul_comm _ _; have h2 : det2 a b x * cross2 d (b - a) = det2 b a x * cross2 d (a - b) := by
  unfold det2 cross2; simp only [ptX_sub, ptY_sub]; ring
 rw [h1, h2]
noncomputable def rayEdgeBit {n : ℕ} (pos : Fin n → Pt)
 (d x : Pt) : Sym2 (Fin n) → ZMod 2 :=
 Sym2.lift ⟨fun a b => rayBit d x (pos a) (pos b), fun a b => rayBit_symm d x (pos a) (pos b)⟩
@[simp] lemma rayEdgeBit_mk {n : ℕ} (pos : Fin n → Pt)
 (d x : Pt) (a b : Fin n) :
 rayEdgeBit pos d x s(a, b) = rayBit d x (pos a) (pos b) := rfl
noncomputable def edgeParity {n : ℕ} (pos : Fin n → Pt)
 (d x : Pt) (E : ESet n) : ZMod 2 :=
 ∑ e ∈ E, rayEdgeBit pos d x e
open Classical in
lemma tri_rayParity {d x a b c : Pt}
 (hpos : 0 < det2 a b c)
 (hsa : cross2 d (a - x) ≠ 0) (hsb : cross2 d (b - x) ≠ 0) (hsc : cross2 d (c - x) ≠ 0)
 (h1 : det2 a b x ≠ 0) (h2 : det2 b c x ≠ 0) (h3 : det2 c a x ≠ 0) :
 rayBit d x a b + rayBit d x b c + rayBit d x c a =
  if inIntTri a b c x then (1 : ZMod 2) else 0 := by
 set sa := cross2 d (a - x); set sb := cross2 d (b - x); set sc := cross2 d (c - x); set d1 := det2 a b x; set d2 := det2 b c x; set d3 := det2 c a x; have hsum : d1 + d2 + d3 = det2 a b c := det2_barycentric_sum a b c x
 have hlin : d2 * sa + d3 * sb + d1 * sc = 0 := by
  unfold d1 d2 d3 sa sb sc det2 cross2; simp only [ptX_sub, ptY_sub]; ring
 have hba : cross2 d (b - a) = sb - sa := by
  unfold sa sb cross2; simp only [ptX_sub, ptY_sub]; ring
 have hcb : cross2 d (c - b) = sc - sb := by
  unfold sb sc cross2; simp only [ptX_sub, ptY_sub]; ring
 have hac : cross2 d (a - c) = sa - sc := by
  unfold sa sc cross2; simp only [ptX_sub, ptY_sub]; ring
 have hmain : ∀ (p q r e1 e2 e3 : ℝ),
  p < 0 → 0 < q → 0 < r → e1 ≠ 0 → e2 ≠ 0 → e3 ≠ 0 →
  0 < e1 + e2 + e3 → e2 * p + e3 * q + e1 * r = 0 →
  (if p * q < 0 ∧ 0 < e1 * (q - p) then (1 : ZMod 2) else 0) +
  (if q * r < 0 ∧ 0 < e2 * (r - q) then (1 : ZMod 2) else 0) +
  (if r * p < 0 ∧ 0 < e3 * (p - r) then (1 : ZMod 2) else 0) =
  if (0 < e1 ∧ 0 < e2 ∧ 0 < e3) then (1 : ZMod 2) else 0 := by
  intro p q r e1 e2 e3 hp hq hr he1 he2 he3 hsum' hlin'; have hpq : p * q < 0 := mul_neg_of_neg_of_pos hp hq; have hqr : ¬ (q * r < 0) := not_lt.mpr (le_of_lt (mul_pos hq hr))
  have hrp : r * p < 0 := mul_neg_of_pos_of_neg hr hp; have hqp : 0 < q - p := by linarith
  have hpr : p - r < 0 := by linarith
  simp only [hpq, hqr, hrp, true_and, false_and, ↓reduceIte, add_zero]; rcases lt_or_gt_of_ne he1 with he1n | he1p <;> rcases lt_or_gt_of_ne he3 with he3n | he3p
  · exfalso; have he2n : e2 < 0 := by nlinarith
    linarith
  · have ha1 : ¬ (0 < e1 * (q - p)) := not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos he1n hqp)); have ha3 : ¬ (0 < e3 * (p - r)) := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg he3p hpr))
    have hni : ¬ (0 < e1 ∧ 0 < e2 ∧ 0 < e3) := fun h => by linarith [h.1]
    simp [ha1, ha3, hni]
  · have ha1 : 0 < e1 * (q - p) := mul_pos he1p hqp; have ha3 : 0 < e3 * (p - r) := mul_pos_of_neg_of_neg he3n hpr; have hni : ¬ (0 < e1 ∧ 0 < e2 ∧ 0 < e3) := fun h => by linarith [h.2.2]
    simp [ha1, ha3, hni]; decide
  · have he2p : 0 < e2 := by nlinarith
    have ha1 : 0 < e1 * (q - p) := mul_pos he1p hqp; have ha3 : ¬ (0 < e3 * (p - r)) := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg he3p hpr)); simp [ha1, ha3, he1p, he2p, he3p]
 have hmain_pos : ∀ (p q r e1 e2 e3 : ℝ),
  0 < p → q < 0 → r < 0 → e1 ≠ 0 → e2 ≠ 0 → e3 ≠ 0 →
  0 < e1 + e2 + e3 → e2 * p + e3 * q + e1 * r = 0 →
  (if p * q < 0 ∧ 0 < e1 * (q - p) then (1 : ZMod 2) else 0) +
  (if q * r < 0 ∧ 0 < e2 * (r - q) then (1 : ZMod 2) else 0) +
  (if r * p < 0 ∧ 0 < e3 * (p - r) then (1 : ZMod 2) else 0) =
  if (0 < e1 ∧ 0 < e2 ∧ 0 < e3) then (1 : ZMod 2) else 0 := by
  intro p q r e1 e2 e3 hp hq hr he1 he2 he3 hsum' hlin'; have hpq : p * q < 0 := mul_neg_of_pos_of_neg hp hq; have hqr : ¬ (q * r < 0) := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hq hr))
  have hrp : r * p < 0 := mul_neg_of_neg_of_pos hr hp; have hqp : q - p < 0 := by linarith
  have hpr : 0 < p - r := by linarith
  simp only [hpq, hqr, hrp, true_and, false_and, ↓reduceIte, add_zero]; rcases lt_or_gt_of_ne he1 with he1n | he1p <;> rcases lt_or_gt_of_ne he3 with he3n | he3p
  · exfalso; have he2n : e2 < 0 := by nlinarith
    linarith
  · have ha1 : 0 < e1 * (q - p) := mul_pos_of_neg_of_neg he1n hqp; have ha3 : 0 < e3 * (p - r) := mul_pos he3p hpr; have hni : ¬ (0 < e1 ∧ 0 < e2 ∧ 0 < e3) := fun h => by linarith [h.1]
    simp [ha1, ha3, hni]; decide
  · have ha1 : ¬ (0 < e1 * (q - p)) := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg he1p hqp)); have ha3 : ¬ (0 < e3 * (p - r)) := not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos he3n hpr))
    have hni : ¬ (0 < e1 ∧ 0 < e2 ∧ 0 < e3) := fun h => by linarith [h.2.2]
    simp [ha1, ha3, hni]
  · have he2p : 0 < e2 := by nlinarith
    have ha1 : ¬ (0 < e1 * (q - p)) := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg he1p hqp)); have ha3 : 0 < e3 * (p - r) := mul_pos he3p hpr; simp [ha1, ha3, he1p, he2p, he3p]
 have hdec : (if inIntTri a b c x then (1 : ZMod 2) else 0) =
  if (0 < d1 ∧ 0 < d2 ∧ 0 < d3) then (1 : ZMod 2) else 0 := by
  unfold inIntTri; dsimp only [d1, d2, d3]; split_ifs <;> rfl
 rw [hdec]; unfold rayBit; change (if sa * sb < 0 ∧ 0 < d1 * cross2 d (b - a) then (1 : ZMod 2) else 0) +
  (if sb * sc < 0 ∧ 0 < d2 * cross2 d (c - b) then (1 : ZMod 2) else 0) +
  (if sc * sa < 0 ∧ 0 < d3 * cross2 d (a - c) then (1 : ZMod 2) else 0) =
  if (0 < d1 ∧ 0 < d2 ∧ 0 < d3) then (1 : ZMod 2) else 0
 rw [hba, hcb, hac]; rcases lt_or_gt_of_ne hsa with hsan | hsap <;>
  rcases lt_or_gt_of_ne hsb with hsbn | hsbp <;>
  rcases lt_or_gt_of_ne hsc with hscn | hscp
 ·
  have hni : ¬ (0 < d1 ∧ 0 < d2 ∧ 0 < d3) := fun ⟨g1, g2, g3⟩ => by nlinarith
  have h12 : ¬ (sa * sb < 0) := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hsan hsbn)); have h23 : ¬ (sb * sc < 0) := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hsbn hscn))
  have h31 : ¬ (sc * sa < 0) := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hscn hsan)); simp [hni, h12, h23, h31]
 ·
  have hm := hmain_pos sc sa sb d3 d1 d2 hscp hsan hsbn h3 h1 h2 (by linarith) (by linarith); have hcond : (0 < d3 ∧ 0 < d1 ∧ 0 < d2) ↔ (0 < d1 ∧ 0 < d2 ∧ 0 < d3) := by tauto
  simp only [hcond] at hm; rw [← hm]; ring
 ·
  have hm := hmain_pos sb sc sa d2 d3 d1 hsbp hscn hsan h2 h3 h1 (by linarith) (by linarith); have hcond : (0 < d2 ∧ 0 < d3 ∧ 0 < d1) ↔ (0 < d1 ∧ 0 < d2 ∧ 0 < d3) := by tauto
  simp only [hcond] at hm; rw [← hm]; ring
 ·
  exact hmain sa sb sc d1 d2 d3 hsan hsbp hscp h1 h2 h3 (by linarith) hlin
 ·
  exact hmain_pos sa sb sc d1 d2 d3 hsap hsbn hscn h1 h2 h3 (by linarith) hlin
 ·
  have hm := hmain sb sc sa d2 d3 d1 hsbn hscp hsap h2 h3 h1 (by linarith) (by linarith); have hcond : (0 < d2 ∧ 0 < d3 ∧ 0 < d1) ↔ (0 < d1 ∧ 0 < d2 ∧ 0 < d3) := by tauto
  simp only [hcond] at hm; rw [← hm]; ring
 ·
  have hm := hmain sc sa sb d3 d1 d2 hscn hsap hsbp h3 h1 h2 (by linarith) (by linarith); have hcond : (0 < d3 ∧ 0 < d1 ∧ 0 < d2) ↔ (0 < d1 ∧ 0 < d2 ∧ 0 < d3) := by tauto
  simp only [hcond] at hm; rw [← hm]; ring
 ·
  have hni : ¬ (0 < d1 ∧ 0 < d2 ∧ 0 < d3) := fun ⟨g1, g2, g3⟩ => by nlinarith
  have h12 : ¬ (sa * sb < 0) := not_lt.mpr (le_of_lt (mul_pos hsap hsbp)); have h23 : ¬ (sb * sc < 0) := not_lt.mpr (le_of_lt (mul_pos hsbp hscp)); have h31 : ¬ (sc * sa < 0) := not_lt.mpr (le_of_lt (mul_pos hscp hsap))
  simp [hni, h12, h23, h31]
def IsEvenDeg {n : ℕ} (E : ESet n) : Prop :=
 (∀ e ∈ E, ¬ e.IsDiag) ∧ ∀ v : Fin n, Even (E.filter fun e => v ∈ e).card
lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
 fin_cases z <;> decide
lemma zmod2_cast_even {k : ℕ} (hk : Even k) : (k : ZMod 2) = 0 := by
 rcases hk with ⟨m, rfl⟩
 push_cast
 exact zmod2_add_self _
lemma isEvenDeg_symmDiff {n : ℕ} {E1 E2 : ESet n}
 (h1 : IsEvenDeg E1) (h2 : IsEvenDeg E2) : IsEvenDeg (symmDiff E1 E2) := by
 refine ⟨fun e he => ?_, fun v => ?_⟩
 · rcases Finset.mem_symmDiff.mp he with ⟨he1, _⟩ | ⟨he2, _⟩
   · exact h1.1 e he1
   · exact h2.1 e he2
 · let A := E1.filter fun e => v ∈ e
   let B := E2.filter fun e => v ∈ e
   have hfilt : (symmDiff E1 E2).filter (fun e => v ∈ e) = symmDiff A B := by
    ext e; simp only [A, B, Finset.mem_filter, Finset.mem_symmDiff]; tauto
   rw [hfilt]; have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
   have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
   rw [hsd, Finset.card_union_of_disjoint hdisj]; have hA := Finset.card_sdiff_add_card_inter A B; have hB := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm] at hB; rcases h1.2 v with ⟨a, ha⟩
   rcases h2.2 v with ⟨b, hb⟩
   change A.card = a + a at ha
   change B.card = b + b at hb
   refine ⟨a + b - (A ∩ B).card, ?_⟩
   have hle1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left; have hle2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right; omega
lemma edgeParity_symmDiff {n : ℕ} (pos : Fin n → Pt)
 (d x : Pt) (E1 E2 : ESet n) :
 edgeParity pos d x (symmDiff E1 E2) = edgeParity pos d x E1 + edgeParity pos d x E2 := by
 unfold edgeParity; have hdisj : Disjoint (E1 \ E2) (E2 \ E1) :=
  Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
 have hsd : symmDiff E1 E2 = (E1 \ E2) ∪ (E2 \ E1) := by
  ext e; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
 rw [hsd, Finset.sum_union hdisj]; have h1 : ∑ e ∈ E1, rayEdgeBit pos d x e =
  (∑ e ∈ E1 \ E2, rayEdgeBit pos d x e) + (∑ e ∈ E1 ∩ E2, rayEdgeBit pos d x e) := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter E1 E2), Finset.sdiff_union_inter]
 have h2 : ∑ e ∈ E2, rayEdgeBit pos d x e =
  (∑ e ∈ E2 \ E1, rayEdgeBit pos d x e) + (∑ e ∈ E2 ∩ E1, rayEdgeBit pos d x e) := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter E2 E1), Finset.sdiff_union_inter]
 rw [h1, h2, Finset.inter_comm E2 E1]; have hzero : (∑ e ∈ E1 ∩ E2, rayEdgeBit pos d x e) + (∑ e ∈ E1 ∩ E2, rayEdgeBit pos d x e) = 0 :=
  zmod2_add_self _
 calc (∑ e ∈ E1 \ E2, rayEdgeBit pos d x e) + (∑ e ∈ E2 \ E1, rayEdgeBit pos d x e)
  = (∑ e ∈ E1 \ E2, rayEdgeBit pos d x e) + (∑ e ∈ E2 \ E1, rayEdgeBit pos d x e) + 0 := by rw [add_zero]
  _ = (∑ e ∈ E1 \ E2, rayEdgeBit pos d x e) + (∑ e ∈ E2 \ E1, rayEdgeBit pos d x e) +
   ((∑ e ∈ E1 ∩ E2, rayEdgeBit pos d x e) + (∑ e ∈ E1 ∩ E2, rayEdgeBit pos d x e)) := by rw [hzero]
  _ = ((∑ e ∈ E1 \ E2, rayEdgeBit pos d x e) + (∑ e ∈ E1 ∩ E2, rayEdgeBit pos d x e)) +
   ((∑ e ∈ E2 \ E1, rayEdgeBit pos d x e) + (∑ e ∈ E1 ∩ E2, rayEdgeBit pos d x e)) := by ring
lemma mem_segment_of_det2_zero_of_cross2_mul_nonpos
 {d a b x : Pt}
 (hd : cross2 d (b - a) ≠ 0) (hdet : det2 a b x = 0)
 (hmul : cross2 d (a - x) * cross2 d (b - x) ≤ 0) :
 x ∈ segment ℝ a b := by
 set s : ℝ := cross2 d (x - a) / cross2 d (b - a); have hax : cross2 d (a - x) = - s * cross2 d (b - a) := by
  have h1 : cross2 d (a - x) = - cross2 d (x - a) := by
   unfold cross2; simp only [ptX_sub, ptY_sub]; ring
  rw [h1]; dsimp only [s]; field_simp [hd]
 have hbx : cross2 d (b - x) = (1 - s) * cross2 d (b - a) := by
  have h1 : cross2 d (b - x) = cross2 d (b - a) - cross2 d (x - a) := by
   unfold cross2; simp only [ptX_sub, ptY_sub]; ring
  rw [h1]; dsimp only [s]; field_simp [hd]
 have hprod : - s * (1 - s) * (cross2 d (b - a)) ^ 2 ≤ 0 := by
  have heq : cross2 d (a - x) * cross2 d (b - x) = - s * (1 - s) * (cross2 d (b - a)) ^ 2 := by
   rw [hax, hbx]; ring
  linarith
 have hsq : 0 < (cross2 d (b - a)) ^ 2 := sq_pos_of_ne_zero hd; have hs1s : 0 ≤ s * (1 - s) := by nlinarith
 have hs0 : 0 ≤ s := by nlinarith
 have hs1 : 0 ≤ 1 - s := by nlinarith
 refine ⟨1 - s, s, hs1, hs0, by ring, ?_⟩
 apply (pt_eq_iff _ _).mpr
 constructor
 · simp only [ptX_add, ptX_smul]; have hx_id : cross2 d (b - a) * (ptX x - ptX a) - cross2 d (x - a) * (ptX b - ptX a) =
    - ptX d * det2 a b x := by
    unfold cross2 det2; simp only [ptX_sub, ptY_sub]; ring
   rw [hdet, mul_zero] at hx_id; have hs_mul : s * (ptX b - ptX a) = ptX x - ptX a := by
    dsimp only [s]; field_simp [hd]; linarith
   linarith
 · simp only [ptY_add, ptY_smul]; have hy_id : cross2 d (b - a) * (ptY x - ptY a) - cross2 d (x - a) * (ptY b - ptY a) =
    - ptY d * det2 a b x := by
    unfold cross2 det2; simp only [ptX_sub, ptY_sub]; ring
   rw [hdet, mul_zero] at hy_id; have hs_mul : s * (ptY b - ptY a) = ptY x - ptY a := by
    dsimp only [s]; field_simp [hd]; linarith
   linarith
lemma evenDeg_parity_seg_invariant {n : ℕ} {pos : Fin n → Pt}
 {d : Pt}
 (hd : ∀ a b : Fin n, a ≠ b → cross2 d (pos b - pos a) ≠ 0)
 {E : ESet n} (hEven : IsEvenDeg E)
 {p q : Pt} (hp : IsGenericPt pos d p) (hq : IsGenericPt pos d q)
 (hdisj : ∀ e ∈ E, ∀ a b : Fin n, e = s(a, b) →
  Disjoint (segment ℝ p q) (segment ℝ (pos a) (pos b))) :
 edgeParity pos d p E = edgeParity pos d q E := by
 let path : ℝ → Pt := fun t => (1 - t) • p + t • q
 have hpath_cont : Continuous path := by
  dsimp only [path]; fun_prop
 have hpath0 : path 0 = p := by simp [path]
 have hpath1 : path 1 = q := by simp [path]
 have hpath_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, path t ∈ segment ℝ p q := fun t ht =>
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
 have hedge_loc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b : Fin n, s(a, b) ∈ E →
  cross2 d (pos a - path t) ≠ 0 → cross2 d (pos b - path t) ≠ 0 →
  ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - t| < δ →
   rayBit d (path s) (pos a) (pos b) = rayBit d (path t) (pos a) (pos b) := by
  intro t ht a b he ha hb; have hab : a ≠ b := by
   intro h; exact hEven.1 s(a, b) he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hcont_c : Continuous fun s => cross2 d (pos a - path s) * cross2 d (pos b - path s) := ((cCrossR d).comp (continuous_const.sub hpath_cont)).mul ((cCrossR d).comp (continuous_const.sub hpath_cont))
  have hcont_d : Continuous fun s => det2 (pos a) (pos b) (path s) * cross2 d (pos b - pos a) := ((cDetR _ _).comp hpath_cont).mul continuous_const
  rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with hneg | hpos_c
  · have hdet_ne : det2 (pos a) (pos b) (path t) ≠ 0 := by
     intro hdet0; have hmem := mem_segment_of_det2_zero_of_cross2_mul_nonpos (hd a b hab) hdet0 (le_of_lt hneg); exact Set.disjoint_left.mp (hdisj s(a, b) he a b rfl) (hpath_mem t ht) hmem
    have hdm_ne : det2 (pos a) (pos b) (path t) * cross2 d (pos b - pos a) ≠ 0 :=
     mul_ne_zero hdet_ne (hd a b hab)
    have hU1 : IsOpen { s : ℝ | cross2 d (pos a - path s) * cross2 d (pos b - path s) < 0 } :=
     isOpen_lt hcont_c continuous_const
    obtain ⟨δ1, hδ1, hsub1⟩ := Metric.isOpen_iff.mp hU1 t hneg; rcases lt_or_gt_of_ne hdm_ne with hdm_n | hdm_p
    · have hU2 : IsOpen { s : ℝ | det2 (pos a) (pos b) (path s) * cross2 d (pos b - pos a) < 0 } :=
       isOpen_lt hcont_d continuous_const
      obtain ⟨δ2, hδ2, hsub2⟩ := Metric.isOpen_iff.mp hU2 t hdm_n; refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
      have hs1 : cross2 d (pos a - path s) * cross2 d (pos b - path s) < 0 :=
       hsub1 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _))
      have hs2 : det2 (pos a) (pos b) (path s) * cross2 d (pos b - pos a) < 0 :=
       hsub2 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _))
      unfold rayBit; simp [hs1, not_lt.mpr (le_of_lt hs2), hneg, not_lt.mpr (le_of_lt hdm_n)]
    · have hU2 : IsOpen { s : ℝ | 0 < det2 (pos a) (pos b) (path s) * cross2 d (pos b - pos a) } :=
       isOpen_lt continuous_const hcont_d
      obtain ⟨δ2, hδ2, hsub2⟩ := Metric.isOpen_iff.mp hU2 t hdm_p; refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
      have hs1 : cross2 d (pos a - path s) * cross2 d (pos b - path s) < 0 :=
       hsub1 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _))
      have hs2 : 0 < det2 (pos a) (pos b) (path s) * cross2 d (pos b - pos a) :=
       hsub2 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _))
      unfold rayBit; simp [hs1, hs2, hneg, hdm_p]
  · have hU1 : IsOpen { s : ℝ | 0 < cross2 d (pos a - path s) * cross2 d (pos b - path s) } :=
     isOpen_lt continuous_const hcont_c
    obtain ⟨δ1, hδ1, hsub1⟩ := Metric.isOpen_iff.mp hU1 t hpos_c; refine ⟨δ1, hδ1, fun s hs => ?_⟩
    have hs1 : 0 < cross2 d (pos a - path s) * cross2 d (pos b - path s) :=
     hsub1 (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
    unfold rayBit; simp [not_lt.mpr (le_of_lt hs1), not_lt.mpr (le_of_lt hpos_c)]
 have hfin_delta : ∀ (S : ESet n) (P : Sym2 (Fin n) → ℝ → Prop),
  (∀ e ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ s, |s - 0| < δ → P e s) →
  ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ S, ∀ s, |s - 0| < δ → P e s := by
  intro S P hS
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun e he => (Finset.notMem_empty e he).elim⟩
  | @insert e0 S' he0 ih =>
   obtain ⟨δ1, hδ1, hP1⟩ := hS e0 (Finset.mem_insert_self e0 S'); obtain ⟨δ2, hδ2, hP2⟩ := ih (fun e he => hS e (Finset.mem_insert_of_mem he)); refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun e he s hs => ?_⟩
   rcases Finset.mem_insert.mp he with rfl | he'
   · exact hP1 s (lt_of_lt_of_le hs (min_le_left _ _))
   · exact hP2 e he' s (lt_of_lt_of_le hs (min_le_right _ _))
 have hpunct : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c : ZMod 2, ∃ δ : ℝ, 0 < δ ∧
  ∀ s : ℝ, |s - t| < δ → s ≠ t → edgeParity pos d (path s) E = c := by
  intro t ht
  by_cases hhit : ∃ v : Fin n, cross2 d (pos v - path t) = 0
  · obtain ⟨v, hv⟩ := hhit; have hcross_aff : ∀ s : ℝ, cross2 d (pos v - path s) = (t - s) * cross2 d (q - p) := by
     intro s; have h1 : cross2 d (pos v - path s) =
      cross2 d (pos v - path t) + (t - s) * cross2 d (q - p) := by
      dsimp only [path]; unfold cross2; simp only [ptX_sub, ptY_sub, ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
     rw [h1, hv, zero_add]
    have hslope : cross2 d (q - p) ≠ 0 := by
     intro h0; have := hcross_aff 0; rw [h0, mul_zero, hpath0] at this; exact hp.1 v this
    have hother : ∀ a : Fin n, a ≠ v → cross2 d (pos a - path t) ≠ 0 := by
     intro a ha; have h1 : cross2 d (pos a - path t) =
      cross2 d (pos a - pos v) + cross2 d (pos v - path t) := by
      unfold cross2; simp only [ptX_sub, ptY_sub]; ring
     rw [h1, hv, add_zero]; exact hd v a ha.symm
    set N : ℝ := ptX d ^ 2 + ptY d ^ 2; set M : ℝ := ptX d * (ptX (pos v) - ptX (path t)) + ptY d * (ptY (pos v) - ptY (path t))
    by_cases hinc : (E.filter fun e => v ∈ e).Nonempty
    · obtain ⟨e_inc, he_inc⟩ := hinc; simp only [Finset.mem_filter] at he_inc; rcases Sym2.mk_surjective e_inc with ⟨⟨a0, b0⟩, he0⟩
      have hab0 : a0 ≠ b0 := fun h => hEven.1 e_inc he_inc.1 (by rw [← he0, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hN_pos : 0 < N := by
       have hcd := hd a0 b0 hab0; have hd_ne : ptX d ≠ 0 ∨ ptY d ≠ 0 := by
        by_contra h
        push Not at h; apply hcd; unfold cross2; rw [h.1, h.2]; ring
       dsimp only [N]; rcases hd_ne with hx | hy
       · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (ptY d)]
       · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (ptX d)]
      have hM_ne : M ≠ 0 := by
       intro hM0; have hsq : N * ((ptX (pos v) - ptX (path t)) ^ 2 + (ptY (pos v) - ptY (path t)) ^ 2) =
        M ^ 2 + (cross2 d (pos v - path t)) ^ 2 := by
        dsimp only [N, M]; unfold cross2; simp only [ptX_sub, ptY_sub]; ring
       rw [hM0, hv] at hsq; have hzero : (ptX (pos v) - ptX (path t)) ^ 2 + (ptY (pos v) - ptY (path t)) ^ 2 = 0 := by
        nlinarith
       have hxv : ptX (pos v) = ptX (path t) := by
        nlinarith [sq_nonneg (ptX (pos v) - ptX (path t)), sq_nonneg (ptY (pos v) - ptY (path t))]
       have hyv : ptY (pos v) = ptY (path t) := by
        nlinarith [sq_nonneg (ptX (pos v) - ptX (path t)), sq_nonneg (ptY (pos v) - ptY (path t))]
       have hpt_eq : path t = pos v := (pt_eq_iff _ _).mpr ⟨hxv.symm, hyv.symm⟩; have hv_mem : path t ∈ segment ℝ (pos a0) (pos b0) := by
        rw [hpt_eq]; rw [← he0] at he_inc; rcases Sym2.mem_iff.mp he_inc.2 with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
       exact Set.disjoint_left.mp (hdisj e_inc he_inc.1 a0 b0 he0.symm) (hpath_mem t ht) hv_mem
      have hper_e : ∀ e ∈ E, ∃ (cL cR : ZMod 2) (δ : ℝ), 0 < δ ∧
       (cR = cL + if v ∈ e ∧ 0 < M then (1 : ZMod 2) else 0) ∧
       (∀ s : ℝ, |s - t| < δ → s < t → rayEdgeBit pos d (path s) e = cL) ∧
       (∀ s : ℝ, |s - t| < δ → t < s → rayEdgeBit pos d (path s) e = cR) := by
       intro e he
       induction e using Sym2.ind with
       | _ a b =>
       have hab : a ≠ b := fun h => hEven.1 s(a, b) he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
       by_cases hve : v ∈ s(a, b)
       ·
        have hexw : ∃ w : Fin n, w ≠ v ∧ s(a, b) = s(v, w) := by
         rcases Sym2.mem_iff.mp hve with rfl | rfl
         · exact ⟨b, hab.symm, rfl⟩
         · exact ⟨a, hab, Sym2.eq_swap⟩
        obtain ⟨w, hwv, hsw⟩ := hexw; rw [hsw]; have hw_ne : cross2 d (pos w - path t) ≠ 0 := hother w hwv; have hident : N * (det2 (pos v) (pos w) (path t) * cross2 d (pos w - pos v)) =
         M * (cross2 d (pos w - pos v)) ^ 2 := by
         have hbase : N * det2 (pos v) (pos w) (path t) - M * cross2 d (pos w - pos v) =
          - (ptX d * (ptX (pos w) - ptX (pos v)) + ptY d * (ptY (pos w) - ptY (pos v))) *
           cross2 d (pos v - path t) := by
          dsimp only [N, M]; unfold det2 cross2; simp only [ptX_sub, ptY_sub]; ring
         rw [hv, mul_zero] at hbase; have : N * det2 (pos v) (pos w) (path t) = M * cross2 d (pos w - pos v) := by linarith
         calc N * (det2 (pos v) (pos w) (path t) * cross2 d (pos w - pos v))
          = (N * det2 (pos v) (pos w) (path t)) * cross2 d (pos w - pos v) := by ring
          _ = (M * cross2 d (pos w - pos v)) * cross2 d (pos w - pos v) := by rw [this]
          _ = M * (cross2 d (pos w - pos v)) ^ 2 := by ring
        have hsq_w : 0 < (cross2 d (pos w - pos v)) ^ 2 := sq_pos_of_ne_zero (hd v w hwv.symm); have hcont_d : Continuous fun s => det2 (pos v) (pos w) (path s) * cross2 d (pos w - pos v) := ((cDetR _ _).comp hpath_cont).mul continuous_const
        have hcont_w : Continuous fun s => cross2 d (pos w - path s) := (cCrossR d).comp (continuous_const.sub hpath_cont)
        rcases lt_or_gt_of_ne hM_ne with hMn | hMp
        · have hdm_n : det2 (pos v) (pos w) (path t) * cross2 d (pos w - pos v) < 0 := by nlinarith
          obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_d continuous_const) t hdm_n; refine ⟨0, 0, δ, hδ, by simp [not_lt.mpr (le_of_lt hMn)], ?_, ?_⟩
          · intro s hs _; have hs2 : det2 (pos v) (pos w) (path s) * cross2 d (pos w - pos v) < 0 :=
             hsub (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
            simp only [rayEdgeBit_mk, rayBit, not_lt.mpr (le_of_lt hs2), and_false, ↓reduceIte]
          · intro s hs _; have hs2 : det2 (pos v) (pos w) (path s) * cross2 d (pos w - pos v) < 0 :=
             hsub (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
            simp only [rayEdgeBit_mk, rayBit, not_lt.mpr (le_of_lt hs2), and_false, ↓reduceIte]
        · have hdm_p : 0 < det2 (pos v) (pos w) (path t) * cross2 d (pos w - pos v) := by nlinarith
          obtain ⟨δ1, hδ1, hsub1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_d) t hdm_p; have hprod_ne : cross2 d (q - p) * cross2 d (pos w - path t) ≠ 0 := mul_ne_zero hslope hw_ne
          have hcont_sw : Continuous fun s => cross2 d (q - p) * cross2 d (pos w - path s) := continuous_const.mul ((cCrossR d).comp (continuous_const.sub hpath_cont))
          rcases lt_or_gt_of_ne hprod_ne with hpn | hpp
          · obtain ⟨δ2, hδ2, hsub2⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_sw continuous_const) t hpn; refine ⟨1, 0, min δ1 δ2, lt_min hδ1 hδ2, ?_, ?_, ?_⟩
            · have hmv : v ∈ s(v, w) := Sym2.mem_mk_left v w; simp only [hmv, hMp, and_self, ↓reduceIte]; decide
            · intro s hs hslt; have hs1 : 0 < det2 (pos v) (pos w) (path s) * cross2 d (pos w - pos v) :=
               hsub1 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _))
              have hs2 : cross2 d (q - p) * cross2 d (pos w - path s) < 0 :=
               hsub2 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _))
              have hcr : cross2 d (pos v - path s) * cross2 d (pos w - path s) < 0 := by
               rw [hcross_aff s, mul_assoc]; exact mul_neg_of_pos_of_neg (by linarith) hs2
              simp only [rayEdgeBit_mk, rayBit, hcr, hs1, and_self, ↓reduceIte]
            · intro s hs hsgt; have hs2 : cross2 d (q - p) * cross2 d (pos w - path s) < 0 :=
               hsub2 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _))
              have hcr : 0 < cross2 d (pos v - path s) * cross2 d (pos w - path s) := by
               rw [hcross_aff s, mul_assoc]; exact mul_pos_of_neg_of_neg (by linarith) hs2
              simp only [rayEdgeBit_mk, rayBit, not_lt.mpr (le_of_lt hcr), false_and, ↓reduceIte]
          · obtain ⟨δ2, hδ2, hsub2⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_sw) t hpp; refine ⟨0, 1, min δ1 δ2, lt_min hδ1 hδ2, ?_, ?_, ?_⟩
            · have hmv : v ∈ s(v, w) := Sym2.mem_mk_left v w; simp only [hmv, hMp, and_self, ↓reduceIte, zero_add]
            · intro s hs hslt; have hs2 : 0 < cross2 d (q - p) * cross2 d (pos w - path s) :=
               hsub2 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _))
              have hcr : 0 < cross2 d (pos v - path s) * cross2 d (pos w - path s) := by
               rw [hcross_aff s, mul_assoc]; exact mul_pos (by linarith) hs2
              simp only [rayEdgeBit_mk, rayBit, not_lt.mpr (le_of_lt hcr), false_and, ↓reduceIte]
            · intro s hs hsgt; have hs1 : 0 < det2 (pos v) (pos w) (path s) * cross2 d (pos w - pos v) :=
               hsub1 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _))
              have hs2 : 0 < cross2 d (q - p) * cross2 d (pos w - path s) :=
               hsub2 (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _))
              have hcr : cross2 d (pos v - path s) * cross2 d (pos w - path s) < 0 := by
               rw [hcross_aff s, mul_assoc]; exact mul_neg_of_neg_of_pos (by linarith) hs2
              simp only [rayEdgeBit_mk, rayBit, hcr, hs1, and_self, ↓reduceIte]
       ·
        have ha : a ≠ v := fun h => hve (h ▸ Sym2.mem_mk_left a b)
        have hb : b ≠ v := fun h => hve (h ▸ Sym2.mem_mk_right a b)
        obtain ⟨δ, hδ, hloc⟩ := hedge_loc t ht a b he (hother a ha) (hother b hb); refine ⟨rayBit d (path t) (pos a) (pos b), rayBit d (path t) (pos a) (pos b), δ, hδ,
         by simp [hve], fun s hs _ => hloc s hs, fun s hs _ => hloc s hs⟩
      choose cL cR δ_e hδ_e hrel hL hR using fun (e : Sym2 (Fin n)) (he : e ∈ E) => hper_e e he
      have hcommon' : ∃ δ : ℝ, 0 < δ ∧ ∀ e (he : e ∈ E), ∀ s : ℝ, |s - t| < δ →
       (s < t → rayEdgeBit pos d (path s) e = cL e he) ∧
       (t < s → rayEdgeBit pos d (path s) e = cR e he) := by
       obtain ⟨δ, hδ, hP⟩ := hfin_delta E (fun e u => ∀ he : e ∈ E,
        (t + u < t → rayEdgeBit pos d (path (t + u)) e = cL e he) ∧
        (t < t + u → rayEdgeBit pos d (path (t + u)) e = cR e he)) (fun e he =>
        ⟨δ_e e he, hδ_e e he, fun u hu he' =>
         ⟨fun hlt => hL e he' (t + u) (by simpa only [add_sub_cancel_left, sub_zero] using hu) hlt,
          fun hgt => hR e he' (t + u) (by simpa only [add_sub_cancel_left, sub_zero] using hu) hgt⟩⟩)
       refine ⟨δ, hδ, fun e he s hs => ?_⟩
       have h := hP e he (s - t) (by simpa only [sub_zero] using hs) he; simpa only [add_sub_cancel] using h
      obtain ⟨δ, hδ, hP⟩ := hcommon'; have hsum_eq : (∑ e ∈ E.attach, cR e.1 e.2) = ∑ e ∈ E.attach, cL e.1 e.2 := by
       have hstep : ∑ e ∈ E.attach, cR e.1 e.2 =
        (∑ e ∈ E.attach, cL e.1 e.2) +
        ∑ e ∈ E.attach, (if v ∈ e.1 ∧ 0 < M then (1 : ZMod 2) else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => hrel e.1 e.2
       rw [hstep]; have hzero : ∑ e ∈ E.attach, (if v ∈ e.1 ∧ 0 < M then (1 : ZMod 2) else 0) = 0 := by
        by_cases hMp : 0 < M
        · simp only [hMp, and_true]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; have hcard : (E.attach.filter fun e => v ∈ e.1).card = (E.filter fun e => v ∈ e).card := by
           rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]; congr 1; ext e; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right, exists_prop]
          rw [hcard]; exact zmod2_cast_even (hEven.2 v)
        · simp [hMp]
       rw [hzero, add_zero]
      refine ⟨∑ e ∈ E.attach, cL e.1 e.2, δ, hδ, fun s hs hne => ?_⟩
      unfold edgeParity; rw [← Finset.sum_attach E (fun e => rayEdgeBit pos d (path s) e)]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.sum_congr rfl fun e _ => (hP e.1 e.2 s hs).1 hlt
      · rw [← hsum_eq]; exact Finset.sum_congr rfl fun e _ => (hP e.1 e.2 s hs).2 hgt
    ·
     rw [Finset.not_nonempty_iff_eq_empty] at hinc; have hno_v : ∀ e ∈ E, v ∉ e := fun e he hve => by
      have : e ∈ E.filter fun e => v ∈ e := Finset.mem_filter.mpr ⟨he, hve⟩
      rw [hinc] at this; exact Finset.notMem_empty e this
     obtain ⟨δ, hδ, hP⟩ := hfin_delta E (fun e u => rayEdgeBit pos d (path (t + u)) e = rayEdgeBit pos d (path t) e) (by
      intro e he; rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
      have hnv := hno_v s(a, b) he; have ha : a ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_right a b)
      obtain ⟨δ, hδ, hloc⟩ := hedge_loc t ht a b he (hother a ha) (hother b hb); exact ⟨δ, hδ, fun u hu => hloc (t + u) (by simpa only [add_sub_cancel_left, sub_zero] using hu)⟩)
     refine ⟨edgeParity pos d (path t) E, δ, hδ, fun s hs _ => ?_⟩
     unfold edgeParity; exact Finset.sum_congr rfl fun e he => by
      have := hP e he (s - t) (by simpa only [sub_zero] using hs); simpa only [add_sub_cancel] using this
  ·
   push Not at hhit; obtain ⟨δ, hδ, hP⟩ := hfin_delta E (fun e u => rayEdgeBit pos d (path (t + u)) e = rayEdgeBit pos d (path t) e) (by
    intro e he; rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
    obtain ⟨δ, hδ, hloc⟩ := hedge_loc t ht a b he (hhit a) (hhit b); exact ⟨δ, hδ, fun u hu => hloc (t + u) (by simpa only [add_sub_cancel_left, sub_zero] using hu)⟩)
   refine ⟨edgeParity pos d (path t) E, δ, hδ, fun s hs _ => ?_⟩
   unfold edgeParity; exact Finset.sum_congr rfl fun e he => by
    have := hP e he (s - t) (by simpa only [sub_zero] using hs); simpa only [add_sub_cancel] using this
 choose val rad hrad hval using fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) => hpunct t ht
 have hval0 : val 0 ⟨le_refl 0, zero_le_one⟩ = edgeParity pos d p E := by
  have h0_loc : ∃ δ : ℝ, 0 < δ ∧ ∀ s, |s - 0| < δ → edgeParity pos d (path s) E = edgeParity pos d p E := by
   obtain ⟨δ, hδ, hP⟩ := hfin_delta E (fun e u => rayEdgeBit pos d (path u) e = rayEdgeBit pos d p e) (by
    intro e he; rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
    obtain ⟨δ, hδ, hloc⟩ := hedge_loc 0 ⟨le_refl 0, zero_le_one⟩ a b he (by rw [hpath0]; exact hp.1 a) (by rw [hpath0]; exact hp.1 b); exact ⟨δ, hδ, fun u hu => by rw [← hpath0]; exact hloc u hu⟩)
   exact ⟨δ, hδ, fun s hs => Finset.sum_congr rfl fun e he => hP e he s hs⟩
  obtain ⟨δ0, hδ0, hP0⟩ := h0_loc; have hr0 : 0 < rad 0 ⟨le_refl 0, zero_le_one⟩ := hrad 0 ⟨le_refl 0, zero_le_one⟩; set s := min (rad 0 ⟨le_refl 0, zero_le_one⟩) δ0 / 2
  have hs_def : s = min (rad 0 ⟨le_refl 0, zero_le_one⟩) δ0 / 2 := rfl; have hs_pos : 0 < s := by rw [hs_def]; positivity
  have hs1 : |s - 0| < rad 0 ⟨le_refl 0, zero_le_one⟩ := by
   rw [sub_zero, abs_of_pos hs_pos, hs_def]; linarith [min_le_left (rad 0 ⟨le_refl 0, zero_le_one⟩) δ0]
  have hs2 : |s - 0| < δ0 := by
   rw [sub_zero, abs_of_pos hs_pos, hs_def]; linarith [min_le_right (rad 0 ⟨le_refl 0, zero_le_one⟩) δ0]
  rw [← hval 0 ⟨le_refl 0, zero_le_one⟩ s hs1 (ne_of_gt hs_pos), hP0 s hs2]
 have hval1 : val 1 ⟨zero_le_one, le_refl 1⟩ = edgeParity pos d q E := by
  have h1_loc : ∃ δ : ℝ, 0 < δ ∧ ∀ s, |s - 1| < δ → edgeParity pos d (path s) E = edgeParity pos d q E := by
   obtain ⟨δ, hδ, hP⟩ := hfin_delta E (fun e u => rayEdgeBit pos d (path (1 + u)) e = rayEdgeBit pos d q e) (by
    intro e he; rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
    obtain ⟨δ, hδ, hloc⟩ := hedge_loc 1 ⟨zero_le_one, le_refl 1⟩ a b he (by rw [hpath1]; exact hq.1 a) (by rw [hpath1]; exact hq.1 b); exact ⟨δ, hδ, fun u hu => by
     rw [← hpath1]; exact hloc (1 + u) (by simpa only [add_sub_cancel_left, sub_zero] using hu)⟩)
   exact ⟨δ, hδ, fun s hs => Finset.sum_congr rfl fun e he => by
    have := hP e he (s - 1) (by simpa only [sub_zero] using hs); simpa only [add_sub_cancel] using this⟩
  obtain ⟨δ1, hδ1, hP1⟩ := h1_loc; have hr1 : 0 < rad 1 ⟨zero_le_one, le_refl 1⟩ := hrad 1 ⟨zero_le_one, le_refl 1⟩; set s := 1 + min (rad 1 ⟨zero_le_one, le_refl 1⟩) δ1 / 2
  have hstep_pos : 0 < min (rad 1 ⟨zero_le_one, le_refl 1⟩) δ1 / 2 := by positivity
  have hs1 : |s - 1| < rad 1 ⟨zero_le_one, le_refl 1⟩ := by
   dsimp only [s]; rw [add_sub_cancel_left, abs_of_pos hstep_pos]; linarith [min_le_left (rad 1 ⟨zero_le_one, le_refl 1⟩) δ1]
  have hs2 : |s - 1| < δ1 := by
   dsimp only [s]; rw [add_sub_cancel_left, abs_of_pos hstep_pos]; linarith [min_le_right (rad 1 ⟨zero_le_one, le_refl 1⟩) δ1]
  rw [← hval 1 ⟨zero_le_one, le_refl 1⟩ s hs1 (by dsimp only [s]; linarith), hP1 s hs2]
 set c0 := edgeParity pos d p E; let U : Set ℝ := ⋃ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (_ : val t ht = c0), Metric.ball t (rad t ht)
 let V : Set ℝ := ⋃ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (_ : val t ht ≠ c0), Metric.ball t (rad t ht); have hU_open : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
 have hV_open : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
 have hcov : Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
  intro t ht
  by_cases heq : val t ht = c0
  · left; exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, Set.mem_iUnion.mpr ⟨heq, Metric.mem_ball_self (hrad t ht)⟩⟩⟩
  · right; exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, Set.mem_iUnion.mpr ⟨heq, Metric.mem_ball_self (hrad t ht)⟩⟩⟩
 have hdisj_UV : (Set.Icc (0 : ℝ) 1 ∩ (U ∩ V)) = ∅ := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]; rintro ⟨_, hyU, hyV⟩; rcases Set.mem_iUnion.mp hyU with ⟨t1, ht1⟩
  rcases Set.mem_iUnion.mp ht1 with ⟨ht1m, hU1⟩
  rcases Set.mem_iUnion.mp hU1 with ⟨hv1, hy1⟩
  rcases Set.mem_iUnion.mp hyV with ⟨t2, ht2⟩
  rcases Set.mem_iUnion.mp ht2 with ⟨ht2m, hV2⟩
  rcases Set.mem_iUnion.mp hV2 with ⟨hv2, hy2⟩
  have hopen_int : IsOpen (Metric.ball t1 (rad t1 ht1m) ∩ Metric.ball t2 (rad t2 ht2m)) :=
   Metric.isOpen_ball.inter Metric.isOpen_ball
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen_int y ⟨hy1, hy2⟩; have hinf : (Metric.ball y ρ).Infinite := by
   have : Set.Ioo (y - ρ) (y + ρ) ⊆ Metric.ball y ρ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
   exact (Set.Ioo_infinite (by linarith)).mono this
  obtain ⟨s, hs_ball, hs_ne⟩ := (hinf.sdiff (Set.toFinite ({t1, t2} : Set ℝ))).nonempty; have hs_in := hsub hs_ball; have hs1 : |s - t1| < rad t1 ht1m := by simpa [Metric.mem_ball, Real.dist_eq] using hs_in.1
  have hs2 : |s - t2| < rad t2 ht2m := by simpa [Metric.mem_ball, Real.dist_eq] using hs_in.2
  have hne1 : s ≠ t1 := fun h => hs_ne (by simp [h])
  have hne2 : s ≠ t2 := fun h => hs_ne (by simp [h])
  have heq1 := hval t1 ht1m s hs1 hne1; have heq2 := hval t2 ht2m s hs2 hne2; exact hv2 (by rw [← heq2, heq1, hv1])
 have h0_in : (Set.Icc (0 : ℝ) 1 ∩ U).Nonempty :=
  ⟨0, ⟨le_refl 0, zero_le_one⟩, Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨le_refl 0, zero_le_one⟩,
   Set.mem_iUnion.mpr ⟨hval0, Metric.mem_ball_self (hrad 0 ⟨le_refl 0, zero_le_one⟩)⟩⟩⟩⟩
 have hV_empty : ¬ (Set.Icc (0 : ℝ) 1 ∩ V).Nonempty := by
  intro hV_ne; have hmeet := isPreconnected_Icc U V hU_open hV_open hcov h0_in hV_ne; rw [hdisj_UV] at hmeet; exact hmeet.ne_empty rfl
 by_contra hneq
 have h1V : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ V :=
  ⟨⟨zero_le_one, le_refl 1⟩, Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨⟨zero_le_one, le_refl 1⟩,
   Set.mem_iUnion.mpr ⟨by rw [hval1]; exact fun h => hneq h.symm,
    Metric.mem_ball_self (hrad 1 ⟨zero_le_one, le_refl 1⟩)⟩⟩⟩⟩
 exact hV_empty ⟨1, h1V⟩
def IsTriFace {n : ℕ} (T : SimpleGraph (Fin n)) (pos : Fin n → Pt)
 (t : VSet n) : Prop :=
 ∃ a b c : Fin n, t = {a, b, c} ∧ IsEmptyTri T pos a b c
def triEdges {n : ℕ} (t : VSet n) : ESet n :=
 t.offDiag.image fun p => s(p.1, p.2)
lemma mem_triEdges_iff {n : ℕ} {t : VSet n} {x y : Fin n} :
 s(x, y) ∈ triEdges t ↔ x ≠ y ∧ x ∈ t ∧ y ∈ t := by
 unfold triEdges; simp only [Finset.mem_image, Finset.mem_offDiag]; constructor
 · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, heq⟩; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   · exact ⟨hab, ha, hb⟩
   · exact ⟨hab.symm, hb, ha⟩
 · rintro ⟨hxy, hx, hy⟩; exact ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩
lemma triEdges_triple {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
 triEdges ({a, b, c} : VSet n) = {s(a, b), s(b, c), s(c, a)} := by
 ext e
 induction e using Sym2.ind with
 | _ x y =>
  rw [mem_triEdges_iff]; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; constructor
  · rintro ⟨hxy, hx, hy⟩; rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
     first | exact absurd rfl hxy | tauto
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
     exact ⟨by first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm,
      by simp, by simp⟩
lemma isEvenDeg_triEdges_triple {n : ℕ} {a b c : Fin n}
 (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
 IsEvenDeg (triEdges ({a, b, c} : VSet n)) := by
 rw [triEdges_triple hab hbc hca]; refine ⟨fun e he => ?_, fun v => ?_⟩
 · simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl <;>
    simpa [Sym2.mk_isDiag_iff] using (by assumption : _ ≠ _)
 · have h12 : s(a, b) ≠ s(b, c) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hca.symm h1
   have h13 : s(a, b) ≠ s(c, a) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hab.symm h2
    · exact hbc h2
   have h23 : s(b, c) ≠ s(c, a) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1
    · exact hab.symm h1
   by_cases hva : v = a
   · subst hva; have hf : ({s(v, b), s(b, c), s(c, v)} : ESet n).filter (fun e => v ∈ e) =
      {s(v, b), s(c, v)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro ⟨rfl | rfl | rfl, hv⟩
        · exact Or.inl rfl
        · exfalso; rcases Sym2.mem_iff.mp hv with h | h
          · exact hab h
          · exact hca h.symm
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right _ _⟩
     rw [hf, Finset.card_pair h13]; exact ⟨1, rfl⟩
   · by_cases hvb : v = b
     · subst hvb; have hf : ({s(a, v), s(v, c), s(c, a)} : ESet n).filter (fun e => v ∈ e) =
        {s(a, v), s(v, c)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro ⟨rfl | rfl | rfl, hv⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; rcases Sym2.mem_iff.mp hv with h | h
            · exact hbc h
            · exact hab h.symm
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
          · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left _ _⟩
       rw [hf, Finset.card_pair h12]; exact ⟨1, rfl⟩
     · by_cases hvc : v = c
       · subst hvc; have hf : ({s(a, b), s(b, v), s(v, a)} : ESet n).filter (fun e => v ∈ e) =
          {s(b, v), s(v, a)} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
          · rintro ⟨rfl | rfl | rfl, hv⟩
            · exfalso; rcases Sym2.mem_iff.mp hv with h | h
              · exact hca h
              · exact hbc h.symm
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
            · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left _ _⟩
         rw [hf, Finset.card_pair h23]; exact ⟨1, rfl⟩
       · have hf : ({s(a, b), s(b, c), s(c, a)} : ESet n).filter (fun e => v ∈ e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
           Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl | rfl) hv <;> rcases Sym2.mem_iff.mp hv with h | h <;> tauto
         rw [hf, Finset.card_empty]; exact ⟨0, rfl⟩
lemma triFace_orient_unique {n : ℕ} {pos : Fin n → Pt}
 {a b c a' b' c' : Fin n}
 (hset : ({a, b, c} : VSet n) = {a', b', c'})
 (hpos : 0 < det2 (pos a) (pos b) (pos c))
 (hpos' : 0 < det2 (pos a') (pos b') (pos c')) :
 (a' = a ∧ b' = b ∧ c' = c) ∨ (a' = b ∧ b' = c ∧ c' = a) ∨ (a' = c ∧ b' = a ∧ c' = b) := by
 have ha'_ne_b' : a' ≠ b' := fun h => by subst h; unfold det2 at hpos'; linarith
 have hb'_ne_c' : b' ≠ c' := fun h => by subst h; rw [det2_self_right] at hpos'; linarith
 have hc'_ne_a' : c' ≠ a' := fun h => by subst h; rw [det2_self_left] at hpos'; linarith
 have hmem : ∀ x, x ∈ ({a', b', c'} : VSet n) → x = a ∨ x = b ∨ x = c := fun x hx => by
  rw [← hset] at hx; simpa using hx
 have ha' := hmem a' (by simp); have hb' := hmem b' (by simp); have hc' := hmem c' (by simp); rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
 all_goals first
  | exact absurd rfl ha'_ne_b'
  | exact absurd rfl hb'_ne_c'
  | exact absurd rfl hc'_ne_a'
  | exact Or.inl ⟨rfl, rfl, rfl⟩
  | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  | (exfalso; unfold det2 at hpos hpos'; linarith)
def inTriFace {n : ℕ} (pos : Fin n → Pt)
 (t : VSet n) (x : Pt) : Prop :=
 ∃ a b c : Fin n, t = {a, b, c} ∧ 0 < det2 (pos a) (pos b) (pos c) ∧
  inTri (pos a) (pos b) (pos c) x
def inIntTriFace {n : ℕ} (pos : Fin n → Pt)
 (t : VSet n) (x : Pt) : Prop :=
 ∃ a b c : Fin n, t = {a, b, c} ∧ 0 < det2 (pos a) (pos b) (pos c) ∧
  inIntTri (pos a) (pos b) (pos c) x
lemma inTriFace_iff {n : ℕ} {pos : Fin n → Pt}
 {a b c : Fin n} (hpos : 0 < det2 (pos a) (pos b) (pos c)) (x : Pt) :
 inTriFace pos {a, b, c} x ↔ inTri (pos a) (pos b) (pos c) x := by
 constructor
 · rintro ⟨a', b', c', hset, hpos', htri⟩; rcases triFace_orient_unique hset hpos hpos' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
   · exact htri
   · exact inTri_cyclic.mpr htri
   · exact inTri_cyclic.mpr (inTri_cyclic.mpr htri)
 · intro htri; exact ⟨a, b, c, rfl, hpos, htri⟩
lemma inIntTriFace_iff {n : ℕ} {pos : Fin n → Pt}
 {a b c : Fin n} (hpos : 0 < det2 (pos a) (pos b) (pos c)) (x : Pt) :
 inIntTriFace pos {a, b, c} x ↔ inIntTri (pos a) (pos b) (pos c) x := by
 constructor
 · rintro ⟨a', b', c', hset, hpos', htri⟩; rcases triFace_orient_unique hset hpos hpos' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
   · exact htri
   · exact ⟨htri.2.2, htri.1, htri.2.1⟩
   · exact ⟨htri.2.1, htri.2.2, htri.1⟩
 · intro htri; exact ⟨a, b, c, rfl, hpos, htri⟩
lemma inIntTriFace_of_inTriFace_generic {n : ℕ} {pos : Fin n → Pt}
 {d x : Pt} (hx : IsGenericPt pos d x)
 {t : VSet n} (ht : inTriFace pos t x) : inIntTriFace pos t x := by
 rcases ht with ⟨a, b, c, rfl, hpos, htri⟩
 have hab : a ≠ b := fun h => by subst h; unfold det2 at hpos; linarith
 have hbc : b ≠ c := fun h => by subst h; rw [det2_self_right] at hpos; linarith
 have hca : c ≠ a := fun h => by subst h; rw [det2_self_left] at hpos; linarith
 exact ⟨a, b, c, rfl, hpos,
  lt_of_le_of_ne htri.1 (hx.2 a b hab).symm,
  lt_of_le_of_ne htri.2.1 (hx.2 b c hbc).symm,
  lt_of_le_of_ne htri.2.2 (hx.2 c a hca).symm⟩
lemma triFace_int_disjoint {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {t1 t2 : VSet n} (h1 : IsTriFace T pos t1) (h2 : IsTriFace T pos t2) (hne : t1 ≠ t2) :
 ∀ x, ¬ (inIntTriFace pos t1 x ∧ inIntTriFace pos t2 x) := by
 rcases h1 with ⟨a1, b1, c1, rfl, he1⟩
 rcases h2 with ⟨a2, b2, c2, rfl, he2⟩
 intro x ⟨hx1, hx2⟩; rw [inIntTriFace_iff he1.2.2.2.1] at hx1; rw [inIntTriFace_iff he2.2.2.2.1] at hx2; exact emptyTri_int_disjoint hmax he1 he2 hne x ⟨hx1, hx2⟩
open Classical in
lemma triFace_rayParity {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} {d x : Pt}
 (hx : IsGenericPt pos d x) {t : VSet n} (ht : IsTriFace T pos t) :
 edgeParity pos d x (triEdges t) = if inIntTriFace pos t x then (1 : ZMod 2) else 0 := by
 rcases ht with ⟨a, b, c, rfl, he⟩
 have hab : a ≠ b := T.ne_of_adj he.1; have hbc : b ≠ c := T.ne_of_adj he.2.1; have hca : c ≠ a := T.ne_of_adj he.2.2.1; have h12 : s(a, b) ≠ s(b, c) := fun h => by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hab h1
  · exact hca.symm h1
 have h13 : s(a, b) ≠ s(c, a) := fun h => by
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hab.symm h2
  · exact hbc h2
 have h23 : s(b, c) ≠ s(c, a) := fun h => by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hbc h1
  · exact hab.symm h1
 unfold edgeParity; rw [triEdges_triple hab hbc hca,
  Finset.sum_insert (by simp [h12, h13]),
  Finset.sum_insert (by simp [h23]),
  Finset.sum_singleton]
 simp only [rayEdgeBit_mk]; have htri := tri_rayParity he.2.2.2.1 (hx.1 a) (hx.1 b) (hx.1 c)
  (hx.2 a b hab) (hx.2 b c hbc) (hx.2 c a hca)
 have hiff : inIntTriFace pos {a, b, c} x ↔ inIntTri (pos a) (pos b) (pos c) x :=
  inIntTriFace_iff he.2.2.2.1 x
 have hadd : rayBit d x (pos a) (pos b) + (rayBit d x (pos b) (pos c) + rayBit d x (pos c) (pos a)) =
  rayBit d x (pos a) (pos b) + rayBit d x (pos b) (pos c) + rayBit d x (pos c) (pos a) := by ring
 rw [hadd, htri]; simp only [hiff]
def HasLeftFace {n : ℕ} (T : SimpleGraph (Fin n)) (pos : Fin n → Pt)
 (F : Finset (VSet n)) (u v : Fin n) : Prop :=
 ∃ w : Fin n, ({u, v, w} : VSet n) ∈ F ∧ IsEmptyTri T pos u v w
lemma triFace_edge_dichotomy {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} {t : VSet n}
 (ht : IsTriFace T pos t) {u v : Fin n} (he : s(u, v) ∈ triEdges t) :
 (∃ w : Fin n, t = {u, v, w} ∧ IsEmptyTri T pos u v w) ∨
 (∃ w : Fin n, t = {v, u, w} ∧ IsEmptyTri T pos v u w) := by
 rcases ht with ⟨a, b, c, rfl, habc⟩
 obtain ⟨huv, hu, hv⟩ := mem_triEdges_iff.mp he; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv; rcases hu with hua | hub | huc <;> rcases hv with hva | hvb | hvc
 · exact absurd (hua.trans hva.symm) huv
 · subst hua; subst hvb; exact Or.inl ⟨c, rfl, habc⟩
 · subst hua; subst hvc; exact Or.inr ⟨b, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, isEmptyTri_cyclic (isEmptyTri_cyclic habc)⟩
 · subst hub; subst hva; exact Or.inr ⟨c, rfl, habc⟩
 · exact absurd (hub.trans hvb.symm) huv
 · subst hub; subst hvc; exact Or.inl ⟨a, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, isEmptyTri_cyclic habc⟩
 · subst huc; subst hva; exact Or.inl ⟨b, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, isEmptyTri_cyclic (isEmptyTri_cyclic habc)⟩
 · subst huc; subst hvb; exact Or.inr ⟨a, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, isEmptyTri_cyclic habc⟩
 · exact absurd (huc.trans hvc.symm) huv
def bdyEdges {n : ℕ} (F : Finset (VSet n)) : ESet n :=
 (F.biUnion triEdges).filter fun e => Odd (F.filter fun t => e ∈ triEdges t).card
lemma bdyEdges_empty {n : ℕ} : bdyEdges (∅ : Finset (VSet n)) = ∅ := by
 simp [bdyEdges]
lemma bdyEdges_insert {n : ℕ} {F : Finset (VSet n)} {t : VSet n} (ht : t ∉ F) :
 bdyEdges (insert t F) = symmDiff (triEdges t) (bdyEdges F) := by
 ext e; simp only [bdyEdges, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_symmDiff]; have hfilt : ((insert t F).filter fun t' => e ∈ triEdges t').card =
  (F.filter fun t' => e ∈ triEdges t').card + if e ∈ triEdges t then 1 else 0 := by
  by_cases he : e ∈ triEdges t
  · rw [Finset.filter_insert, if_pos he, Finset.card_insert_of_notMem (fun h => ht (Finset.mem_filter.mp h).1),
     if_pos he]
  · rw [Finset.filter_insert, if_neg he, if_neg he, add_zero]
 rw [hfilt]
 by_cases he : e ∈ triEdges t
 · simp only [he, ↓reduceIte, true_and, not_true_eq_false, and_false, or_false]; constructor
   · rintro ⟨_, hodd⟩ ⟨_, hodd'⟩; have : Even ((F.filter fun t' => e ∈ triEdges t').card + 1) := hodd'.add_one; exact (Nat.not_even_iff_odd.mpr hodd) this
   · intro hnot; refine ⟨⟨t, Or.inl rfl, he⟩, ?_⟩
     by_cases hodd' : Odd (F.filter fun t' => e ∈ triEdges t').card
     · exfalso; apply hnot
       have hne : (F.filter fun t' => e ∈ triEdges t').Nonempty := by
        rw [← Finset.card_pos]; rcases hodd' with ⟨k, hk⟩; omega
       obtain ⟨t0, ht0⟩ := hne; exact ⟨⟨t0, (Finset.mem_filter.mp ht0).1, (Finset.mem_filter.mp ht0).2⟩, hodd'⟩
     · exact (Nat.not_odd_iff_even.mp hodd').add_one
 · simp only [he, ↓reduceIte, add_zero, false_and, false_or, not_false_eq_true, and_true]; constructor
   · rintro ⟨⟨t', rfl | ht'F, het'⟩, hodd⟩
     · exact absurd het' he
     · exact ⟨⟨t', ht'F, het'⟩, hodd⟩
   · rintro ⟨⟨t', ht'F, het'⟩, hodd⟩; exact ⟨⟨t', Or.inr ht'F, het'⟩, hodd⟩
lemma isEvenDeg_bdyEdges {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} {F : Finset (VSet n)}
 (hF : ∀ t ∈ F, IsTriFace T pos t) : IsEvenDeg (bdyEdges F) := by
 induction F using Finset.induction_on with
 | empty =>
  rw [bdyEdges_empty]; exact ⟨fun e he => (Finset.notMem_empty e he).elim, fun _ => by simp⟩
 | @insert t F' ht ih =>
  rw [bdyEdges_insert ht]; rcases hF t (Finset.mem_insert_self t F') with ⟨a, b, c, rfl, he⟩
  exact isEvenDeg_symmDiff
   (isEvenDeg_triEdges_triple (T.ne_of_adj he.1) (T.ne_of_adj he.2.1) (T.ne_of_adj he.2.2.1))
   (ih fun t' ht' => hF t' (Finset.mem_insert_of_mem ht'))
lemma mem_bdyEdges_iff {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {F : Finset (VSet n)} (hF : ∀ t ∈ F, IsTriFace T pos t) {u v : Fin n} (huv : u ≠ v) :
 s(u, v) ∈ bdyEdges F ↔
  (HasLeftFace T pos F u v ∧ ¬ HasLeftFace T pos F v u) ∨
  (HasLeftFace T pos F v u ∧ ¬ HasLeftFace T pos F u v) := by
 let S := F.filter fun t => s(u, v) ∈ triEdges t
 have hS_sub : ∀ t ∈ S, (∃ w, t = {u, v, w} ∧ IsEmptyTri T pos u v w) ∨
  (∃ w, t = {v, u, w} ∧ IsEmptyTri T pos v u w) := fun t ht =>
  triFace_edge_dichotomy (hF t (Finset.mem_filter.mp ht).1) (Finset.mem_filter.mp ht).2
 have hmem_S_left : ∀ w, ({u, v, w} : VSet n) ∈ F → IsEmptyTri T pos u v w →
  ({u, v, w} : VSet n) ∈ S := fun w hwF hwe =>
  Finset.mem_filter.mpr ⟨hwF, mem_triEdges_iff.mpr ⟨huv, by simp, by simp⟩⟩
 have hmem_S_right : ∀ w, ({v, u, w} : VSet n) ∈ F → IsEmptyTri T pos v u w →
  ({v, u, w} : VSet n) ∈ S := fun w hwF hwe =>
  Finset.mem_filter.mpr ⟨hwF, mem_triEdges_iff.mpr ⟨huv, by simp, by simp⟩⟩
 by_cases hL : HasLeftFace T pos F u v <;> by_cases hR : HasLeftFace T pos F v u
 ·
  rcases hL with ⟨w1, hw1F, hw1e⟩
  rcases hR with ⟨w2, hw2F, hw2e⟩
  have hL' : HasLeftFace T pos F u v := ⟨w1, hw1F, hw1e⟩; have hR' : HasLeftFace T pos F v u := ⟨w2, hw2F, hw2e⟩; have hne_LR : ({u, v, w1} : VSet n) ≠ {v, u, w2} := by
   intro heq; have hw1_in : w1 ∈ ({v, u, w2} : VSet n) := heq ▸ by simp
   simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
   rcases hw1_in with rfl | rfl | rfl
   · exact T.ne_of_adj hw1e.2.1 rfl
   · exact (T.ne_of_adj hw1e.2.2.1).symm rfl
   · have h1 := hw1e.2.2.2.1; have h2 := hw2e.2.2.2.1; rw [det2_swap12] at h2; linarith
  have hS_eq : S = {{u, v, w1}, {v, u, w2}} := by
   ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
   · intro ht; rcases hS_sub t ht with ⟨w, rfl, hwe⟩ | ⟨w, rfl, hwe⟩
     · left; rw [emptyTri_left_unique hmax hwe hw1e]
     · right; rw [emptyTri_left_unique hmax hwe hw2e]
   · rintro (rfl | rfl)
     · exact hmem_S_left w1 hw1F hw1e
     · exact hmem_S_right w2 hw2F hw2e
  have hcard : S.card = 2 := by rw [hS_eq, Finset.card_pair hne_LR]
  simp only [bdyEdges, Finset.mem_filter, hL', hR', not_true_eq_false, and_false, or_self, iff_false]; rintro ⟨_, hodd⟩; change Odd S.card at hodd
  rw [hcard] at hodd; rcases hodd with ⟨k, hk⟩; omega
 ·
  rcases hL with ⟨w1, hw1F, hw1e⟩
  have hL' : HasLeftFace T pos F u v := ⟨w1, hw1F, hw1e⟩; have hS_eq : S = {{u, v, w1}} := by
   ext t; simp only [Finset.mem_singleton]; constructor
   · intro ht; rcases hS_sub t ht with ⟨w, rfl, hwe⟩ | ⟨w, rfl, hwe⟩
     · rw [emptyTri_left_unique hmax hwe hw1e]
     · exact absurd ⟨w, (Finset.mem_filter.mp ht).1, hwe⟩ hR
   · rintro rfl; exact hmem_S_left w1 hw1F hw1e
  simp only [bdyEdges, Finset.mem_filter, Finset.mem_biUnion, hL', hR, not_false_eq_true, and_true, true_or, iff_true]; refine ⟨⟨{u, v, w1}, hw1F, mem_triEdges_iff.mpr ⟨huv, by simp, by simp⟩⟩, ?_⟩
  change Odd S.card; rw [hS_eq, Finset.card_singleton]; exact ⟨0, rfl⟩
 ·
  rcases hR with ⟨w2, hw2F, hw2e⟩
  have hR' : HasLeftFace T pos F v u := ⟨w2, hw2F, hw2e⟩; have hS_eq : S = {{v, u, w2}} := by
   ext t; simp only [Finset.mem_singleton]; constructor
   · intro ht; rcases hS_sub t ht with ⟨w, rfl, hwe⟩ | ⟨w, rfl, hwe⟩
     · exact absurd ⟨w, (Finset.mem_filter.mp ht).1, hwe⟩ hL
     · rw [emptyTri_left_unique hmax hwe hw2e]
   · rintro rfl; exact hmem_S_right w2 hw2F hw2e
  simp only [bdyEdges, Finset.mem_filter, Finset.mem_biUnion, hL, hR', not_false_eq_true, and_true, or_true, iff_true]; refine ⟨⟨{v, u, w2}, hw2F, mem_triEdges_iff.mpr ⟨huv, by simp, by simp⟩⟩, ?_⟩
  change Odd S.card; rw [hS_eq, Finset.card_singleton]; exact ⟨0, rfl⟩
 ·
  have hS_eq : S = ∅ := by
   ext t; simp only [Finset.notMem_empty, iff_false]; intro ht; rcases hS_sub t ht with ⟨w, rfl, hwe⟩ | ⟨w, rfl, hwe⟩
   · exact hL ⟨w, (Finset.mem_filter.mp ht).1, hwe⟩
   · exact hR ⟨w, (Finset.mem_filter.mp ht).1, hwe⟩
  simp only [bdyEdges, Finset.mem_filter, hL, hR, false_and, or_self, iff_false]; rintro ⟨_, hodd⟩; change Odd S.card at hodd
  rw [hS_eq, Finset.card_empty] at hodd; rcases hodd with ⟨k, hk⟩; omega
open Classical in
lemma faceSum_eq_bdyParity {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d x : Pt} (hx : IsGenericPt pos d x)
 {F : Finset (VSet n)} (hF : ∀ t ∈ F, IsTriFace T pos t) :
 edgeParity pos d x (bdyEdges F) =
  if ∃ t ∈ F, inIntTriFace pos t x then (1 : ZMod 2) else 0 := by
 induction F using Finset.induction_on with
 | empty => simp [bdyEdges_empty, edgeParity]
 | @insert t F' ht ih =>
  have ht_valid : IsTriFace T pos t := hF t (Finset.mem_insert_self t F'); have hF'_valid : ∀ t' ∈ F', IsTriFace T pos t' := fun t' ht' => hF t' (Finset.mem_insert_of_mem ht')
  rw [bdyEdges_insert ht, edgeParity_symmDiff, triFace_rayParity hx ht_valid, ih hF'_valid]
  by_cases hxt : inIntTriFace pos t x
  · have hnotF' : ¬ ∃ t' ∈ F', inIntTriFace pos t' x := by
     rintro ⟨t', ht'F', hxt'⟩; have hne : t ≠ t' := fun h => ht (h ▸ ht'F')
     exact triFace_int_disjoint hmax ht_valid (hF'_valid t' ht'F') hne x ⟨hxt, hxt'⟩
    simp [hxt, hnotF']
  · have heq : (∃ t' ∈ insert t F', inIntTriFace pos t' x) ↔ (∃ t' ∈ F', inIntTriFace pos t' x) := by
     constructor
     · rintro ⟨t', ht', hxt'⟩; rcases Finset.mem_insert.mp ht' with rfl | ht'F'
       · exact absurd hxt' hxt
       · exact ⟨t', ht'F', hxt'⟩
     · rintro ⟨t', ht'F', hxt'⟩; exact ⟨t', Finset.mem_insert_of_mem ht'F', hxt'⟩
    simp [hxt]
lemma emptyTri_disjoint_edge {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {a b c u v : Fin n} (he : IsEmptyTri T pos a b c) (huv : T.Adj u v)
 {p : Pt} (hp_int : inIntTri (pos a) (pos b) (pos c) p) :
 p ∉ segment ℝ (pos u) (pos v) := by
 intro hp_seg; have hnot_both : u ∉ ({a, b, c} : VSet n) ∨ v ∉ ({a, b, c} : VSet n) := by
  by_contra h
  push Not at h; rcases h with ⟨hu, hv⟩
  have hdet0 : det2 (pos u) (pos v) p = 0 := det2_eq_zero_of_mem_segment hp_seg; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first
   | exact T.ne_of_adj huv rfl
   | linarith [hp_int.1]
   | linarith [hp_int.2.1]
   | linarith [hp_int.2.2]
   | (rw [det2_swap12] at hdet0; linarith [hp_int.1])
   | (rw [det2_swap12] at hdet0; linarith [hp_int.2.1])
   | (rw [det2_swap12] at hdet0; linarith [hp_int.2.2])
 have hex : ∃ u' v' : Fin n, T.Adj u' v' ∧ u' ∉ ({a, b, c} : VSet n) ∧ p ∈ segment ℝ (pos u') (pos v') := by
  rcases hnot_both with hu | hv
  · exact ⟨u, v, huv, hu, hp_seg⟩
  · exact ⟨v, u, huv.symm, hv, by rwa [segment_symm]⟩
 rcases hex with ⟨u', v', huv', hu'_out, hp_seg'⟩
 have hu'_not : ¬ inTri (pos a) (pos b) (pos c) (pos u') := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'_out; exact he.2.2.2.2 u' hu'_out.1 hu'_out.2.1 hu'_out.2.2
 obtain ⟨t, ht0, ht1, _, hy_edge⟩ := tri_exit_edge hp_int (fun h => hu'_not (inIntTri_imp_inTri h)); set y := (1 - t) • p + t • pos u'; have ht_lt1 : t < 1 := by
  rcases lt_or_eq_of_le ht1 with h | rfl
  · exact h
  · exfalso; have hy_eq : y = pos u' := by simp [y]
    rw [hy_eq] at hy_edge; have hsub_inTri : ∀ x1 x2 x3 : Fin n, 0 < det2 (pos x1) (pos x2) (pos x3) →
     segment ℝ (pos x1) (pos x2) ⊆ { q | inTri (pos x1) (pos x2) (pos x3) q } := by
     intro x1 x2 x3 hpos q ⟨α, β, hα, hβ, hsum, hq⟩; have hα_eq : α = 1 - β := by linarith
     refine ⟨by rw [← hq, hα_eq, det2_combo_right, det2_self_left, det2_self_right]; ring_nf; linarith,
      by rw [← hq, hα_eq, det2_combo_right, det2_self_left, mul_zero, add_zero, det2_cyclic]; nlinarith,
      by rw [← hq, hα_eq, det2_combo_right, det2_self_right, mul_zero, zero_add, det2_cyclic, det2_cyclic]; nlinarith⟩
    rcases hy_edge with h | h | h
    · exact hu'_not (hsub_inTri a b c he.2.2.2.1 h)
    · exact hu'_not (inTri_cyclic.mpr (hsub_inTri b c a (by rw [det2_cyclic]; exact he.2.2.2.1) h))
    · exact hu'_not (inTri_cyclic.mpr (inTri_cyclic.mpr (hsub_inTri c a b (by rw [det2_cyclic, det2_cyclic]; exact he.2.2.2.1) h)))
 rcases hp_seg' with ⟨α, β, hα, hβ, hsum, hp_eq⟩
 have hβ_pos : 0 < β := by
  rcases eq_or_lt_of_le hβ with rfl | h
  · exfalso; have hα1 : α = 1 := by linarith
    rw [hα1, one_smul, zero_smul, add_zero] at hp_eq; exact hu'_not (inIntTri_imp_inTri (hp_eq ▸ hp_int))
  · exact h
 have hy_seg : y ∈ segment ℝ (pos u') (pos v') := by
  refine ⟨(1 - t) * α + t, (1 - t) * β, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  dsimp only [y]; rw [← hp_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; constructor <;> ring
 have hy_ne_u' : y ≠ pos u' := by
  intro h; have hsub : ((1 - t) * β) • (pos v' - pos u') = 0 := by
   have : y - pos u' = ((1 - t) * β) • (pos v' - pos u') := by
    have hα_eq : α = 1 - β := by linarith
    dsimp only [y]; rw [← hp_eq, hα_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; constructor <;> ring
   rw [← this, h, sub_self]
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt (mul_pos (by linarith) hβ_pos))); exact T.ne_of_adj huv' (hmax.1.1 heq).symm
 have hhit : ∀ x1 x2 : Fin n, T.Adj x1 x2 → x1 ∈ ({a, b, c} : VSet n) →
  x2 ∈ ({a, b, c} : VSet n) → y ∈ segment ℝ (pos x1) (pos x2) → False := by
  intro x1 x2 hx12 hx1 hx2 hyx; have hne_e : s(u', v') ≠ s(x1, x2) := fun h => by
   rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
   · exact hu'_out hx1
   · exact hu'_out hx2
  rcases hmax.1.2 u' v' x1 x2 huv' hx12 hne_e ⟨hy_seg, hyx⟩ with ⟨w, hw, hwy⟩
  rcases hw.1 with hwu | hwv
  · exact hy_ne_u' (hwu ▸ hwy).symm
  · have hsub : ((1 - t) * α + t) • (pos u' - pos v') = 0 := by
     have : y - pos v' = ((1 - t) * α + t) • (pos u' - pos v') := by
      have hβ_eq : β = 1 - α := by linarith
      dsimp only [y]; rw [← hp_eq, hβ_eq, pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; constructor <;> ring
     rw [← this, ← hwy, ← hwv, sub_self]
    have hpos_c : 0 < (1 - t) * α + t := by nlinarith
    have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hpos_c)); exact T.ne_of_adj huv' (hmax.1.1 heq)
 rcases hy_edge with h | h | h
 · exact hhit a b he.1 (by simp) (by simp) h
 · exact hhit b c he.2.1 (by simp) (by simp) h
 · exact hhit c a he.2.2.1 (by simp) (by simp) h
lemma exists_ball_avoiding_edges {n : ℕ} {pos : Fin n → Pt}
 (hgp : InGeneralPosition pos) {E : ESet n}
 (hloop : ∀ e ∈ E, ¬ e.IsDiag) {v : Fin n} (hno_v : ∀ e ∈ E, v ∉ e) :
 ∃ ρ : ℝ, 0 < ρ ∧ ∀ e ∈ E, ∀ a b : Fin n, e = s(a, b) →
  Disjoint (Metric.ball (pos v) ρ) (segment ℝ (pos a) (pos b)) := by
 induction E using Finset.induction_on with
 | empty => exact ⟨1, one_pos, fun e he => (Finset.notMem_empty e he).elim⟩
 | @insert e0 E' he0 ih =>
  obtain ⟨ρ2, hρ2, hdisj2⟩ := ih
   (fun e he => hloop e (Finset.mem_insert_of_mem he))
   (fun e he => hno_v e (Finset.mem_insert_of_mem he))
  induction e0 using Sym2.ind with
  | _ a0 b0 =>
   have hab0 : a0 ≠ b0 := fun h => hloop s(a0, b0) (Finset.mem_insert_self _ _) (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
   have hnv0 := hno_v s(a0, b0) (Finset.mem_insert_self _ _); have hva0 : v ≠ a0 := fun h => hnv0 (h ▸ Sym2.mem_mk_left _ _)
   have hvb0 : v ≠ b0 := fun h => hnv0 (h ▸ Sym2.mem_mk_right _ _)
   have hnot_seg : pos v ∉ segment ℝ (pos a0) (pos b0) := fun h =>
    hgp a0 b0 v hab0 hva0.symm hvb0.symm (det2_eq_zero_of_mem_segment h)
   have hclosed_seg : IsClosed (segment ℝ (pos a0) (pos b0)) := by
    have heq : segment ℝ (pos a0) (pos b0) = (fun t : ℝ => (1 - t) • pos a0 + t • pos b0) '' Set.Icc (0 : ℝ) 1 := by
     ext q; constructor
     · rintro ⟨s, t, hs, ht, hst, rfl⟩; exact ⟨t, ⟨ht, by linarith⟩, by rw [show s = 1 - t by linarith]⟩
     · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [heq]; exact (isCompact_Icc.image (by fun_prop)).isClosed
   have hopen : IsOpen (segment ℝ (pos a0) (pos b0))ᶜ := hclosed_seg.isOpen_compl; obtain ⟨ρ1, hρ1, hsub1⟩ := Metric.isOpen_iff.mp hopen (pos v) hnot_seg; refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, fun e he a b hab_eq => ?_⟩
   rcases Finset.mem_insert.mp he with rfl | he'
   · refine Set.disjoint_left.mpr fun q hq_ball hq_seg => ?_
     have hq1 : q ∈ Metric.ball (pos v) ρ1 :=
      Metric.ball_subset_ball (min_le_left _ _) hq_ball
     have hq_seg0 : q ∈ segment ℝ (pos a0) (pos b0) := by
      rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq_seg
      · rwa [segment_symm] at hq_seg
     exact hsub1 hq1 hq_seg0
   · exact (hdisj2 e he' a b hab_eq).mono_left (Metric.ball_subset_ball (min_le_right _ _))
lemma exists_generic_in_tri_ball {n : ℕ} {pos : Fin n → Pt}
 (hinj : Function.Injective pos) {d : Pt} (hd_ne : d ≠ 0)
 {a b c : Fin n} (hpos : 0 < det2 (pos a) (pos b) (pos c))
 {r : ℝ} (hr : 0 < r) :
 ∃ x ∈ Metric.ball (pos a) r, IsGenericPt pos d x ∧ inIntTri (pos a) (pos b) (pos c) x := by
 set D : ℝ := ‖pos b - pos a‖ + ‖pos c - pos a‖ + 1; have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg (pos b - pos a), norm_nonneg (pos c - pos a)]
 set ε : ℝ := min (1 / 4 : ℝ) (r / (2 * D)); have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hr (by linarith)); have hε_le14 : ε ≤ 1 / 4 := min_le_left _ _; set m : Pt := (1 - 2 * ε) • pos a + ε • pos b + ε • pos c
 have hm_ball : m ∈ Metric.ball (pos a) r := by
  rw [Metric.mem_ball, dist_eq_norm]; have hdiff : m - pos a = ε • (pos b - pos a) + ε • (pos c - pos a) := by
   dsimp only [m]; rw [pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; constructor <;> ring
  rw [hdiff]; have htri := norm_add_le (ε • (pos b - pos a)) (ε • (pos c - pos a)); rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos] at htri; have hle : ε * (‖pos b - pos a‖ + ‖pos c - pos a‖) < ε * D :=
   mul_lt_mul_of_pos_left (by dsimp only [D]; linarith) hε_pos
  have hεD : ε * D ≤ r / 2 := by
   have h1 : ε ≤ r / (2 * D) := min_le_right _ _; have h2 := (le_div_iff₀ (by linarith : 0 < 2 * D)).mp h1; linarith
  linarith
 have hm_int : inIntTri (pos a) (pos b) (pos c) m := by
  have h1 : det2 (pos a) (pos b) m = ε * det2 (pos a) (pos b) (pos c) := by
   dsimp only [m]; unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
  have h2 : det2 (pos b) (pos c) m = (1 - 2 * ε) * det2 (pos a) (pos b) (pos c) := by
   dsimp only [m]; unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
  have h3 : det2 (pos c) (pos a) m = ε * det2 (pos a) (pos b) (pos c) := by
   dsimp only [m]; unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul]; ring
  exact ⟨by rw [h1]; exact mul_pos hε_pos hpos,
   by rw [h2]; exact mul_pos (by linarith) hpos,
   by rw [h3]; exact mul_pos hε_pos hpos⟩
 have hopen : IsOpen ({ q | inIntTri (pos a) (pos b) (pos c) q } ∩ Metric.ball (pos a) r) := by
  refine IsOpen.inter ?_ Metric.isOpen_ball
  have hc1 : Continuous fun q => det2 (pos a) (pos b) q := cDetR _ _
  have hc2 : Continuous fun q => det2 (pos b) (pos c) q := cDetR _ _
  have hc3 : Continuous fun q => det2 (pos c) (pos a) q := cDetR _ _
  exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3))
 obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen m ⟨hm_int, hm_ball⟩; obtain ⟨x, hx_ball, hx_gen⟩ := exists_genericPt_in_ball hinj hd_ne m hρ; exact ⟨x, (hsub hx_ball).2, hx_gen, (hsub hx_ball).1⟩
lemma exists_generic_outside_near_bdy {n : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (hd_ne : d ≠ 0)
 {F : Finset (VSet n)} (hF : ∀ t ∈ F, IsTriFace T pos t)
 {u v : Fin n} (hL : HasLeftFace T pos F u v) (hnoR : ¬ HasLeftFace T pos F v u)
 {r : ℝ} (hr : 0 < r) :
 ∃ q ∈ Metric.ball (pos v) r, IsGenericPt pos d q ∧ ∀ t ∈ F, ¬ inTriFace pos t q := by
 rcases hL with ⟨wL, _, hwLe⟩
 have huv_adj : T.Adj u v := hwLe.1; have huv_ne : u ≠ v := T.ne_of_adj huv_adj; set D : ℝ := ‖pos u - pos v‖ + 1; have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg (pos u - pos v)]
 set α : ℝ := min (1 / 2 : ℝ) (r / (4 * D)); have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hr (by linarith)); have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 set p0 : Pt := (1 - α) • pos v + α • pos u; have hp0_ball : p0 ∈ Metric.ball (pos v) (r / 2) := by
  rw [Metric.mem_ball, dist_eq_norm]; have hdiff : p0 - pos v = α • (pos u - pos v) := by
   dsimp only [p0]; rw [pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; constructor <;> ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]; have h1 : α * ‖pos u - pos v‖ < α * D := mul_lt_mul_of_pos_left (by dsimp only [D]; linarith) hα_pos; have h2 : α * D ≤ r / 4 := by
   have := (le_div_iff₀ (by linarith : 0 < 4 * D)).mp (min_le_right (1 / 2 : ℝ) (r / (4 * D))); linarith
  linarith
 have hp0_seg : p0 ∈ segment ℝ (pos u) (pos v) := ⟨α, 1 - α, le_of_lt hα_pos, by linarith, by ring, by rw [add_comm]⟩; have hp0_neu : p0 ≠ pos u := fun h => by
  have hsub : (1 - α) • (pos v - pos u) = 0 := by
   have : p0 - pos u = (1 - α) • (pos v - pos u) := by
    dsimp only [p0]; rw [pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; constructor <;> ring
   rw [← this, h, sub_self]
  exact huv_ne (hmax.1.1 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by linarith)))).symm
 have hp0_nev : p0 ≠ pos v := fun h => by
  have hsub : α • (pos u - pos v) = 0 := by
   have : p0 - pos v = α • (pos u - pos v) := by
    dsimp only [p0]; rw [pt_eq_iff]; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; constructor <;> ring
   rw [← this, h, sub_self]
  exact huv_ne (hmax.1.1 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hα_pos))))
 have hmiss : ∀ t ∈ F, s(u, v) ∉ triEdges t → ¬ inTriFace pos t p0 := by
  intro t ht hnot_e hpin
  rcases hF t ht with ⟨a, b, c, rfl, he⟩
  rw [inTriFace_iff he.2.2.2.1] at hpin
  by_cases hint : inIntTri (pos a) (pos b) (pos c) p0
  · exact emptyTri_disjoint_edge hmax he huv_adj hint hp0_seg
  ·
   have hside : p0 ∈ segment ℝ (pos a) (pos b) ∨ p0 ∈ segment ℝ (pos b) (pos c) ∨ p0 ∈ segment ℝ (pos c) (pos a) := by
    have hsum := det2_barycentric_sum (pos a) (pos b) (pos c) p0; have hvec := det2_barycentric_vec (pos a) (pos b) (pos c) p0; have hD := he.2.2.2.1
    have hzero : det2 (pos a) (pos b) p0 = 0 ∨ det2 (pos b) (pos c) p0 = 0 ∨ det2 (pos c) (pos a) p0 = 0 := by
     by_contra h; push Not at h
     exact hint ⟨lt_of_le_of_ne hpin.1 h.1.symm, lt_of_le_of_ne hpin.2.1 h.2.1.symm, lt_of_le_of_ne hpin.2.2 h.2.2.symm⟩
    rcases hzero with h0 | h0 | h0
    · left; refine ⟨det2 (pos b) (pos c) p0 / det2 (pos a) (pos b) (pos c),
       det2 (pos c) (pos a) p0 / det2 (pos a) (pos b) (pos c),
       div_nonneg hpin.2.1 (le_of_lt hD), div_nonneg hpin.2.2 (le_of_lt hD),
       by field_simp [ne_of_gt hD]; linarith, ?_⟩
      rw [h0, zero_smul, add_zero] at hvec; rw [pt_eq_iff]; have hx := congrArg ptX hvec; have hy := congrArg ptY hvec; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul] at hx hy ⊢
      constructor <;> (field_simp [ne_of_gt hD]; linarith)
    · right; left
      refine ⟨det2 (pos c) (pos a) p0 / det2 (pos a) (pos b) (pos c),
       det2 (pos a) (pos b) p0 / det2 (pos a) (pos b) (pos c),
       div_nonneg hpin.2.2 (le_of_lt hD), div_nonneg hpin.1 (le_of_lt hD),
       by field_simp [ne_of_gt hD]; linarith, ?_⟩
      rw [h0, zero_smul, zero_add] at hvec; rw [pt_eq_iff]; have hx := congrArg ptX hvec; have hy := congrArg ptY hvec; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul] at hx hy ⊢
      constructor <;> (field_simp [ne_of_gt hD]; linarith)
    · right; right
      refine ⟨det2 (pos a) (pos b) p0 / det2 (pos a) (pos b) (pos c),
       det2 (pos b) (pos c) p0 / det2 (pos a) (pos b) (pos c),
       div_nonneg hpin.1 (le_of_lt hD), div_nonneg hpin.2.1 (le_of_lt hD),
       by field_simp [ne_of_gt hD]; linarith, ?_⟩
      rw [h0, zero_smul, add_zero] at hvec; rw [pt_eq_iff]; have hx := congrArg ptX hvec; have hy := congrArg ptY hvec; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul] at hx hy ⊢
      constructor <;> (field_simp [ne_of_gt hD]; linarith)
   have hbad_side : ∀ x y : Fin n, T.Adj x y → s(x, y) ∈ triEdges ({a, b, c} : VSet n) →
    p0 ∈ segment ℝ (pos x) (pos y) → False := fun x y hxy hmem hp_xy => by
    have hne : s(u, v) ≠ s(x, y) := fun h => hnot_e (h ▸ hmem)
    rcases hmax.1.2 u v x y huv_adj hxy hne ⟨hp0_seg, hp_xy⟩ with ⟨w, hw, hwp⟩
    rcases hw.1 with rfl | rfl
    · exact hp0_neu hwp.symm
    · exact hp0_nev hwp.symm
   rcases hside with h | h | h
   · exact hbad_side a b he.1 (mem_triEdges_iff.mpr ⟨T.ne_of_adj he.1, by simp, by simp⟩) h
   · exact hbad_side b c he.2.1 (mem_triEdges_iff.mpr ⟨T.ne_of_adj he.2.1, by simp, by simp⟩) h
   · exact hbad_side c a he.2.2.1 (mem_triEdges_iff.mpr ⟨T.ne_of_adj he.2.2.1, by simp, by simp⟩) h
 let Fother := F.filter fun t => s(u, v) ∉ triEdges t
 have hclosed_tri : ∀ t ∈ Fother, IsClosed { q | inTriFace pos t q } := fun t ht => by
  rcases hF t (Finset.mem_filter.mp ht).1 with ⟨a, b, c, rfl, he⟩
  have heq : { q | inTriFace pos {a, b, c} q } = { q | inTri (pos a) (pos b) (pos c) q } := by
   ext q; exact inTriFace_iff he.2.2.2.1 q
  rw [heq]; have hc1 : Continuous fun q => det2 (pos a) (pos b) q := cDetR _ _
  have hc2 : Continuous fun q => det2 (pos b) (pos c) q := cDetR _ _
  have hc3 : Continuous fun q => det2 (pos c) (pos a) q := cDetR _ _
  exact (isClosed_le continuous_const hc1).inter ((isClosed_le continuous_const hc2).inter (isClosed_le continuous_const hc3))
 have hopen_other : IsOpen (⋃ t ∈ Fother, { q | inTriFace pos t q })ᶜ :=
  (Fother.finite_toSet.isClosed_biUnion hclosed_tri).isOpen_compl
 have hp0_in_other : p0 ∈ (⋃ t ∈ Fother, { q | inTriFace pos t q })ᶜ := by
  simp only [Set.mem_compl_iff, Set.mem_iUnion]; rintro ⟨t, ht, hpin⟩; exact hmiss t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2 hpin
 obtain ⟨δ, hδ, hsub_other⟩ := Metric.isOpen_iff.mp hopen_other p0 hp0_in_other; set dR : Pt := mkPt (ptY (pos v) - ptY (pos u)) (-(ptX (pos v) - ptX (pos u)))
 have hnorm2 : 0 < (ptX (pos v) - ptX (pos u)) ^ 2 + (ptY (pos v) - ptY (pos u)) ^ 2 := by
  have hne : pos u ≠ pos v := fun h => huv_ne (hmax.1.1 h)
  have hxy : ptX (pos v) - ptX (pos u) ≠ 0 ∨ ptY (pos v) - ptY (pos u) ≠ 0 := by
   by_contra h; push Not at h; apply hne; rw [pt_eq_iff]; constructor <;> linarith
  rcases hxy with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (ptY (pos v) - ptY (pos u))]
  · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (ptX (pos v) - ptX (pos u))]
 set ρ0 : ℝ := min δ (r / 2); have hρ0_pos : 0 < ρ0 := lt_min hδ (by linarith); set step : ℝ := ρ0 / (2 * (‖dR‖ + 1)); have hstep_pos : 0 < step := div_pos hρ0_pos (by linarith [norm_nonneg dR])
 set q0 : Pt := p0 + step • dR; have hq0_p0 : dist q0 p0 < ρ0 := by
  rw [dist_eq_norm, show q0 - p0 = step • dR by simp [q0], norm_smul, Real.norm_eq_abs, abs_of_pos hstep_pos]; have h1 : step * ‖dR‖ < step * (‖dR‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hstep_pos
  have h2 : step * (‖dR‖ + 1) = ρ0 / 2 := by dsimp only [step]; field_simp [show ‖dR‖ + 1 ≠ 0 by linarith [norm_nonneg dR]]
  linarith
 have hq0_det : det2 (pos u) (pos v) q0 < 0 := by
  have hdet : det2 (pos u) (pos v) q0 =
   - step * ((ptX (pos v) - ptX (pos u)) ^ 2 + (ptY (pos v) - ptY (pos u)) ^ 2) := by
   dsimp only [q0, p0, dR]; unfold det2; simp only [ptX_add, ptY_add, ptX_smul, ptY_smul, ptX_mkPt, ptY_mkPt]; ring
  rw [hdet]; nlinarith
 have hq0_ball_v : q0 ∈ Metric.ball (pos v) r := by
  rw [Metric.mem_ball]; have h1 := dist_triangle q0 p0 (pos v); have h2 : dist q0 p0 < r / 2 := lt_of_lt_of_le hq0_p0 (min_le_right _ _); have h3 : dist p0 (pos v) < r / 2 := Metric.mem_ball.mp hp0_ball; linarith
 have hq0_other : q0 ∈ (⋃ t ∈ Fother, { q | inTriFace pos t q })ᶜ :=
  hsub_other (Metric.mem_ball.mpr (lt_of_lt_of_le hq0_p0 (min_le_left _ _)))
 have hopen_good : IsOpen (Metric.ball (pos v) r ∩
  (⋃ t ∈ Fother, { q | inTriFace pos t q })ᶜ ∩
  { q | det2 (pos u) (pos v) q < 0 }) :=
  (Metric.isOpen_ball.inter hopen_other).inter (isOpen_lt (cDetR _ _) continuous_const)
 obtain ⟨ρ, hρ, hsub_good⟩ := Metric.isOpen_iff.mp hopen_good q0 ⟨⟨hq0_ball_v, hq0_other⟩, hq0_det⟩; obtain ⟨q, hq_ball, hq_gen⟩ := exists_genericPt_in_ball hmax.1.1 hd_ne q0 hρ
 obtain ⟨⟨hq_v, hq_other⟩, hq_neg⟩ := hsub_good hq_ball; refine ⟨q, hq_v, hq_gen, fun t ht hqin => ?_⟩
 by_cases he : s(u, v) ∈ triEdges t
 · rcases triFace_edge_dichotomy (hF t ht) he with ⟨w, rfl, hwe⟩ | ⟨w, rfl, hwe⟩
   · rw [inTriFace_iff hwe.2.2.2.1] at hqin
     change det2 (pos u) (pos v) q < 0 at hq_neg
     linarith [hqin.1]
   · exact hnoR ⟨w, ht, hwe⟩
 · apply hq_other
   exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, he⟩, hqin⟩
def cycleEdges {n : ℕ} (C : List (Fin n)) : ESet n :=
 (Finset.univ : Finset (Fin C.length)).image fun i =>
  s(C[i.val]'i.isLt, C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega))))
lemma mem_cycleEdges_iff {n : ℕ} {C : List (Fin n)} {e : Sym2 (Fin n)} :
 e ∈ cycleEdges C ↔ ∃ (i : ℕ) (hi : i < C.length),
  e = s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
 unfold cycleEdges; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
 · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
 · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
lemma isEvenDeg_cycleEdges {n : ℕ} {C : List (Fin n)} (hlen : 3 ≤ C.length) (hnd : C.Nodup) :
 IsEvenDeg (cycleEdges C) := by
 have hinj := List.nodup_iff_injective_getElem.mp hnd; have hget_ne : ∀ i j (hi : i < C.length) (hj : j < C.length), i ≠ j → C[i]'hi ≠ C[j]'hj :=
  fun i j hi hj hne heq => hne (congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
 refine ⟨fun e he => ?_, fun v => ?_⟩
 · rcases mem_cycleEdges_iff.mp he with ⟨i, hi, rfl⟩
   rw [Sym2.mk_isDiag_iff]; apply hget_ne i ((i + 1) % C.length) hi (Nat.mod_lt _ (by omega))
   by_cases hlast : i + 1 = C.length
   · rw [hlast, Nat.mod_self]; omega
   · rw [Nat.mod_eq_of_lt (by omega)]; omega
 · by_cases hv : v ∈ C
   · rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
     let prev := (idx + C.length - 1) % C.length; let next := (idx + 1) % C.length; have hprev_lt : prev < C.length := Nat.mod_lt _ (by omega); have hnext_lt : next < C.length := Nat.mod_lt _ (by omega)
     have hprev_succ : (prev + 1) % C.length = idx := by
      dsimp only [prev]
      by_cases h0 : idx = 0
      · subst h0; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length),
         Nat.sub_add_cancel (by omega : 1 ≤ C.length), Nat.mod_self]
      · have h1 : (idx + C.length - 1) % C.length = idx - 1 := by
         rw [show idx + C.length - 1 = (idx - 1) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ idx), Nat.mod_eq_of_lt hidx]
     have hne_pn : prev ≠ next := by
      dsimp only [prev, next]
      by_cases h0 : idx = 0
      · subst h0; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length),
         Nat.mod_eq_of_lt (by omega : 1 < C.length)]; omega
      · have h1 : (idx + C.length - 1) % C.length = idx - 1 := by
         rw [show idx + C.length - 1 = (idx - 1) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        by_cases hlast : idx + 1 = C.length
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
     have hedge_ne : s(C[prev]'hprev_lt, C[idx]'hidx) ≠ s(C[idx]'hidx, C[next]'hnext_lt) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hget_ne prev idx hprev_lt hidx (by
         intro heq; rw [heq] at hprev_succ
         by_cases hlast : idx + 1 = C.length
         · rw [hlast, Nat.mod_self] at hprev_succ; omega
         · rw [Nat.mod_eq_of_lt (by omega)] at hprev_succ; omega) h1
      · exact hget_ne prev next hprev_lt hnext_lt hne_pn h1
     have hf : (cycleEdges C).filter (fun e => C[idx]'hidx ∈ e) =
      {s(C[prev]'hprev_lt, C[idx]'hidx), s(C[idx]'hidx, C[next]'hnext_lt)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro ⟨he, hv_in⟩; rcases mem_cycleEdges_iff.mp he with ⟨i, hi, rfl⟩
        rcases Sym2.mem_iff.mp hv_in with h1 | h2
        · right; have hi_eq : i = idx := congrArg Fin.val (hinj (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨i, hi⟩) h1).symm; subst hi_eq; rfl
        · left; have hi1_eq : (i + 1) % C.length = idx :=
           congrArg Fin.val (hinj (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨(i + 1) % C.length, Nat.mod_lt _ (by omega)⟩) h2).symm
          have hi_prev : i = prev := by
           dsimp only [prev]
           by_cases hlast : i + 1 = C.length
           · rw [hlast, Nat.mod_self] at hi1_eq; subst hi1_eq; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length)]; omega
           · rw [Nat.mod_eq_of_lt (by omega)] at hi1_eq; subst hi1_eq; rw [show i + 1 + C.length - 1 = i + C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          subst hi_prev; simp only [hprev_succ]
      · rintro (rfl | rfl)
        · refine ⟨mem_cycleEdges_iff.mpr ⟨prev, hprev_lt, ?_⟩, Sym2.mem_mk_right _ _⟩
          simp only [hprev_succ]
        · exact ⟨mem_cycleEdges_iff.mpr ⟨idx, hidx, rfl⟩, Sym2.mem_mk_left _ _⟩
     rw [hf, Finset.card_pair hedge_ne]; exact ⟨1, rfl⟩
   · have hf : (cycleEdges C).filter (fun e => v ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro he hv_in
      rcases mem_cycleEdges_iff.mp he with ⟨i, hi, rfl⟩
      rcases Sym2.mem_iff.mp hv_in with rfl | rfl <;> exact hv (List.getElem_mem _)
     rw [hf, Finset.card_empty]; exact ⟨0, rfl⟩
lemma hull_cycle_inside_parity {n : ℕ} {pos : Fin n → Pt}
 (hinj : Function.Injective pos) (hgp : InGeneralPosition pos)
 {d x : Pt} (hx : IsGenericPt pos d x)
 {C : List (Fin n)} (hlen : 3 ≤ C.length) (hnd : C.Nodup)
 (hC_hull : ∀ (i : ℕ) (hi : i < C.length),
  IsHullEdge pos (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))))
 (hx_in : ∀ (i : ℕ) (hi : i < C.length),
  0 < det2 (pos (C[i]'hi)) (pos (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) x) :
 edgeParity pos d x (cycleEdges C) = 1 := by
 set m := C.length; have hm3 : 3 ≤ m := hlen; have hinjC := List.nodup_iff_injective_getElem.mp hnd; have hget_ne : ∀ i j (hi : i < m) (hj : j < m), i ≠ j → C[i]'hi ≠ C[j]'hj :=
  fun i j hi hj hne heq => hne (congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
 let v0 := C[0]'(by omega); let v1 := C[1]'(by omega); let base := pos v1 - pos v0; have hbase_norm2 : 0 < ptX base ^ 2 + ptY base ^ 2 := by
  have hne : pos v1 ≠ pos v0 := fun h => hget_ne 1 0 (by omega) (by omega) (by omega) (hinj h)
  have hxy : ptX base ≠ 0 ∨ ptY base ≠ 0 := by
   by_contra h; push Not at h; apply hne; rw [pt_eq_iff]
   simp only [base, ptX_sub, ptY_sub] at h; constructor <;> linarith
  rcases hxy with hx0 | hy0
  · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (ptY base)]
  · nlinarith [sq_pos_of_ne_zero hy0, sq_nonneg (ptX base)]
 let cot : Pt → ℝ := fun q =>
  (ptX base * (ptX q - ptX (pos v0)) + ptY base * (ptY q - ptY (pos v0))) /
   det2 (pos v0) (pos v1) q
 have hcot_sign : ∀ p q : Pt,
  0 < det2 (pos v0) (pos v1) p → 0 < det2 (pos v0) (pos v1) q →
  (0 < det2 (pos v0) p q ↔ cot q < cot p) := by
  intro p q hp hq; have hid : (ptX base ^ 2 + ptY base ^ 2) * det2 (pos v0) p q =
   (ptX base * (ptX p - ptX (pos v0)) + ptY base * (ptY p - ptY (pos v0))) * det2 (pos v0) (pos v1) q -
   (ptX base * (ptX q - ptX (pos v0)) + ptY base * (ptY q - ptY (pos v0))) * det2 (pos v0) (pos v1) p := by
   dsimp only [base]; unfold det2; simp only [ptX_sub, ptY_sub]; ring
  have hsub : cot p - cot q =
   ((ptX base ^ 2 + ptY base ^ 2) * det2 (pos v0) p q) /
    (det2 (pos v0) (pos v1) p * det2 (pos v0) (pos v1) q) := by
   dsimp only [cot]; rw [div_sub_div _ _ (ne_of_gt hp) (ne_of_gt hq), hid]; ring
  constructor
  · intro hpos; have : 0 < cot p - cot q := by rw [hsub]; exact div_pos (mul_pos hbase_norm2 hpos) (mul_pos hp hq)
    linarith
  · intro hlt; have hpos_diff : 0 < cot p - cot q := by linarith
    rw [hsub, div_pos_iff_of_pos_right (mul_pos hp hq)] at hpos_diff; nlinarith
 have hpos_v01 : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < m), 0 < det2 (pos v0) (pos v1) (pos (C[k]'hk2)) := by
  intro k hk1 hk2; have hh := hC_hull 0 (by omega); have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega); simp only [hmod] at hh; exact lt_of_le_of_ne (hh.2 (C[k]'hk2))
   (hgp v0 v1 (C[k]'hk2) (hget_ne 0 1 (by omega) (by omega) (by omega))
    (hget_ne 0 k (by omega) hk2 (by omega)) (hget_ne 1 k (by omega) hk2 (by omega))).symm
 have htri_pos : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m),
  0 < det2 (pos v0) (pos (C[k]'(by omega))) (pos (C[k + 1]'hk2)) := by
  intro k hk1 hk2; have hh := hC_hull k (by omega); have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hk2; simp only [hmod] at hh; have hge : 0 ≤ det2 (pos v0) (pos (C[k]'(by omega))) (pos (C[k + 1]'hk2)) := by
   rw [← det2_cyclic]; exact hh.2 v0
  exact lt_of_le_of_ne hge
   (hgp v0 (C[k]'(by omega)) (C[k + 1]'hk2) (hget_ne 0 k (by omega) (by omega) (by omega))
    (hget_ne 0 (k + 1) (by omega) hk2 (by omega)) (hget_ne k (k + 1) (by omega) hk2 (by omega))).symm
 have hcot_anti : ∀ (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < m),
  cot (pos (C[b]'hb)) ≤ cot (pos (C[a]'(by omega))) := by
  intro a b ha hab hb
  induction b with
  | zero => omega
  | succ b ih =>
   rcases eq_or_lt_of_le hab with rfl | hlt
   · exact le_rfl
   · have hle := ih (by omega) (by omega); have hstep : cot (pos (C[b + 1]'hb)) < cot (pos (C[b]'(by omega))) :=
      (hcot_sign _ _ (hpos_v01 b (by omega) (by omega)) (hpos_v01 (b + 1) (by omega) hb)).mp
       (htri_pos b (by omega) hb)
     linarith
 have hx_v01 : 0 < det2 (pos v0) (pos v1) x := by
  have h := hx_in 0 (by omega); have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega); simpa only [hmod, v0, v1] using h
 have hcycle_sum : edgeParity pos d x (cycleEdges C) =
  ∑ i : Fin m, rayBit d x (pos (C[i.val]'i.isLt))
   (pos (C[(i.val + 1) % m]'(Nat.mod_lt _ (by omega)))) := by
  unfold edgeParity cycleEdges; rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun i _ => rfl
  · intro ⟨i, hi⟩ _ ⟨j, hj⟩ _ heq
    ext
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h1)
    · have hj1 : (j + 1) % m = i := congrArg Fin.val (hinjC (a₁ := ⟨(j + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) h1.symm)
      have hi1 : (i + 1) % m = j := congrArg Fin.val (hinjC (a₁ := ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨j, hj⟩) h2); have h2mod : (i + 2) % m = i := by
       rw [show i + 2 = (i + 1) + 1 by omega, Nat.add_mod, hi1, Nat.mod_eq_of_lt (by omega : 1 < m), hj1]
      have hmod2 : (i + 2) % m = if i + 2 < m then i + 2 else i + 2 - m := by
       split_ifs with hlt
       · exact Nat.mod_eq_of_lt hlt
       · rw [show i + 2 = (i + 2 - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod2] at h2mod
      split_ifs at h2mod <;> omega
 have htele : ∀ (k : ℕ) (hk : k ≤ m - 2),
  ∑ i ∈ Finset.Icc 1 k, (if hi : i + 1 < m then
   rayBit d x (pos v0) (pos (C[i]'(by omega))) +
   rayBit d x (pos (C[i]'(by omega))) (pos (C[i + 1]'hi)) +
   rayBit d x (pos (C[i + 1]'hi)) (pos v0) else 0) =
  if hk1 : 1 ≤ k then
   rayBit d x (pos v0) (pos v1) +
   (∑ i ∈ Finset.Icc 1 k, if hi : i + 1 < m then
    rayBit d x (pos (C[i]'(by omega))) (pos (C[i + 1]'hi)) else 0) +
   rayBit d x (pos (C[k + 1]'(by omega))) (pos v0)
  else 0 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
   by_cases hk0 : k = 0
   · subst hk0; have hlt : 1 + 1 < m := by omega
     simp [hlt, v1]
   · have hk1 : 1 ≤ k := by omega
     have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
     have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
     rw [hIcc, Finset.sum_insert hnot, ih (by omega), dif_pos hk1, dif_pos (by omega : 1 ≤ k + 1),
      Finset.sum_insert hnot]
     have hlt : k + 1 + 1 < m := by omega
     rw [dif_pos hlt, dif_pos hlt]; have hsym : rayBit d x (pos v0) (pos (C[k + 1]'(by omega))) =
      rayBit d x (pos (C[k + 1]'(by omega))) (pos v0) := rayBit_symm _ _ _ _
     rw [hsym]; have hz := zmod2_add_self (rayBit d x (pos (C[k + 1]'(by omega))) (pos v0))
     linear_combination hz
 have hsum_eq : edgeParity pos d x (cycleEdges C) =
  ∑ i ∈ Finset.Icc 1 (m - 2), (if hi : i + 1 < m then
   rayBit d x (pos v0) (pos (C[i]'(by omega))) +
   rayBit d x (pos (C[i]'(by omega))) (pos (C[i + 1]'hi)) +
   rayBit d x (pos (C[i + 1]'hi)) (pos v0) else 0) := by
  rw [htele (m - 2) le_rfl, dif_pos (by omega), hcycle_sum]; have hfin : (∑ i : Fin m, rayBit d x (pos (C[i.val]'i.isLt))
   (pos (C[(i.val + 1) % m]'(Nat.mod_lt _ (by omega))))) =
   ∑ i ∈ Finset.range m, if hi : i < m then
    rayBit d x (pos (C[i]'hi)) (pos (C[(i + 1) % m]'(Nat.mod_lt _ (by omega)))) else 0 := by
   rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
  rw [hfin]; have hsplit : Finset.range m = insert 0 (insert (m - 1) (Finset.Icc 1 (m - 2))) := by
   ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]; have h0 : (if hi : 0 < m then rayBit d x (pos (C[0]'hi)) (pos (C[(0 + 1) % m]'(Nat.mod_lt _ (by omega)))) else 0) =
   rayBit d x (pos v0) (pos v1) := by
   rw [dif_pos (by omega)]; simp [v0, v1, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hlast : (if hi : m - 1 < m then rayBit d x (pos (C[m - 1]'hi)) (pos (C[(m - 1 + 1) % m]'(Nat.mod_lt _ (by omega)))) else 0) =
   rayBit d x (pos (C[m - 2 + 1]'(by omega))) (pos v0) := by
   rw [dif_pos (by omega)]; have h1 : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
   have h2 : m - 2 + 1 = m - 1 := by omega
   simp only [h1, h2, v0]
  have hmid : (∑ i ∈ Finset.Icc 1 (m - 2), if hi : i < m then
   rayBit d x (pos (C[i]'hi)) (pos (C[(i + 1) % m]'(Nat.mod_lt _ (by omega)))) else 0) =
   ∑ i ∈ Finset.Icc 1 (m - 2), if hi : i + 1 < m then
    rayBit d x (pos (C[i]'(by omega))) (pos (C[i + 1]'hi)) else 0 := by
   refine Finset.sum_congr rfl fun i hi => ?_
   simp only [Finset.mem_Icc] at hi; rw [dif_pos (by omega), dif_pos (by omega)]; simp only [Nat.mod_eq_of_lt (by omega : i + 1 < m)]
  rw [h0, hlast, hmid]; ring
 let J : Finset ℕ := (Finset.Icc 1 (m - 2)).filter fun i =>
  if hi : i < m then 0 < det2 (pos v0) (pos (C[i]'hi)) x else False
 have h1J : 1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [dif_pos (by omega)]; exact hx_v01⟩; let j := J.max' ⟨1, h1J⟩; have hj_mem : j ∈ J := Finset.max'_mem J ⟨1, h1J⟩
 have hj_icc : j ∈ Finset.Icc 1 (m - 2) := (Finset.mem_filter.mp hj_mem).1; have hj_ge1 : 1 ≤ j := (Finset.mem_Icc.mp hj_icc).1; have hj_le : j ≤ m - 2 := (Finset.mem_Icc.mp hj_icc).2
 have hj_det1 : 0 < det2 (pos v0) (pos (C[j]'(by omega))) x := by
  have h := (Finset.mem_filter.mp hj_mem).2; rwa [dif_pos (by omega)] at h
 have hj_det2 : 0 < det2 (pos (C[j]'(by omega))) (pos (C[j + 1]'(by omega))) x := by
  have h := hx_in j (by omega); have hmod : (j + 1) % C.length = j + 1 := Nat.mod_eq_of_lt (by omega); simpa only [hmod] using h
 have hj_det3 : 0 < det2 (pos (C[j + 1]'(by omega))) (pos v0) x := by
  by_cases hlast : j = m - 2
  · have h := hx_in (m - 1) (by omega); have hm1 : (m - 1 + 1) % C.length = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), show m = C.length from rfl, Nat.mod_self]
    have hj1 : j + 1 = m - 1 := by omega
    simp only [hm1] at h; simpa only [hj1, v0] using h
  · have hnot : j + 1 ∉ J := fun hm' => by have := Finset.le_max' J (j + 1) hm'; omega
    simp only [J, Finset.mem_filter, Finset.mem_Icc, dif_pos (show j + 1 < m by omega)] at hnot; have hle : det2 (pos v0) (pos (C[j + 1]'(by omega))) x ≤ 0 := not_lt.mp fun hp => hnot ⟨⟨by omega, by omega⟩, hp⟩
    have hne : det2 (pos v0) (pos (C[j + 1]'(by omega))) x ≠ 0 :=
     hx.2 v0 (C[j + 1]'(by omega)) (hget_ne 0 (j + 1) (by omega) (by omega) (by omega))
    rw [det2_swap12]; linarith [lt_of_le_of_ne hle hne]
 have hj_int : inIntTri (pos v0) (pos (C[j]'(by omega))) (pos (C[j + 1]'(by omega))) x :=
  ⟨hj_det1, hj_det2, hj_det3⟩
 have huniq : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 2), i ≠ j →
  ¬ inIntTri (pos v0) (pos (C[i]'(by omega))) (pos (C[i + 1]'(by omega))) x := by
  intro i hi1 hi2 hne hint; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hci1 : cot (pos (C[i + 1]'(by omega))) < cot x := by
     have hneg : det2 (pos v0) (pos (C[i + 1]'(by omega))) x < 0 := by
      rw [det2_swap12]; linarith [hint.2.2]
     have hpos' : 0 < det2 (pos v0) x (pos (C[i + 1]'(by omega))) := by rw [det2_swap23]; linarith
     exact (hcot_sign _ _ hx_v01 (hpos_v01 (i + 1) (by omega) (by omega))).mp hpos'
    have hcj : cot x < cot (pos (C[j]'(by omega))) :=
     (hcot_sign _ _ (hpos_v01 j (by omega) (by omega)) hx_v01).mp hj_det1
    have hle := hcot_anti (i + 1) j (by omega) (by omega) (by omega); linarith
  · have hcj1 : cot (pos (C[j + 1]'(by omega))) < cot x := by
     have hpos' : 0 < det2 (pos v0) x (pos (C[j + 1]'(by omega))) := by rw [det2_swap23, det2_swap12]; linarith [hj_det3]
     exact (hcot_sign _ _ hx_v01 (hpos_v01 (j + 1) (by omega) (by omega))).mp hpos'
    have hci : cot x < cot (pos (C[i]'(by omega))) :=
     (hcot_sign _ _ (hpos_v01 i (by omega) (by omega)) hx_v01).mp hint.1
    have hle := hcot_anti (j + 1) i (by omega) (by omega) (by omega); linarith
 rw [hsum_eq, Finset.sum_eq_single j]
 · rw [dif_pos (by omega),
    tri_rayParity (htri_pos j hj_ge1 (by omega)) (hx.1 v0) (hx.1 _) (hx.1 _)
     (hx.2 _ _ (hget_ne 0 j (by omega) (by omega) (by omega)))
     (hx.2 _ _ (hget_ne j (j + 1) (by omega) (by omega) (by omega)))
     (hx.2 _ _ (hget_ne (j + 1) 0 (by omega) (by omega) (by omega))),
    if_pos hj_int]
 · intro i hi hne; have hi_bounds := Finset.mem_Icc.mp hi; rw [dif_pos (by omega),
    tri_rayParity (htri_pos i hi_bounds.1 (by omega)) (hx.1 v0) (hx.1 _) (hx.1 _)
     (hx.2 _ _ (hget_ne 0 i (by omega) (by omega) (by omega)))
     (hx.2 _ _ (hget_ne i (i + 1) (by omega) (by omega) (by omega)))
     (hx.2 _ _ (hget_ne (i + 1) 0 (by omega) (by omega) (by omega))),
    if_neg (huniq i hi_bounds.1 hi_bounds.2 hne)]
 · intro hnot; exact absurd hj_icc hnot
structure CanonState {n : ℕ} (T : SimpleGraph (Fin n))
 (pos : Fin n → Pt) (d : Pt) (k : ℕ) where
 V : VSet n
 F : Finset (VSet n)
 C : List (Fin n)
 hV_card : V.card = k
 hV_cov : ∀ w ∈ V, ∃ t ∈ F, w ∈ t
 hF_valid : ∀ t ∈ F, IsTriFace T pos t
 hF_inV : ∀ t ∈ F, t ⊆ V
 hC_len : 3 ≤ C.length
 hC_nd : C.Nodup
 hC_inV : ∀ w ∈ C, w ∈ V
 hBdy_eq : bdyEdges F = cycleEdges C
 hBdy_dir : ∀ (i : ℕ) (hi : i < C.length),
  HasLeftFace T pos F (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∧
  ¬ HasLeftFace T pos F (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) (C[i]'hi)
 hT_inV : ∀ u v : Fin n, u ∈ V → v ∈ V → T.Adj u v → ∃ t ∈ F, s(u, v) ∈ triEdges t
 hExt : ∀ x : Pt, IsGenericPt pos d x →
  (∀ t ∈ F, ¬ inTriFace pos t x) →
  ∀ E : ESet n, (∀ e ∈ E, ∃ t ∈ F, e ∈ triEdges t) → IsEvenDeg E →
   edgeParity pos d x E = 0
lemma canonState_init {n : ℕ} (hn : 3 ≤ n) {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (hd_ne : d ≠ 0)
 (hd : ∀ a b : Fin n, a ≠ b → cross2 d (pos b - pos a) ≠ 0) :
 Nonempty (CanonState T pos d n) := by
 classical
 obtain ⟨C, hC_len, hC_nd, hC_hull, hC_all⟩ := exists_hull_cycle hn hmax.1.1 hmax.2.1; let F : Finset (VSet n) := Finset.univ.filter fun t => IsTriFace T pos t
 have hF_valid : ∀ t ∈ F, IsTriFace T pos t := fun t ht => (Finset.mem_filter.mp ht).2
 have hF_mem : ∀ a b c : Fin n, IsEmptyTri T pos a b c → ({a, b, c} : VSet n) ∈ F :=
  fun a b c he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, c, rfl, he⟩
 have hex_third : ∀ u v : Fin n, ∃ w : Fin n, w ≠ u ∧ w ≠ v := fun u v => by
  have hlt : ({u, v} : VSet n).card < (Finset.univ : VSet n).card := by
   rw [Finset.card_univ, Fintype.card_fin]; have := Finset.card_le_two (a := u) (b := v); omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; exact ⟨w, hw.1, hw.2⟩
 have hL_hull : ∀ u v : Fin n, IsHullEdge pos u v → HasLeftFace T pos F u v ∧ ¬ HasLeftFace T pos F v u := by
  intro u v huv; have hadj : T.Adj u v := isHullEdge_adj hmax huv; obtain ⟨w0, hw0u, hw0v⟩ := hex_third u v; have hw0_pos : 0 < det2 (pos u) (pos v) (pos w0) :=
   lt_of_le_of_ne (huv.2 w0) (hmax.2.1 u v w0 huv.1 hw0u.symm hw0v.symm).symm
  obtain ⟨w, hwe⟩ := exists_emptyTri_left hmax hadj ⟨w0, hw0_pos⟩; refine ⟨⟨w, hF_mem u v w hwe, hwe⟩, ?_⟩
  rintro ⟨w', _, hwe'⟩; have h1 := huv.2 w'; have h2 := hwe'.2.2.2.1; rw [det2_swap12] at h2; linarith
 have hBdy_eq : bdyEdges F = cycleEdges C := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
   by_cases huv : u = v
   · subst huv; constructor
     · intro he; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) ((isEvenDeg_bdyEdges hF_valid).1 _ he)
     · intro he; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) ((isEvenDeg_cycleEdges hC_len hC_nd).1 _ he)
   · rw [mem_bdyEdges_iff hmax hF_valid huv, mem_cycleEdges_iff]; constructor
     · rintro (⟨hL, hnoR⟩ | ⟨hR, hnoL⟩)
       · have hadj : T.Adj u v := by rcases hL with ⟨_, _, he⟩; exact he.1
         have hh : IsHullEdge pos u v := by
          refine ⟨huv, fun w => ?_⟩
          by_contra hneg; push Not at hneg
          have hvup : 0 < det2 (pos v) (pos u) (pos w) := by rw [det2_swap12]; linarith
          obtain ⟨w', hwe'⟩ := exists_emptyTri_left hmax hadj.symm ⟨w, hvup⟩; exact hnoR ⟨w', hF_mem v u w' hwe', hwe'⟩
         rcases hC_all u v hh with ⟨i, hi, rfl, rfl⟩
         exact ⟨i, hi, rfl⟩
       · have hadj : T.Adj v u := by rcases hR with ⟨_, _, he⟩; exact he.1
         have hh : IsHullEdge pos v u := by
          refine ⟨Ne.symm huv, fun w => ?_⟩
          by_contra hneg; push Not at hneg
          have huvp : 0 < det2 (pos u) (pos v) (pos w) := by rw [det2_swap12]; linarith
          obtain ⟨w', hwe'⟩ := exists_emptyTri_left hmax hadj.symm ⟨w, huvp⟩; exact hnoL ⟨w', hF_mem u v w' hwe', hwe'⟩
         rcases hC_all v u hh with ⟨i, hi, h1, h2⟩
         exact ⟨i, hi, by rw [h1, h2, Sym2.eq_swap]⟩
     · rintro ⟨i, hi, heq⟩; have hh := hC_hull i hi; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact Or.inl (hL_hull _ _ hh)
       · exact Or.inr (hL_hull _ _ hh)
 have hBdy_dir : ∀ (i : ℕ) (hi : i < C.length),
  HasLeftFace T pos F (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∧
  ¬ HasLeftFace T pos F (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) (C[i]'hi) :=
  fun i hi => hL_hull _ _ (hC_hull i hi)
 have hT_inV : ∀ u v : Fin n, u ∈ (Finset.univ : VSet n) → v ∈ (Finset.univ : VSet n) →
  T.Adj u v → ∃ t ∈ F, s(u, v) ∈ triEdges t := by
  intro u v _ _ huv; obtain ⟨w0, hw0u, hw0v⟩ := hex_third u v; rcases lt_or_gt_of_ne (hmax.2.1 u v w0 (T.ne_of_adj huv) hw0u.symm hw0v.symm) with hneg | hpos
  · obtain ⟨w, hwe⟩ := exists_emptyTri_left hmax huv.symm ⟨w0, by rw [det2_swap12]; linarith⟩; exact ⟨{v, u, w}, hF_mem v u w hwe, mem_triEdges_iff.mpr ⟨T.ne_of_adj huv, by simp, by simp⟩⟩
  · obtain ⟨w, hwe⟩ := exists_emptyTri_left hmax huv ⟨w0, hpos⟩; exact ⟨{u, v, w}, hF_mem u v w hwe, mem_triEdges_iff.mpr ⟨T.ne_of_adj huv, by simp, by simp⟩⟩
 have hV_cov : ∀ w ∈ (Finset.univ : VSet n), ∃ t ∈ F, w ∈ t := by
  intro w _
  by_cases hwC : w ∈ C
  · rcases List.mem_iff_getElem.mp hwC with ⟨i, hi, rfl⟩
    rcases (hBdy_dir i hi).1 with ⟨w', hw'F, _⟩
    exact ⟨{C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)), w'}, hw'F, by simp⟩
  · by_contra hno
    push Not at hno; have hw_in_hull : ∀ (i : ℕ) (hi : i < C.length),
     0 < det2 (pos (C[i]'hi)) (pos (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) (pos w) := by
     intro i hi; have hh := hC_hull i hi; have h1 : w ≠ C[i]'hi := fun h => hwC (h ▸ List.getElem_mem hi)
     have h2 : w ≠ C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := fun h => hwC (h ▸ List.getElem_mem _)
     exact lt_of_le_of_ne (hh.2 w) (hmax.2.1 _ _ w hh.1 h1.symm h2.symm).symm
    have hw_not_F : ∀ t ∈ F, ¬ inTriFace pos t (pos w) := by
     intro t ht hwin
     rcases hF_valid t ht with ⟨a, b, c, rfl, he⟩
     have hnw := hno {a, b, c} ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnw; rw [inTriFace_iff he.2.2.2.1] at hwin
     exact he.2.2.2.2 w hnw.1 hnw.2.1 hnw.2.2 hwin
    have hopen_hull : IsOpen (⋂ i : Fin C.length,
     { q | 0 < det2 (pos (C[i.val]'i.isLt)) (pos (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))) q }) :=
     isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cDetR _ _)
    have hopen_F : IsOpen (⋃ t ∈ F, { q | inTriFace pos t q })ᶜ := by
     refine (F.finite_toSet.isClosed_biUnion fun t ht => ?_).isOpen_compl
     rcases hF_valid t ht with ⟨a, b, c, rfl, he⟩
     have heq : { q | inTriFace pos {a, b, c} q } = { q | inTri (pos a) (pos b) (pos c) q } := by
      ext q; exact inTriFace_iff he.2.2.2.1 q
     rw [heq]; have hc1 : Continuous fun q => det2 (pos a) (pos b) q := cDetR _ _
     have hc2 : Continuous fun q => det2 (pos b) (pos c) q := cDetR _ _
     have hc3 : Continuous fun q => det2 (pos c) (pos a) q := cDetR _ _
     exact (isClosed_le continuous_const hc1).inter ((isClosed_le continuous_const hc2).inter (isClosed_le continuous_const hc3))
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hopen_hull.inter hopen_F) (pos w)
     ⟨Set.mem_iInter.mpr fun i => hw_in_hull i.val i.isLt,
      by simp only [Set.mem_compl_iff, Set.mem_iUnion]; rintro ⟨t, ht, h⟩; exact hw_not_F t ht h⟩
    obtain ⟨x, hx_ball, hx_gen⟩ := exists_genericPt_in_ball hmax.1.1 hd_ne (pos w) hr; have hx_hull := fun i hi => Set.mem_iInter.mp (hsub hx_ball).1 ⟨i, hi⟩
    have hx_noF : ∀ t ∈ F, ¬ inIntTriFace pos t x := fun t ht hint =>
     (hsub hx_ball).2 (Set.mem_iUnion₂.mpr ⟨t, ht, by
      rcases hint with ⟨a, b, c, rfl, hp, hi⟩; exact ⟨a, b, c, rfl, hp, inIntTri_imp_inTri hi⟩⟩)
    have h1 := hull_cycle_inside_parity hmax.1.1 hmax.2.1 hx_gen hC_len hC_nd hC_hull hx_hull; have h2 := faceSum_eq_bdyParity hmax hx_gen hF_valid; rw [hBdy_eq, h1, if_neg (by push Not; exact hx_noF)] at h2
    exact absurd h2 (by decide)
 have hExt : ∀ x : Pt, IsGenericPt pos d x →
  (∀ t ∈ F, ¬ inTriFace pos t x) →
  ∀ E : ESet n, (∀ e ∈ E, ∃ t ∈ F, e ∈ triEdges t) → IsEvenDeg E →
   edgeParity pos d x E = 0 := by
  intro x hx hnoF E _ hEven; have hex_neg : ∃ (i : ℕ) (hi : i < C.length),
   det2 (pos (C[i]'hi)) (pos (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) x < 0 := by
   by_contra h
   push Not at h; have hpos : ∀ (i : ℕ) (hi : i < C.length),
    0 < det2 (pos (C[i]'hi)) (pos (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) x := fun i hi =>
    lt_of_le_of_ne (h i hi) (hx.2 _ _ (hC_hull i hi).1).symm
   have h1 := hull_cycle_inside_parity hmax.1.1 hmax.2.1 hx hC_len hC_nd hC_hull hpos; have h2 := faceSum_eq_bdyParity hmax hx hF_valid; have hnoI : ∀ t ∈ F, ¬ inIntTriFace pos t x := fun t ht hint =>
    hnoF t ht (by rcases hint with ⟨a, b, c, rfl, hp, hi⟩; exact ⟨a, b, c, rfl, hp, inIntTri_imp_inTri hi⟩)
   rw [hBdy_eq, h1, if_neg (by push Not; exact hnoI)] at h2; exact absurd h2 (by decide)
  rcases hex_neg with ⟨i, hi, hx_neg⟩
  let a := C[i]'hi; let b := C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)); have hab : IsHullEdge pos a b := hC_hull i hi; have hcd_ne : cross2 d (pos b - pos a) ≠ 0 := hd a b hab.1
  let bound : ℝ := Finset.univ.sup' ⟨a, Finset.mem_univ _⟩ fun w => |cross2 d (pos w - x)|
  set M : ℝ := (bound + 1) / |cross2 d (pos b - pos a)|
  have hM_pos : 0 < M := div_pos (by
   have h0 : 0 ≤ |cross2 d (pos a - x)| := abs_nonneg _; have hle : |cross2 d (pos a - x)| ≤ bound := Finset.le_sup' (f := fun w => |cross2 d (pos w - x)|) (Finset.mem_univ a); linarith) (abs_pos.mpr hcd_ne)
  set z0 : Pt := x + M • (pos b - pos a); have hz0_det : det2 (pos a) (pos b) z0 < 0 := by
   have heq : det2 (pos a) (pos b) z0 = det2 (pos a) (pos b) x := by
    dsimp only [z0]; unfold det2; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; ring
   rwa [heq]
  have hz0_sign : ∀ w : Fin n, 0 < cross2 d (pos w - z0) * (- cross2 d (pos b - pos a)) := by
   intro w; have heq : cross2 d (pos w - z0) = cross2 d (pos w - x) - M * cross2 d (pos b - pos a) := by
    dsimp only [z0]; unfold cross2; simp only [ptX_add, ptY_add, ptX_sub, ptY_sub, ptX_smul, ptY_smul]; ring
   rw [heq]; have hle : |cross2 d (pos w - x)| ≤ bound := Finset.le_sup' (f := fun w => |cross2 d (pos w - x)|) (Finset.mem_univ w); have hM_mul : M * |cross2 d (pos b - pos a)| = bound + 1 := by
    dsimp only [M]; exact div_mul_cancel₀ _ (ne_of_gt (abs_pos.mpr hcd_ne))
   rcases lt_or_gt_of_ne hcd_ne with hneg | hpos
   · have habs : |cross2 d (pos b - pos a)| = - cross2 d (pos b - pos a) := abs_of_neg hneg; rw [habs] at hM_mul; have h1 : 0 < cross2 d (pos w - x) - M * cross2 d (pos b - pos a) := by
      have := neg_le_of_abs_le hle; linarith
     exact mul_pos h1 (by linarith)
   · have habs : |cross2 d (pos b - pos a)| = cross2 d (pos b - pos a) := abs_of_pos hpos; rw [habs] at hM_mul; have h1 : cross2 d (pos w - x) - M * cross2 d (pos b - pos a) < 0 := by
      have := le_of_abs_le hle; linarith
     exact mul_pos_of_neg_of_neg h1 (by linarith)
  have hopen_z : IsOpen ({ q | det2 (pos a) (pos b) q < 0 } ∩
   ⋂ w : Fin n, { q | 0 < cross2 d (pos w - q) * (- cross2 d (pos b - pos a)) }) :=
   (isOpen_lt (cDetR _ _) continuous_const).inter
    (isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (((cCrossR d).comp (continuous_const.sub continuous_id)).mul continuous_const))
  obtain ⟨ρ, hρ, hsub_z⟩ := Metric.isOpen_iff.mp hopen_z z0 ⟨hz0_det, Set.mem_iInter.mpr hz0_sign⟩; obtain ⟨z, hz_ball, hz_gen⟩ := exists_genericPt_in_ball hmax.1.1 hd_ne z0 hρ; obtain ⟨hz_neg, hz_signs⟩ := hsub_z hz_ball
  have hpar_eq : edgeParity pos d x E = edgeParity pos d z E := by
   refine evenDeg_parity_seg_invariant hd hEven hx hz_gen fun e _ u v _ => ?_
   refine Set.disjoint_left.mpr fun q hq_xz hq_uv => ?_
   rcases hq_xz with ⟨s, t, hs, ht, hst, rfl⟩
   have hq_neg : det2 (pos a) (pos b) (s • x + t • z) < 0 := by
    change det2 (pos a) (pos b) z < 0 at hz_neg
    rw [show s = 1 - t by linarith, det2_combo_right]; rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa using hx_neg
    · nlinarith [hx_neg, hz_neg, hs]
   rcases hq_uv with ⟨α, β, hα, hβ, hαβ, hq_eq⟩
   have hq_nn : 0 ≤ det2 (pos a) (pos b) (α • pos u + β • pos v) := by
    rw [show α = 1 - β by linarith, det2_combo_right]; nlinarith [hab.2 u, hab.2 v, hα, hβ]
   rw [hq_eq] at hq_nn; linarith
  rw [hpar_eq]; unfold edgeParity; refine Finset.sum_eq_zero fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
   simp only [rayEdgeBit_mk, rayBit]; have hu := Set.mem_iInter.mp hz_signs u; have hv := Set.mem_iInter.mp hz_signs v; have hprod_pos : 0 < cross2 d (pos u - z) * cross2 d (pos v - z) := by
    have hsq : 0 < (- cross2 d (pos b - pos a)) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hcd_ne); have hmul : 0 < (cross2 d (pos u - z) * (- cross2 d (pos b - pos a))) *
     (cross2 d (pos v - z) * (- cross2 d (pos b - pos a))) := mul_pos hu hv
    have : (cross2 d (pos u - z) * cross2 d (pos v - z)) * (- cross2 d (pos b - pos a)) ^ 2 =
     (cross2 d (pos u - z) * (- cross2 d (pos b - pos a))) *
     (cross2 d (pos v - z) * (- cross2 d (pos b - pos a))) := by ring
    nlinarith
   simp [not_lt.mpr (le_of_lt hprod_pos)]
 exact ⟨⟨Finset.univ, F, C, by simp, hV_cov, hF_valid, fun t _ => Finset.subset_univ t,
  hC_len, hC_nd, fun _ _ => Finset.mem_univ _, hBdy_eq, hBdy_dir, hT_inV, hExt⟩⟩
lemma exists_chordfree_outer_vertex {n k : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (hd_ne : d ≠ 0)
 (hd : ∀ a b : Fin n, a ≠ b → cross2 d (pos b - pos a) ≠ 0)
 (S : CanonState T pos d k) :
 ∃ (idx : ℕ) (_h2 : 2 ≤ idx) (hlt : idx < S.C.length),
  ∀ (j : ℕ) (hj : j < S.C.length),
   T.Adj (S.C[idx]'hlt) (S.C[j]'hj) →
   j = idx - 1 ∨ j = (idx + 1) % S.C.length := by
 classical
 set m := S.C.length; have hm3 : 3 ≤ m := S.hC_len; let L : List (Fin n) := S.C.drop 1 ++ [S.C[0]'(by omega)]; have hL_len : L.length = m := by simp [L, m]; omega
 have hL_get : ∀ (p : ℕ) (hp : p < L.length),
  L[p]'hp = S.C[(p + 1) % m]'(Nat.mod_lt _ (by omega)) := by
  intro p hp; have hpm : p < m := by omega
  dsimp only [L]
  by_cases hlast : p + 1 = m
  · rw [List.getElem_append_right (by simp; omega)]; have hmod : (p + 1) % m = 0 := by rw [hlast, Nat.mod_self]
    simp [hmod]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]; have hmod : (p + 1) % m = p + 1 := Nat.mod_eq_of_lt (by omega); simp only [hmod, add_comm 1 p]
 have hL_nd : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ heq; have hp1m : p1 < m := by omega
  have hp2m : p2 < m := by omega
  simp only [hL_get] at heq; have hmod_eq : (p1 + 1) % m = (p2 + 1) % m :=
   congrArg Fin.val (List.nodup_iff_injective_getElem.mp S.hC_nd
    (a₁ := ⟨(p1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (a₂ := ⟨(p2 + 1) % m, Nat.mod_lt _ (by omega)⟩) heq)
  ext
  dsimp only
  by_cases h1 : p1 + 1 = m <;> by_cases h2 : p2 + 1 = m
  · omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
  · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
 have hL_edges : cycleEdges L = cycleEdges S.C := by
  ext e; simp only [mem_cycleEdges_iff]; constructor
  · rintro ⟨p, hp, rfl⟩; refine ⟨(p + 1) % m, Nat.mod_lt _ (by omega), ?_⟩
    rw [hL_get p hp, hL_get ((p + 1) % L.length) (Nat.mod_lt _ (by omega)), hL_len]
  · rintro ⟨q, hq, rfl⟩; have hqm : q < m := hq; let p := (q + m - 1) % m; have hp : p < L.length := by rw [hL_len]; exact Nat.mod_lt _ (by omega)
    have hp1 : (p + 1) % m = q := by
     dsimp only [p]
     by_cases hq0 : q = 0
     · subst hq0; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
     · have hqm1 : q - 1 < m := by omega
       rw [show q + m - 1 = (q - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hqm1,
        Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mod_eq_of_lt hqm]
    refine ⟨p, hp, ?_⟩
    rw [hL_get p hp, hL_get ((p + 1) % L.length) (Nat.mod_lt _ (by omega))]; simp only [hL_len, hp1]; rfl
 have hL_inV : ∀ w ∈ L, w ∈ S.V := fun w hw => by
  rcases List.mem_iff_getElem.mp hw with ⟨p, hp, rfl⟩
  rw [hL_get p hp]; exact S.hC_inV _ (List.getElem_mem _)
 let chords : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun p =>
  p.1 + 2 ≤ p.2 ∧ ¬ (p.1 = 0 ∧ p.2 = m - 1) ∧
  if h1 : p.1 < L.length then if h2 : p.2 < L.length then T.Adj (L[p.1]'h1) (L[p.2]'h2) else False else False
 by_cases hch_empty : chords = ∅
 · refine ⟨2, le_rfl, by omega, fun j hj hadj => ?_⟩
   have hjm : j < m := hj
   by_contra hnot
   push Not at hnot; have hne2 : j ≠ 2 := fun h => T.ne_of_adj hadj (by subst h; rfl)
   let p := (j + m - 1) % m; have hpm : p < m := Nat.mod_lt _ (by omega); have hp1 : (p + 1) % m = j := by
    dsimp only [p]
    by_cases hj0 : j = 0
    · subst hj0; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
    · have hjm1 : j - 1 < m := by omega
      rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjm1,
       Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.mod_eq_of_lt hjm]
   have hLp : L[p]'(by omega) = S.C[j]'hj := by rw [hL_get p (by omega)]; simp only [hp1]
   have hL1 : L[1]'(by omega) = S.C[2]'(by omega) := by rw [hL_get 1 (by omega)]; simp [Nat.mod_eq_of_lt (by omega : 2 < m)]
   have hp_ne0 : p ≠ 0 := fun h => hnot.1 (by rw [← hp1, h]; simp [Nat.mod_eq_of_lt (by omega : 1 < m)])
   have hp_ne1 : p ≠ 1 := fun h => hne2 (by rw [← hp1, h]; simp [Nat.mod_eq_of_lt (by omega : 2 < m)])
   have hp_ne2 : p ≠ 2 := fun h => hnot.2 (by rw [← hp1, h])
   have hp_ge3 : 3 ≤ p := by omega
   have hmem : (1, p) ∈ chords := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hpm⟩,
     by omega, by omega, ?_⟩
    rw [dif_pos (by omega), dif_pos (by omega), hL1, hLp]; exact hadj
   rw [hch_empty] at hmem; exact Finset.notMem_empty _ hmem
 ·
  have hch_ne : chords.Nonempty := Finset.nonempty_iff_ne_empty.mpr hch_empty; obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ := Finset.exists_min_image chords (fun p => p.2 - p.1) hch_ne
  simp only [chords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij_mem; rcases hij_mem with ⟨⟨hi_m, hj_m⟩, hij_gap, hij_not_wrap, hij_adj⟩
  rw [dif_pos (by omega), dif_pos (by omega)] at hij_adj; have hi2_lt : i + 2 < m := by omega
  have hL_i1 : L[i + 1]'(by omega) = S.C[i + 2]'hi2_lt := by
   rw [hL_get (i + 1) (by omega)]; simp [Nat.mod_eq_of_lt hi2_lt]
  refine ⟨i + 2, by omega, hi2_lt, fun q hq hadj => ?_⟩
  by_contra hnot; push Not at hnot
  have hq_ne : q ≠ i + 2 := fun h => T.ne_of_adj hadj (by subst h; rfl)
  let r := (q + m - 1) % m; have hrm : r < m := Nat.mod_lt _ (by omega); have hr1 : (r + 1) % m = q := by
   have hqm : q < m := hq; dsimp only [r]
   by_cases hq0 : q = 0
   · subst hq0; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
   · have hqm1 : q - 1 < m := by omega
     rw [show q + m - 1 = (q - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hqm1,
      Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mod_eq_of_lt hqm]
  have hLr : L[r]'(by omega) = S.C[q]'hq := by rw [hL_get r (by omega)]; simp only [hr1]
  have hr_nei : r ≠ i := fun h => hnot.1 (by rw [← hr1, h, Nat.mod_eq_of_lt (by omega)]; omega)
  have hr_nei1 : r ≠ i + 1 := fun h => hq_ne (by rw [← hr1, h, Nat.mod_eq_of_lt hi2_lt])
  have hr_nei2 : r ≠ i + 2 := fun h => hnot.2 (by rw [← hr1, h])
  have hadj_L : T.Adj (L[i + 1]'(by omega)) (L[r]'(by omega)) := by rwa [hL_i1, hLr]
  have hr_out : r < i ∨ j < r := by
   by_contra hin; push Not at hin
   have hr_ge : i + 3 ≤ r := by omega
   have hmem : (i + 1, r) ∈ chords := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hrm⟩,
     by omega, by omega, ?_⟩
    rw [dif_pos (by omega), dif_pos (by omega)]; exact hadj_L
   have hle := hij_min (i + 1, r) hmem; dsimp only at hle; omega
  let C1 : List (Fin n) := (L.drop i).take (j - i + 1); let C2 : List (Fin n) := L.drop j ++ L.take (i + 1); have hC1_len : C1.length = j - i + 1 := by simp [C1, hL_len]; omega
  have hC2_len : C2.length = (m - j) + (i + 1) := by simp [C2, hL_len]; omega
  have hC1_len3 : 3 ≤ C1.length := by omega
  have hC2_len3 : 3 ≤ C2.length := by omega
  have hC1_get : ∀ (t : ℕ) (ht : t < C1.length), C1[t]'ht = L[i + t]'(by omega) := by
   intro t ht; simp [C1, List.getElem_take, List.getElem_drop]
  have hC2_get : ∀ (t : ℕ) (ht : t < C2.length),
   C2[t]'ht = if hlt : t < m - j then L[j + t]'(by omega) else L[t - (m - j)]'(by omega) := by
   intro t ht; dsimp only [C2]
   split_ifs with hlt
   · rw [List.getElem_append_left (by simp [hL_len]; omega), List.getElem_drop]
   · rw [List.getElem_append_right (by simp [hL_len]; omega), List.getElem_take]; simp [hL_len]
  have hC1_nd : C1.Nodup := hL_nd.drop.take; have hL_inj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b :=
   fun a b ha hb h => congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hC2_nd : C2.Nodup := by
   rw [List.nodup_iff_injective_getElem]; intro ⟨t1, ht1⟩ ⟨t2, ht2⟩ heq; simp only [hC2_get] at heq
   ext; dsimp only
   split_ifs at heq with h1 h2 h2
   · have := hL_inj _ _ _ _ heq; omega
   · have := hL_inj _ _ _ _ heq; omega
   · have := hL_inj _ _ _ _ heq; omega
   · have := hL_inj _ _ _ _ heq; omega
  let e_ch : Sym2 (Fin n) := s(L[i]'(by omega), L[j]'(by omega)); have hinjL := List.nodup_iff_injective_getElem.mp hL_nd; have he_ch_notL : e_ch ∉ cycleEdges L := by
   intro hmem; rcases mem_cycleEdges_iff.mp hmem with ⟨p, hp, heq⟩
   have hne_pair : ∀ a b, a < m → b < m → (b = (a + 1) % m) →
    ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i) := fun a b ha hb hsucc => by
    constructor <;> rintro ⟨ha_eq, hb_eq⟩
    · subst ha_eq; subst hb_eq
      by_cases hlast : a + 1 = m
      · rw [hlast, Nat.mod_self] at hsucc; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hsucc; omega
    · subst ha_eq; subst hb_eq
      by_cases hlast : a + 1 = m
      · rw [hlast, Nat.mod_self] at hsucc; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hsucc; omega
   rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · have hi' : i = p := hL_inj _ _ _ _ h1; have hj' : j = (p + 1) % m := by rw [← hL_len]; exact hL_inj _ _ _ _ h2
     exact (hne_pair p ((p + 1) % m) (by omega) (Nat.mod_lt _ (by omega)) rfl).1 ⟨hi'.symm, hj'.symm⟩
   · have hi' : i = (p + 1) % m := by rw [← hL_len]; exact hL_inj _ _ _ _ h1
     have hj' : j = p := hL_inj _ _ _ _ h2; exact (hne_pair p ((p + 1) % m) (by omega) (Nat.mod_lt _ (by omega)) rfl).2 ⟨hj'.symm, hi'.symm⟩
  have hC1_mem : ∀ e, e ∈ cycleEdges C1 ↔ e = e_ch ∨
   ∃ (p : ℕ) (hp : i ≤ p ∧ p < j), e = s(L[p]'(by omega), L[p + 1]'(by omega)) := by
   intro e; rw [mem_cycleEdges_iff]; constructor
   · rintro ⟨t, ht, rfl⟩
     by_cases hlast : t = j - i
     · left; have hmod : (t + 1) % C1.length = 0 := by rw [hC1_len, hlast, Nat.mod_self]
       rw [hC1_get t ht, hC1_get ((t + 1) % C1.length) (Nat.mod_lt _ (by omega))]; simp only [hmod, add_zero, show i + t = j by omega, e_ch]; exact Sym2.eq_swap
     · right; have hmod : (t + 1) % C1.length = t + 1 := Nat.mod_eq_of_lt (by omega); refine ⟨i + t, ⟨by omega, by omega⟩, ?_⟩
       rw [hC1_get t ht, hC1_get ((t + 1) % C1.length) (Nat.mod_lt _ (by omega))]; simp only [hmod, add_assoc]
   · rintro (rfl | ⟨p, ⟨hp1, hp2⟩, rfl⟩)
     · refine ⟨j - i, by omega, ?_⟩
       have hmod : (j - i + 1) % C1.length = 0 := by rw [hC1_len, Nat.mod_self]
       rw [hC1_get (j - i) (by omega), hC1_get ((j - i + 1) % C1.length) (Nat.mod_lt _ (by omega))]; simp only [hmod, add_zero, show i + (j - i) = j by omega, e_ch]; exact Sym2.eq_swap
     · refine ⟨p - i, by omega, ?_⟩
       have hmod : (p - i + 1) % C1.length = p - i + 1 := Nat.mod_eq_of_lt (by omega); rw [hC1_get (p - i) (by omega), hC1_get ((p - i + 1) % C1.length) (Nat.mod_lt _ (by omega))]
       simp only [hmod, show i + (p - i) = p by omega, show i + (p - i + 1) = p + 1 by omega]
  have hC2_mem : ∀ e, e ∈ cycleEdges C2 ↔ e = e_ch ∨
   ∃ (p : ℕ) (hp : p < m), (p < i ∨ j ≤ p) ∧
    e = s(L[p]'(by omega), L[(p + 1) % m]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) := by
   intro e; rw [mem_cycleEdges_iff]; constructor
   · rintro ⟨t, ht, rfl⟩
     by_cases hlast : t + 1 = C2.length
     · left; have hmod : (t + 1) % C2.length = 0 := by rw [hlast, Nat.mod_self]
       rw [hC2_get t ht, hC2_get ((t + 1) % C2.length) (Nat.mod_lt _ (by omega))]; simp only [hmod, dif_pos (by omega : 0 < m - j), dif_neg (by omega : ¬ (t < m - j)),
        add_zero, show t - (m - j) = i by omega, e_ch]
     · right; have hmod : (t + 1) % C2.length = t + 1 := Nat.mod_eq_of_lt (by omega); rw [hC2_get t ht, hC2_get ((t + 1) % C2.length) (Nat.mod_lt _ (by omega))]; simp only [hmod]
       by_cases ht1 : t + 1 < m - j
       · refine ⟨j + t, by omega, Or.inr (by omega), ?_⟩
         rw [dif_pos (by omega), dif_pos ht1]; simp only [add_assoc, Nat.mod_eq_of_lt (by omega : j + (t + 1) < m)]
       · by_cases htm : t < m - j
         · refine ⟨m - 1, by omega, Or.inr (by omega), ?_⟩
           rw [dif_pos htm, dif_neg ht1]; have h1 : j + t = m - 1 := by omega
           have h2 : t + 1 - (m - j) = 0 := by omega
           have h3 : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
           simp only [h1, h2, h3]
         · refine ⟨t - (m - j), by omega, Or.inl (by omega), ?_⟩
           rw [dif_neg htm, dif_neg ht1]; have h1 : t + 1 - (m - j) = t - (m - j) + 1 := by omega
           have h2 : (t - (m - j) + 1) % m = t - (m - j) + 1 := Nat.mod_eq_of_lt (by omega); simp only [h1, h2]
   · rintro (rfl | ⟨p, hpm, hrange, rfl⟩)
     · refine ⟨C2.length - 1, by omega, ?_⟩
       have hmod : (C2.length - 1 + 1) % C2.length = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ C2.length), Nat.mod_self]
       rw [hC2_get (C2.length - 1) (by omega), hC2_get ((C2.length - 1 + 1) % C2.length) (Nat.mod_lt _ (by omega))]; simp only [hmod, dif_pos (by omega : 0 < m - j), dif_neg (by omega : ¬ (C2.length - 1 < m - j)),
        add_zero, show C2.length - 1 - (m - j) = i by omega, e_ch]
     · rcases hrange with hpi | hjp
       · refine ⟨(m - j) + p, by omega, ?_⟩
         have hmod : ((m - j) + p + 1) % C2.length = (m - j) + p + 1 := Nat.mod_eq_of_lt (by omega); rw [hC2_get ((m - j) + p) (by omega), hC2_get (((m - j) + p + 1) % C2.length) (Nat.mod_lt _ (by omega))]
         simp only [hmod, dif_neg (by omega : ¬ ((m - j) + p < m - j)),
          dif_neg (by omega : ¬ ((m - j) + p + 1 < m - j)),
          show (m - j) + p - (m - j) = p by omega, show (m - j) + p + 1 - (m - j) = p + 1 by omega,
          Nat.mod_eq_of_lt (by omega : p + 1 < m)]
       · refine ⟨p - j, by omega, ?_⟩
         have hmod : (p - j + 1) % C2.length = p - j + 1 := Nat.mod_eq_of_lt (by omega); rw [hC2_get (p - j) (by omega), hC2_get ((p - j + 1) % C2.length) (Nat.mod_lt _ (by omega))]
         simp only [hmod, dif_pos (by omega : p - j < m - j), show j + (p - j) = p by omega]
         by_cases hlast : p + 1 = m
         · rw [dif_neg (by omega : ¬ (p - j + 1 < m - j))]; have h1 : p - j + 1 - (m - j) = 0 := by omega
           have h2 : (p + 1) % m = 0 := by rw [hlast, Nat.mod_self]
           simp only [h1, h2]
         · rw [dif_pos (by omega : p - j + 1 < m - j)]; simp only [show j + (p - j + 1) = p + 1 by omega, Nat.mod_eq_of_lt (by omega : p + 1 < m)]
  have hsymm_eq : symmDiff (cycleEdges C1) (cycleEdges C2) = cycleEdges S.C := by
   rw [← hL_edges]; ext e; simp only [Finset.mem_symmDiff, hC1_mem, hC2_mem, mem_cycleEdges_iff]; have hdisj_arc : ∀ p1 p2 (hp1 : i ≤ p1 ∧ p1 < j) (hp2 : p2 < m), (p2 < i ∨ j ≤ p2) →
    s(L[p1]'(by omega), L[p1 + 1]'(by omega)) ≠ s(L[p2]'(by omega), L[(p2 + 1) % m]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) := by
    intro p1 p2 hp1 hp2 hr2 heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := hL_inj _ _ _ _ h1; omega
    · have ha : p1 = (p2 + 1) % m := hL_inj _ _ _ _ h1; have hb : p1 + 1 = p2 := hL_inj _ _ _ _ h2
      by_cases hlast : p2 + 1 = m
      · rw [hlast, Nat.mod_self] at ha; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at ha; omega
   constructor
   · rintro (⟨rfl | ⟨p, hp, rfl⟩, hnot2⟩ | ⟨rfl | ⟨p, hp, hrp, rfl⟩, hnot1⟩)
     · exact absurd (Or.inl rfl) hnot2
     · refine ⟨p, by omega, ?_⟩
       simp only [hL_len, Nat.mod_eq_of_lt (by omega : p + 1 < m)]
     · exact absurd (Or.inl rfl) hnot1
     · exact ⟨p, by omega, by simp only [hL_len]⟩
   · rintro ⟨p, hp, rfl⟩; have hpm : p < m := by omega
     by_cases hin : i ≤ p ∧ p < j
     · left; have heq1 : s(L[p]'hp, L[(p + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
        s(L[p]'(by omega), L[p + 1]'(by omega)) := by
        simp only [hL_len, Nat.mod_eq_of_lt (by omega : p + 1 < m)]
       refine ⟨Or.inr ⟨p, hin, heq1⟩, ?_⟩
       rintro (hech | ⟨p2, hp2, hr2, heq2⟩)
       · exact he_ch_notL (by rw [← hech]; exact mem_cycleEdges_iff.mpr ⟨p, hp, rfl⟩)
       · exact hdisj_arc p p2 hin hp2 hr2 (heq1.symm.trans heq2)
     · right; have hrange : p < i ∨ j ≤ p := by omega
       refine ⟨Or.inr ⟨p, hpm, hrange, by simp only [hL_len]⟩, ?_⟩
       rintro (hech | ⟨p1, hp1, heq1⟩)
       · exact he_ch_notL (by rw [← hech]; exact mem_cycleEdges_iff.mpr ⟨p, hp, rfl⟩)
       · exact hdisj_arc p1 p hp1 hpm hrange (heq1.symm.trans (by simp only [hL_len]))
  have hE_in_F : ∀ C' : List (Fin n),
   (∀ e ∈ cycleEdges C', e = e_ch ∨ e ∈ cycleEdges S.C) →
   ∀ e ∈ cycleEdges C', ∃ t ∈ S.F, e ∈ triEdges t := by
   intro C' hsub e he; rcases hsub e he with rfl | heC
   · exact S.hT_inV _ _ (hL_inV _ (List.getElem_mem _)) (hL_inV _ (List.getElem_mem _)) hij_adj
   · rw [← S.hBdy_eq] at heC; exact Finset.mem_biUnion.mp (Finset.mem_filter.mp heC).1
  have hC1_F : ∀ e ∈ cycleEdges C1, ∃ t ∈ S.F, e ∈ triEdges t :=
   hE_in_F C1 fun e he => by
    rcases (hC1_mem e).mp he with rfl | ⟨p, hp, rfl⟩
    · exact Or.inl rfl
    · right; rw [← hL_edges]; exact mem_cycleEdges_iff.mpr ⟨p, by omega, by simp [hL_len, Nat.mod_eq_of_lt (by omega : p + 1 < m)]⟩
  have hC2_F : ∀ e ∈ cycleEdges C2, ∃ t ∈ S.F, e ∈ triEdges t :=
   hE_in_F C2 fun e he => by
    rcases (hC2_mem e).mp he with rfl | ⟨p, hp, _, rfl⟩
    · exact Or.inl rfl
    · right; rw [← hL_edges]; exact mem_cycleEdges_iff.mpr ⟨p, by omega, by simp [hL_len]⟩
  obtain ⟨t0, ht0F, ht0e⟩ := S.hT_inV _ _ (hL_inV _ (List.getElem_mem _)) (hL_inV _ (List.getElem_mem _)) hadj_L; rcases S.hF_valid t0 ht0F with ⟨a0, b0, c0, ht0_eq, ht0_emp⟩
  obtain ⟨p0, _, hp0_gen, hp0_int⟩ := exists_generic_in_tri_ball hmax.1.1 hd_ne ht0_emp.2.2.2.1 one_pos; have hp0_intF : inIntTriFace pos t0 p0 := by rw [ht0_eq, inIntTriFace_iff ht0_emp.2.2.2.1]; exact hp0_int
  have hzero_of_avoid : ∀ (E : ESet n) (w : Fin n),
   IsEvenDeg E → (∀ e ∈ E, ∃ t ∈ S.F, e ∈ triEdges t) →
   w ∈ t0 → w ∈ S.C → (∀ e ∈ E, w ∉ e) → edgeParity pos d p0 E = 0 := by
   intro E w hEven hEF hw_t0 hw_C hno_w; obtain ⟨ρ, hρ, hball_avoid⟩ := exists_ball_avoiding_edges hmax.2.1 hEven.1 hno_w; have hw_t0' : w ∈ ({a0, b0, c0} : VSet n) := ht0_eq ▸ hw_t0
   have hex_p1 : ∃ p1 ∈ Metric.ball (pos w) ρ, IsGenericPt pos d p1 ∧ inIntTri (pos a0) (pos b0) (pos c0) p1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_t0'; rcases hw_t0' with rfl | rfl | rfl
    · exact exists_generic_in_tri_ball hmax.1.1 hd_ne ht0_emp.2.2.2.1 hρ
    · obtain ⟨p1, h1, h2, h3⟩ := exists_generic_in_tri_ball hmax.1.1 hd_ne (isEmptyTri_cyclic ht0_emp).2.2.2.1 hρ; exact ⟨p1, h1, h2, h3.2.2, h3.1, h3.2.1⟩
    · obtain ⟨p1, h1, h2, h3⟩ := exists_generic_in_tri_ball hmax.1.1 hd_ne (isEmptyTri_cyclic (isEmptyTri_cyclic ht0_emp)).2.2.2.1 hρ; exact ⟨p1, h1, h2, h3.2.1, h3.2.2, h3.1⟩
   obtain ⟨p1, hp1_ball, hp1_gen, hp1_int⟩ := hex_p1; rcases List.mem_iff_getElem.mp hw_C with ⟨k_w, hk_w, rfl⟩
   let prev_w := (k_w + m - 1) % m; have hprev_lt : prev_w < S.C.length := Nat.mod_lt _ (by omega); have hprev_succ : (prev_w + 1) % S.C.length = k_w := by
    dsimp only [prev_w, m]
    by_cases h0 : k_w = 0
    · subst h0; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega : S.C.length - 1 < S.C.length),
       Nat.sub_add_cancel (by omega : 1 ≤ S.C.length), Nat.mod_self]
    · have hk_lt1 : k_w - 1 < S.C.length := by omega
      rw [show k_w + S.C.length - 1 = (k_w - 1) + S.C.length by omega, Nat.add_mod_right,
       Nat.mod_eq_of_lt hk_lt1, Nat.sub_add_cancel (by omega : 1 ≤ k_w), Nat.mod_eq_of_lt hk_w]
   have hdir_w := S.hBdy_dir prev_w hprev_lt; simp only [hprev_succ] at hdir_w; obtain ⟨q_out, hq_ball, hq_gen, hq_out⟩ :=
    exists_generic_outside_near_bdy hmax hd_ne S.hF_valid hdir_w.1 hdir_w.2 hρ
   have hpar1 : edgeParity pos d p0 E = edgeParity pos d p1 E := by
    refine evenDeg_parity_seg_invariant hd hEven hp0_gen hp1_gen fun e he u v he_eq => ?_
    obtain ⟨t', ht'F, het'⟩ := hEF e he; rcases S.hF_valid t' ht'F with ⟨a', b', c', ht'_eq, he'⟩
    have huv_adj : T.Adj u v := by
     rw [he_eq, ht'_eq, mem_triEdges_iff] at het'; rcases het' with ⟨huv, hu, hv⟩
     simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
     all_goals first | exact absurd rfl huv | exact he'.1 | exact he'.1.symm | exact he'.2.1 | exact he'.2.1.symm | exact he'.2.2.1 | exact he'.2.2.1.symm
    refine Set.disjoint_left.mpr fun z hz_seg hz_uv => ?_
    rcases hz_seg with ⟨α, β, hα, hβ, hsum, rfl⟩
    have hz_int : inIntTri (pos a0) (pos b0) (pos c0) (α • p0 + β • p1) := by
     have hα_eq : α = 1 - β := by linarith
     rw [hα_eq]; refine ⟨?_, ?_, ?_⟩ <;> (rw [det2_combo_right]; rcases eq_or_lt_of_le hβ with rfl | hβ0)
     · simpa using hp0_int.1
     · nlinarith [hp0_int.1, hp1_int.1, hα]
     · simpa using hp0_int.2.1
     · nlinarith [hp0_int.2.1, hp1_int.2.1, hα]
     · simpa using hp0_int.2.2
     · nlinarith [hp0_int.2.2, hp1_int.2.2, hα]
    exact emptyTri_disjoint_edge hmax ht0_emp huv_adj hz_int hz_uv
   have hpar2 : edgeParity pos d p1 E = edgeParity pos d q_out E := by
    refine evenDeg_parity_seg_invariant hd hEven hp1_gen hq_gen fun e he u v he_eq => ?_
    have hsub : segment ℝ p1 q_out ⊆ Metric.ball (pos (S.C[k_w]'hk_w)) ρ :=
     (convex_ball _ _).segment_subset hp1_ball hq_ball
    exact (hball_avoid e he u v he_eq).mono_left hsub
   rw [hpar1, hpar2, S.hExt q_out hq_gen hq_out E hEF hEven]
  have hLr_not_C1 : L[r]'(by omega) ∉ C1 := by
   intro hm; rcases List.mem_iff_getElem.mp hm with ⟨t, ht, heq⟩; rw [hC1_get t ht] at heq; have := hL_inj _ _ _ _ heq; omega
  have hLi1_not_C2 : L[i + 1]'(by omega) ∉ C2 := by
   intro hm; rcases List.mem_iff_getElem.mp hm with ⟨t, ht, heq⟩; rw [hC2_get t ht] at heq
   split_ifs at heq with hlt <;> (have := hL_inj _ _ _ _ heq; omega)
  have hno_edge_of_notMem : ∀ (C' : List (Fin n)) (w : Fin n), w ∉ C' → ∀ e ∈ cycleEdges C', w ∉ e := by
   intro C' w hnw e he hwe; rcases mem_cycleEdges_iff.mp he with ⟨t, ht, rfl⟩
   rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> exact hnw (List.getElem_mem _)
  have hpar_C1 : edgeParity pos d p0 (cycleEdges C1) = 0 :=
   hzero_of_avoid (cycleEdges C1) (L[r]'(by omega)) (isEvenDeg_cycleEdges hC1_len3 hC1_nd) hC1_F
    (mem_triEdges_iff.mp ht0e).2.2 (by rw [hLr]; exact List.getElem_mem hq)
    (hno_edge_of_notMem C1 _ hLr_not_C1)
  have hpar_C2 : edgeParity pos d p0 (cycleEdges C2) = 0 :=
   hzero_of_avoid (cycleEdges C2) (L[i + 1]'(by omega)) (isEvenDeg_cycleEdges hC2_len3 hC2_nd) hC2_F
    (mem_triEdges_iff.mp ht0e).2.1 (by rw [hL_i1]; exact List.getElem_mem hi2_lt)
    (hno_edge_of_notMem C2 _ hLi1_not_C2)
  have hpar_C : edgeParity pos d p0 (cycleEdges S.C) = 0 := by
   rw [← hsymm_eq, edgeParity_symmDiff, hpar_C1, hpar_C2, add_zero]
  have hpar_1 : edgeParity pos d p0 (cycleEdges S.C) = 1 := by
   rw [← S.hBdy_eq, faceSum_eq_bdyParity hmax hp0_gen S.hF_valid, if_pos ⟨t0, ht0F, hp0_intF⟩]
  rw [hpar_C] at hpar_1; exact absurd hpar_1 (by decide)
lemma triple_eq_cyclic {α : Type*} [DecidableEq α] (a b c : α) :
 ({a, b, c} : Finset α) = {b, c, a} := by
 ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
lemma canonStep_extract_fan {n k : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (hd_ne : d ≠ 0)
 (hd : ∀ a b : Fin n, a ≠ b → cross2 d (pos b - pos a) ≠ 0)
 (S : CanonState T pos d k) {idx : ℕ} (hidx2 : 2 ≤ idx) (hidx_lt : idx < S.C.length) :
 ∃ (p : ℕ) (seq : ℕ → Fin n),
  1 ≤ p ∧
  seq 0 = S.C[idx - 1]'(by omega) ∧
  seq p = S.C[(idx + 1) % S.C.length]'(Nat.mod_lt _ (by omega)) ∧
  (∀ i < p, seq i ≠ S.C[(idx + 1) % S.C.length]'(Nat.mod_lt _ (by omega))) ∧
  (∀ i < p, seq (i + 1) ≠ S.C[idx - 1]'(by omega)) ∧
  (∀ i j, i < j → j ≤ p → seq i ≠ seq j) ∧
  (∀ j < p, ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n) ∈ S.F ∧
   IsEmptyTri T pos (seq j) (S.C[idx]'hidx_lt) (seq (j + 1))) ∧
  (∀ t ∈ S.F, S.C[idx]'hidx_lt ∈ t →
   t ∈ (Finset.range p).image fun j => ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n)) := by
 classical
 set m := S.C.length; have hm3 : 3 ≤ m := S.hC_len; let vk := S.C[idx]'hidx_lt; let uL := S.C[idx - 1]'(by omega); let uR := S.C[(idx + 1) % m]'(Nat.mod_lt _ (by omega))
 have hinjC := List.nodup_iff_injective_getElem.mp S.hC_nd; have hget_ne : ∀ i j (hi : i < m) (hj : j < m), i ≠ j → S.C[i]'hi ≠ S.C[j]'hj :=
  fun i j hi hj hne heq => hne (congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
 have huL_ne_vk : uL ≠ vk := hget_ne (idx - 1) idx (by omega) hidx_lt (by omega); have huR_ne_vk : uR ≠ vk := hget_ne ((idx + 1) % m) idx (Nat.mod_lt _ (by omega)) hidx_lt (by
  by_cases hl : idx + 1 = m
  · rw [hl, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega)
 have hL_dir : HasLeftFace T pos S.F uL vk ∧ ¬ HasLeftFace T pos S.F vk uL := by
  have h := S.hBdy_dir (idx - 1) (by omega); have hmod : (idx - 1 + 1) % S.C.length = idx := by rw [Nat.sub_add_cancel (by omega : 1 ≤ idx), Nat.mod_eq_of_lt hidx_lt]
  simpa only [uL, vk, hmod] using h
 have hR_dir : HasLeftFace T pos S.F vk uR ∧ ¬ HasLeftFace T pos S.F uR vk := S.hBdy_dir idx hidx_lt; let nextSpoke : Fin n → Fin n := fun z =>
  if h : HasLeftFace T pos S.F z vk then Classical.choose h else z
 have hnext_spec : ∀ z, HasLeftFace T pos S.F z vk →
  ({z, vk, nextSpoke z} : VSet n) ∈ S.F ∧ IsEmptyTri T pos z vk (nextSpoke z) := fun z hz => by
  dsimp only [nextSpoke]; rw [dif_pos hz]; exact Classical.choose_spec hz
 let seq : ℕ → Fin n := Nat.rec uL (fun _ z => nextSpoke z); have hseq0 : seq 0 = uL := rfl; have hseq_succ : ∀ j, seq (j + 1) = nextSpoke (seq j) := fun _ => rfl
 have hcycle_vk_nb : ∀ z : Fin n, s(vk, z) ∈ cycleEdges S.C → z = uL ∨ z = uR := by
  intro z hz; rcases mem_cycleEdges_iff.mp hz with ⟨i, hi, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi_eq : i = idx := congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨idx, hidx_lt⟩) h1.symm)
    right; subst hi_eq; exact h2
  · have hi1 : (i + 1) % m = idx := congrArg Fin.val (hinjC (a₁ := ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨idx, hidx_lt⟩) h1.symm); have hi_eq : i = idx - 1 := by
     by_cases hl : i + 1 = m
     · rw [hl, Nat.mod_self] at hi1; omega
     · rw [Nat.mod_eq_of_lt (by omega)] at hi1; omega
    left; subst hi_eq; exact h2
 have hwalk_ok : ∀ r : ℕ, (∀ i ≤ r, seq i ≠ uR) →
  (∀ i ≤ r, HasLeftFace T pos S.F (seq i) vk) ∧
  (∀ i ≤ r, seq (i + 1) ≠ uL) ∧
  (∀ i j, i < j → j ≤ r + 1 → seq i ≠ seq j) := by
  intro r
  induction r with
  | zero =>
   intro _; have ht0 := hnext_spec uL hL_dir.1; have hs1_R : HasLeftFace T pos S.F vk (seq 1) :=
    ⟨uL, (triple_eq_cyclic uL vk (seq 1)) ▸ ht0.1, isEmptyTri_cyclic ht0.2⟩
   have hs1_ne : seq 1 ≠ uL := fun h => hL_dir.2 (h ▸ hs1_R)
   exact ⟨fun i hi => by rw [Nat.le_zero.mp hi, hseq0]; exact hL_dir.1,
    fun i hi => by rw [Nat.le_zero.mp hi]; exact hs1_ne,
    fun i j hij hj => by
     have hi0 : i = 0 := by omega
     have hj1 : j = 1 := by omega
     subst hi0; subst hj1; exact hs1_ne.symm⟩
  | succ r ih =>
   intro hnoR; obtain ⟨hL_r, hnoL_r, hinj_r⟩ := ih fun i hi => hnoR i (by omega)
   have htr := hnext_spec (seq r) (hL_r r le_rfl); have hsr1_ne_vk : seq (r + 1) ≠ vk := (T.ne_of_adj htr.2.2.1).symm; have hsr1_R : HasLeftFace T pos S.F vk (seq (r + 1)) :=
    ⟨seq r, (triple_eq_cyclic (seq r) vk (seq (r + 1))) ▸ htr.1, isEmptyTri_cyclic htr.2⟩
   have hsr1_ne_uL : seq (r + 1) ≠ uL := hnoL_r r le_rfl; have hsr1_L : HasLeftFace T pos S.F (seq (r + 1)) vk := by
    have hnot_bdy : s(vk, seq (r + 1)) ∉ bdyEdges S.F := by
     rw [S.hBdy_eq]; intro hm; rcases hcycle_vk_nb _ hm with h | h
     · exact hsr1_ne_uL h
     · exact hnoR (r + 1) le_rfl h
    rw [mem_bdyEdges_iff hmax S.hF_valid hsr1_ne_vk.symm] at hnot_bdy
    by_contra hno; exact hnot_bdy (Or.inl ⟨hsr1_R, hno⟩)
   have htr1 := hnext_spec (seq (r + 1)) hsr1_L; have hsr2_R : HasLeftFace T pos S.F vk (seq (r + 2)) :=
    ⟨seq (r + 1), (triple_eq_cyclic (seq (r + 1)) vk (seq (r + 2))) ▸ htr1.1, isEmptyTri_cyclic htr1.2⟩
   have hsr2_ne_uL : seq (r + 2) ≠ uL := fun h => hL_dir.2 (h ▸ hsr2_R)
   have hsr2_new : ∀ i ≤ r + 1, seq i ≠ seq (r + 2) := by
    intro i hi heq
    by_cases hi0 : i = 0
    · subst hi0; exact hsr2_ne_uL heq.symm
    · have hti := hnext_spec (seq (i - 1)) (hL_r (i - 1) (by omega)); have hti' : IsEmptyTri T pos vk (seq (r + 2)) (seq (i - 1)) := by
       have := isEmptyTri_cyclic hti.2; rwa [← hseq_succ, Nat.sub_add_cancel (by omega : 1 ≤ i), heq] at this
      have hprev := emptyTri_left_unique hmax hti' (isEmptyTri_cyclic htr1.2); exact hinj_r (i - 1) (r + 1) (by omega) le_rfl hprev
   refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
   · rcases eq_or_lt_of_le hi with rfl | hlt
     · exact hsr1_L
     · exact hL_r i (by omega)
   · rcases eq_or_lt_of_le hi with rfl | hlt
     · exact hsr2_ne_uL
     · exact hnoL_r i (by omega)
   · rcases eq_or_lt_of_le hj with rfl | hlt
     · exact hsr2_new i (by omega)
     · exact hinj_r i j hij (by omega)
 have hex_uR : ∃ p : ℕ, seq p = uR := by
  by_contra hno; push Not at hno
  obtain ⟨_, _, hinj_n⟩ := hwalk_ok n fun i _ => hno i
  have hinjOn : Set.InjOn seq (Finset.range (n + 1) : Set ℕ) := by
   intro a ha b hb hab; simp only [Finset.coe_range, Set.mem_Iio] at ha hb; rcases lt_trichotomy a b with h | h | h
   · exact absurd hab (hinj_n a b h (by omega))
   · exact h
   · exact absurd hab.symm (hinj_n b a h (by omega))
  have hcard := Finset.card_image_of_injOn hinjOn; have hle : ((Finset.range (n + 1)).image seq).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _; rw [hcard, Finset.card_range, Fintype.card_fin] at hle; omega
 let p := @Nat.find (fun k => seq k = uR) (Classical.decPred _) hex_uR; have hp_eq : seq p = uR := @Nat.find_spec (fun k => seq k = uR) (Classical.decPred _) hex_uR
 have hp_min : ∀ i < p, seq i ≠ uR := fun i hi => @Nat.find_min (fun k => seq k = uR) (Classical.decPred _) hex_uR i hi
 have hp_pos : 1 ≤ p := by
  by_contra h0; have hp0 : p = 0 := by omega
  have huLR : uL = uR := by rw [← hseq0, ← hp0, hp_eq]
  have hidx_ne : idx - 1 ≠ (idx + 1) % m := by
   by_cases hl : idx + 1 = m
   · rw [hl, Nat.mod_self]; omega
   · rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact hget_ne (idx - 1) ((idx + 1) % m) (by omega) (Nat.mod_lt _ (by omega)) hidx_ne huLR
 obtain ⟨hseq_L, hseq_ne_uL, hseq_inj⟩ := hwalk_ok (p - 1) fun i hi => hp_min i (by omega)
 have hfan_tri : ∀ j < p, ({seq j, vk, seq (j + 1)} : VSet n) ∈ S.F ∧
  IsEmptyTri T pos (seq j) vk (seq (j + 1)) := fun j hj => hnext_spec (seq j) (hseq_L j (by omega))
 let Fan : Finset (VSet n) := (Finset.range p).image fun j => ({seq j, vk, seq (j + 1)} : VSet n)
 have hFan_sub : Fan ⊆ S.F := fun t ht => by
  rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
  exact (hfan_tri j (Finset.mem_range.mp hj)).1
 have hseq_ne_vk : ∀ j ≤ p, seq j ≠ vk := fun j hj => by
  by_cases hjp : j = p
  · rw [hjp, hp_eq]; exact huR_ne_vk
  · exact T.ne_of_adj (hfan_tri j (by omega)).2.1
 have hfan_all : ∀ t ∈ S.F, vk ∈ t → t ∈ Fan := by
  intro t ht hvk_t
  by_contra ht_not_Fan
  rcases S.hF_valid t ht with ⟨a, b, c, ht_eq, habc⟩
  have hvk_abc : vk ∈ ({a, b, c} : VSet n) := ht_eq ▸ hvk_t; have hex_orient : ∃ a0 a1 : Fin n, t = {a0, vk, a1} ∧ IsEmptyTri T pos a0 vk a1 := by
   simp only [Finset.mem_insert, Finset.mem_singleton] at hvk_abc; rcases hvk_abc with h1 | h2 | h3
   · refine ⟨c, b, ?_, by rw [h1]; exact isEmptyTri_cyclic (isEmptyTri_cyclic habc)⟩
     rw [ht_eq, h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
   · exact ⟨a, c, by rw [ht_eq, h2], by rw [h2]; exact habc⟩
   · refine ⟨b, a, ?_, by rw [h3]; exact isEmptyTri_cyclic habc⟩
     rw [ht_eq, h3]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases hex_orient with ⟨a0, a1, ht_o, he_o⟩
  let aseq : ℕ → Fin n := Nat.rec a0 (fun _ x => nextSpoke x); have haseq0 : aseq 0 = a0 := rfl; have haseq_succ : ∀ j, aseq (j + 1) = nextSpoke (aseq j) := fun _ => rfl
  have ha_step : ∀ j : ℕ, HasLeftFace T pos S.F (aseq j) vk ∧
   ({aseq j, vk, aseq (j + 1)} : VSet n) ∉ Fan := by
   intro j
   induction j with
   | zero =>
    have hL0 : HasLeftFace T pos S.F a0 vk := ⟨a1, ht_o ▸ ht, he_o⟩; have ha1_eq : aseq 1 = a1 := emptyTri_left_unique hmax (hnext_spec a0 hL0).2 he_o
    exact ⟨hL0, by rw [haseq0, show aseq (0 + 1) = a1 from ha1_eq, ← ht_o]; exact ht_not_Fan⟩
   | succ j ih =>
    have htj := hnext_spec (aseq j) ih.1; have ha_R : HasLeftFace T pos S.F vk (aseq (j + 1)) :=
     ⟨aseq j, (triple_eq_cyclic (aseq j) vk (aseq (j + 1))) ▸ htj.1, isEmptyTri_cyclic htj.2⟩
    have ha_ne_uL : aseq (j + 1) ≠ uL := fun h => hL_dir.2 (h ▸ ha_R)
    have ha_ne_uR : aseq (j + 1) ≠ uR := by
     intro h; have hlast := hfan_tri (p - 1) (by omega); have hlast_e : IsEmptyTri T pos vk uR (seq (p - 1)) := by
      have := isEmptyTri_cyclic hlast.2; rwa [Nat.sub_add_cancel hp_pos, hp_eq] at this
     have hcur_e : IsEmptyTri T pos vk uR (aseq j) := h ▸ isEmptyTri_cyclic htj.2; have hprev := emptyTri_left_unique hmax hcur_e hlast_e; apply ih.2
     exact Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), by
      rw [Nat.sub_add_cancel hp_pos, hp_eq, h, hprev]⟩
    have ha_ne_vk : aseq (j + 1) ≠ vk := (T.ne_of_adj htj.2.2.1).symm; have ha_L : HasLeftFace T pos S.F (aseq (j + 1)) vk := by
     have hnot_bdy : s(vk, aseq (j + 1)) ∉ bdyEdges S.F := by
      rw [S.hBdy_eq]; intro hm; rcases hcycle_vk_nb _ hm with h | h
      · exact ha_ne_uL h
      · exact ha_ne_uR h
     rw [mem_bdyEdges_iff hmax S.hF_valid ha_ne_vk.symm] at hnot_bdy
     by_contra hno; exact hnot_bdy (Or.inl ⟨ha_R, hno⟩)
    refine ⟨ha_L, fun hmem => ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨i, hi_rng, hteq⟩
    have hi_lt : i < p := Finset.mem_range.mp hi_rng; have hti := hfan_tri i hi_lt; have htj1 := hnext_spec (aseq (j + 1)) ha_L; rcases triFace_orient_unique hteq hti.2.2.2.2.1 htj1.2.2.2.2.1 with
     ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · by_cases hi0 : i = 0
      · rw [hi0, hseq0] at h1; exact ha_ne_uL h1
      · have hti_prev := hfan_tri (i - 1) (by omega); have he1 : IsEmptyTri T pos vk (seq i) (seq (i - 1)) := by
         have := isEmptyTri_cyclic hti_prev.2; rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
        have he2 : IsEmptyTri T pos vk (seq i) (aseq j) := h1 ▸ isEmptyTri_cyclic htj.2; have hprev := emptyTri_left_unique hmax he2 he1; apply ih.2
        exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by
         rw [Nat.sub_add_cancel (by omega : 1 ≤ i), h1, hprev]⟩
    · exact hseq_ne_vk (i + 1) (by omega) h2.symm
    · exact hseq_ne_vk i (by omega) h2.symm
  have hex_rep : ∃ b : ℕ, ∃ a < b, aseq a = aseq b := by
   have hnot_inj : ¬ Set.InjOn aseq (Finset.range (n + 1) : Set ℕ) := by
    intro hinj_a; have hcard := Finset.card_image_of_injOn hinj_a; have hle : ((Finset.range (n + 1)).image aseq).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [hcard, Finset.card_range, Fintype.card_fin] at hle; omega
   unfold Set.InjOn at hnot_inj; push Not at hnot_inj; rcases hnot_inj with ⟨x, _, y, _, hxy, hne⟩
   rcases lt_or_gt_of_ne hne with h | h
   · exact ⟨y, x, h, hxy⟩
   · exact ⟨x, y, h, hxy.symm⟩
  let rb := @Nat.find (fun b => ∃ a < b, aseq a = aseq b) (Classical.decPred _) hex_rep; obtain ⟨ra, hra_lt, hrep_eq⟩ := @Nat.find_spec (fun b => ∃ a < b, aseq a = aseq b) (Classical.decPred _) hex_rep
  let Ring : Finset (VSet n) := (Finset.Ico ra rb).image fun j => ({aseq j, vk, aseq (j + 1)} : VSet n)
  have hRing_sub : Ring ⊆ S.F := fun t' ht' => by
   rcases Finset.mem_image.mp ht' with ⟨j, _, rfl⟩; exact (hnext_spec (aseq j) (ha_step j).1).1
  have hRing_valid : ∀ t' ∈ Ring, IsTriFace T pos t' := fun t' ht' => S.hF_valid t' (hRing_sub ht')
  have hno_vk_bdy : ∀ e ∈ bdyEdges Ring, vk ∉ e := by
   intro e he hvk_e
   induction e using Sym2.ind with
   | _ x y =>
    have hne : x ≠ y := fun h => (isEvenDeg_bdyEdges hRing_valid).1 s(x, y) he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hexw : ∃ w : Fin n, w ≠ vk ∧ s(x, y) = s(vk, w) := by
     rcases Sym2.mem_iff.mp hvk_e with rfl | rfl
     · exact ⟨y, hne.symm, rfl⟩
     · exact ⟨x, hne, Sym2.eq_swap⟩
    rcases hexw with ⟨w, hw_ne, hsw⟩
    rw [hsw, mem_bdyEdges_iff hmax hRing_valid hw_ne.symm] at he; have hRL : HasLeftFace T pos Ring vk w ↔ HasLeftFace T pos Ring w vk := by
     constructor
     · rintro ⟨z, hzR, hze⟩; rcases Finset.mem_image.mp hzR with ⟨j, hjIco, hteq⟩
       have hj := Finset.mem_Ico.mp hjIco; have htj := hnext_spec (aseq j) (ha_step j).1; have hset' : ({aseq j, vk, aseq (j + 1)} : VSet n) = {vk, w, z} := hteq
       rcases triFace_orient_unique hset' htj.2.2.2.2.1 hze.2.2.2.1 with
        ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
       · exact absurd h1 (T.ne_of_adj htj.2.1).symm
       · let j' := if j + 1 = rb then ra else j + 1
         have hj'_Ico : j' ∈ Finset.Ico ra rb := Finset.mem_Ico.mpr (by dsimp only [j']; split_ifs <;> omega); have hj'_eq : aseq j' = w := by
          dsimp only [j']; split_ifs with hl
          · rw [hrep_eq]; change aseq rb = w; rw [← hl]; exact h2.symm
          · exact h2.symm
         refine ⟨aseq (j' + 1), ?_, ?_⟩
         · rw [← hj'_eq]; exact Finset.mem_image.mpr ⟨j', hj'_Ico, rfl⟩
         · rw [← hj'_eq]; exact (hnext_spec (aseq j') (ha_step j').1).2
       · exact absurd h1 (T.ne_of_adj htj.2.2.1)
     · rintro ⟨z, hzR, hze⟩; rcases Finset.mem_image.mp hzR with ⟨j, hjIco, hteq⟩
       have hj := Finset.mem_Ico.mp hjIco; have htj := hnext_spec (aseq j) (ha_step j).1; rcases triFace_orient_unique hteq htj.2.2.2.2.1 hze.2.2.2.1 with
        ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
       · let j' := if j = ra then rb - 1 else j - 1
         have hj'_Ico : j' ∈ Finset.Ico ra rb := Finset.mem_Ico.mpr (by dsimp only [j']; split_ifs <;> omega); have hj'_succ : aseq (j' + 1) = w := by
          dsimp only [j']; split_ifs with hl
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ rb), ← hrep_eq, ← hl]; exact h1.symm
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact h1.symm
         have htj' := hnext_spec (aseq j') (ha_step j').1; refine ⟨aseq j', ?_, ?_⟩
         · rw [← hj'_succ]; exact (triple_eq_cyclic (aseq j') vk (aseq (j' + 1))) ▸
            Finset.mem_image.mpr ⟨j', hj'_Ico, rfl⟩
         · rw [← hj'_succ]; exact isEmptyTri_cyclic htj'.2
       · exact absurd h2 (T.ne_of_adj htj.2.2.1)
       · exact absurd h2 (T.ne_of_adj htj.2.1).symm
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hRL.mp h1)
    · exact h2 (hRL.mpr h1)
  obtain ⟨ρ, hρ, hball_avoid⟩ := exists_ball_avoiding_edges hmax.2.1 (isEvenDeg_bdyEdges hRing_valid).1 hno_vk_bdy; have hta := hnext_spec (aseq ra) (ha_step ra).1; have ht0 := hfan_tri 0 hp_pos
  obtain ⟨p1, hp1_ball, hp1_gen, hp1_int⟩ := exists_generic_in_tri_ball hmax.1.1 hd_ne (isEmptyTri_cyclic hta.2).2.2.2.1 hρ
  obtain ⟨p2, hp2_ball, hp2_gen, hp2_int⟩ := exists_generic_in_tri_ball hmax.1.1 hd_ne (isEmptyTri_cyclic ht0.2).2.2.2.1 hρ; have hpar_eq : edgeParity pos d p1 (bdyEdges Ring) = edgeParity pos d p2 (bdyEdges Ring) :=
   evenDeg_parity_seg_invariant hd (isEvenDeg_bdyEdges hRing_valid) hp1_gen hp2_gen fun e he a' b' hab =>
    (hball_avoid e he a' b' hab).mono_left ((convex_ball _ _).segment_subset hp1_ball hp2_ball)
  have hpar1 : edgeParity pos d p1 (bdyEdges Ring) = 1 := by
   rw [faceSum_eq_bdyParity hmax hp1_gen hRing_valid, if_pos]; refine ⟨{aseq ra, vk, aseq (ra + 1)}, Finset.mem_image.mpr ⟨ra, Finset.mem_Ico.mpr ⟨le_rfl, hra_lt⟩, rfl⟩, ?_⟩
   exact ⟨vk, aseq (ra + 1), aseq ra, triple_eq_cyclic _ _ _, (isEmptyTri_cyclic hta.2).2.2.2.1, hp1_int⟩
  have hpar2 : edgeParity pos d p2 (bdyEdges Ring) = 0 := by
   rw [faceSum_eq_bdyParity hmax hp2_gen hRing_valid, if_neg]; rintro ⟨t', ht'R, hp2_t'⟩; have ht'_ne : t' ≠ {seq 0, vk, seq 1} := by
    rintro rfl; rcases Finset.mem_image.mp ht'R with ⟨j, _, hj_eq⟩
    exact (ha_step j).2 (hj_eq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩)
   have hp2_t0 : inIntTriFace pos {seq 0, vk, seq 1} p2 :=
    ⟨vk, seq 1, seq 0, triple_eq_cyclic _ _ _, (isEmptyTri_cyclic ht0.2).2.2.2.1, hp2_int⟩
   exact triFace_int_disjoint hmax (hRing_valid t' ht'R) (S.hF_valid _ ht0.1) ht'_ne p2 ⟨hp2_t', hp2_t0⟩
  rw [hpar1, hpar2] at hpar_eq; exact absurd hpar_eq (by decide)
 exact ⟨p, seq, hp_pos, hseq0, hp_eq, hp_min, fun i hi => hseq_ne_uL i (by omega),
  fun i j hij hj => hseq_inj i j hij (by omega), hfan_tri, hfan_all⟩
lemma canonStep_fan_base {n k : ℕ} (hk4 : 4 ≤ k) {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (hd_ne : d ≠ 0)
 (S : CanonState T pos d k) {idx : ℕ} (hidx2 : 2 ≤ idx) (hidx_lt : idx < S.C.length)
 (hcf : ∀ j (hj : j < S.C.length), T.Adj (S.C[idx]'hidx_lt) (S.C[j]'hj) →
  j = idx - 1 ∨ j = (idx + 1) % S.C.length)
 {p : ℕ} {seq : ℕ → Fin n} (hp_pos : 1 ≤ p)
 (hseq0 : seq 0 = S.C[idx - 1]'(by omega))
 (hp_eq : seq p = S.C[(idx + 1) % S.C.length]'(Nat.mod_lt _ (by omega)))
 (hp_min : ∀ i < p, seq i ≠ S.C[(idx + 1) % S.C.length]'(Nat.mod_lt _ (by omega)))
 (hseq_ne_uL : ∀ i < p, seq (i + 1) ≠ S.C[idx - 1]'(by omega))
 (hseq_inj : ∀ i j, i < j → j ≤ p → seq i ≠ seq j)
 (hfan_tri : ∀ j < p, ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n) ∈ S.F ∧
  IsEmptyTri T pos (seq j) (S.C[idx]'hidx_lt) (seq (j + 1)))
 (hfan_all : ∀ t ∈ S.F, S.C[idx]'hidx_lt ∈ t →
  t ∈ (Finset.range p).image fun j => ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n)) :
 let vk := S.C[idx]'hidx_lt
 let Z := (List.range (p - 1)).map fun j => seq (j + 1)
 let Fan := (Finset.range p).image fun j => ({seq j, vk, seq (j + 1)} : VSet n)
 let F' := S.F \ Fan
 ¬ (p = 1 ∧ S.C.length = 3) ∧ Z.Nodup ∧ (∀ z ∈ Z, z ∉ S.C) ∧
  (∀ j < p, s(seq j, seq (j + 1)) ∉ cycleEdges S.C) ∧
  (∀ j < p, HasLeftFace T pos F' (seq j) (seq (j + 1)) ∧ ¬ HasLeftFace T pos F' (seq (j + 1)) (seq j)) := by
 classical
 set m := S.C.length; have hm3 : 3 ≤ m := S.hC_len; let v0 := S.C[0]'(by omega); let v1 := S.C[1]'(by omega); let vk := S.C[idx]'hidx_lt; let uL := S.C[idx - 1]'(by omega)
 let uR := S.C[(idx + 1) % m]'(Nat.mod_lt _ (by omega)); have hinjC := List.nodup_iff_injective_getElem.mp S.hC_nd; have hget_ne : ∀ i j (hi : i < m) (hj : j < m), i ≠ j → S.C[i]'hi ≠ S.C[j]'hj :=
  fun i j hi hj hne heq => hne (congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
 have huR_ne_vk : uR ≠ vk := hget_ne ((idx + 1) % m) idx (Nat.mod_lt _ (by omega)) hidx_lt (by
  by_cases hl : idx + 1 = m
  · rw [hl, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega)
 let Fan : Finset (VSet n) := (Finset.range p).image fun j => ({seq j, vk, seq (j + 1)} : VSet n)
 have hseq_ne_vk : ∀ j ≤ p, seq j ≠ vk := fun j hj => by
  by_cases hjp : j = p
  · rw [hjp, hp_eq]; exact huR_ne_vk
  · exact T.ne_of_adj (hfan_tri j (by omega)).2.1
 have hnot_p1_m3 : ¬ (p = 1 ∧ m = 3) := by
  rintro ⟨hp1, hm3_eq⟩; have hClen3 : S.C.length = 3 := hm3_eq; have ht0_eq : ({seq 0, vk, seq 1} : VSet n) = {v0, v1, vk} := by
   have hidx_eq : idx = 2 := by omega
   have huL_eq : uL = v1 := by simp [uL, v1, hidx_eq]
   have huR_eq : uR = v0 := by
    have hmod : (2 + 1) % 3 = 0 := by decide
    simp [uR, v0, hidx_eq, hm3_eq, hmod]
   have hseq1_eq : seq 1 = uR := by rw [← hp1]; exact hp_eq
   rw [hseq0, hseq1_eq]; change ({uL, vk, uR} : VSet n) = {v0, v1, vk}
   rw [huL_eq, huR_eq]; exact (triple_eq_cyclic v0 v1 vk).symm
  have ht0F : ({v0, v1, vk} : VSet n) ∈ S.F := ht0_eq ▸ (hfan_tri 0 hp_pos).1; have htri_eq_C : triEdges ({v0, v1, vk} : VSet n) = cycleEdges S.C := by
   have hv01 : v0 ≠ v1 := hget_ne 0 1 (by omega) (by omega) (by omega); have hv1k : v1 ≠ vk := hget_ne 1 idx (by omega) hidx_lt (by omega); have hvk0 : vk ≠ v0 := hget_ne idx 0 hidx_lt (by omega) (by omega)
   rw [triEdges_triple hv01 hv1k hvk0]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, mem_cycleEdges_iff]; constructor
   · rintro (rfl | rfl | rfl)
     · exact ⟨0, by omega, by simp [v0, v1, hClen3]⟩
     · exact ⟨1, by omega, by simp [v1, vk, show idx = 2 by omega, hClen3]⟩
     · exact ⟨2, by omega, by simp [vk, v0, show idx = 2 by omega, hClen3]⟩
   · rintro ⟨i, hi, rfl⟩; have hi3 : i < 3 := by omega
     interval_cases i
     · left; simp [v0, v1, hClen3]
     · right; left; simp [v1, vk, show idx = 2 by omega, hClen3]
     · right; right; simp [vk, v0, show idx = 2 by omega, hClen3]
  have hF'_empty : S.F.erase {v0, v1, vk} = ∅ := by
   by_contra hne
   obtain ⟨t', ht'⟩ := Finset.nonempty_iff_ne_empty.mpr hne; have hFbdy : bdyEdges (S.F.erase {v0, v1, vk}) = ∅ := by
    have hins := bdyEdges_insert (F := S.F.erase {v0, v1, vk}) (t := {v0, v1, vk}) (Finset.notMem_erase _ _); rw [Finset.insert_erase ht0F, S.hBdy_eq, ← htri_eq_C] at hins; ext e; simp only [Finset.notMem_empty, iff_false]
    intro he; have : e ∈ triEdges ({v0, v1, vk} : VSet n) ↔ e ∈ bdyEdges (S.F.erase {v0, v1, vk}) := by
     have := Finset.ext_iff.mp hins e; simp only [Finset.mem_symmDiff] at this; tauto
    have h1 := this.mpr he; have := Finset.ext_iff.mp hins e; simp only [Finset.mem_symmDiff] at this; have h2 := this.mp h1; tauto
   rcases S.hF_valid t' (Finset.mem_of_mem_erase ht') with ⟨a', b', c', ht'_eq, he'⟩
   obtain ⟨q, _, hq_gen, hq_int⟩ := exists_generic_in_tri_ball hmax.1.1 hd_ne he'.2.2.2.1 one_pos
   have hpar := faceSum_eq_bdyParity hmax hq_gen (F := S.F.erase {v0, v1, vk}) (fun s hs => S.hF_valid s (Finset.mem_of_mem_erase hs))
   rw [hFbdy, if_pos ⟨t', ht', by rw [ht'_eq, inIntTriFace_iff he'.2.2.2.1]; exact hq_int⟩] at hpar; simp [edgeParity] at hpar
  have hS_sub : S.V ⊆ {v0, v1, vk} := fun w hw => by
   obtain ⟨t', ht'F, hwt'⟩ := S.hV_cov w hw
   by_cases hteq : t' = {v0, v1, vk}
   · rwa [← hteq]
   · exact absurd (Finset.mem_erase.mpr ⟨hteq, ht'F⟩) (by rw [hF'_empty]; simp)
  have hcard_le : S.V.card ≤ 3 := (Finset.card_le_card hS_sub).trans (by
   calc ({v0, v1, vk} : VSet n).card ≤ ({v1, vk} : VSet n).card + 1 := Finset.card_insert_le _ _
    _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1)
  rw [S.hV_card] at hcard_le; omega
 let Z : List (Fin n) := (List.range (p - 1)).map fun j => seq (j + 1)
 have hZ_len : Z.length = p - 1 := by simp [Z]
 have hZ_nd : Z.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro ⟨a, ha⟩ ⟨b, hb⟩ heq; simp only [Z, List.getElem_map, List.getElem_range] at heq
  ext; rcases lt_trichotomy a b with h | h | h
  · exact absurd heq (hseq_inj (a + 1) (b + 1) (by omega) (by omega))
  · exact h
  · exact absurd heq.symm (hseq_inj (b + 1) (a + 1) (by omega) (by omega))
 have hZ_not_C : ∀ z ∈ Z, z ∉ S.C := by
  intro z hz hzC; rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
  have hj_lt : j < p - 1 := List.mem_range.mp hj; rcases List.mem_iff_getElem.mp hzC with ⟨q, hq, hq_eq⟩
  have hadj : T.Adj vk (S.C[q]'hq) := by rw [hq_eq]; exact (hfan_tri j (by omega)).2.2.1
  rcases hcf q hq hadj with rfl | hqR
  · exact hseq_ne_uL j (by omega) hq_eq.symm
  · exact hp_min (j + 1) (by omega) (by rw [← hq_eq]; simp [hqR])
 let F' : Finset (VSet n) := S.F \ Fan; have hF'_no_vk : ∀ t ∈ F', vk ∉ t := fun t ht hvk =>
  (Finset.mem_sdiff.mp ht).2 (hfan_all t (Finset.mem_sdiff.mp ht).1 hvk)
 have hbase_not_C : ∀ j < p, s(seq j, seq (j + 1)) ∉ cycleEdges S.C := by
  intro j hj hmem
  by_cases hp1 : p = 1
  · have hj0 : j = 0 := by omega
    have hm4 : 4 ≤ m := by omega
    have hseq1_eq : seq 1 = uR := by rw [← hp1]; exact hp_eq
    rw [hj0, hseq0, show 0 + 1 = 1 from rfl, hseq1_eq] at hmem; rcases mem_cycleEdges_iff.mp hmem with ⟨q, hq, heq⟩
    have hne_adj : ∀ a b, a < m → b < m → b = (a + 1) % m →
     ¬ (a = idx - 1 ∧ b = (idx + 1) % m) ∧ ¬ (a = (idx + 1) % m ∧ b = idx - 1) := by
     intro a b ha hb hsucc
     constructor <;> rintro ⟨rfl, hb_eq⟩
     · have h1 : (idx - 1 + 1) % m = idx := by rw [Nat.sub_add_cancel (by omega : 1 ≤ idx), Nat.mod_eq_of_lt hidx_lt]
       rw [h1] at hsucc
       by_cases hl : idx + 1 = m
       · rw [hl, Nat.mod_self] at hb_eq; omega
       · rw [Nat.mod_eq_of_lt (by omega)] at hb_eq; omega
     · by_cases hl : idx + 1 = m
       · rw [hl, Nat.mod_self] at hsucc; have h01 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega); rw [h01] at hsucc; omega
       · have hmod1 : (idx + 1) % m = idx + 1 := Nat.mod_eq_of_lt (by omega); rw [hmod1] at hsucc
         by_cases hl2 : idx + 2 = m
         · rw [show idx + 1 + 1 = m by omega, Nat.mod_self] at hsucc; omega
         · rw [Nat.mod_eq_of_lt (by omega)] at hsucc; omega
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hne_adj q ((q + 1) % m) hq (Nat.mod_lt _ (by omega)) rfl).1
       ⟨(congrArg Fin.val (hinjC (a₁ := ⟨idx - 1, by omega⟩) (a₂ := ⟨q, hq⟩) h1)).symm,
        (congrArg Fin.val (hinjC (a₁ := ⟨(idx + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨(q + 1) % m, Nat.mod_lt _ (by omega)⟩) h2)).symm⟩
    · exact (hne_adj q ((q + 1) % m) hq (Nat.mod_lt _ (by omega)) rfl).2
       ⟨(congrArg Fin.val (hinjC (a₁ := ⟨(idx + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨q, hq⟩) h2)).symm,
        (congrArg Fin.val (hinjC (a₁ := ⟨idx - 1, by omega⟩) (a₂ := ⟨(q + 1) % m, Nat.mod_lt _ (by omega)⟩) h1)).symm⟩
  · rcases mem_cycleEdges_iff.mp hmem with ⟨q, hq, heq⟩
    have hboth_C : seq j ∈ S.C ∧ seq (j + 1) ∈ S.C := by
     rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
     · exact ⟨h1 ▸ List.getElem_mem hq, h2 ▸ List.getElem_mem _⟩
     · exact ⟨h1 ▸ List.getElem_mem _, h2 ▸ List.getElem_mem hq⟩
    by_cases hj0 : j = 0
    · exact hZ_not_C (seq 1) (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩) (by subst hj0; exact hboth_C.2)
    · exact hZ_not_C (seq j) (List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]⟩) hboth_C.1
 have hbase_F' : ∀ j < p, HasLeftFace T pos F' (seq j) (seq (j + 1)) ∧ ¬ HasLeftFace T pos F' (seq (j + 1)) (seq j) := by
  intro j hj; have htj := hfan_tri j hj; have hR : HasLeftFace T pos S.F (seq (j + 1)) (seq j) :=
   ⟨vk, (triple_eq_cyclic vk (seq (j + 1)) (seq j)) ▸ ((triple_eq_cyclic (seq j) vk (seq (j + 1))) ▸ htj.1),
    isEmptyTri_cyclic (isEmptyTri_cyclic htj.2)⟩
  have hne : seq j ≠ seq (j + 1) := hseq_inj j (j + 1) (by omega) (by omega); have hnb := hbase_not_C j hj; rw [← S.hBdy_eq, mem_bdyEdges_iff hmax S.hF_valid hne] at hnb
  have hL : HasLeftFace T pos S.F (seq j) (seq (j + 1)) := by
   by_contra hno; exact hnb (Or.inr ⟨hR, hno⟩)
  rcases hL with ⟨w', hw'F, hw'e⟩
  have hvk_not_w' : vk ∉ ({seq j, seq (j + 1), w'} : VSet n) := by
   simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨(hseq_ne_vk j (by omega)).symm, (hseq_ne_vk (j + 1) (by omega)).symm, fun h => ?_⟩
   subst h; have h1 := hw'e.2.2.2.1; have h2 := (isEmptyTri_cyclic (isEmptyTri_cyclic htj.2)).2.2.2.1; rw [det2_swap12] at h2; linarith
  have hw'F' : ({seq j, seq (j + 1), w'} : VSet n) ∈ F' :=
   Finset.mem_sdiff.mpr ⟨hw'F, fun hm => by
    rcases Finset.mem_image.mp hm with ⟨i, _, hi_eq⟩
    exact hvk_not_w' (hi_eq ▸ by simp)⟩
  refine ⟨⟨w', hw'F', hw'e⟩, ?_⟩
  rintro ⟨w2, hw2F', hw2e⟩; have heq_w := emptyTri_left_unique hmax hw2e (isEmptyTri_cyclic (isEmptyTri_cyclic htj.2))
  exact hF'_no_vk _ hw2F' (by rw [heq_w]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
 exact ⟨hnot_p1_m3, hZ_nd, hZ_not_C, hbase_not_C, hbase_F'⟩
lemma canonStep_c'_edges {n k : ℕ} (hk4 : 4 ≤ k) {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (hd_ne : d ≠ 0)
 (S : CanonState T pos d k) {idx : ℕ} (hidx2 : 2 ≤ idx) (hidx_lt : idx < S.C.length)
 (hcf : ∀ j (hj : j < S.C.length), T.Adj (S.C[idx]'hidx_lt) (S.C[j]'hj) →
  j = idx - 1 ∨ j = (idx + 1) % S.C.length)
 {p : ℕ} {seq : ℕ → Fin n} (hp_pos : 1 ≤ p)
 (hseq0 : seq 0 = S.C[idx - 1]'(by omega))
 (hp_eq : seq p = S.C[(idx + 1) % S.C.length]'(Nat.mod_lt _ (by omega)))
 (hp_min : ∀ i < p, seq i ≠ S.C[(idx + 1) % S.C.length]'(Nat.mod_lt _ (by omega)))
 (hseq_ne_uL : ∀ i < p, seq (i + 1) ≠ S.C[idx - 1]'(by omega))
 (hseq_inj : ∀ i j, i < j → j ≤ p → seq i ≠ seq j)
 (hfan_tri : ∀ j < p, ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n) ∈ S.F ∧
  IsEmptyTri T pos (seq j) (S.C[idx]'hidx_lt) (seq (j + 1)))
 (hfan_all : ∀ t ∈ S.F, S.C[idx]'hidx_lt ∈ t →
  t ∈ (Finset.range p).image fun j => ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n)) :
 let v0 := S.C[0]'(by omega)
 let v1 := S.C[1]'(by omega)
 let vk := S.C[idx]'hidx_lt
 let D1 := (S.C.drop 2).take (idx - 2)
 let D2 := S.C.drop (idx + 1)
 let Z := (List.range (p - 1)).map fun j => seq (j + 1)
 let Fan := (Finset.range p).image fun j => ({seq j, vk, seq (j + 1)} : VSet n)
 let F' := S.F \ Fan
 let C' := [v0, v1] ++ D1 ++ Z ++ D2
 ∃ (hlen : C'.length = S.C.length - 1 + (p - 1)) (h3 : 3 ≤ C'.length),
  S.C = [v0, v1] ++ D1 ++ [vk] ++ D2 ∧
  D1.length = idx - 2 ∧ D2.length = S.C.length - idx - 1 ∧
  C'.Nodup ∧
  (∀ j < p, s(seq j, seq (j + 1)) ∉ cycleEdges S.C) ∧
  (∀ j < p, HasLeftFace T pos F' (seq j) (seq (j + 1)) ∧ ¬ HasLeftFace T pos F' (seq (j + 1)) (seq j)) ∧
  (∀ (t : ℕ) (ht : t < C'.length),
   C'[t]'ht =
    if h1 : t < idx then S.C[t]'(by omega)
    else if h2 : t < idx + (p - 1) then seq (t - idx + 1)
    else S.C[t - (p - 1) + 1]'(by omega)) ∧
  (∀ (t : ℕ) (ht : t < C'.length),
   let a := C'[t]'ht
   let b := C'[(t + 1) % C'.length]'(Nat.mod_lt _ (by omega))
   (∃ j < p, a = seq j ∧ b = seq (j + 1)) ∨
   (∃ (q : ℕ) (hq : q < S.C.length), q ≠ idx - 1 ∧ q ≠ idx ∧
    a = S.C[q]'hq ∧ b = S.C[(q + 1) % S.C.length]'(Nat.mod_lt _ (by omega)))) ∧
  (∀ j < p, ∃ hlt : idx - 1 + j < C'.length,
   C'[idx - 1 + j]'hlt = seq j ∧
   C'[(idx - 1 + j + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = seq (j + 1)) := by
 classical
 set m := S.C.length; have hm3 : 3 ≤ m := S.hC_len; let v0 := S.C[0]'(by omega); let v1 := S.C[1]'(by omega); let vk := S.C[idx]'hidx_lt; let uR := S.C[(idx + 1) % m]'(Nat.mod_lt _ (by omega))
 let Z : List (Fin n) := (List.range (p - 1)).map fun j => seq (j + 1); have hZ_len : Z.length = p - 1 := by simp [Z]
 obtain ⟨hnot_p1_m3, hZ_nd, hZ_not_C, hbase_not_C, hbase_F'⟩ :=
  canonStep_fan_base hk4 hmax hd_ne S hidx2 hidx_lt hcf hp_pos hseq0 hp_eq hp_min hseq_ne_uL hseq_inj hfan_tri hfan_all
 let D1 : List (Fin n) := (S.C.drop 2).take (idx - 2); let D2 : List (Fin n) := S.C.drop (idx + 1); have hD1_len : D1.length = idx - 2 := by simp [D1]; omega
 have hD2_len : D2.length = m - idx - 1 := by simp [D2, m]; omega
 have hC_split : S.C = [v0, v1] ++ D1 ++ [vk] ++ D2 := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_cons, List.length_nil, hD1_len, hD2_len]; omega
  · intro i hi1 hi2; have h1 : i < m := hi1
    by_cases h0 : i = 0
    · subst h0; simp [v0]
    · by_cases h1' : i = 1
      · subst h1'; simp [v1]
      · by_cases hlt : i < idx
        · rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega),
           List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega),
           List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
          simp only [D1, List.getElem_take, List.getElem_drop, List.length_cons, List.length_nil]; congr 1; omega
        · by_cases heq : i = idx
          · subst heq; rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega),
             List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega)]
            simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; have hz : i - (0 + 1 + 1 + (i - 2)) = 0 := by omega
            simp [hz, vk]
          · rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega)]; simp only [D2, List.getElem_drop, List.length_append, List.length_cons, List.length_nil, hD1_len]
            congr 1; omega
 let C' : List (Fin n) := [v0, v1] ++ D1 ++ Z ++ D2; have hC'_len_eq : C'.length = m - 1 + (p - 1) := by
  simp only [C', List.length_append, List.length_cons, List.length_nil, hD1_len, hD2_len, hZ_len]; omega
 have hC'_len : 3 ≤ C'.length := by
  rw [hC'_len_eq]
  by_cases hp1 : p = 1
  · have : 4 ≤ m := by omega
    omega
  · omega
 have hC'_nd : C'.Nodup := by
  have hC_nd' : ([v0, v1] ++ D1 ++ [vk] ++ D2).Nodup := hC_split ▸ S.hC_nd; rw [List.nodup_append] at hC_nd' ⊢; rcases hC_nd' with ⟨hnd123, hndD2, hdisjD2⟩
  rw [List.nodup_append] at hnd123; rcases hnd123 with ⟨hnd12, _, hdisj_vk⟩
  refine ⟨?_, hndD2, fun x hx y hy => ?_⟩
  · rw [List.nodup_append]; refine ⟨hnd12, hZ_nd, fun x hx y hy heq => ?_⟩
    subst heq; exact hZ_not_C x hy (by rw [hC_split]; exact List.mem_append_left _ (List.mem_append_left _ hx))
  · intro heq; subst heq; rcases List.mem_append.mp hx with hx12 | hxZ
    · exact hdisjD2 x (List.mem_append_left _ hx12) x hy rfl
    · exact hZ_not_C x hxZ (by rw [hC_split]; exact List.mem_append_right _ hy)
 have hC'_get : ∀ (t : ℕ) (ht : t < C'.length),
  C'[t]'ht =
   if h1 : t < idx then S.C[t]'(by omega)
   else if h2 : t < idx + (p - 1) then seq (t - idx + 1)
   else S.C[t - (p - 1) + 1]'(by omega) := by
  intro t ht; dsimp only [C']
  split_ifs with h1 h2
  · rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len, hZ_len]; omega),
     List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega)]
    have hpre : (([v0, v1] ++ D1) ++ [vk] ++ D2)[t]'(by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len, hD2_len]; omega) =
     ([v0, v1] ++ D1)[t]'(by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega) := by
     rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega)]
    rw [← hpre]; simp only [← hC_split]
  · rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len, hZ_len]; omega),
     List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len]; omega)]
    simp only [Z, List.getElem_map, List.getElem_range, List.length_append, List.length_cons, List.length_nil, hD1_len]; congr 1; omega
  · rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len, hZ_len]; omega)]
    simp only [D2, List.getElem_drop, List.length_append, List.length_cons, List.length_nil, hD1_len, hZ_len]; congr 1; omega
 have hC'_step : ∀ (t : ℕ) (ht : t < C'.length),
  let a := C'[t]'ht
  let b := C'[(t + 1) % C'.length]'(Nat.mod_lt _ (by omega))
  (∃ j < p, a = seq j ∧ b = seq (j + 1)) ∨
  (∃ (q : ℕ) (hq : q < m), q ≠ idx - 1 ∧ q ≠ idx ∧
   a = S.C[q]'hq ∧ b = S.C[(q + 1) % m]'(Nat.mod_lt _ (by omega))) := by
  intro t ht; dsimp only; rw [hC'_get t ht, hC'_get ((t + 1) % C'.length) (Nat.mod_lt _ (by omega))]
  by_cases hlt1 : t + 1 < idx
  · right; have hmod : (t + 1) % C'.length = t + 1 := Nat.mod_eq_of_lt (by omega); refine ⟨t, by omega, by omega, by omega, ?_, ?_⟩
    · rw [dif_pos (by omega)]
    · simp only [hmod, dif_pos hlt1, Nat.mod_eq_of_lt (by omega : t + 1 < m)]
  · by_cases heq1 : t + 1 = idx
    · left; refine ⟨0, hp_pos, ?_, ?_⟩
      · rw [dif_pos (by omega), hseq0]; congr 1; omega
      · by_cases hwrap : t + 1 = C'.length
        · have hmod : (t + 1) % C'.length = 0 := by rw [hwrap, Nat.mod_self]
          have hp1 : p = 1 := by omega
          have hl : idx + 1 = m := by omega
          have hseq1_eq : seq 1 = uR := by rw [← hp1]; exact hp_eq
          simp only [hmod, dif_pos (by omega : 0 < idx), show 0 + 1 = 1 from rfl, hseq1_eq, uR, hl, Nat.mod_self]
        · have hmod : (t + 1) % C'.length = idx := by rw [heq1, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, dif_neg (by omega : ¬ (idx < idx))]
          by_cases hp1 : p = 1
          · rw [dif_neg (by omega : ¬ (idx < idx + (p - 1)))]; have hseq1_eq : seq 1 = uR := by rw [← hp1]; exact hp_eq
            rw [show 0 + 1 = 1 from rfl, hseq1_eq]; have hl : idx + 1 < m := by omega
            simp only [uR, Nat.mod_eq_of_lt hl]; congr 1; omega
          · rw [dif_pos (by omega : idx < idx + (p - 1))]; congr 1; omega
    · by_cases hmid : t < idx + (p - 1)
      · left
        by_cases hlastZ : t + 1 = idx + (p - 1)
        · refine ⟨p - 1, by omega, ?_, ?_⟩
          · rw [dif_neg (by omega), dif_pos hmid]; congr 1; omega
          · rw [Nat.sub_add_cancel hp_pos, hp_eq]
            by_cases hwrap : t + 1 = C'.length
            · have hmod : (t + 1) % C'.length = 0 := by rw [hwrap, Nat.mod_self]
              simp only [hmod, dif_pos (by omega : 0 < idx)]; have hl : idx + 1 = m := by omega
              congr 1; change 0 = (idx + 1) % m; rw [hl, Nat.mod_self]
            · have hmod : (t + 1) % C'.length = t + 1 := Nat.mod_eq_of_lt (by omega); simp only [hmod, dif_neg (by omega : ¬ (t + 1 < idx)),
               dif_neg (by omega : ¬ (t + 1 < idx + (p - 1)))]
              have h1 : t + 1 - (p - 1) + 1 = idx + 1 := by omega
              have hl : idx + 1 < m := by omega
              congr 1; change t + 1 - (p - 1) + 1 = (idx + 1) % m; rw [h1, Nat.mod_eq_of_lt hl]
        · have hmod : (t + 1) % C'.length = t + 1 := Nat.mod_eq_of_lt (by omega); refine ⟨t - idx + 1, by omega, ?_, ?_⟩
          · rw [dif_neg (by omega), dif_pos hmid]
          · simp only [hmod, dif_neg (by omega : ¬ (t + 1 < idx)), dif_pos (by omega : t + 1 < idx + (p - 1))]; congr 1; omega
      · right; refine ⟨t - (p - 1) + 1, by omega, by omega, by omega, ?_, ?_⟩
        · rw [dif_neg (by omega), dif_neg hmid]
        · by_cases hwrap : t + 1 = C'.length
          · have hmod : (t + 1) % C'.length = 0 := by rw [hwrap, Nat.mod_self]
            have hq1 : (t - (p - 1) + 1 + 1) % m = 0 := by
             rw [show t - (p - 1) + 1 + 1 = m by omega, Nat.mod_self]
            simp only [hmod, dif_pos (by omega : 0 < idx), hq1]
          · have hmod : (t + 1) % C'.length = t + 1 := Nat.mod_eq_of_lt (by omega); have hq1 : (t - (p - 1) + 1 + 1) % m = t + 1 - (p - 1) + 1 := by
             rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hmod, dif_neg (by omega : ¬ (t + 1 < idx)),
             dif_neg (by omega : ¬ (t + 1 < idx + (p - 1))), hq1]
 have hC'_base_at : ∀ j < p,
  ∃ hlt : idx - 1 + j < C'.length,
   C'[idx - 1 + j]'hlt = seq j ∧
   C'[(idx - 1 + j + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = seq (j + 1) := by
  intro j hj; have hlt : idx - 1 + j < C'.length := by rw [hC'_len_eq]; omega
  refine ⟨hlt, ?_, ?_⟩
  · rw [hC'_get (idx - 1 + j) hlt]
    by_cases hj0 : j = 0
    · subst hj0; rw [dif_pos (by omega), hseq0]; simp only [Nat.add_zero]
    · rw [dif_neg (by omega), dif_pos (by omega)]; congr 1; omega
  · rw [hC'_get ((idx - 1 + j + 1) % C'.length) (Nat.mod_lt _ (by omega))]
    by_cases hlast : j + 1 = p
    · rw [hlast, hp_eq]
      by_cases hwrap : idx - 1 + j + 1 = C'.length
      · have hmod : (idx - 1 + j + 1) % C'.length = 0 := by rw [hwrap, Nat.mod_self]
        simp only [hmod, dif_pos (by omega : 0 < idx)]; have hl : idx + 1 = m := by omega
        congr 1; change 0 = (idx + 1) % m; rw [hl, Nat.mod_self]
      · have hlt1 : idx - 1 + j + 1 < C'.length := by rw [hC'_len_eq]; omega
        have hmod : (idx - 1 + j + 1) % C'.length = idx - 1 + j + 1 := Nat.mod_eq_of_lt hlt1
        simp only [hmod, dif_neg (by omega : ¬ (idx - 1 + j + 1 < idx)),
         dif_neg (by omega : ¬ (idx - 1 + j + 1 < idx + (p - 1)))]
        have h1' : idx - 1 + j + 1 - (p - 1) + 1 = idx + 1 := by omega
        have hl : idx + 1 < m := by omega
        congr 1; change idx - 1 + j + 1 - (p - 1) + 1 = (idx + 1) % m; rw [h1', Nat.mod_eq_of_lt hl]
    · have hlt1 : idx - 1 + j + 1 < C'.length := by rw [hC'_len_eq]; omega
      have hmod : (idx - 1 + j + 1) % C'.length = idx - 1 + j + 1 := Nat.mod_eq_of_lt hlt1
      simp only [hmod, dif_neg (by omega : ¬ (idx - 1 + j + 1 < idx)),
       dif_pos (by omega : idx - 1 + j + 1 < idx + (p - 1))]
      congr 1; omega
 exact ⟨hC'_len_eq, hC'_len, hC_split, hD1_len, hD2_len, hC'_nd, hbase_not_C, hbase_F',
  hC'_get, hC'_step, hC'_base_at⟩
lemma canonStep_bdy {n k : ℕ} {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (S : CanonState T pos d k)
 {idx : ℕ} (hidx2 : 2 ≤ idx) (hidx_lt : idx < S.C.length)
 {p : ℕ} {seq : ℕ → Fin n}
 (hfan_all : ∀ t ∈ S.F, S.C[idx]'hidx_lt ∈ t →
  t ∈ (Finset.range p).image fun j => ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n))
 {C' : List (Fin n)}
 (hC'_len_eq : C'.length = S.C.length - 1 + (p - 1))
 (hC'_len : 3 ≤ C'.length) (hC'_nd : C'.Nodup)
 (hbase_not_C : ∀ j < p, s(seq j, seq (j + 1)) ∉ cycleEdges S.C)
 (hbase_F' : ∀ j < p,
  HasLeftFace T pos (S.F \ ((Finset.range p).image fun j => ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n))) (seq j) (seq (j + 1)) ∧
  ¬ HasLeftFace T pos (S.F \ ((Finset.range p).image fun j => ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n))) (seq (j + 1)) (seq j))
 (hC'_get : ∀ (t : ℕ) (ht : t < C'.length),
  C'[t]'ht =
   if h1 : t < idx then S.C[t]'(by omega)
   else if h2 : t < idx + (p - 1) then seq (t - idx + 1)
   else S.C[t - (p - 1) + 1]'(by omega))
 (hC'_step : ∀ (t : ℕ) (ht : t < C'.length),
  let a := C'[t]'ht
  let b := C'[(t + 1) % C'.length]'(Nat.mod_lt _ (by omega))
  (∃ j < p, a = seq j ∧ b = seq (j + 1)) ∨
  (∃ (q : ℕ) (hq : q < S.C.length), q ≠ idx - 1 ∧ q ≠ idx ∧
   a = S.C[q]'hq ∧ b = S.C[(q + 1) % S.C.length]'(Nat.mod_lt _ (by omega))))
 (hC'_base_at : ∀ j < p, ∃ hlt : idx - 1 + j < C'.length,
  C'[idx - 1 + j]'hlt = seq j ∧
  C'[(idx - 1 + j + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = seq (j + 1)) :
 let F' := S.F \ ((Finset.range p).image fun j => ({seq j, S.C[idx]'hidx_lt, seq (j + 1)} : VSet n))
 (∀ (t : ℕ) (ht : t < C'.length),
  HasLeftFace T pos F' (C'[t]'ht) (C'[(t + 1) % C'.length]'(Nat.mod_lt _ (by omega))) ∧
  ¬ HasLeftFace T pos F' (C'[(t + 1) % C'.length]'(Nat.mod_lt _ (by omega))) (C'[t]'ht)) ∧
 bdyEdges F' = cycleEdges C' := by
 classical
 set m := S.C.length; let vk := S.C[idx]'hidx_lt; let Fan : Finset (VSet n) := (Finset.range p).image fun j => ({seq j, vk, seq (j + 1)} : VSet n)
 let F' : Finset (VSet n) := S.F \ Fan; have hinjC := List.nodup_iff_injective_getElem.mp S.hC_nd; have hget_ne : ∀ i j (hi : i < m) (hj : j < m), i ≠ j → S.C[i]'hi ≠ S.C[j]'hj :=
  fun i j hi hj hne heq => hne (congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
 have hF'_no_vk : ∀ t ∈ F', vk ∉ t := fun t ht hvk =>
  (Finset.mem_sdiff.mp ht).2 (hfan_all t (Finset.mem_sdiff.mp ht).1 hvk)
 have hkeep_nonvk : ∀ a b : Fin n, a ≠ vk → b ≠ vk →
  (∀ j < p, s(a, b) ≠ s(seq j, seq (j + 1))) →
  (HasLeftFace T pos F' a b ↔ HasLeftFace T pos S.F a b) := by
  intro a b ha hb hnot_base; constructor
  · rintro ⟨w, hwF', hwe⟩; exact ⟨w, (Finset.mem_sdiff.mp hwF').1, hwe⟩
  · rintro ⟨w, hwF, hwe⟩; refine ⟨w, Finset.mem_sdiff.mpr ⟨hwF, fun hm => ?_⟩, hwe⟩
    rcases Finset.mem_image.mp hm with ⟨j, hj, hteq⟩
    have hsub_e : s(a, b) ∈ triEdges ({seq j, vk, seq (j + 1)} : VSet n) := by
     rw [hteq]; exact mem_triEdges_iff.mpr ⟨T.ne_of_adj hwe.1, by simp, by simp⟩
    obtain ⟨hab, ha_in, hb_in⟩ := mem_triEdges_iff.mp hsub_e; simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
    rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
    all_goals first
     | exact absurd rfl hab
     | exact ha rfl
     | exact hb rfl
     | exact hnot_base j (Finset.mem_range.mp hj) rfl
     | exact hnot_base j (Finset.mem_range.mp hj) Sym2.eq_swap
 have hBdy_dir' : ∀ (t : ℕ) (ht : t < C'.length),
  HasLeftFace T pos F' (C'[t]'ht) (C'[(t + 1) % C'.length]'(Nat.mod_lt _ (by omega))) ∧
  ¬ HasLeftFace T pos F' (C'[(t + 1) % C'.length]'(Nat.mod_lt _ (by omega))) (C'[t]'ht) := by
  intro t ht; rcases hC'_step t ht with ⟨j, hj, h1, h2⟩ | ⟨q, hq, hq1, hq2, h1, h2⟩
  · rw [h1, h2]; exact hbase_F' j hj
  · rw [h1, h2]; have ha_ne : S.C[q]'hq ≠ vk := hget_ne q idx hq hidx_lt hq2; have hb_ne : S.C[(q + 1) % m]'(Nat.mod_lt _ (by omega)) ≠ vk :=
     hget_ne ((q + 1) % m) idx (Nat.mod_lt _ (by omega)) hidx_lt (by
      by_cases hl : q + 1 = m
      · rw [hl, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hnb : ∀ j < p, s(S.C[q]'hq, S.C[(q + 1) % m]'(Nat.mod_lt _ (by omega))) ≠ s(seq j, seq (j + 1)) :=
     fun j hj heq => hbase_not_C j hj (heq ▸ mem_cycleEdges_iff.mpr ⟨q, hq, rfl⟩)
    have hnb' : ∀ j < p, s(S.C[(q + 1) % m]'(Nat.mod_lt _ (by omega)), S.C[q]'hq) ≠ s(seq j, seq (j + 1)) :=
     fun j hj heq => hnb j hj (Sym2.eq_swap.trans heq)
    rw [hkeep_nonvk _ _ ha_ne hb_ne hnb, hkeep_nonvk _ _ hb_ne ha_ne hnb']; exact S.hBdy_dir q hq
 have hF'_valid : ∀ t ∈ F', IsTriFace T pos t := fun t ht => S.hF_valid t (Finset.mem_sdiff.mp ht).1
 have hBdy_eq' : bdyEdges F' = cycleEdges C' := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
   by_cases hab : a = b
   · subst hab; constructor
     · intro he; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) ((isEvenDeg_bdyEdges hF'_valid).1 _ he)
     · intro he; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) ((isEvenDeg_cycleEdges hC'_len hC'_nd).1 _ he)
   · rw [mem_bdyEdges_iff hmax hF'_valid hab]; constructor
     · intro hxor; have ha_ne : a ≠ vk := fun h => by
        subst h; rcases hxor with ⟨⟨w, hw, _⟩, _⟩ | ⟨⟨w, hw, _⟩, _⟩ <;> exact hF'_no_vk _ hw (by simp)
       have hb_ne : b ≠ vk := fun h => by
        subst h; rcases hxor with ⟨⟨w, hw, _⟩, _⟩ | ⟨⟨w, hw, _⟩, _⟩ <;> exact hF'_no_vk _ hw (by simp)
       by_cases hbase : ∃ j < p, s(a, b) = s(seq j, seq (j + 1))
       · rcases hbase with ⟨j, hj, hjeq⟩
         obtain ⟨hlt, hget1, hget2⟩ := hC'_base_at j hj; rw [hjeq, mem_cycleEdges_iff]; exact ⟨idx - 1 + j, hlt, by rw [hget1, hget2]⟩
       · push Not at hbase; have hbase' : ∀ j < p, s(b, a) ≠ s(seq j, seq (j + 1)) := fun j hj heq => hbase j hj (Sym2.eq_swap.trans heq)
         rw [hkeep_nonvk a b ha_ne hb_ne hbase, hkeep_nonvk b a hb_ne ha_ne hbase'] at hxor; have hmemC : s(a, b) ∈ cycleEdges S.C := by
          rw [← S.hBdy_eq, mem_bdyEdges_iff hmax S.hF_valid hab]; exact hxor
         rcases mem_cycleEdges_iff.mp hmemC with ⟨q, hq, heq⟩
         have hq_ne_idx : q ≠ idx := fun h => by
          subst h; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha_ne h1
          · exact hb_ne h2
         have hq_ne_im1 : q ≠ idx - 1 := fun h => by
          subst h; have hmod : (idx - 1 + 1) % S.C.length = idx := by rw [Nat.sub_add_cancel (by omega : 1 ≤ idx), Nat.mod_eq_of_lt hidx_lt]
          simp only [hmod] at heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hb_ne h2
          · exact ha_ne h1
         rw [heq, mem_cycleEdges_iff]
         by_cases hqlt : q < idx - 1
         · refine ⟨q, by omega, ?_⟩
           have hmod1 : (q + 1) % S.C.length = q + 1 := Nat.mod_eq_of_lt (by omega); have hmod2 : (q + 1) % C'.length = q + 1 := Nat.mod_eq_of_lt (by omega)
           rw [hC'_get q (by omega), hC'_get ((q + 1) % C'.length) (Nat.mod_lt _ (by omega))]; simp only [hmod1, hmod2, dif_pos (by omega : q < idx), dif_pos (by omega : q + 1 < idx)]
         · refine ⟨q + (p - 1) - 1, by omega, ?_⟩
           rw [hC'_get (q + (p - 1) - 1) (by omega), hC'_get ((q + (p - 1) - 1 + 1) % C'.length) (Nat.mod_lt _ (by omega))]; rw [dif_neg (by omega), dif_neg (by omega)]; have h1 : q + (p - 1) - 1 - (p - 1) + 1 = q := by omega
           by_cases hl : q + 1 = m
           · have hmod1 : (q + 1) % S.C.length = 0 := by rw [show q + 1 = S.C.length by omega, Nat.mod_self]
             have hmod2 : (q + (p - 1) - 1 + 1) % C'.length = 0 := by
              rw [show q + (p - 1) - 1 + 1 = C'.length by omega, Nat.mod_self]
             simp only [h1, hmod1, hmod2, dif_pos (by omega : 0 < idx)]
           · have hmod1 : (q + 1) % S.C.length = q + 1 := Nat.mod_eq_of_lt (by omega); have hmod2 : (q + (p - 1) - 1 + 1) % C'.length = q + (p - 1) := by
              rw [show q + (p - 1) - 1 + 1 = q + (p - 1) by omega, Nat.mod_eq_of_lt (by omega)]
             simp only [h1, hmod1, hmod2, dif_neg (by omega : ¬ (q + (p - 1) < idx)),
              dif_neg (by omega : ¬ (q + (p - 1) < idx + (p - 1)))]
             have h2 : q + (p - 1) - (p - 1) + 1 = q + 1 := by omega
             simp only [h2]
     · intro heC'; rcases mem_cycleEdges_iff.mp heC' with ⟨t, ht, heq⟩
       have hd_t := hBdy_dir' t ht; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact Or.inl hd_t
       · exact Or.inr hd_t
 exact ⟨hBdy_dir', hBdy_eq'⟩
lemma canonStep_down {n k : ℕ} (hk4 : 4 ≤ k) {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos)
 {d : Pt} (hd_ne : d ≠ 0)
 (hd : ∀ a b : Fin n, a ≠ b → cross2 d (pos b - pos a) ≠ 0)
 (S : CanonState T pos d k) :
 ∃ (vk : Fin n) (S' : CanonState T pos d (k - 1)) (D1 D2 Z : List (Fin n)) (uL uR : Fin n),
  vk ∈ S.V ∧ S'.V = S.V.erase vk ∧
  S.C = [S.C[0]'(by have := S.hC_len; omega), S.C[1]'(by have := S.hC_len; omega)] ++ D1 ++ [vk] ++ D2 ∧
  S'.C = [S.C[0]'(by have := S.hC_len; omega), S.C[1]'(by have := S.hC_len; omega)] ++ D1 ++ Z ++ D2 ∧
  ([S.C[1]'(by have := S.hC_len; omega)] ++ D1).getLast (by simp) = uL ∧
  (D2 ++ [S.C[0]'(by have := S.hC_len; omega)]).head (by simp) = uR ∧
  (∀ u ∈ S'.V, T.Adj u vk → u ∈ [uL] ++ Z ++ [uR]) := by
 classical
 obtain ⟨idx, hidx2, hidx_lt, hcf⟩ := exists_chordfree_outer_vertex hmax hd_ne hd S; set m := S.C.length; have hm3 : 3 ≤ m := S.hC_len; let v0 := S.C[0]'(by omega); let v1 := S.C[1]'(by omega); let vk := S.C[idx]'hidx_lt
 let uL := S.C[idx - 1]'(by omega); let uR := S.C[(idx + 1) % m]'(Nat.mod_lt _ (by omega)); have hL_dir : HasLeftFace T pos S.F uL vk ∧ ¬ HasLeftFace T pos S.F vk uL := by
  have h := S.hBdy_dir (idx - 1) (by omega); have hmod : (idx - 1 + 1) % S.C.length = idx := by rw [Nat.sub_add_cancel (by omega : 1 ≤ idx), Nat.mod_eq_of_lt hidx_lt]
  simpa only [uL, vk, hmod] using h
 obtain ⟨p, seq, hp_pos, hseq0, hp_eq, hp_min, hseq_ne_uL, hseq_inj, hfan_tri, hfan_all⟩ :=
  canonStep_extract_fan hmax hd_ne hd S hidx2 hidx_lt
 let D1 : List (Fin n) := (S.C.drop 2).take (idx - 2); let D2 : List (Fin n) := S.C.drop (idx + 1); let Z : List (Fin n) := (List.range (p - 1)).map fun j => seq (j + 1)
 let Fan : Finset (VSet n) := (Finset.range p).image fun j => ({seq j, vk, seq (j + 1)} : VSet n)
 let F' : Finset (VSet n) := S.F \ Fan; let C' : List (Fin n) := [v0, v1] ++ D1 ++ Z ++ D2; obtain ⟨hC'_len_eq, hC'_len, hC_split, hD1_len, hD2_len, hC'_nd, hbase_not_C, hbase_F',
  hC'_get, hC'_step, hC'_base_at⟩ :=
  canonStep_c'_edges hk4 hmax hd_ne S hidx2 hidx_lt hcf hp_pos hseq0 hp_eq hp_min hseq_ne_uL
   hseq_inj hfan_tri hfan_all
 obtain ⟨hBdy_dir', hBdy_eq'⟩ :=
  canonStep_bdy hmax S hidx2 hidx_lt hfan_all hC'_len_eq hC'_len hC'_nd hbase_not_C hbase_F'
   hC'_get hC'_step hC'_base_at
 have hF'_no_vk : ∀ t ∈ F', vk ∉ t := fun t ht hvk =>
  (Finset.mem_sdiff.mp ht).2 (hfan_all t (Finset.mem_sdiff.mp ht).1 hvk)
 have hF'_valid : ∀ t ∈ F', IsTriFace T pos t := fun t ht => S.hF_valid t (Finset.mem_sdiff.mp ht).1
 let V' : VSet n := S.V.erase vk; have hvk_V : vk ∈ S.V := S.hC_inV vk (List.getElem_mem hidx_lt); have hV'_card : V'.card = k - 1 := by rw [Finset.card_erase_of_mem hvk_V, S.hV_card]
 have hF'_inV : ∀ t ∈ F', t ⊆ V' := fun t ht w hwt =>
  Finset.mem_erase.mpr ⟨fun h => hF'_no_vk t ht (h ▸ hwt), S.hF_inV t (Finset.mem_sdiff.mp ht).1 hwt⟩
 have hC'_inV : ∀ w ∈ C', w ∈ V' := fun w hw => by
  rcases List.mem_iff_getElem.mp hw with ⟨t, ht, rfl⟩
  rcases (hBdy_dir' t ht).1 with ⟨z, hzF', _⟩
  exact hF'_inV _ hzF' (Finset.mem_insert_self _ _)
 have hV'_cov : ∀ w ∈ V', ∃ t ∈ F', w ∈ t := by
  intro w hw; have hw_ne_vk : w ≠ vk := (Finset.mem_erase.mp hw).1; obtain ⟨t, htF, hwt⟩ := S.hV_cov w (Finset.mem_of_mem_erase hw)
  by_cases hvk_t : vk ∈ t
  · rcases Finset.mem_image.mp (hfan_all t htF hvk_t) with ⟨j, hj, rfl⟩
    rcases (hbase_F' j (Finset.mem_range.mp hj)).1 with ⟨z, hzF', _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwt; rcases hwt with rfl | rfl | rfl
    · exact ⟨_, hzF', by simp⟩
    · exact absurd rfl hw_ne_vk
    · exact ⟨_, hzF', by simp⟩
  · exact ⟨t, Finset.mem_sdiff.mpr ⟨htF, fun hm => by
     rcases Finset.mem_image.mp hm with ⟨j, _, hjeq⟩; exact hvk_t (hjeq ▸ by simp)⟩, hwt⟩
 have hT_inV' : ∀ u v : Fin n, u ∈ V' → v ∈ V' → T.Adj u v → ∃ t ∈ F', s(u, v) ∈ triEdges t := by
  intro u v hu hv huv; obtain ⟨t, htF, het⟩ := S.hT_inV u v (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) huv
  by_cases hvk_t : vk ∈ t
  · rcases Finset.mem_image.mp (hfan_all t htF hvk_t) with ⟨j, hj, rfl⟩
    rcases (hbase_F' j (Finset.mem_range.mp hj)).1 with ⟨z, hzF', _⟩
    obtain ⟨huv_ne, hu_t, hv_t⟩ := mem_triEdges_iff.mp het; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_t hv_t; have hu_ne : u ≠ vk := (Finset.mem_erase.mp hu).1
    have hv_ne : v ≠ vk := (Finset.mem_erase.mp hv).1; refine ⟨_, hzF', mem_triEdges_iff.mpr ⟨huv_ne, ?_, ?_⟩⟩
    · rcases hu_t with rfl | rfl | rfl; simp; exact absurd rfl hu_ne; simp
    · rcases hv_t with rfl | rfl | rfl; simp; exact absurd rfl hv_ne; simp
  · exact ⟨t, Finset.mem_sdiff.mpr ⟨htF, fun hm => by
     rcases Finset.mem_image.mp hm with ⟨j, _, hjeq⟩; exact hvk_t (hjeq ▸ by simp)⟩, het⟩
 have hExt' : ∀ x : Pt, IsGenericPt pos d x →
  (∀ t ∈ F', ¬ inTriFace pos t x) →
  ∀ E : ESet n, (∀ e ∈ E, ∃ t ∈ F', e ∈ triEdges t) → IsEvenDeg E →
   edgeParity pos d x E = 0 := by
  intro x hx hnoF' E hEF' hEven; have hEF : ∀ e ∈ E, ∃ t ∈ S.F, e ∈ triEdges t := fun e he => by
   obtain ⟨t, ht, het⟩ := hEF' e he; exact ⟨t, (Finset.mem_sdiff.mp ht).1, het⟩
  by_cases hnoF : ∀ t ∈ S.F, ¬ inTriFace pos t x
  · exact S.hExt x hx hnoF E hEF hEven
  · push Not at hnoF; rcases hnoF with ⟨t, htF, hxt⟩
    have ht_Fan : t ∈ Fan := by
     by_contra hnot; exact hnoF' t (Finset.mem_sdiff.mpr ⟨htF, hnot⟩) hxt
    rcases Finset.mem_image.mp ht_Fan with ⟨j, hj, rfl⟩
    have htj := hfan_tri j (Finset.mem_range.mp hj); have hx_int : inIntTri (pos vk) (pos (seq (j + 1))) (pos (seq j)) x := by
     have hi := inIntTriFace_of_inTriFace_generic hx hxt; rw [triple_eq_cyclic (seq j) vk (seq (j + 1)),
      inIntTriFace_iff (isEmptyTri_cyclic htj.2).2.2.2.1] at hi
     exact hi
    have hno_vk_E : ∀ e ∈ E, vk ∉ e := fun e he hvke => by
     obtain ⟨t', ht'F', het'⟩ := hEF' e he
     induction e using Sym2.ind with
     | _ a b =>
      obtain ⟨_, ha, hb⟩ := mem_triEdges_iff.mp het'; rcases Sym2.mem_iff.mp hvke with rfl | rfl
      · exact hF'_no_vk t' ht'F' ha
      · exact hF'_no_vk t' ht'F' hb
    obtain ⟨ρ, hρ, hball_avoid⟩ := exists_ball_avoiding_edges hmax.2.1 hEven.1 hno_vk_E; obtain ⟨p1, hp1_ball, hp1_gen, hp1_int⟩ := exists_generic_in_tri_ball hmax.1.1 hd_ne (isEmptyTri_cyclic htj.2).2.2.2.1 hρ
    obtain ⟨q_out, hq_ball, hq_gen, hq_out⟩ := exists_generic_outside_near_bdy hmax hd_ne S.hF_valid hL_dir.1 hL_dir.2 hρ; have hpar1 : edgeParity pos d x E = edgeParity pos d p1 E := by
     refine evenDeg_parity_seg_invariant hd hEven hx hp1_gen fun e he a b heq => ?_
     obtain ⟨t', ht'F, het'⟩ := hEF e he; rcases S.hF_valid t' ht'F with ⟨a', b', c', ht'_eq, he'⟩
     have hab_adj : T.Adj a b := by
      rw [heq, ht'_eq, mem_triEdges_iff] at het'; rcases het' with ⟨hab, ha, hb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first | exact absurd rfl hab | exact he'.1 | exact he'.1.symm | exact he'.2.1 | exact he'.2.1.symm | exact he'.2.2.1 | exact he'.2.2.1.symm
     refine Set.disjoint_left.mpr fun z hz_seg hz_ab => ?_
     rcases hz_seg with ⟨α, β, hα, hβ, hsum, rfl⟩
     have hz_int : inIntTri (pos vk) (pos (seq (j + 1))) (pos (seq j)) (α • x + β • p1) := by
      rw [show α = 1 - β by linarith]; refine ⟨?_, ?_, ?_⟩ <;> (rw [det2_combo_right]; rcases eq_or_lt_of_le hβ with rfl | hβ0)
      · simpa using hx_int.1
      · nlinarith [hx_int.1, hp1_int.1, hα]
      · simpa using hx_int.2.1
      · nlinarith [hx_int.2.1, hp1_int.2.1, hα]
      · simpa using hx_int.2.2
      · nlinarith [hx_int.2.2, hp1_int.2.2, hα]
     exact emptyTri_disjoint_edge hmax (isEmptyTri_cyclic htj.2) hab_adj hz_int hz_ab
    have hpar2 : edgeParity pos d p1 E = edgeParity pos d q_out E :=
     evenDeg_parity_seg_invariant hd hEven hp1_gen hq_gen fun e he a b heq =>
      (hball_avoid e he a b heq).mono_left ((convex_ball _ _).segment_subset hp1_ball hq_ball)
    rw [hpar1, hpar2, S.hExt q_out hq_gen hq_out E hEF hEven]
 have hD1_len' : D1.length = idx - 2 := hD1_len; have hD2_len' : D2.length = m - idx - 1 := hD2_len; have huL_last : ([v1] ++ D1).getLast (by simp) = uL := by
  rw [List.getLast_eq_getElem]
  by_cases h2 : idx = 2
  · have hD1_nil : D1 = [] := List.eq_nil_of_length_eq_zero (by omega); simp [hD1_nil, h2, uL, v1]
  · rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hD1_len']; omega)]; have hlen1 : ([v1] ++ D1).length - 1 - [v1].length = idx - 3 := by
     simp only [List.length_append, List.length_cons, List.length_nil, hD1_len']; omega
    simp only [hlen1, D1, List.getElem_take, List.getElem_drop, uL]; congr 1; omega
 have huR_head : (D2 ++ [v0]).head (by simp) = uR := by
  by_cases hl : idx + 1 = m
  · have hD2_nil : D2 = [] := List.eq_nil_of_length_eq_zero (by omega); simp only [hD2_nil, List.nil_append, List.head_cons, uR, v0, hl, Nat.mod_self]
  · rw [List.head_append_of_ne_nil (by intro h; have := congrArg List.length h; simp [hD2_len'] at this; omega)]; rw [List.head_eq_getElem]; simp only [D2, List.getElem_drop, uR, Nat.mod_eq_of_lt (by omega : idx + 1 < m)]
 have hnb_vk : ∀ u ∈ V', T.Adj u vk → u ∈ [uL] ++ Z ++ [uR] := by
  intro u hu hadj; obtain ⟨t, htF, het⟩ := S.hT_inV u vk (Finset.mem_of_mem_erase hu) hvk_V hadj; have hvk_t : vk ∈ t := (mem_triEdges_iff.mp het).2.2; rcases Finset.mem_image.mp (hfan_all t htF hvk_t) with ⟨j, hj, rfl⟩
  have hj_lt : j < p := Finset.mem_range.mp hj; have hu_in : u ∈ ({seq j, vk, seq (j + 1)} : VSet n) := (mem_triEdges_iff.mp het).2.1; have hseq_mem : ∀ r ≤ p, seq r ∈ [uL] ++ Z ++ [uR] := fun r hr => by
   by_cases hr0 : r = 0
   · subst hr0; rw [hseq0]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
   · by_cases hrp : r = p
     · subst hrp; rw [hp_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
     · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]⟩))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
  rcases hu_in with rfl | rfl | rfl
  · exact hseq_mem j (by omega)
  · exact absurd rfl (Finset.mem_erase.mp hu).1
  · exact hseq_mem (j + 1) (by omega)
 exact ⟨vk, ⟨V', F', C', hV'_card, hV'_cov, hF'_valid, hF'_inV, hC'_len, hC'_nd, hC'_inV,
  hBdy_eq', hBdy_dir', hT_inV', hExt'⟩, D1, D2, Z, uL, uR, hvk_V, rfl, hC_split, rfl,
  huL_last, huR_head, hnb_vk⟩
lemma exists_canonicalOrder {n : ℕ} (hn : 3 ≤ n) {T : SimpleGraph (Fin n)}
 {pos : Fin n → Pt} (hmax : IsMaximalTriangulation T pos) :
 Nonempty (CanonicalOrder T) := by
 classical
 obtain ⟨d, hd⟩ := exists_generic_ray hmax.1.1; have hd_ne : d ≠ 0 := by
  intro h0; have := hd ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this); rw [h0] at this; unfold cross2 at this; simp [ptX, ptY] at this
 obtain ⟨S_init⟩ := canonState_init hn hmax hd_ne hd; let v0 := S_init.C[0]'(by have := S_init.hC_len; omega); let v1 := S_init.C[1]'(by have := S_init.hC_len; omega); have hchain : ∀ j : ℕ, j ≤ n - 3 →
  ∃ (St : ∀ m : ℕ, n - j ≤ m → m ≤ n → CanonState T pos d m)
   (w : ∀ m : ℕ, n - j ≤ m → m < n → Fin n),
   (∀ m h1 h2, (St m h1 h2).C[0]'(by have := (St m h1 h2).hC_len; omega) = v0 ∧
    (St m h1 h2).C[1]'(by have := (St m h1 h2).hC_len; omega) = v1) ∧
   (∀ m h1 h2, w m h1 h2 ∈ (St (m + 1) (by omega) h2).V ∧
    (St m h1 (le_of_lt h2)).V = (St (m + 1) (by omega) h2).V.erase (w m h1 h2) ∧
    ∃ (L M R : List (Fin n)) (uL uR : Fin n),
     ([v0] ++ ((St m h1 (le_of_lt h2)).C.drop 2).reverse ++ [v1]) = L ++ [uL] ++ M ++ [uR] ++ R ∧
     ([v0] ++ ((St (m + 1) (by omega) h2).C.drop 2).reverse ++ [v1]) = L ++ [uL, w m h1 h2, uR] ++ R ∧
     ∀ u ∈ (St m h1 (le_of_lt h2)).V, T.Adj u (w m h1 h2) → u ∈ [uL] ++ M ++ [uR]) := by
  intro j
  induction j with
  | zero =>
   intro _; refine ⟨fun m h1 h2 => (show n = m by omega) ▸ S_init,
    fun m h1 h2 => absurd (by omega : m < m) (lt_irrefl _), ?_, ?_⟩
   · intro m h1 h2; have hm : n = m := by omega
     subst hm; exact ⟨rfl, rfl⟩
   · intro m h1 h2; omega
  | succ j ih =>
   intro hj; obtain ⟨St, w, h01, hstep⟩ := ih (by omega); let k := n - j; have hk4 : 4 ≤ k := by omega
   have hkn : k ≤ n := by omega
   let Sk := St k le_rfl hkn; obtain ⟨vk, Sk1, D1, D2, Z, uL_c, uR_c, hvk_V, hV_eq, hC_sp, hC'_sp, huL_last, huR_head, hnb⟩ :=
    canonStep_down hk4 hmax hd_ne hd Sk
   have hSk01 : Sk.C[0]'(by have := Sk.hC_len; omega) = v0 ∧
    Sk.C[1]'(by have := Sk.hC_len; omega) = v1 := h01 k le_rfl hkn
   have hC_sp' : Sk.C = [v0, v1] ++ D1 ++ [vk] ++ D2 := by simpa only [hSk01.1, hSk01.2] using hC_sp
   have hC'_sp' : Sk1.C = [v0, v1] ++ D1 ++ Z ++ D2 := by simpa only [hSk01.1, hSk01.2] using hC'_sp
   have hSk1_01 : Sk1.C[0]'(by have := Sk1.hC_len; omega) = v0 ∧
    Sk1.C[1]'(by have := Sk1.hC_len; omega) = v1 := by simp [hC'_sp']
   let St' : ∀ m : ℕ, n - (j + 1) ≤ m → m ≤ n → CanonState T pos d m := fun m h1 h2 =>
    if hlow : m = k - 1 then hlow.symm ▸ Sk1 else St m (by omega) h2
   let w' : ∀ m : ℕ, n - (j + 1) ≤ m → m < n → Fin n := fun m h1 h2 =>
    if hlow : m = k - 1 then vk else w m (by omega) h2
   have hSt_eq_VC : ∀ (a b : ℕ) (ha1 : n - j ≤ a) (ha2 : a ≤ n) (hb1 : n - j ≤ b) (hb2 : b ≤ n),
    a = b → (St a ha1 ha2).V = (St b hb1 hb2).V ∧ (St a ha1 ha2).C = (St b hb1 hb2).C :=
    fun a b _ _ _ _ h => by subst h; exact ⟨rfl, rfl⟩
   refine ⟨St', w', ?_, ?_⟩
   · intro m h1 h2; dsimp only [St']
     split_ifs with hlow
     · subst hlow; exact hSk1_01
     · exact h01 m (by omega) h2
   · intro m h1 h2
     by_cases hlow : m = k - 1
     · subst hlow; have hSt_m : St' (k - 1) h1 (le_of_lt h2) = Sk1 := by simp [St']
       have hw_m : w' (k - 1) h1 h2 = vk := by simp [w']
       have hSt_cast : (St' (k - 1 + 1) (by omega) h2).V = Sk.V ∧
        (St' (k - 1 + 1) (by omega) h2).C = Sk.C := by
        dsimp only [St']; rw [dif_neg (by omega)]; exact hSt_eq_VC (k - 1 + 1) k (by omega) h2 le_rfl hkn (by omega)
       rw [hSt_m, hw_m, hSt_cast.1, hSt_cast.2]; refine ⟨hvk_V, hV_eq, ?_⟩
       have huR_head' : (D2 ++ [v0]).head (by simp) = uR_c := by simpa only [hSk01.1] using huR_head
       have hL_split : ∃ L : List (Fin n), [v0] ++ D2.reverse = L ++ [uR_c] := by
        have hrev : ([v0] ++ D2.reverse) = (D2 ++ [v0]).reverse := by simp
        rw [hrev]
        match hd2 : D2 ++ [v0] with
        | [] => simp at hd2
        | a :: rest =>
         have ha : a = uR_c := by simpa [hd2] using huR_head'
         subst ha; exact ⟨rest.reverse, by simp⟩
       have hR_split : ∃ R : List (Fin n), D1.reverse ++ [v1] = [uL_c] ++ R := by
        have hrev : (D1.reverse ++ [v1]) = ([v1] ++ D1).reverse := by simp
        rw [hrev]; have hne : ([v1] ++ D1) ≠ [] := by simp
        have hlast_eq : ([v1] ++ D1) = ([v1] ++ D1).dropLast ++ [([v1] ++ D1).getLast hne] :=
         (List.dropLast_append_getLast hne).symm
        rw [hlast_eq, List.reverse_append, List.reverse_singleton]; have huL' : ([v1] ++ D1).getLast hne = uL_c := by simpa only [hSk01.2] using huL_last
        rw [huL']; exact ⟨([v1] ++ D1).dropLast.reverse, rfl⟩
       rcases hL_split with ⟨L, hL⟩
       rcases hR_split with ⟨R, hR⟩
       refine ⟨L, Z.reverse, R, uR_c, uL_c, ?_, ?_, ?_⟩
       · have hdrop : Sk1.C.drop 2 = D1 ++ Z ++ D2 := by simp [hC'_sp']
         rw [hdrop, List.reverse_append, List.reverse_append]
         calc [v0] ++ (D2.reverse ++ (Z.reverse ++ D1.reverse)) ++ [v1]
          = ([v0] ++ D2.reverse) ++ Z.reverse ++ (D1.reverse ++ [v1]) := by simp [List.append_assoc]
          _ = (L ++ [uR_c]) ++ Z.reverse ++ ([uL_c] ++ R) := by rw [hL, hR]
          _ = L ++ [uR_c] ++ Z.reverse ++ [uL_c] ++ R := by simp [List.append_assoc]
       · have hdrop : Sk.C.drop 2 = D1 ++ [vk] ++ D2 := by simp [hC_sp']
         rw [hdrop, List.reverse_append, List.reverse_append]
         calc [v0] ++ (D2.reverse ++ ([vk].reverse ++ D1.reverse)) ++ [v1]
          = ([v0] ++ D2.reverse) ++ [vk] ++ (D1.reverse ++ [v1]) := by simp [List.append_assoc]
          _ = (L ++ [uR_c]) ++ [vk] ++ ([uL_c] ++ R) := by rw [hL, hR]
          _ = L ++ [uR_c, vk, uL_c] ++ R := by simp [List.append_assoc]
       · intro u hu hadj; have hmem := hnb u hu hadj; simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hmem ⊢; tauto
     · have hSt_m : St' m h1 (le_of_lt h2) = St m (by omega) (le_of_lt h2) := by dsimp only [St']; rw [dif_neg hlow]
       have hSt_m1 : St' (m + 1) (by omega) h2 = St (m + 1) (by omega) h2 := by dsimp only [St']; rw [dif_neg (by omega)]
       have hw_m : w' m h1 h2 = w m (by omega) h2 := by dsimp only [w']; rw [dif_neg hlow]
       rw [hSt_m, hSt_m1, hw_m]; exact hstep m (by omega) h2
 obtain ⟨St, w, h01, hstep⟩ := hchain (n - 3) le_rfl; let S3 := St 3 (by omega) hn; have hS3_Clen : S3.C.length = 3 := by
  have hle : S3.C.toFinset.card ≤ S3.V.card := Finset.card_le_card fun x hx => S3.hC_inV x (List.mem_toFinset.mp hx)
  rw [List.toFinset_card_of_nodup S3.hC_nd, S3.hV_card] at hle; have := S3.hC_len; omega
 let v2 := S3.C[2]'(by omega); have hS3_Ceq : S3.C = [v0, v1, v2] := by
  have h01_3 : S3.C[0]'(by have := S3.hC_len; omega) = v0 ∧
   S3.C[1]'(by have := S3.hC_len; omega) = v1 := h01 3 (by omega) hn
  match hC : S3.C with
  | [a, b, c] =>
   have ha : a = v0 := by simpa [hC] using h01_3.1
   have hb : b = v1 := by simpa [hC] using h01_3.2
   have hc : c = v2 := by simp [v2, hC]
   rw [ha, hb, hc]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hC] at hS3_Clen
 have hS3_Veq : S3.V = {v0, v1, v2} := by
  have hsub : ({v0, v1, v2} : VSet n) ⊆ S3.V := fun x hx => by
   apply S3.hC_inV x; rw [hS3_Ceq]; simpa using hx
  have hcard : ({v0, v1, v2} : VSet n).card = S3.V.card := by
   have hnd := S3.hC_nd; rw [hS3_Ceq] at hnd; have hto : S3.C.toFinset = {v0, v1, v2} := by rw [hS3_Ceq]; ext x; simp
   rw [← hto, List.toFinset_card_of_nodup S3.hC_nd, hS3_Clen, S3.hV_card]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
 let vf : Fin n → Fin n := fun i =>
  if h0 : i.val = 0 then v0
  else if h1 : i.val = 1 then v1
  else if h2 : i.val = 2 then v2
  else w i.val (by omega) i.isLt
 have hV_mem_iff : ∀ (m : ℕ) (h1 : 3 ≤ m) (h2 : m ≤ n) (u : Fin n),
  u ∈ (St m (by omega) h2).V ↔ ∃ i : Fin n, i.val < m ∧ vf i = u := by
  intro m h1 h2
  induction m with
  | zero => omega
  | succ m ih =>
   by_cases hm3 : m + 1 = 3
   · have hm2 : m = 2 := by omega
     subst hm2; intro u; change u ∈ S3.V ↔ _
     rw [hS3_Veq]; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
     · rintro (rfl | rfl | rfl)
       · exact ⟨⟨0, by omega⟩, by dsimp only; omega, by simp [vf]⟩
       · exact ⟨⟨1, by omega⟩, by dsimp only; omega, by simp [vf]⟩
       · exact ⟨⟨2, by omega⟩, by dsimp only; omega, by simp [vf]⟩
     · rintro ⟨⟨j, hj⟩, hj3, rfl⟩
       interval_cases j <;> simp [vf]
   · intro u; have hm3' : 3 ≤ m := by omega
     obtain ⟨hw_in, hV_er, _⟩ := hstep m (by omega) h2; have hV_ins : (St (m + 1) (by omega) h2).V = insert (w m (by omega) h2) (St m (by omega) (le_of_lt h2)).V := by
      rw [hV_er, Finset.insert_erase hw_in]
     rw [hV_ins, Finset.mem_insert, ih hm3' (le_of_lt h2)]; constructor
     · rintro (rfl | ⟨i, hi, rfl⟩)
       · exact ⟨⟨m, h2⟩, by dsimp only; omega, by simp [vf, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]⟩
       · exact ⟨i, by omega, rfl⟩
     · rintro ⟨i, hi, rfl⟩
       by_cases him : i.val = m
       · left; dsimp only [vf]
         rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; congr 1
       · right; exact ⟨i, by omega, rfl⟩
 have hvf_surj : Function.Surjective vf := fun u => by
  have hu : u ∈ (St n (by omega) le_rfl).V := by
   have hcard : (St n (by omega) le_rfl).V.card = Fintype.card (Fin n) := by rw [(St n _ _).hV_card, Fintype.card_fin]
   rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ u
  rcases (hV_mem_iff n hn le_rfl u).mp hu with ⟨i, _, hi⟩
  exact ⟨i, hi⟩
 have hvf_bij : Function.Bijective vf := ⟨Finite.injective_iff_surjective.mpr hvf_surj, hvf_surj⟩; let vEquiv : Fin n ≃ Fin n := Equiv.ofBijective vf hvf_bij; have hv_apply : ∀ i : Fin n, vEquiv i = vf i := fun _ => rfl
 let P : (k : ℕ) → 2 ≤ k → k ≤ n → List (Fin n) := fun k hk1 hk2 =>
  if h2 : k = 2 then [v0, v1]
  else [v0] ++ ((St k (by omega) hk2).C.drop 2).reverse ++ [v1]
 have hP_two : P 2 le_rfl (by omega) = [vEquiv ⟨0, by omega⟩, vEquiv ⟨1, by omega⟩] := by
  simp [P, hv_apply, vf]
 have hP_nodup : ∀ k hk1 hk2, (P k hk1 hk2).Nodup := by
  intro k hk1 hk2; dsimp only [P]
  split_ifs with h2
  · have hnd := S3.hC_nd; rw [hS3_Ceq] at hnd; have h01_ne : v0 ≠ v1 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
    simp [h01_ne]
  · have h01_k := h01 k (by omega) hk2; have hC_k : (St k (by omega) hk2).C = [v0, v1] ++ (St k (by omega) hk2).C.drop 2 := by
     have hlen := (St k (by omega) hk2).hC_len
     match hC : (St k (by omega) hk2).C with
     | a :: b :: rest =>
      have ha : a = v0 := by simpa [hC] using h01_k.1
      have hb : b = v1 := by simpa [hC] using h01_k.2
      simp [ha, hb]
     | [] | [_] => simp [hC] at hlen
    have hnd := (St k (by omega) hk2).hC_nd; rw [hC_k] at hnd; have hperm : ([v0] ++ ((St k (by omega) hk2).C.drop 2).reverse ++ [v1]).Perm
     ([v0, v1] ++ (St k (by omega) hk2).C.drop 2) := by
     have h1 : ([v0] ++ ((St k (by omega) hk2).C.drop 2).reverse ++ [v1]).Perm
      ([v0, v1] ++ ((St k (by omega) hk2).C.drop 2).reverse) := by
      simp
     exact h1.trans (List.Perm.append_left [v0, v1] (List.reverse_perm _))
    exact hperm.nodup_iff.mpr hnd
 have hP_idx_lt : ∀ k hk1 hk2 u, u ∈ P k hk1 hk2 → (vEquiv.symm u).val < k := by
  intro k hk1 hk2 u hu; dsimp only [P] at hu
  split_ifs at hu with h2
  · subst h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl
    · have : vEquiv.symm v0 = ⟨0, by omega⟩ := vEquiv.symm_apply_eq.mpr (by simp [hv_apply, vf]); rw [this]; dsimp only; omega
    · have : vEquiv.symm v1 = ⟨1, by omega⟩ := vEquiv.symm_apply_eq.mpr (by simp [hv_apply, vf]); rw [this]; dsimp only; omega
  · have hu_C : u ∈ (St k (by omega) hk2).C := by
     have h01_k := h01 k (by omega) hk2; simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hu; rcases hu with (rfl | hdrop) | rfl
     · rw [← h01_k.1]; exact List.getElem_mem _
     · exact List.mem_of_mem_drop hdrop
     · rw [← h01_k.2]; exact List.getElem_mem _
    have hu_V : u ∈ (St k (by omega) hk2).V := (St k (by omega) hk2).hC_inV u hu_C; rcases (hV_mem_iff k (by omega) hk2 u).mp hu_V with ⟨i, hi, hiu⟩
    have : vEquiv.symm u = i := vEquiv.symm_apply_eq.mpr hiu.symm; rw [this]; exact hi
 refine ⟨⟨hn, vEquiv, P, hP_two, hP_nodup, hP_idx_lt, ?_⟩⟩
 intro k hk1 hk2
 by_cases h2 : k = 2
 · subst h2; refine ⟨[], [], [], v0, v1, ?_, ?_, ?_⟩
   · simp [P]
   · dsimp only [P]; rw [dif_neg (by omega)]; have h3 : (St 3 (by omega) hk2).C = [v0, v1, v2] := hS3_Ceq; have hv2_eq : vEquiv ⟨2, hk2⟩ = v2 := by simp [hv_apply, vf]
     simp [h3, hv2_eq]
   · intro u hu _; rcases (by omega : (vEquiv.symm u).val = 0 ∨ (vEquiv.symm u).val = 1) with h0 | h1
     · have : u = v0 := by
        rw [← vEquiv.apply_symm_apply u, show vEquiv.symm u = ⟨0, by omega⟩ from Fin.ext h0]; simp [hv_apply, vf]
       simp [this]
     · have : u = v1 := by
        rw [← vEquiv.apply_symm_apply u, show vEquiv.symm u = ⟨1, by omega⟩ from Fin.ext h1]; simp [hv_apply, vf]
       simp [this]
 · obtain ⟨_, _, L, M, R, uL, uR, hPk, hPk1, hnb⟩ := hstep k (by omega) hk2; have hvk_eq : vEquiv ⟨k, hk2⟩ = w k (by omega) hk2 := by
    simp [hv_apply, vf, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
   refine ⟨L, M, R, uL, uR, ?_, ?_, ?_⟩
   · dsimp only [P]; rw [dif_neg h2]; exact hPk
   · dsimp only [P]; rw [dif_neg (by omega), hvk_eq]; exact hPk1
   · intro u hu hadj; have hu_V : u ∈ (St k (by omega) (le_of_lt hk2)).V :=
      (hV_mem_iff k (by omega) (le_of_lt hk2) u).mpr ⟨vEquiv.symm u, hu, vEquiv.apply_symm_apply u⟩
     rw [hvk_eq] at hadj; exact hnb u hu_V hadj
end UniversalPointSets
theorem OMA.solution :
 type_of% @OMA.S_wp_universal_point_sets_of_subquadratic_size_for_planar_graphs.main := by
 refine ⟨UniversalPointSets.univBound, UniversalPointSets.univBound_isLittleO, fun n => ?_⟩
 by_cases hn3 : 3 ≤ n
 · refine ⟨UniversalPointSets.univPoints n, UniversalPointSets.univPoints_card_le n, fun G ⟨pos0, hdraw0⟩ => ?_⟩
   obtain ⟨pos1, hdraw1, hgp1⟩ := UniversalPointSets.exists_general_position_drawing hdraw0; obtain ⟨T, hGT, hmax⟩ := UniversalPointSets.exists_maximal_triangulation hdraw1 hgp1
   obtain ⟨co⟩ := UniversalPointSets.exists_canonicalOrder hn3 hmax; obtain ⟨pos2, hdraw2, hmem2⟩ := UniversalPointSets.exists_drawing_of_canonicalOrder co
   exact ⟨pos2, ⟨hdraw2.1, fun u v x y huv hxy hne => hdraw2.2 u v x y (hGT huv) (hGT hxy) hne⟩, hmem2⟩
 ·
  let P0 : Finset (EuclideanSpace ℝ (Fin 2)) :=
   {UniversalPointSets.mkPt 0 0, UniversalPointSets.mkPt 1 0, UniversalPointSets.mkPt 0 1}
  have hP0_card : P0.card ≤ UniversalPointSets.univBound n := by
   have h3 : P0.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
   exact h3.trans (le_max_left 3 _)
  refine ⟨P0, hP0_card, fun G _ => ?_⟩
  let pos : Fin n → EuclideanSpace ℝ (Fin 2) := fun v =>
   if v.val = 0 then UniversalPointSets.mkPt 0 0 else UniversalPointSets.mkPt 1 0
  have hinj : Function.Injective pos := fun a b hab => by
   have ha : a.val < 3 := by omega
   have hb : b.val < 3 := by omega
   have hne_pt : UniversalPointSets.mkPt 0 0 ≠ UniversalPointSets.mkPt 1 0 := fun h => by
    have := congrArg UniversalPointSets.ptX h; simp [UniversalPointSets.ptX_mkPt] at this
   dsimp only [pos] at hab
   ext
   split_ifs at hab with h1 h2 h2
   · omega
   · exact absurd hab hne_pt
   · exact absurd hab.symm hne_pt
   · omega
  refine ⟨pos, ⟨hinj, fun u v x y huv hxy hne => ?_⟩, fun v => ?_⟩
  ·
   exfalso; apply hne
   have huv_ne := G.ne_of_adj huv; have hxy_ne := G.ne_of_adj hxy; have : n ≤ 2 := by omega
   have hfin : ∀ a b : Fin n, a ≠ b → s(a, b) = s(⟨0, by omega⟩, ⟨1, by omega⟩) := fun a b hab => by
    rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1 <;>
     rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
    · exact absurd (Fin.ext (by omega)) hab
    · congr 1 <;> exact Fin.ext (by omega)
    · rw [Sym2.eq_swap]; congr 1 <;> exact Fin.ext (by omega)
    · exact absurd (Fin.ext (by omega)) hab
   rw [hfin u v huv_ne, hfin x y hxy_ne]
  · dsimp only [pos]; split_ifs <;> simp [P0]
