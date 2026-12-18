import OMAStatements.S_mo_380902

open scoped Matrix
open Matrix Finset Filter
open OMA.S_mo_380902

namespace OMA.Geodesic380902

private abbrev Walk {V : Type} (R : V → V → Prop) (k : ℕ) (a b : V) :=
  { w : Fin (k+1) → V // w 0 = a ∧ w (Fin.last k) = b ∧
    ∀ i : Fin k, R (w i.castSucc) (w i.succ) }

private def adjacency {V : Type} (R : V → V → Prop) [DecidableRel R] :
    Matrix V V ℕ := fun a b => if R a b then 1 else 0

private def walkStep {V : Type} (R : V → V → Prop) (k : ℕ) (a b : V) :
    Walk R (k+1) a b ≃ Σ v : {v : V // R a v}, Walk R k v b where
  toFun w :=
    ⟨⟨w.val (Fin.succ 0), by
        have h := w.property.2.2 (0 : Fin (k+1))
        simpa [w.property.1] using h⟩,
      ⟨Fin.tail w.val, by
        refine ⟨rfl, ?_, ?_⟩
        · exact w.property.2.1
        · intro i
          exact w.property.2.2 i.succ⟩⟩
  invFun v :=
    ⟨Fin.cons a v.2.val, by
      refine ⟨Fin.cons_zero _ _, ?_, ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ]
        exact v.2.property.2.1
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change R a (v.2.val 0)
          rw [v.2.property.1]
          exact v.1.property
        · exact v.2.property.2.2 j⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact w.property.1.symm
    · rfl
  right_inv := by
    rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    have h₀ : w 0 = v := hw.1
    subst v
    congr 1
    all_goals
      first
      | rfl
      | apply Subtype.ext; simp

private theorem walk_count {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (k : ℕ) (a b : V) :
    (adjacency R ^ k) a b = Nat.card (Walk R k a b) := by
  classical
  induction k generalizing a b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst b
      let : Unique (Walk R 0 a a) := ⟨⟨fun _ => a, rfl, rfl, Fin.elim0⟩,
        fun w => Subtype.ext (funext fun i => by have hi : i = 0 := Fin.ext (by omega); rw [hi]; exact w.property.1)⟩
      simp [Nat.card_unique]
    · have : IsEmpty (Walk R 0 a b) := ⟨fun w => hab (w.property.1.symm.trans w.property.2.1)⟩
      simp [hab]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Nat.card_congr (walkStep R k a b), Nat.card_sigma]
    simp only [adjacency, ite_mul, one_mul, zero_mul] 
    rw [← sum_filter]
    simp_rw [ih]
    exact Finset.sum_subtype _ (by simp) _

private abbrev Arc {n : ℕ} (G : SimpleGraph (Fin n)) :=
  { e : Fin n × Fin n // G.Adj e.1 e.2 }

private def step {n : ℕ} {G : SimpleGraph (Fin n)} (a b : Arc G) : Prop :=
  a.val.2 = b.val.1 ∧ a.val.1 ≠ b.val.2

private instance decStep {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel (@step n G) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private abbrev ArcCycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :=
  Σ a : Arc G, Walk (@step n G) (2*k) a a

private def arcAt {n k : ℕ} {G : SimpleGraph (Fin n)} (p : ArcCycle G k)
    (i : ℕ) (hi : i < 2*k) : Arc G :=
  p.2.val (Fin.castSucc ⟨i,hi⟩)

private theorem cycle_step {n k : ℕ} {G : SimpleGraph (Fin n)} (p : ArcCycle G k)
    (i : ℕ) (hi : i < 2*k) :
    step (arcAt p i hi) (arcAt p ((i+1)%(2*k)) (Nat.mod_lt _ (by omega))) := by
  have hh := p.2.property.2.2 ⟨i,hi⟩
  unfold arcAt
  by_cases hn : i+1 < 2*k
  · have he : Fin.castSucc (⟨(i+1)%(2*k), Nat.mod_lt _ (by omega)⟩ : Fin (2*k)) =
        (⟨i,hi⟩ : Fin (2*k)).succ := Fin.ext (Nat.mod_eq_of_lt hn)
    rw [he]
    exact hh
  · have he : i+1 = 2*k := by omega
    have hz : (i+1)%(2*k) = 0 := by rw [he, Nat.mod_self]
    have hlast : (⟨i,hi⟩ : Fin (2*k)).succ = Fin.last (2*k) := Fin.ext he
    rw [hlast, p.2.property.2.1] at hh
    have hfirst : Fin.castSucc (⟨(i+1)%(2*k), Nat.mod_lt _ (by omega)⟩ : Fin (2*k)) = 0 := Fin.ext hz
    rw [hfirst, p.2.property.1]
    exact hh

private def geodesicMap {n k : ℕ} {G : SimpleGraph (Fin n)} (p : ArcCycle G k) :
    ClosedGeodesic G k :=
  ⟨fun i => (arcAt p i i.isLt).val.1, by
    constructor
    · intro i hi
      have hh := (cycle_step p i hi).1
      change G.Adj (arcAt p i hi).val.1 (arcAt p ((i+1)%(2*k)) _).val.1
      rw [← hh]
      exact (arcAt p i hi).property
    · intro i hi
      have hnext : (i+1)%(2*k) < 2*k := Nat.mod_lt _ (by omega)
      have hh := (cycle_step p i hi).2
      have hh' := (cycle_step p ((i+1)%(2*k)) hnext).1
      have hmod : ((i+1)%(2*k)+1)%(2*k) = (i+2)%(2*k) := Nat.mod_add_mod ..
      have hv : Fin.castSucc
          (⟨((i+1)%(2*k)+1)%(2*k), Nat.mod_lt _ (by omega)⟩ : Fin (2*k)) =
          Fin.castSucc (⟨(i+2)%(2*k), Nat.mod_lt _ (by omega)⟩ : Fin (2*k)) := Fin.ext hmod
      unfold arcAt at hh'
      rw [hv] at hh'
      change (arcAt p i hi).val.1 ≠ (p.2.val (Fin.castSucc ⟨(i+2)%(2*k), _⟩)).val.1
      rw [← hh']
      exact hh⟩

private theorem geodesicMap_injective {n k : ℕ} {G : SimpleGraph (Fin n)} (hk : 0 < k) :
    Function.Injective (@geodesicMap n k G) := by
  intro p q h
  have hpq (i : Fin (2*k)) : arcAt p i i.isLt = arcAt q i i.isLt := by
    have hval (j : Fin (2*k)) :
        (arcAt p j j.isLt).val.1 = (arcAt q j j.isLt).val.1 :=
      congrFun (congrArg Subtype.val h) j
    apply Subtype.ext
    apply Prod.ext (hval i)
    rw [(cycle_step p i i.isLt).1, (cycle_step q i i.isLt).1]
    exact hval ⟨((i : ℕ)+1)%(2*k), Nat.mod_lt _ (by omega)⟩
  have hstart : p.1 = q.1 := by
    have hh := hpq ⟨0, by omega⟩
    change p.2.val 0 = q.2.val 0 at hh
    rwa [p.2.property.1, q.2.property.1] at hh
  rcases p with ⟨a,p⟩
  rcases q with ⟨b,q⟩
  dsimp only at hstart
  subst b
  congr 1
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact p.property.2.1.trans q.property.2.1.symm
  · exact hpq j

private theorem arc_trace_bound {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 0 < k) :
    (adjacency (@step n G) ^ (2*k)).trace ≤ Nat.card (ClosedGeodesic G k) := by
  classical
  change (∑ a : Arc G, (adjacency (@step n G)^(2*k)) a a) ≤ _
  simp_rw [walk_count]
  rw [← Nat.card_sigma]
  exact Nat.card_le_card_of_injective geodesicMap (geodesicMap_injective hk)

private noncomputable def realMatrix {V : Type} (A : Matrix V V ℕ) : Matrix V V ℝ :=
  A.map (Nat.castRingHom ℝ)

private theorem realMatrix_pow {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (k : ℕ) (i j : V) :
    (realMatrix A ^ k) i j = ((A ^ k) i j : ℝ) := by
  change (((Nat.castRingHom ℝ).mapMatrix A)^k) i j =
    (((Nat.castRingHom ℝ).mapMatrix (A^k)) i j)
  rw [map_pow]

private theorem path_product_le {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (k r : ℕ) (i j l : V) :
    (A^k) i j * (A^r) j l ≤ (A^(k+r)) i l := by
  rw [pow_add, Matrix.mul_apply]
  exact single_le_sum (f := fun m => (A^k) i m * (A^r) m l) (fun _ _ => Nat.zero_le _) (mem_univ j)

private def Reaches {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (i j : V) : Prop :=
  ∃ k : ℕ, 0 < (A^k) i j

private theorem reaches_self {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (i : V) : Reaches A i i := ⟨0, by simp⟩

private theorem reaches_trans {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℕ} {i j l : V} (h₁ : Reaches A i j) (h₂ : Reaches A j l) :
    Reaches A i l := by
  obtain ⟨k,hk⟩ := h₁
  obtain ⟨r,hr⟩ := h₂
  exact ⟨k+r, (Nat.mul_pos hk hr).trans_le (path_product_le A k r i j l)⟩

private theorem return_factor {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (γ : ℝ) (hγ : 0 < γ) (k₀ : ℕ)
    (ht : ∀ k ≥ k₀, ((A^(2*k)).trace : ℝ) ≤ γ^(2*k))
    (i j : V) (r : ℕ) (hr : 0 < (A^r) j i) (k : ℕ) (hk : k₀ ≤ k) :
    ((A^k) i j : ℝ) ≤ γ^k * γ^r := by
  have hb : (A^k) i j ≤ (A^(k+r)) i i :=
    (Nat.le_mul_of_pos_right _ hr).trans (path_product_le A k r i j i)
  have hc : ((A^(k+r)) i i)^2 ≤ (A^(2*(k+r))).trace := by
    have hh := path_product_le A (k+r) (k+r) i i i
    rw [← two_mul, ← pow_two] at hh
    exact hh.trans (single_le_sum (f := fun j => (A^(2*(k+r))) j j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hs : ((A^k) i j)^2 ≤ (A^(2*(k+r))).trace := (Nat.pow_le_pow_left hb 2).trans hc
  have hs' : (((A^k) i j : ℝ))^2 ≤ ((A^(2*(k+r))).trace : ℝ) := by exact_mod_cast hs
  rw [← pow_add]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ _ := hs'
    _ ≤ γ^(2*(k+r)) := ht (k+r) (by omega)
    _ = _ := by rw [Nat.mul_comm, pow_mul]

private theorem powers_dominate {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (t : ℝ) (ht : 0 < t) (w : V → ℝ)
    (h : ∀ i, t*w i ≤ (realMatrix A *ᵥ w) i) (k : ℕ) (i : V) :
    t^k * w i ≤ (realMatrix A ^ k *ᵥ w) i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ (realMatrix A), ← Matrix.mulVec_mulVec]
    calc
      _ = t * (t^k * w i) := by ring
      _ ≤ t * (realMatrix A ^ k *ᵥ w) i := mul_le_mul_of_nonneg_left (ih i) ht.le
      _ ≤ _ := by
        have hscale : t * (realMatrix A ^ k *ᵥ w) i =
            ∑ j : V, (realMatrix A ^ k) i j * (t*w j) := by
          simp only [Matrix.mulVec, dotProduct, mul_sum]
          apply sum_congr rfl
          intro j _
          ring
        rw [hscale]
        change _ ≤ ∑ j : V, (realMatrix A ^ k) i j * (realMatrix A *ᵥ w) j
        exact sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (h j) (by rw [realMatrix_pow]; positivity))

/- A nonzero nonnegative subeigenvector forces growth of the even traces. -/
set_option maxHeartbeats 450000 in
private theorem even_trace_controls {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (γ : ℝ) (hγ : 0 < γ) (k₀ : ℕ)
    (ht : ∀ k ≥ k₀, ((A^(2*k)).trace : ℝ) ≤ γ^(2*k))
    (c : ℝ) (hc : 0 < c) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    (hdom : ∀ i, c*w i ≤ (realMatrix A *ᵥ w) i) : c ≤ γ := by
  classical
  by_contra! hcg
  let S (i : V) := univ.filter (fun j : V => 0 < w j ∧ Reaches A i j)
  let candidates := univ.filter (fun i : V => 0 < w i)
  have hnon : candidates.Nonempty := by
    obtain ⟨i,hi⟩ := hpos
    exact ⟨i, by simpa [candidates]⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image candidates (fun i => (S i).card) hnon
  have hwi : 0 < w i := (mem_filter.mp hi).2
  have hreturn (j : V) (hj : j ∈ S i) : Reaches A j i := by
    have hji := (mem_filter.mp hj).2
    have hsub : S j ⊆ S i := by
      intro q hq
      have hh := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨mem_univ _, hh.1, reaches_trans hji.2 hh.2⟩
    have hcard : (S i).card ≤ (S j).card :=
      hmin j (mem_filter.mpr ⟨mem_univ _, hji.1⟩)
    have hEq : S j = S i := eq_of_subset_of_card_le hsub hcard
    have hiS : i ∈ S i := mem_filter.mpr ⟨mem_univ _, hwi, reaches_self A i⟩
    rw [← hEq] at hiS
    exact (mem_filter.mp hiS).2.2
  have hex (j : V) : ∃ r : ℕ, j ∈ S i → 0 < (A^r) j i := by
    by_cases hj : j ∈ S i
    · obtain ⟨r,hr⟩ := hreturn j hj
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose r hr using hex
  let C := ∑ j : V, γ^(r j) * w j
  have hupper (k : ℕ) (hk : k₀ ≤ k) : (realMatrix A ^ k *ᵥ w) i ≤ γ^k * C := by
    simp only [Matrix.mulVec, dotProduct, C, mul_sum]
    apply sum_le_sum
    intro j _
    rw [realMatrix_pow, ← mul_assoc]
    by_cases hj : j ∈ S i
    · exact mul_le_mul_of_nonneg_right (return_factor A γ hγ k₀ ht i j (r j) (hr j hj) k hk) (hw j)
    · have hzero : (A^k) i j = 0 ∨ w j = 0 := by
        by_contra! h
        exact hj (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hw j) h.2.symm,
          k, Nat.pos_of_ne_zero h.1⟩)
      rcases hzero with h | h
      · simp only [h, Nat.cast_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (pow_nonneg hγ.le _) (pow_nonneg hγ.le _)) (hw j)
      · rw [h, mul_zero, mul_zero]
  have hratio : 1 < c / γ := (lt_div_iff₀ hγ).mpr (by simpa using hcg)
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_gt_atTop (C/w i))
  let l := max k k₀
  have hl : C/w i < (c/γ)^l := hk l (le_max_left _ _)
  rw [div_pow, div_lt_div_iff₀ hwi (pow_pos hγ _)] at hl
  have hu := (powers_dominate A c hc w hdom l i).trans (hupper l (le_max_right _ _))
  linarith

private def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => G.Adj i j)

private theorem mem_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : j ∈ neighbors G i ↔ G.Adj i j := by simp [neighbors]

private theorem arc_row {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Arc G) (f : Fin n → ℝ) :
    (realMatrix (adjacency (@step n G)) *ᵥ (fun b => f b.val.2)) e =
      ∑ j ∈ (neighbors G e.val.2).erase e.val.1, f j := by
  classical
  have he (b : Arc G) : realMatrix (adjacency (@step n G)) e b =
      if step e b then (1 : ℝ) else 0 := by
    by_cases h : step e b <;> simp [realMatrix, adjacency, h]
  simp only [Matrix.mulVec, dotProduct, he, ite_mul, one_mul, zero_mul, ← sum_filter]
  symm
  let mapArc (j : Fin n) (hj : j ∈ (neighbors G e.val.2).erase e.val.1) : Arc G :=
    ⟨(e.val.2,j), (mem_neighbors G _ _).mp (mem_of_mem_erase hj)⟩
  refine sum_bij mapArc ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, rfl, (ne_of_mem_erase hj).symm⟩
  · intro j _ l _ h
    exact congrArg (fun b : Arc G => b.val.2) h
  · intro b hb
    have hh := (mem_filter.mp hb).2
    have hadj : G.Adj e.val.2 b.val.2 := hh.1 ▸ b.property
    have hj : b.val.2 ∈ (neighbors G e.val.2).erase e.val.1 :=
      mem_erase.mpr ⟨hh.2.symm,(mem_neighbors G _ _).mpr hadj⟩
    exact ⟨b.val.2, hj, Subtype.ext (Prod.ext hh.1 rfl)⟩
  · intro j _
    rfl

private theorem abs_eigen_comparison {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : ℝ) (v : Fin n → ℝ) (hv : (G.adjMatrix ℝ) *ᵥ v = μ • v) (j : Fin n) :
    |μ| * |v j| ≤ ∑ z ∈ neighbors G j, |v z| := by
  have hh := congrFun hv j
  change (∑ z : Fin n, (G.adjMatrix ℝ) j z * v z) = μ * v j at hh
  calc
    _ = |∑ z : Fin n, (G.adjMatrix ℝ) j z * v z| := by rw [hh, abs_mul]
    _ ≤ ∑ z : Fin n, |(G.adjMatrix ℝ) j z * v z| := abs_sum_le_sum_abs _ _
    _ = _ := by
      simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, apply_ite abs, abs_zero,
        neighbors, sum_filter]

private noncomputable def edgeWeight {n : ℕ} {G : SimpleGraph (Fin n)}
    (r : ℝ) (v : Fin n → ℝ) (e : Arc G) : ℝ :=
  max 0 (r*|v e.val.2| - |v e.val.1|)

private theorem edgeWeight_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ r : ℝ) (hμ : 0 < |μ|) (hr : 1 < r) (v : Fin n → ℝ)
    (hv : v ≠ 0) (hEig : (G.adjMatrix ℝ) *ᵥ v = μ • v) :
    ∃ e : Arc G, 0 < edgeWeight r v e := by
  classical
  have hn : ∃ j : Fin n, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin n)) (fun k => |v k|)
    ⟨i,mem_univ i⟩
  have hpos : 0 < |v j| := (abs_pos.mpr hi).trans_le (hj i (mem_univ _))
  have hnei : (neighbors G j).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have hh := abs_eigen_comparison G μ v hEig j
    rw [hn, sum_empty] at hh
    exact (not_le_of_gt (mul_pos hμ hpos)) hh
  obtain ⟨k,hk⟩ := hnei
  let e : Arc G := ⟨(k,j),G.adj_symm ((mem_neighbors G _ _).mp hk)⟩
  refine ⟨e, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
  change 0 < r*|v j| - |v k|
  have h := hj k (mem_univ _)
  have hh := mul_lt_mul_of_pos_right hr hpos
  linarith

set_option maxHeartbeats 500000 in
private theorem edgeWeight_dominates {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hD : ∀ i, (neighbors G i).card ≤ D)
    (μ r : ℝ) (hr : 0 < r) (hroot : r^2 + ((D : ℝ)-1) ≤ r*|μ|)
    (v : Fin n → ℝ) (hv : (G.adjMatrix ℝ) *ᵥ v = μ • v) (e : Arc G) :
    r * edgeWeight r v e ≤ (realMatrix (adjacency (@step n G)) *ᵥ edgeWeight r v) e := by
  classical
  let i := e.val.1
  let j := e.val.2
  let S := (neighbors G j).erase i
  have hi : i ∈ neighbors G j := (mem_neighbors G _ _).mpr (G.adj_symm e.property)
  have hcard : (S.card : ℝ) ≤ (D : ℝ)-1 := by
    have hc : S.card + 1 = (neighbors G j).card := card_erase_add_one hi
    have hd : (S.card : ℝ)+1 ≤ (D : ℝ) := by
      have hh : S.card + 1 ≤ D := hc.trans_le (hD j)
      exact_mod_cast hh
    linarith
  have hsum : (∑ z ∈ S, |v z|) + |v i| = ∑ z ∈ neighbors G j, |v z| :=
    sum_erase_add _ _ hi
  have hrow :
      (realMatrix (adjacency (@step n G)) *ᵥ edgeWeight r v) e =
        ∑ z ∈ S, max 0 (r*|v z| - |v j|) := by
    change (realMatrix (adjacency (@step n G)) *ᵥ
      (fun b : Arc G => max 0 (r*|v b.val.2| - |v b.val.1|))) e = _
    have hb (b : Arc G) (hb : step e b) : b.val.1 = j := hb.1.symm
    calc
      _ = (realMatrix (adjacency (@step n G)) *ᵥ
          (fun b : Arc G => max 0 (r*|v b.val.2| - |v j|))) e := by
        apply sum_congr rfl
        intro b _
        change realMatrix (adjacency (@step n G)) e b *
          max 0 (r*|v b.val.2| - |v b.val.1|) =
          realMatrix (adjacency (@step n G)) e b * max 0 (r*|v b.val.2| - |v j|)
        by_cases h : step e b
        · rw [hb b h]
        · have hz : realMatrix (adjacency (@step n G)) e b = 0 := by simp [realMatrix, adjacency, h]
          rw [hz, zero_mul, zero_mul]
      _ = _ := arc_row G e (fun z => max 0 (r*|v z| - |v j|))
  rw [hrow, edgeWeight, mul_max_of_nonneg 0 _ hr.le, mul_zero, max_le_iff]
  constructor
  · exact sum_nonneg (fun _ _ => le_max_left _ _)
  · calc
      r * (r*|v j| - |v i|) ≤ ∑ z ∈ S, (r*|v z| - |v j|) := by
        have hμ := abs_eigen_comparison G μ v hv j
        rw [← hsum] at hμ
        have hlo := mul_le_mul_of_nonneg_left hμ hr.le
        have hc := mul_le_mul_of_nonneg_right hcard (abs_nonneg (v j))
        have hrt := mul_le_mul_of_nonneg_right hroot (abs_nonneg (v j))
        rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        nlinarith
      _ ≤ _ := sum_le_sum (fun _ _ => le_max_right _ _)

end OMA.Geodesic380902

open OMA.Geodesic380902

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_380902.main := by
  classical
  intro n D hD G _ hdegrees γ hγ hgeo μ v hv hEig
  obtain ⟨k₀,hgeo⟩ := hgeo
  let d : ℝ := (D : ℝ)-1
  have hd : 1 ≤ d := by
    have hD' : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    dsimp [d]
    linarith
  let b := max γ (Real.sqrt d)
  have hsq : (Real.sqrt d)^2 = d := Real.sq_sqrt (by linarith)
  have hb₁ : 1 ≤ b := by
    have hh : 1 ≤ Real.sqrt d := by nlinarith [Real.sqrt_nonneg d]
    exact hh.trans (le_max_right _ _)
  have hbpos : 0 < b := by linarith
  have htarget : b+d/b = if Real.sqrt d ≤ γ then γ + d/γ else 2*Real.sqrt d := by
    dsimp only [b]
    split_ifs with h
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h)]
      have hp : Real.sqrt d ≠ 0 := by
        intro hn
        rw [hn, zero_pow (by decide : (2:ℕ) ≠ 0)] at hsq
        linarith
      have hdiv : d / Real.sqrt d = Real.sqrt d := (div_eq_iff hp).mpr (by nlinarith only [hsq])
      rw [hdiv]
      ring
  change |μ| ≤ if Real.sqrt d ≤ γ then γ + d/γ else 2*Real.sqrt d
  rw [← htarget]
  by_contra! hμ
  let r := b + (|μ| - (b+d/b))/2
  have hbr : b < r := by dsimp [r]; linarith
  have hr₁ : 1 < r := hb₁.trans_lt hbr
  have hrγ : γ < r := (le_max_left γ (Real.sqrt d)).trans_lt hbr
  have hrpos : 0 < r := by linarith
  have hdiv : d/r ≤ d/b := div_le_div_of_nonneg_left (by linarith) hbpos hbr.le
  have hrμ : r + d/r < |μ| := by dsimp only [r] at *; linarith
  have hroot : r^2 + d ≤ r*|μ| := by
    have h := mul_lt_mul_of_pos_right hrμ hrpos
    rw [add_mul, div_mul_cancel₀ _ hrpos.ne'] at h
    nlinarith
  let w := edgeWeight (G := G) r v
  have hpos : ∃ e, 0 < w e := edgeWeight_pos G μ r (by
    have hh := div_nonneg (show 0 ≤ d by linarith) hrpos.le
    linarith) hr₁ v hv hEig
  have hw (e : Arc G) : 0 ≤ w e := le_max_left _ _
  have hdom := edgeWeight_dominates G hdegrees μ r hrpos hroot v hEig
  let A := adjacency (@step n G)
  have ht (k : ℕ) (hk : max k₀ 1 ≤ k) : ((A^(2*k)).trace : ℝ) ≤ γ^(2*k) := by
    have hh : ((A^(2*k)).trace : ℝ) ≤ (Nat.card (ClosedGeodesic G k) : ℝ) := by
      exact_mod_cast arc_trace_bound G (by omega : 0 < k)
    exact hh.trans (hgeo k (by omega))
  exact (not_le_of_gt hrγ) (even_trace_controls A γ hγ (max k₀ 1) ht r hrpos w hw hpos hdom)
