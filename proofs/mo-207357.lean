import OMAStatements.S_mo_207357

-- Problem: Euclidean minimum spanning trees intersecting each unit square
-- Upstream: formal-conjectures statements/mo-207357.lean:0 (declaration OMA.S_mo_207357.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)
-- Disproof at k = 7: lattice points on the diagonals 4(y - x) = 7m (spacing 1/4 along each
-- diagonal) meet every closed unit square, and their MST is shorter than the claimed value.

namespace OMA.S_mo_207357.Disproof

open SimpleGraph OMA.S_mo_207357

abbrev V := Fin 517 × Fin 74

noncomputable def pt (v : V) : ℝ × ℝ :=
  (((v.1.val : ℕ) : ℝ) / 4, ((7 * v.2.val + v.1.val % 7 : ℕ) : ℝ) / 4)

def par (v : V) : V :=
  if h : v.1.val = 0 then (v.1, ⟨v.2.val - 1, by omega⟩)
  else (⟨v.1.val - 1, by omega⟩,
    ⟨if v.1.val % 7 = 0 ∧ 0 < v.2.val then v.2.val - 1 else v.2.val, by split_ifs <;> omega⟩)

def H : SimpleGraph V := SimpleGraph.fromRel (fun u v => v = par u)

lemma H_adj (u v : V) : H.Adj u v ↔ u ≠ v ∧ (v = par u ∨ u = par v) :=
  fromRel_adj _ _ _

lemma pt_inj : Function.Injective pt := by
  intro u v h
  simp only [pt, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (u.1.val : ℝ) = v.1.val := by linarith
  have e2 : ((7 * u.2.val + u.1.val % 7 : ℕ) : ℝ) = ((7 * v.2.val + v.1.val % 7 : ℕ) : ℝ) := by
    linarith
  have f1 : u.1.val = v.1.val := by exact_mod_cast e1
  have f2 : 7 * u.2.val + u.1.val % 7 = 7 * v.2.val + v.1.val % 7 := by exact_mod_cast e2
  have g2 : u.2.val = v.2.val := by omega
  exact Prod.ext (Fin.ext f1) (Fin.ext g2)

lemma reach : ∀ n : ℕ, ∀ v : V, v.1.val + v.2.val = n → H.Reachable v (0, 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    by_cases h0 : v.1.val = 0 ∧ v.2.val = 0
    · have : v = (0, 0) := Prod.ext (Fin.ext h0.1) (Fin.ext h0.2)
      rw [this]
    · have hlt : (par v).1.val + (par v).2.val < n := by
        unfold par
        split_ifs with h1 h2 <;> simp <;> omega
      have hne : v ≠ par v := by
        intro he
        have h' : v.1.val + v.2.val = (par v).1.val + (par v).2.val :=
          congrArg (fun w : V => w.1.val + w.2.val) he
        omega
      have hadj : H.Adj v (par v) := by
        exact (H_adj _ _).2 ⟨hne, Or.inl rfl⟩
      exact (Adj.reachable hadj).trans (ih _ hlt _ rfl)

lemma H_conn : H.Connected := by
  have : Nonempty V := ⟨(0, 0)⟩
  refine Connected.mk ?_
  intro u v
  exact (reach _ u rfl).trans (reach _ v rfl).symm

noncomputable def w (v : V) : ℝ := edgeLength pt s(v, par v)

lemma edgeLength_nonneg (e : Sym2 V) : 0 ≤ edgeLength pt e := by
  induction e using Sym2.ind with
  | _ a b => simp [edgeLength, Real.sqrt_nonneg]

set_option maxRecDepth 100000 in
lemma treeLength_H_le : treeLength pt H ≤ ∑ v, w v := by
  classical
  unfold treeLength
  have hsub : H.edgeFinset ⊆ Finset.image (fun v => s(v, par v)) Finset.univ := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he
      have he' := ((H_adj a b).1 he).2
      rcases he' with h | h
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by rw [h]⟩
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by rw [h, Sym2.eq_swap]⟩
  calc ∑ e ∈ H.edgeFinset, edgeLength pt e
      ≤ ∑ e ∈ Finset.image (fun v => s(v, par v)) Finset.univ, edgeLength pt e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => edgeLength_nonneg e)
    _ ≤ ∑ v, edgeLength pt s(v, par v) :=
        Finset.sum_image_le_of_nonneg (fun e _ => edgeLength_nonneg e)
    _ = ∑ v, w v := rfl

lemma treeLength_mono {T G : SimpleGraph V} (h : T ≤ G) : treeLength pt T ≤ treeLength pt G := by
  classical
  unfold treeLength
  exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono h)
    (fun e _ _ => edgeLength_nonneg e)

noncomputable def c : ℝ := 3536 / 10000

noncomputable def B (v : V) : ℝ :=
  c + (if v.1.val = 0 then 7 / 4 else 0) + (if v.2.val = 0 then 7 / 4 else 0)

lemma len_le (u v : V) (dx dy L : ℝ) (hx : (u.1.val : ℝ) = (v.1.val : ℝ) + 4 * dx)
    (hy : ((7 * u.2.val + u.1.val % 7 : ℕ) : ℝ) = ((7 * v.2.val + v.1.val % 7 : ℕ) : ℝ) + 4 * dy)
    (hL : 0 ≤ L) (h : dx ^ 2 + dy ^ 2 ≤ L ^ 2) : edgeLength pt s(u, v) ≤ L := by
  simp only [edgeLength, Sym2.lift_mk, pt]
  rw [Real.sqrt_le_iff]
  refine ⟨hL, ?_⟩
  rw [hx, hy]
  nlinarith

lemma cast_up (a b K : ℕ) (d : ℝ) (h : a = b + K) (hd : (K : ℝ) = 4 * d) :
    (a : ℝ) = (b : ℝ) + 4 * d := by
  rw [h]; push_cast; linarith

lemma cast_down (a b K : ℕ) (d : ℝ) (h : a + K = b) (hd : (K : ℝ) = -(4 * d)) :
    (a : ℝ) = (b : ℝ) + 4 * d := by
  rw [← h]; push_cast; linarith

lemma B_ge (v : V) : c ≤ B v := by
  unfold B; split_ifs <;> norm_num [c]

lemma B_ge1 (v : V) (h : v.1.val = 0) : c + 7 / 4 ≤ B v := by
  unfold B; split_ifs <;> norm_num [c] at *

lemma B_ge2 (v : V) (h : v.2.val = 0) : c + 7 / 4 ≤ B v := by
  unfold B; split_ifs <;> norm_num [c] at *

lemma c_pos : 0 ≤ c := by norm_num [c]

lemma w_le (v : V) : w v ≤ B v := by
  unfold w
  by_cases h1 : v.1.val = 0
  · have e1 : (par v).1.val = 0 := by simp [par, h1]
    have e2 : (par v).2.val = v.2.val - 1 := by simp [par, h1]
    by_cases h2 : v.2.val = 0
    · refine le_trans (len_le _ _ 0 0 0 ?_ ?_ le_rfl (by norm_num)) (le_trans c_pos (B_ge v))
      · exact cast_up _ _ 0 0 (by omega) (by norm_num)
      · exact cast_up _ _ 0 0 (by omega) (by norm_num)
    · refine le_trans (len_le _ _ 0 (7 / 4) (7 / 4) ?_ ?_ (by norm_num) (by norm_num))
        (le_trans (by linarith [c_pos]) (B_ge1 v h1))
      · exact cast_up _ _ 0 0 (by omega) (by norm_num)
      · exact cast_up _ _ 7 (7 / 4) (by omega) (by norm_num)
  · have e1 : (par v).1.val = v.1.val - 1 := by simp [par, h1]
    by_cases h3 : v.1.val % 7 = 0 ∧ 0 < v.2.val
    · have e2 : (par v).2.val = v.2.val - 1 := by simp [par, h1, h3]
      refine le_trans (len_le _ _ (1 / 4) (1 / 4) c ?_ ?_ c_pos (by norm_num [c])) (B_ge v)
      · exact cast_up _ _ 1 (1 / 4) (by omega) (by norm_num)
      · exact cast_up _ _ 1 (1 / 4) (by omega) (by norm_num)
    · have e2 : (par v).2.val = v.2.val := by
        simp only [par, h1, dite_false, if_neg h3]
      by_cases h4 : v.1.val % 7 = 0
      · have h5 : v.2.val = 0 := by omega
        refine le_trans (len_le _ _ (1 / 4) (-(3 / 2)) (7 / 4) ?_ ?_ (by norm_num)
          (by norm_num)) (le_trans (by linarith [c_pos]) (B_ge2 v h5))
        · exact cast_up _ _ 1 (1 / 4) (by omega) (by norm_num)
        · exact cast_down _ _ 6 (-(3 / 2)) (by omega) (by norm_num)
      · refine le_trans (len_le _ _ (1 / 4) (1 / 4) c ?_ ?_ c_pos (by norm_num [c])) (B_ge v)
        · exact cast_up _ _ 1 (1 / 4) (by omega) (by norm_num)
        · exact cast_up _ _ 1 (1 / 4) (by omega) (by norm_num)

lemma sum_B : ∑ v, B v = 38258 * c + 517 * (7 / 4) + 74 * (7 / 4) := by
  have hx : ∑ y : Fin 517, (if y.val = 0 then (7 / 4 : ℝ) else 0) = 7 / 4 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then (7 / 4 : ℝ) else 0)]
    simp
  have hy : ∑ y : Fin 74, (if y.val = 0 then (7 / 4 : ℝ) else 0) = 7 / 4 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then (7 / 4 : ℝ) else 0)]
    simp
  have hx2 : ∑ x : Fin 517, ∑ _y : Fin 74, (if x.val = 0 then (7 / 4 : ℝ) else 0) = 74 * (7 / 4) := by
    rw [Finset.sum_comm]
    simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  unfold B
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_prod]
  push_cast
  linarith [hx2]

lemma meets (G : SimpleGraph V) : meetsSquares pt G (2 ^ 7 + 1) := by
  intro a b ha ha' hb hb'
  push_cast at ha' hb'
  have hI1 : 4 * a ≤ (⌈4 * a⌉₊ : ℝ) := Nat.le_ceil _
  have hI2 : (⌈4 * a⌉₊ : ℝ) < 4 * a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hY1 : 4 * b ≤ (⌈4 * b⌉₊ : ℝ) := Nat.le_ceil _
  have hY2 : (⌈4 * b⌉₊ : ℝ) < 4 * b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hIb : ⌈4 * a⌉₊ < 513 := by
    have : (⌈4 * a⌉₊ : ℝ) < 513 := by linarith
    exact_mod_cast this
  have hYb : ⌈4 * b⌉₊ < 513 := by
    have : (⌈4 * b⌉₊ : ℝ) < 513 := by linarith
    exact_mod_cast this
  obtain ⟨t, s, ht, hs, hmod⟩ : ∃ t s : ℕ, t ≤ 3 ∧ s ≤ 3 ∧
      (⌈4 * b⌉₊ + s) % 7 = (⌈4 * a⌉₊ + t) % 7 := by
    have : (⌈4 * b⌉₊ + 6 * ⌈4 * a⌉₊) % 7 < 7 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : (⌈4 * b⌉₊ + 6 * ⌈4 * a⌉₊) % 7
    · exact ⟨0, 0, by norm_num, by norm_num, by omega⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by omega⟩
    · exact ⟨2, 0, by norm_num, by norm_num, by omega⟩
    · exact ⟨3, 0, by norm_num, by norm_num, by omega⟩
    · exact ⟨0, 3, by norm_num, by norm_num, by omega⟩
    · exact ⟨0, 2, by norm_num, by norm_num, by omega⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by omega⟩
  have hx : ⌈4 * a⌉₊ + t < 517 := by omega
  have hy : (⌈4 * b⌉₊ + s) / 7 < 74 := by omega
  have key : 7 * ((⌈4 * b⌉₊ + s) / 7) + (⌈4 * a⌉₊ + t) % 7 = ⌈4 * b⌉₊ + s := by omega
  refine ⟨pt (⟨⌈4 * a⌉₊ + t, hx⟩, ⟨(⌈4 * b⌉₊ + s) / 7, hy⟩), ?_, ?_, Or.inl ⟨_, rfl⟩⟩
  · simp only [pt, Set.mem_Icc]
    have : (t : ℝ) ≤ 3 := by exact_mod_cast ht
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith
  · simp only [pt, Set.mem_Icc]
    rw [key]
    have : (s : ℝ) ≤ 3 := by exact_mod_cast hs
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith

end OMA.S_mo_207357.Disproof

open OMA.S_mo_207357 OMA.S_mo_207357.Disproof in
set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207357.main) := by
  intro h
  have h7 := (h 7).2
  classical
  obtain ⟨T, hTle, hT⟩ := H_conn.exists_isTree_le
  obtain ⟨G, hG, hmin⟩ := Set.exists_min_image {G : SimpleGraph V | G.IsTree}
    (treeLength pt) (Set.toFinite _) ⟨T, hT⟩
  have hGT : G.IsTree := hG
  have mem : treeLength pt G ∈ admissibleLengths (2 ^ 7 + 1) :=
    ⟨V, inferInstance, pt, G, pt_inj, hGT, fun H' hH' => hmin H' hH',
      meets G, rfl⟩
  have hle := h7 mem
  have h1 : treeLength pt G ≤ treeLength pt T := hmin T hT
  have h2 := treeLength_mono hTle
  have h3 := treeLength_H_le
  have h4 : ∑ v, w v ≤ ∑ v, B v := Finset.sum_le_sum (fun v _ => w_le v)
  rw [sum_B] at h4
  have hs3 : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt] <;> norm_num
  norm_num [c] at h4 hle
  nlinarith
