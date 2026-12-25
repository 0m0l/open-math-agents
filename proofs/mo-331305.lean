import OMAStatements.S_mo_331305
import Mathlib

open OMA.S_mo_331305

private lemma list_edges_add_length : ∀ (cs : List RTree),
    (∀ t ∈ cs, edges t + 1 = verts t) →
    cs.length + (cs.map edges).sum = (cs.map verts).sum
  | [], _ => rfl
  | t :: ts, h => by
    have ht := h t (List.mem_cons_self ..)
    have hts := list_edges_add_length ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma tree_edges_verts : ∀ T : RTree, 1 ≤ verts T ∧ edges T + 1 = verts T
  | .node cs => by
    have ih : ∀ t ∈ cs, edges t + 1 = verts t := fun t ht => (tree_edges_verts t).2
    have hsum := list_edges_add_length cs ih
    simp only [verts, edges]
    omega

private lemma tree_delta_surj (K : Type) [Field K] (r : ℕ) :
    ∀ (T : RTree), Function.Surjective (treeDelta K r T)
  | .node cs => by
    intro target
    have ih : ∀ i : Fin cs.length, ∃ s : VIdx (cs.get i) → Fin r → K,
        ∀ e : EIdx (cs.get i), ∀ j : Fin r, s (tgtV e) j - s (srcV e) j = target (.child i e) j :=
      fun i =>
        let ⟨s, hs⟩ := tree_delta_surj K r (cs.get i) (fun e j => target (.child i e) j)
        ⟨s, fun e j => congrFun (congrFun hs e) j⟩
    choose sub hsub using ih
    let s : VIdx (.node cs) → Fin r → K
      | .here _ => fun _ => 0
      | .child i v => fun j => sub i v j - sub i (rootV (cs.get i)) j + target (.top i) j
    refine ⟨s, ?_⟩
    funext e j
    cases e with
    | top i =>
      change s (.child i (rootV (cs.get i))) j - s (.here cs) j = target (.top i) j
      simp [s]
    | child i e' =>
      change s (.child i (tgtV e')) j - s (.child i (srcV e')) j = target (.child i e') j
      simp only [s]
      have h := hsub i e' j
      linear_combination h
termination_by T => T
decreasing_by
  have h := List.sizeOf_lt_of_mem (List.get_mem cs i)
  change sizeOf cs[i.val] < sizeOf (RTree.node cs)
  change sizeOf cs[i.val] < sizeOf cs at h
  simp only [RTree.node.sizeOf_spec]; omega

private lemma tree_delta_ker (K : Type) [Field K] (r : ℕ) :
    ∀ (T : RTree) (s : VIdx T → Fin r → K),
      treeDelta K r T s = 0 ↔ ∀ v : VIdx T, s v = s (rootV T)
  | .node cs, s => by
    constructor
    · intro h0 v
      cases v with
      | here _ => rfl
      | child i u =>
        have htop : s (.child i (rootV (cs.get i))) = s (.here cs) := by
          funext j
          have := congrFun (congrFun h0 (.top i)) j
          exact sub_eq_zero.mp this
        have hsub : treeDelta K r (cs.get i) (fun w => s (.child i w)) = 0 := by
          funext e j
          exact congrFun (congrFun h0 (.child i e)) j
        have hu := (tree_delta_ker K r (cs.get i) (fun w => s (.child i w))).mp hsub u
        exact hu.trans htop
    · intro hconst
      funext e j
      change s (tgtV e) j - s (srcV e) j = 0
      rw [hconst (tgtV e), hconst (srcV e), sub_self]
termination_by T _ => T
decreasing_by
  have h := List.sizeOf_lt_of_mem (List.get_mem cs i)
  change sizeOf cs[i.val] < sizeOf (RTree.node cs)
  change sizeOf cs[i.val] < sizeOf cs at h
  simp only [RTree.node.sizeOf_spec]; omega

mutual
private lemma sumV_add : ∀ (T : RTree) (f g : VIdx T → ℕ),
    sumV T (fun v => f v + g v) = sumV T f + sumV T g
  | .node cs, f, g => by
    simp only [sumV, sumVL_add]
    omega
private lemma sumVL_add : ∀ (cs : List RTree)
    (f g : (i : Fin cs.length) → VIdx (cs.get i) → ℕ),
    sumVL cs (fun i v => f i v + g i v) = sumVL cs f + sumVL cs g
  | [], _, _ => rfl
  | t :: ts, f, g => by
    change sumV t (fun v => f ⟨0, Nat.zero_lt_succ _⟩ v + g ⟨0, Nat.zero_lt_succ _⟩ v) +
        sumVL ts (fun i v => f i.succ v + g i.succ v) =
      (sumV t (f ⟨0, Nat.zero_lt_succ _⟩) + sumVL ts (fun i v => f i.succ v)) +
      (sumV t (g ⟨0, Nat.zero_lt_succ _⟩) + sumVL ts (fun i v => g i.succ v))
    rw [sumV_add t, sumVL_add ts (fun i v => f i.succ v) (fun i v => g i.succ v)]; omega
end

mutual
private lemma sumV_const : ∀ (T : RTree) (c : ℕ), sumV T (fun _ => c) = c * verts T
  | .node cs, c => by
    simp only [sumV, verts, sumVL_const]
    ring
private lemma sumVL_const : ∀ (cs : List RTree) (c : ℕ),
    sumVL cs (fun _ _ => c) = c * (cs.map verts).sum
  | [], _ => by simp [sumVL]
  | t :: ts, c => by
    change sumV t (fun _ => c) + sumVL ts (fun _ _ => c) = c * (verts t + (ts.map verts).sum)
    rw [sumV_const t, sumVL_const ts]; ring
end

theorem OMA.solution : type_of% @OMA.S_mo_331305.main := by
  refine ⟨tree_edges_verts, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ a p
    refine ⟨by simp [p1H0], by simp [p1H1], ?_, ?_⟩
    · intro c
      refine ⟨⟨Polynomial.C c, Polynomial.mem_degreeLT.mpr ?_⟩, by simp [polyEvalAt]⟩
      calc (Polynomial.C c).degree ≤ 0 := Polynomial.degree_C_le
        _ < (a + 1 : ℕ) := by exact_mod_cast Nat.succ_pos a
    · have hsurj : Function.Surjective (polyEvalAt K a p) := fun c =>
        ⟨⟨Polynomial.C c, Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos a))⟩,
          by simp [polyEvalAt]⟩
      have hdim_dom : Module.finrank K (Polynomial.degreeLT K (a + 1)) = a + 1 := by
        let e : (Fin (a + 1) → K) ≃ₗ[K] Polynomial.degreeLT K (a + 1) :=
          { toFun := fun v => ⟨∑ i : Fin (a + 1), Polynomial.monomial i.val (v i), by
              rw [Polynomial.mem_degreeLT]
              refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
              rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
              intro i _
              exact lt_of_le_of_lt (Polynomial.degree_monomial_le i.val (v i)) (by exact_mod_cast i.isLt)⟩
            map_add' := fun u v => Subtype.ext (by
              simp only [Submodule.coe_add, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => map_add _ _ _)
            map_smul' := fun c v => Subtype.ext (by
              change ∑ i : Fin (a + 1), Polynomial.monomial i.val (c * v i) =
                c • ∑ i : Fin (a + 1), Polynomial.monomial i.val (v i)
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.smul_monomial, smul_eq_mul])
            invFun := fun f i => f.1.coeff i.val
            left_inv := fun v => funext fun i => by
              simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; rw [if_neg]; intro heq; exact hji (Fin.ext heq)
              · intro h; exact absurd (Finset.mem_univ i) h
            right_inv := fun f => Subtype.ext (by
              ext n
              simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
              by_cases hn : n < a + 1
              · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (a + 1))]
                · simp
                · intro j _ hji; rw [if_neg]; intro heq; exact hji (Fin.ext heq)
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_eq_zero]
                · symm; apply Polynomial.coeff_eq_zero_of_degree_lt
                  exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.2) (by exact_mod_cast Nat.le_of_not_lt hn)
                · intro j _
                  rw [if_neg]; omega) }
        rw [← e.finrank_eq, Module.finrank_fin_fun]
      have hrn := LinearMap.finrank_range_add_finrank_ker (polyEvalAt K a p)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim_dom] at hrn
      omega
  · intro K _ r T
    refine ⟨tree_delta_surj K r T, tree_delta_ker K r T, ?_⟩
    let e : (Fin r → K) ≃ₗ[K] LinearMap.ker (treeDelta K r T) :=
      { toFun := fun v => ⟨fun _ => v, (tree_delta_ker K r T _).mpr fun _ => rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun s => s.1 (rootV T)
        left_inv := fun _ => rfl
        right_inv := fun s => Subtype.ext (funext fun v => ((tree_delta_ker K r T s.1).mp s.2 v).symm) }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  · intro r T deg
    have h1 : sumV T (fun v => ∑ j : Fin r, p1H0 (deg v j)) =
        sumV T (fun v => ∑ j : Fin r, deg v j) + sumV T (fun _ => r) := by
      rw [← sumV_add]
      congr 1; funext v
      simp only [p1H0, Nat.cast_nonneg, ↓reduceIte,
        show ∀ j : Fin r, ((deg v j : ℤ) + 1).toNat = deg v j + 1 by intro j; omega,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    have hc := sumV_const T r
    have hev := (tree_edges_verts T).2
    constructor
    · rw [h1, hc]
      have : r * verts T = r + edges T * r := by rw [← hev]; ring
      omega
    · constructor
      · rw [h1, hc]
        have : r * verts T = r + edges T * r := by rw [← hev]; ring
        omega
      · intro h3; omega
  · intro h0 h1 dimS dimZ hh1 hS hle
    exact ⟨by omega, fun _ => by omega⟩
  · refine ⟨by decide, by decide, ?_⟩
    intro K _ hsurj
    obtain ⟨_, h⟩ := hsurj 1
    exact zero_ne_one h
