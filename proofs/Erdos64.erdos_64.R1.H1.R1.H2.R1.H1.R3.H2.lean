import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3

/-! Extract a trail by deleting its first edge in the powerset sum. -/

open SimpleGraph Finset
open scoped Classical BigOperators

private noncomputable def walkEntry {V : Type} [Fintype V] (T : Finset (Sym2 V))
    (n : ℕ) (a b : V) : ZMod 2 :=
  (Matrix.of (fun i j : V => if s(i,j) ∈ T then (1 : ZMod 2) else 0) ^ n) a b

private noncomputable def coeff {V : Type} [Fintype V] (S : Finset (Sym2 V))
    (n : ℕ) (a b : V) : ZMod 2 :=
  ∑ T ∈ S.powerset, walkEntry T n a b

private theorem coeff_succ {V : Type} [Fintype V] (S : Finset (Sym2 V))
    (n : ℕ) (a b : V) :
    coeff S (n+1) a b = ∑ z : V, (coeff S n z b - coeff (S.erase s(a,z)) n z b) := by
  classical
  unfold coeff
  calc
    _ = ∑ T ∈ S.powerset, ∑ z : V, if s(a,z) ∈ T then walkEntry T n z b else 0 := by
      apply sum_congr rfl
      intro T _
      simp only [walkEntry, pow_succ', Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply eq_sub_iff_add_eq.mpr
      have h : (S.erase s(a,z)).powerset = S.powerset.filter (fun T => s(a,z) ∉ T) := by
        ext T
        simp [Finset.subset_erase]
      rw [h, sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun T _ => by by_cases hm : s(a,z) ∈ T <;> simp [hm]

private theorem coeff_zero {V : Type} [Fintype V] (S : Finset (Sym2 V)) (a b : V) :
    coeff S 0 a b = if S = ∅ ∧ a = b then 1 else 0 := by
  classical
  by_cases eq : a = b
  · subst b
    by_cases hs : S = ∅
    · simp [hs, coeff, walkEntry]
    · have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
      simp [coeff, walkEntry, card_powerset, hk, pow_succ, hs, show (2 : ZMod 2) = 0 by decide]
  · simp [coeff, walkEntry, eq]

private theorem trail_of_coeff {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (S : Finset (Sym2 V)) (a b : V) (he : ∀ e ∈ S, e ∈ G.edgeSet)
    (hn : n ≤ S.card) (hm : coeff S n a b ≠ 0) :
    n = S.card ∧ ∃ p : G.Walk a b, p.IsTrail ∧ p.edges.toFinset = S ∧ p.length = n := by
  classical
  induction n generalizing S a with
  | zero =>
    rw [coeff_zero] at hm
    split at hm
    · obtain ⟨rfl,rfl⟩ := ‹S = ∅ ∧ a = b›
      exact ⟨rfl, .nil, Walk.IsTrail.nil, rfl, rfl⟩
    · contradiction
  | succ n ih =>
    rw [coeff_succ] at hm
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have full : coeff S n z b = 0 := by
      by_contra h
      have := (ih S z he (by omega) h).1
      omega
    have mem : s(a,z) ∈ S := by
      by_contra h
      simp [Finset.erase_eq_of_notMem h] at hz
    have small : coeff (S.erase s(a,z)) n z b ≠ 0 := by
      intro h
      simp [full,h] at hz
    have card := Finset.card_erase_of_mem mem
    obtain ⟨sn,p,pt,ps,pl⟩ := ih _ z (fun e h => he e (Finset.mem_of_mem_erase h))
      (by omega) small
    have adj : G.Adj a z := he _ mem
    have fresh : s(a,z) ∉ p.edges := by
      intro h
      have hh := List.mem_toFinset.mpr h
      rw [ps] at hh
      exact Finset.notMem_erase _ _ hh
    exact ⟨by omega,.cons adj p,(Walk.isTrail_cons adj p).mpr ⟨pt,fresh⟩,
      by simp [ps,mem],by simp [pl]⟩

private theorem count_incident {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (v : V) :
    p.edges.countP (fun e => v ∈ e) + (if v = a then 1 else 0) + (if v = b then 1 else 0)
      = 2 * p.support.count v := by
  induction p with
  | @nil a => by_cases h : v = a <;> simp [h, Ne.symm]
  | @cons a z b adj p ih =>
    have ne := adj.ne
    simp only [Walk.edges_cons, Walk.support_cons, List.countP_cons, Sym2.mem_iff,
      List.count_cons]
    simp only [beq_iff_eq, decide_eq_true_eq]
    split_ifs at * <;> grind

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3.H2 := by
  classical
  intro V G _ a b S hab he hv ha hb hm
  obtain ⟨_,p,pt,ps,pl⟩ := trail_of_coeff G S.card S a b he le_rfl hm
  refine ⟨p,⟨pt,List.nodup_iff_count_le_one.mpr ?_⟩,pl⟩
  intro v
  have h := count_incident p v
  have eq : p.edges.countP (fun e => v ∈ e) = (S.filter (fun e => v ∈ e)).card := by
    rw [← ps]
    exact pt.edges_nodup.card_eq_countP.symm
  rw [eq] at h
  have := hv v
  by_cases va : v = a <;> by_cases vb : v = b <;> simp_all <;> omega
