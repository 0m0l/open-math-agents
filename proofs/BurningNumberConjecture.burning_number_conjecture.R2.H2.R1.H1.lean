import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1

/-!
# Step `BurningNumberConjecture.burning_number_conjecture.R2.H2.R1.H1`

In any tree `T`, given a root `o`, a vertex `x`, and a radius `r`, we construct a vertex `z`
whose closed `r`-ball covers every vertex `y` satisfying `T.dist o y ≤ T.dist o x` and
`T.dist x y ≤ 2 * r`: take `z = o` when `T.dist o x ≤ r`, and otherwise take `z` along the
unique `o`–`x` path at distance `r` from `x`. By uniqueness of paths in `T`, `z` lies on the
bypass of the concatenated `o`–`y`–`x` walk, hence lies on either the unique `o`–`y` path or
the unique `y`–`x` path; additive distance splitting along that path bounds `T.dist z y ≤ r`.
-/

namespace BurningR2H2R1H1Proof

open SimpleGraph

private lemma length_eq_dist_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist u v
  have hpq : p = q := (hT.existsUnique_path u v).unique hp hq
  rw [hpq, hlen]

private lemma dist_eq_add_of_mem_support {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v z : V} {p : T.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support) :
    T.dist u v = T.dist u z + T.dist z v := by
  have hspec := Walk.take_spec p hz
  have hlen : p.length = (p.takeUntil z hz).length + (p.dropUntil z hz).length := by
    conv_lhs => rw [← hspec]
    exact Walk.length_append _ _
  rw [length_eq_dist_of_isPath hT hp,
    length_eq_dist_of_isPath hT (hp.takeUntil hz),
    length_eq_dist_of_isPath hT (hp.dropUntil hz)] at hlen
  exact hlen

private lemma exists_split_of_le_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {k : ℕ}, k ≤ p.length →
      ∃ z ∈ p.support, ∃ (p1 : G.Walk u z) (p2 : G.Walk z v),
        p1.append p2 = p ∧ p1.length = k
  | u, _, .nil, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨u, Walk.start_mem_support _, .nil, .nil, rfl, rfl⟩
  | u, _, .cons hadj tail, 0, _ =>
    ⟨u, Walk.start_mem_support _, .nil, .cons hadj tail, rfl, rfl⟩
  | _, _, .cons hadj tail, k + 1, hk => by
    have hk' : k ≤ tail.length := by simpa using hk
    obtain ⟨z, hz, p1, p2, rfl, hlen⟩ := exists_split_of_le_length tail hk'
    exact ⟨z, List.mem_cons_of_mem _ hz, .cons hadj p1, p2, rfl, by simp [hlen]⟩

end BurningR2H2R1H1Proof

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1.H1 := by
  classical
  intro V _ T hT o x r
  by_cases hle : T.dist o x ≤ r
  · refine ⟨o, fun y hdy _ => hdy.trans hle⟩
  · push Not at hle
    obtain ⟨p, hp, hp_len⟩ := hT.connected.exists_path_of_dist o x
    obtain ⟨z, hz, p1, p2, hp_eq, hp1_len⟩ :=
      BurningR2H2R1H1Proof.exists_split_of_le_length p (k := T.dist o x - r) (by omega)
    have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.of_append_left (hp_eq ▸ hp)
    have hp2 : p2.IsPath := SimpleGraph.Walk.IsPath.of_append_right (hp_eq ▸ hp)
    have hdoz : T.dist o z = T.dist o x - r := by
      rw [← BurningR2H2R1H1Proof.length_eq_dist_of_isPath hT hp1, hp1_len]
    have hdzx : T.dist z x = r := by
      have htot : p.length = p1.length + p2.length := by
        rw [← hp_eq, SimpleGraph.Walk.length_append]
      have hp2_len : p2.length = r := by omega
      rw [← BurningR2H2R1H1Proof.length_eq_dist_of_isPath hT hp2, hp2_len]
    refine ⟨z, fun y hdoy hdxy => ?_⟩
    obtain ⟨q, hq, _⟩ := hT.connected.exists_path_of_dist o y
    obtain ⟨s, hs, _⟩ := hT.connected.exists_path_of_dist y x
    have hbypass : (q.append s).bypass = p :=
      (hT.existsUnique_path o x).unique (q.append s).bypass_isPath hp
    have hz_app : z ∈ (q.append s).support := by
      apply (q.append s).support_bypass_subset_support
      rwa [hbypass]
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_app
    rcases hz_app with hzq | hzs_tail
    · have hsplit := BurningR2H2R1H1Proof.dist_eq_add_of_mem_support hT hq hzq
      omega
    · have hzs : z ∈ s.support := List.mem_of_mem_tail hzs_tail
      have hsplit := BurningR2H2R1H1Proof.dist_eq_add_of_mem_support hT hs hzs
      rw [@SimpleGraph.dist_comm _ T y x, @SimpleGraph.dist_comm _ T y z] at hsplit
      omega
