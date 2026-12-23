-- Credit: @t1c1
-- Author: Thomas Ciszek
import OMAStatements.S_mo_342663

open Equiv OMA.S_mo_342663

private def evalWord (l : List (Fin 3)) : Perm (Fin 6) :=
  (l.map gen).prod

private def b3Len (u : Perm (Fin 6)) : ℕ :=
  ((Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ u p.2 < u p.1).card +
   (Finset.univ.filter fun i : Fin 3 => u ⟨i.1 + 3, by omega⟩ < 3).card) / 2

private def W_words : List (List (Fin 3)) :=
  [[], [0], [1], [2], [1, 0], [2, 0], [0, 1], [2, 1], [1, 2], [0, 1, 0], [2, 1, 0], [1, 2, 0],
   [1, 0, 1], [2, 0, 1], [1, 2, 1], [0, 1, 2], [1, 0, 1, 0], [2, 0, 1, 0], [1, 2, 1, 0],
   [0, 1, 2, 0], [2, 1, 0, 1], [1, 2, 0, 1], [0, 1, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1, 0],
   [1, 2, 0, 1, 0], [0, 1, 2, 1, 0], [1, 0, 1, 2, 0], [1, 2, 1, 0, 1], [0, 1, 2, 0, 1],
   [1, 0, 1, 2, 1], [2, 1, 0, 1, 2], [1, 2, 1, 0, 1, 0], [0, 1, 2, 0, 1, 0], [1, 0, 1, 2, 1, 0],
   [2, 1, 0, 1, 2, 0], [0, 1, 2, 1, 0, 1], [1, 0, 1, 2, 0, 1], [2, 1, 0, 1, 2, 1],
   [0, 1, 2, 1, 0, 1, 0], [1, 0, 1, 2, 0, 1, 0], [2, 1, 0, 1, 2, 1, 0], [1, 0, 1, 2, 1, 0, 1],
   [2, 1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 1, 0, 1, 0], [2, 1, 0, 1, 2, 0, 1, 0],
   [2, 1, 0, 1, 2, 1, 0, 1], [2, 1, 0, 1, 2, 1, 0, 1, 0]]

private def W_elems : List (Perm (Fin 6)) := W_words.map evalWord

private def refl_wit : List (List (Fin 3) × Fin 3) :=
  [([], 0), ([], 1), ([], 2), ([0], 1), ([1], 0), ([1], 2), ([2, 0], 1), ([2, 1], 0), ([1, 2, 0], 1)]

private def refl_elems : List (Perm (Fin 6)) :=
  refl_wit.map (fun p => evalWord p.1 * gen p.2 * (evalWord p.1)⁻¹)

private def wTarget : Perm (Fin 6) := evalWord [1, 0, 1, 2, 1, 0, 1]

private def belowW_words : List (List (Fin 3)) :=
  [[], [0], [1], [2], [1, 0], [2, 0], [0, 1], [2, 1], [1, 2], [0, 1, 0], [2, 1, 0], [1, 2, 0],
   [1, 0, 1], [2, 0, 1], [1, 2, 1], [0, 1, 2], [1, 0, 1, 0], [2, 0, 1, 0], [1, 2, 1, 0],
   [0, 1, 2, 0], [2, 1, 0, 1], [1, 2, 0, 1], [0, 1, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1, 0],
   [1, 2, 0, 1, 0], [0, 1, 2, 1, 0], [1, 0, 1, 2, 0], [1, 2, 1, 0, 1], [0, 1, 2, 0, 1],
   [1, 0, 1, 2, 1], [1, 2, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0], [0, 1, 2, 1, 0, 1],
   [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 1, 0, 1]]

private def belowW : List (Perm (Fin 6)) := belowW_words.map evalWord

private lemma evalWord_mem_W (l : List (Fin 3)) : evalWord l ∈ W := by
  induction l with
  | nil => exact W.one_mem
  | cons i t ih =>
    simpa [evalWord] using W.mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) ih

private lemma mem_W_of_mem_W_elems {u : Perm (Fin 6)} (hu : u ∈ W_elems) : u ∈ W := by
  rcases List.mem_map.mp hu with ⟨l, _, rfl⟩
  exact evalWord_mem_W l

private lemma gen_mul_mem_W_elems : ∀ i : Fin 3, ∀ v ∈ W_elems, gen i * v ∈ W_elems := by
  decide +kernel

private lemma gen_inv_eq : ∀ i : Fin 3, (gen i)⁻¹ = gen i := by
  decide +kernel

private lemma one_mem_W_elems : (1 : Perm (Fin 6)) ∈ W_elems := by
  decide +kernel

private lemma mem_W_elems_of_mem_W {u : Perm (Fin 6)} (hu : u ∈ W) : u ∈ W_elems := by
  let H : Subgroup (Perm (Fin 6)) :=
    { carrier := {g | ∀ v ∈ W_elems, g * v ∈ W_elems ∧ g⁻¹ * v ∈ W_elems}
      one_mem' := fun v hv => by simpa using hv
      mul_mem' := fun ha hb v hv =>
        ⟨by rw [mul_assoc]; exact (ha _ (hb v hv).1).1,
         by rw [mul_inv_rev, mul_assoc]; exact (hb _ (ha v hv).2).2⟩
      inv_mem' := fun ha v hv => ⟨(ha v hv).2, by simpa using (ha v hv).1⟩ }
  have hle : W ≤ H := (Subgroup.closure_le H).mpr (by
    rintro _ ⟨i, rfl⟩ v hv
    exact ⟨gen_mul_mem_W_elems i v hv, by rw [gen_inv_eq i]; exact gen_mul_mem_W_elems i v hv⟩)
  simpa using (hle hu 1 one_mem_W_elems).1

private lemma b3Len_gen_mul_le : ∀ i : Fin 3, ∀ v ∈ W_elems, b3Len (gen i * v) ≤ b3Len v + 1 := by
  decide +kernel

private lemma W_words_len_exact : ∀ l ∈ W_words, l.length = b3Len (evalWord l) := by
  decide +kernel

private lemma b3Len_one : b3Len 1 = 0 := by
  decide +kernel

private lemma b3Len_evalWord_le (l : List (Fin 3)) :
    evalWord l ∈ W_elems ∧ b3Len (evalWord l) ≤ l.length := by
  induction l with
  | nil => exact ⟨one_mem_W_elems, by simp [evalWord, b3Len_one]⟩
  | cons i t ih =>
    refine ⟨gen_mul_mem_W_elems i (evalWord t) ih.1, ?_⟩
    have hstep := b3Len_gen_mul_le i (evalWord t) ih.1
    simpa [evalWord] using Nat.le_trans hstep (Nat.add_le_add_right ih.2 1)

private lemma len_eq_b3Len {u : Perm (Fin 6)} (hu : u ∈ W) : len u = b3Len u := by
  have huE : u ∈ W_elems := mem_W_elems_of_mem_W hu
  rcases List.mem_map.mp huE with ⟨l, hl, rfl⟩
  apply le_antisymm
  · have hmem : l.length ∈ {n | ∃ l' : List (Fin 3), l'.length = n ∧ (l'.map gen).prod = evalWord l} :=
      ⟨l, rfl, rfl⟩
    have hle : len (evalWord l) ≤ l.length := Nat.sInf_le hmem
    rwa [W_words_len_exact l hl] at hle
  · have hne : {n | ∃ l' : List (Fin 3), l'.length = n ∧ (l'.map gen).prod = evalWord l}.Nonempty :=
      ⟨l.length, l, rfl, rfl⟩
    apply le_csInf hne
    rintro n ⟨l', rfl, heq⟩
    have := (b3Len_evalWord_le l').2
    rwa [evalWord, heq] at this

private lemma mem_refl_of_mem_refl_elems {r : Perm (Fin 6)} (hr : r ∈ refl_elems) : r ∈ refl := by
  rcases List.mem_map.mp hr with ⟨⟨gw, i⟩, _, rfl⟩
  exact ⟨evalWord gw, evalWord_mem_W gw, i, rfl⟩

private lemma conj_mem_refl_elems : ∀ g ∈ W_elems, ∀ i : Fin 3, g * gen i * g⁻¹ ∈ refl_elems := by
  decide +kernel

private lemma mem_refl_iff {r : Perm (Fin 6)} : r ∈ refl ↔ r ∈ refl_elems := by
  constructor
  · rintro ⟨g, hg, i, rfl⟩
    exact conj_mem_refl_elems g (mem_W_elems_of_mem_W hg) i
  · exact mem_refl_of_mem_refl_elems

private lemma b3Len_le_nine : ∀ u ∈ W_elems, b3Len u ≤ 9 := by
  decide +kernel

private lemma belowW_step :
    ∀ u ∈ belowW, u = wTarget ∨ ∃ t ∈ refl_elems, b3Len u < b3Len (t * u) ∧ t * u ∈ belowW := by
  decide +kernel

private lemma belowW_sub_W_elems : ∀ u ∈ belowW, u ∈ W_elems := by
  decide +kernel

private lemma bruhat_of_mem_belowW {u : Perm (Fin 6)} (hu : u ∈ belowW) : bruhat u wTarget := by
  suffices ∀ k : ℕ, ∀ v ∈ belowW, 9 - b3Len v ≤ k → bruhat v wTarget from
    this (9 - b3Len u) u hu le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv hk
    rcases belowW_step v hv with rfl | ⟨t, _, hlt, htv⟩
    · exact Relation.ReflTransGen.refl
    · have hle9 := b3Len_le_nine (t * v) (belowW_sub_W_elems (t * v) htv)
      omega
  | succ k ih =>
    intro v hv hk
    rcases belowW_step v hv with rfl | ⟨t, ht, hlt, htv⟩
    · exact Relation.ReflTransGen.refl
    · have hvW : v ∈ W := mem_W_of_mem_W_elems (belowW_sub_W_elems v hv)
      have htvW : t * v ∈ W := mem_W_of_mem_W_elems (belowW_sub_W_elems (t * v) htv)
      have hstep : bruhat v (t * v) := Relation.ReflTransGen.single
        ⟨t, mem_refl_of_mem_refl_elems ht, rfl, by rw [len_eq_b3Len hvW, len_eq_b3Len htvW]; exact hlt⟩
      have hle9 := b3Len_le_nine (t * v) (belowW_sub_W_elems (t * v) htv)
      exact Relation.ReflTransGen.trans hstep (ih (t * v) htv (by omega))

private lemma wTarget_mem_belowW : wTarget ∈ belowW := by
  decide +kernel

private lemma not_belowW_closed :
    ∀ u ∈ W_elems, u ∉ belowW → ∀ t ∈ refl_elems, b3Len u < b3Len (t * u) → t * u ∉ belowW := by
  decide +kernel

private lemma mem_belowW_of_bruhat {u : Perm (Fin 6)} (hu : u ∈ W) (hb : bruhat u wTarget) :
    u ∈ belowW := by
  by_contra hnot
  have hprop : ∀ a c : Perm (Fin 6), bruhat a c → a ∈ W → a ∉ belowW → c ∈ W ∧ c ∉ belowW := by
    intro a c hac
    induction hac with
    | refl => intro ha hna; exact ⟨ha, hna⟩
    | @tail b d _ hstep ih =>
      intro ha hna
      obtain ⟨hbW, hnb⟩ := ih ha hna
      rcases hstep with ⟨t, ht, rfl, hlt⟩
      have htW : t ∈ W := by
        rcases ht with ⟨g, hg, i, rfl⟩
        exact W.mul_mem (W.mul_mem hg (Subgroup.subset_closure ⟨i, rfl⟩)) (W.inv_mem hg)
      have htbW : t * b ∈ W := W.mul_mem htW hbW
      rw [len_eq_b3Len hbW, len_eq_b3Len htbW] at hlt
      exact ⟨htbW, not_belowW_closed b (mem_W_elems_of_mem_W hbW) hnb t (mem_refl_iff.mp ht) hlt⟩
  exact (hprop u wTarget hb hu hnot).2 wTarget_mem_belowW

private lemma refl_elems_nodup : refl_elems.Nodup := by
  decide +kernel

private lemma ncard_filter_belowW (z : Perm (Fin 6)) (hz : z ∈ W) :
    {r | r ∈ refl ∧ bruhat (r * z) wTarget}.ncard =
      (refl_elems.filter (fun r => decide (r * z ∈ belowW))).length := by
  have hset : {r | r ∈ refl ∧ bruhat (r * z) wTarget} =
      ((refl_elems.filter (fun r => decide (r * z ∈ belowW))).toFinset : Set (Perm (Fin 6))) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, mem_refl_iff]
    constructor
    · rintro ⟨hr, hb⟩
      have hrW : r ∈ W := by
        rcases mem_refl_of_mem_refl_elems hr with ⟨g, hg, i, rfl⟩
        exact W.mul_mem (W.mul_mem hg (Subgroup.subset_closure ⟨i, rfl⟩)) (W.inv_mem hg)
      exact ⟨hr, mem_belowW_of_bruhat (W.mul_mem hrW hz) hb⟩
    · rintro ⟨hr, hmem⟩
      exact ⟨hr, bruhat_of_mem_belowW hmem⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (refl_elems_nodup.filter _)]

private lemma counterexample_counts :
    (refl_elems.filter (fun r => decide (r * evalWord [0] ∈ belowW))).length = b3Len wTarget ∧
    (refl_elems.filter (fun r => decide (r * evalWord [2, 0] ∈ belowW))).length ≠ b3Len wTarget ∧
    evalWord [2, 0] = gen 2 * evalWord [0] ∧
    b3Len (evalWord [0]) < b3Len (evalWord [2, 0]) ∧
    evalWord [2, 0] ∈ belowW := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342663.main) := by
  intro hmain
  let x := evalWord [0]
  let y := evalWord [2, 0]
  have hxW : x ∈ W := evalWord_mem_W [0]
  have hyW : y ∈ W := evalWord_mem_W [2, 0]
  have hwW : wTarget ∈ W := evalWord_mem_W [1, 0, 1, 2, 1, 0, 1]
  obtain ⟨hcx, hcy, hyx, hlt, hyb⟩ := counterexample_counts
  have hxy : bruhat x y := Relation.ReflTransGen.single
    ⟨gen 2, ⟨1, W.one_mem, 2, by simp⟩, hyx, by rw [len_eq_b3Len hxW, len_eq_b3Len hyW]; exact hlt⟩
  have hyw : bruhat y wTarget := bruhat_of_mem_belowW hyb
  have hcardx : {r | r ∈ refl ∧ bruhat (r * x) wTarget}.ncard = len wTarget := by
    rw [ncard_filter_belowW x hxW, len_eq_b3Len hwW, hcx]
  have hcardy := hmain x y wTarget hxW hyW hwW hxy hyw hcardx
  rw [ncard_filter_belowW y hyW, len_eq_b3Len hwW] at hcardy
  exact hcy hcardy
