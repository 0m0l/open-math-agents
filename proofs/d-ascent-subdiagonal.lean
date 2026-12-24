import OMAStatements.S_d_ascent_subdiagonal

open OMA.S_d_ascent_subdiagonal

/-!
# Proof of `d-ascent-subdiagonal`

For any sequence `a` of length `n` with `1 ≤ a_i ≤ i + 1` and `w = hatmax a`:
1. Each step of `hatmax` applies the strictly order-preserving map
   `shiftUp x c = if x ≤ c then c + 1 else c` and appends `x`, so relative orders among
   earlier entries are preserved by all subsequent steps.
2. Consequently, `IsCut d w k` holds iff `k` is not a `d`-ascent of `a` (`¬ (a_{k-1} < a_k + d)`),
   yielding `blockIndex d w k + ascD d (a.take (k + 1)) = k + 2`.
3. Counting how many later elements are inserted strictly above `w_k` yields
   `w_k + #{j ∈ (k, n) | w_k < w_j} + k + 1 = a_k + n`.
4. Combining (2) and (3), the block-subdiagonality inequality `w_k + blockIndex d w k ≤ n + 1`
   is equivalent to `a_k ≤ ascD d (a.take (k + 1)) + #{j ∈ (k, n) | w_k < w_j}`.
5. Both `IsDAscentSeq d a` and `IsBlockSubdiagonal d w` are equivalent to the condition
   `∀ k < n, a_k ≤ ascD d (a.take (k + 1))`.
-/

namespace OMA.S_d_ascent_subdiagonal_proof

private def shiftUp (x c : ℕ) : ℕ :=
  if x ≤ c then c + 1 else c

private def shiftDown (x c : ℕ) : ℕ :=
  if x < c then c - 1 else c

private def hatStep (w : List ℕ) (x : ℕ) : List ℕ :=
  w.map (shiftUp x) ++ [x]

private def ValidSeq (a : List ℕ) : Prop :=
  ∀ i < a.length, 1 ≤ a.getD i 0 ∧ a.getD i 0 ≤ i + 1

private lemma shiftUp_lt_iff (x u v : ℕ) : shiftUp x u < shiftUp x v ↔ u < v := by
  unfold shiftUp
  split_ifs <;> omega

private lemma shiftUp_inj (x : ℕ) : Function.Injective (shiftUp x) := by
  intro u v h
  unfold shiftUp at h
  split_ifs at h <;> omega

private lemma shiftUp_lt_self_iff (x u : ℕ) : shiftUp x u < x ↔ u < x := by
  unfold shiftUp
  split_ifs <;> omega

private lemma shiftUp_shiftDown_of_ne (x c : ℕ) (h : c ≠ x) :
    shiftUp x (shiftDown x c) = c := by
  unfold shiftUp shiftDown
  split_ifs <;> omega

private lemma shiftDown_inj_on {x u v : ℕ} (hu : u ≠ x) (hv : v ≠ x)
    (h : shiftDown x u = shiftDown x v) : u = v := by
  have := congrArg (shiftUp x) h
  rwa [shiftUp_shiftDown_of_ne x u hu, shiftUp_shiftDown_of_ne x v hv] at this

private lemma hatmax_eq_foldl (a : List ℕ) :
    hatmax a = a.foldl hatStep [] := rfl

private lemma hatmax_nil : hatmax [] = [] := rfl

private lemma hatmax_append_singleton (a : List ℕ) (x : ℕ) :
    hatmax (a ++ [x]) = hatStep (hatmax a) x := by
  simp [hatmax_eq_foldl, List.foldl_append]

private lemma hatmax_length (a : List ℕ) : (hatmax a).length = a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [hatmax_nil]
  | append_singleton a x ih =>
    rw [hatmax_append_singleton, hatStep, List.length_append, List.length_map,
      List.length_singleton, List.length_append, List.length_singleton, ih]

private lemma getD_hatStep_lt (w : List ℕ) (x i : ℕ) (hi : i < w.length) :
    (hatStep w x).getD i 0 = shiftUp x (w.getD i 0) := by
  simp only [hatStep, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.getD_some]

private lemma getD_hatStep_last (w : List ℕ) (x : ℕ) :
    (hatStep w x).getD w.length 0 = x := by
  simp only [hatStep, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
  simp

private lemma hatmax_getD_last (a : List ℕ) (x : ℕ) :
    (hatmax (a ++ [x])).getD a.length 0 = x := by
  rw [hatmax_append_singleton, ← hatmax_length a, getD_hatStep_last]

private lemma hatmax_getD_last_of_lt (a : List ℕ) (i : ℕ) (hi : i < a.length) :
    (hatmax (a.take (i + 1))).getD i 0 = a.getD i 0 := by
  have htake : a.take (i + 1) = a.take i ++ [a.getD i 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hlen_t : (a.take i).length = i := by simp [Nat.le_of_lt hi]
  rw [htake]
  simpa [hlen_t] using hatmax_getD_last (a.take i) (a.getD i 0)

private lemma hatmax_take_lt_iff (a : List ℕ) (m i j : ℕ)
    (hi : i < m) (hj : j < m) (hm : m ≤ a.length) :
    (hatmax a).getD i 0 < (hatmax a).getD j 0 ↔
      (hatmax (a.take m)).getD i 0 < (hatmax (a.take m)).getD j 0 := by
  induction a using List.reverseRecOn with
  | nil =>
    simp at hm
    omega
  | append_singleton a x ih =>
    by_cases hmeq : m = a.length + 1
    · rw [hmeq, show a.length + 1 = (a ++ [x]).length by simp, List.take_length]
    · have hm' : m ≤ a.length := by
        simp at hm
        omega
      rw [hatmax_append_singleton,
        getD_hatStep_lt (hatmax a) x i (by rw [hatmax_length]; omega),
        getD_hatStep_lt (hatmax a) x j (by rw [hatmax_length]; omega),
        shiftUp_lt_iff,
        List.take_append_of_le_length hm']
      exact ih hm'

private lemma perm_range'_map_shiftUp (n x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ n + 1) :
    ((List.range' 1 n).map (shiftUp x) ++ [x]).Perm (List.range' 1 (n + 1)) := by
  have hnd_r : (List.range' 1 n).Nodup := List.nodup_range'
  have hnd_l : ((List.range' 1 n).map (shiftUp x) ++ [x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_r.map (shiftUp_inj x), List.nodup_singleton x, ?_⟩
    intro y hy z hz hzy
    simp only [List.mem_singleton] at hz
    subst hz hzy
    simp only [List.mem_map] at hy
    rcases hy with ⟨c, -, hc⟩
    unfold shiftUp at hc
    split_ifs at hc <;> omega
  rw [List.perm_ext_iff_of_nodup hnd_l List.nodup_range']
  intro y
  simp only [List.mem_append, List.mem_map, List.mem_range', List.mem_singleton, one_mul]
  constructor
  · rintro (⟨c, ⟨k, hk, rfl⟩, rfl⟩ | rfl)
    · unfold shiftUp
      split_ifs
      · exact ⟨k + 1, by omega, by omega⟩
      · exact ⟨k, by omega, by omega⟩
    · exact ⟨y - 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hxy : 1 + k = x
    · exact Or.inr hxy
    · left
      by_cases hlt : 1 + k < x
      · refine ⟨1 + k, ⟨k, by omega, rfl⟩, ?_⟩
        unfold shiftUp; split_ifs <;> omega
      · refine ⟨k, ⟨k - 1, by omega, by omega⟩, ?_⟩
        unfold shiftUp; split_ifs <;> omega

private lemma perm_range'_erase_map_shiftDown (n x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ n + 1) :
    (((List.range' 1 (n + 1)).erase x).map (shiftDown x)).Perm (List.range' 1 n) := by
  have hnd_e : ((List.range' 1 (n + 1)).erase x).Nodup :=
    List.Nodup.erase x List.nodup_range'
  have hmem_e : ∀ c, c ∈ (List.range' 1 (n + 1)).erase x ↔ c ≠ x ∧ c ∈ List.range' 1 (n + 1) :=
    fun c => List.Nodup.mem_erase_iff List.nodup_range'
  have hnd_l : (((List.range' 1 (n + 1)).erase x).map (shiftDown x)).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_e]
    intro u hu v hv huv
    exact shiftDown_inj_on ((hmem_e u).mp hu).1 ((hmem_e v).mp hv).1 huv
  rw [List.perm_ext_iff_of_nodup hnd_l List.nodup_range']
  intro y
  simp only [List.mem_map, hmem_e, List.mem_range', one_mul]
  constructor
  · rintro ⟨c, ⟨hcx, k, hk, rfl⟩, rfl⟩
    unfold shiftDown
    split_ifs
    · exact ⟨k - 1, by omega, by omega⟩
    · exact ⟨k, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hlt : 1 + k < x
    · refine ⟨1 + k, ⟨by omega, ⟨k, by omega, rfl⟩⟩, ?_⟩
      unfold shiftDown; split_ifs <;> omega
    · refine ⟨1 + k + 1, ⟨by omega, ⟨k + 1, by omega, by omega⟩⟩, ?_⟩
      unfold shiftDown; split_ifs <;> omega

private lemma hatmax_perm_range' (a : List ℕ) (hv : ValidSeq a) :
    (hatmax a).Perm (List.range' 1 a.length) := by
  induction a using List.reverseRecOn with
  | nil => simp [hatmax_nil]
  | append_singleton a x ih =>
    have hv_a : ValidSeq a := by
      intro i hi
      have h := hv i (by simp; omega)
      have hg : (a ++ [x]).getD i 0 = a.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rwa [hg] at h
    have hx := hv a.length (by simp)
    have hxa : (a ++ [x]).getD a.length 0 = x := by
      simp [List.getD_eq_getElem?_getD]
    rw [hxa] at hx
    rw [hatmax_append_singleton, hatStep, List.length_append, List.length_singleton]
    have hp1 : ((hatmax a).map (shiftUp x) ++ [x]).Perm
        ((List.range' 1 a.length).map (shiftUp x) ++ [x]) :=
      ((ih hv_a).map (shiftUp x)).append_right [x]
    exact hp1.trans (perm_range'_map_shiftUp a.length x hx.1 hx.2)

private lemma hatmax_surj (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range' 1 n)) :
    ∃ a : List ℕ, a.length = n ∧ ValidSeq a ∧ hatmax a = w := by
  induction n generalizing w with
  | zero =>
    have hnil : w = [] := by
      simpa using hw.length_eq
    exact ⟨[], rfl, fun i hi => by simp at hi, by simp [hnil, hatmax_nil]⟩
  | succ n ih =>
    have hlen : w.length = n + 1 := by simpa using hw.length_eq
    have hne : w ≠ [] := by intro h; simp [h] at hlen
    let w' := w.dropLast
    let x := w.getLast hne
    have hsplit : w = w' ++ [x] := (List.dropLast_append_getLast hne).symm
    have hlen' : w'.length = n := by
      have := congrArg List.length hsplit
      simp [hlen] at this
      omega
    have hx_mem : x ∈ List.range' 1 (n + 1) := by
      apply hw.subset
      rw [hsplit]
      simp
    simp only [List.mem_range', one_mul] at hx_mem
    rcases hx_mem with ⟨k, hk, hxk⟩
    have hx1 : 1 ≤ x := by omega
    have hx2 : x ≤ n + 1 := by omega
    have hnd_w : w.Nodup := hw.nodup_iff.mpr List.nodup_range'
    have hnotmem : x ∉ w' := by
      rw [hsplit, List.nodup_append] at hnd_w
      intro hx'
      exact hnd_w.2.2 x hx' x (by simp) rfl
    have hw'_perm : w'.Perm ((List.range' 1 (n + 1)).erase x) := by
      have h1 : (w' ++ [x]).Perm (List.range' 1 (n + 1)) := hsplit ▸ hw
      have h2 : (w' ++ [x]).erase x = w' := by
        rw [List.erase_append_right _ hnotmem]
        simp
      have h3 := h1.erase x
      rwa [h2] at h3
    let w0 := w'.map (shiftDown x)
    have hw0_perm : w0.Perm (List.range' 1 n) :=
      (hw'_perm.map (shiftDown x)).trans (perm_range'_erase_map_shiftDown n x hx1 hx2)
    rcases ih w0 hw0_perm with ⟨a0, ha0_len, ha0_val, ha0_hat⟩
    refine ⟨a0 ++ [x], by simp [ha0_len], ?_, ?_⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < a0.length
      · have h := ha0_val i hil
        have hg : (a0 ++ [x]).getD i 0 = a0.getD i 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
        rwa [hg]
      · have hieq : i = a0.length := by omega
        subst hieq
        have hg : (a0 ++ [x]).getD a0.length 0 = x := by
          simp [List.getD_eq_getElem?_getD]
        rw [hg, ha0_len]
        exact ⟨hx1, hx2⟩
    · rw [hatmax_append_singleton, ha0_hat, hatStep, hsplit]
      congr 1
      change (w'.map (shiftDown x)).map (shiftUp x) = w'
      rw [List.map_map]
      have hid : ∀ c ∈ w', (shiftUp x ∘ shiftDown x) c = c := fun c hc =>
        shiftUp_shiftDown_of_ne x c (fun h => hnotmem (h ▸ hc))
      rw [List.map_congr_left hid]
      simp

private lemma isCut_hatStep_lt (d : ℕ) (w : List ℕ) (x k : ℕ) (hk : k < w.length) :
    IsCut d (hatStep w x) k ↔ IsCut d w k := by
  unfold IsCut
  have hlen : (hatStep w x).length = w.length + 1 := by
    simp [hatStep]
  by_cases h1 : 1 ≤ k
  · have hkm1 : k - 1 < w.length := by omega
    have hg_k : (hatStep w x).getD k 0 = shiftUp x (w.getD k 0) :=
      getD_hatStep_lt w x k hk
    have hg_km1 : (hatStep w x).getD (k - 1) 0 = shiftUp x (w.getD (k - 1) 0) :=
      getD_hatStep_lt w x (k - 1) hkm1
    have htake : (hatStep w x).take (k - 1) = (w.take (k - 1)).map (shiftUp x) := by
      unfold hatStep
      rw [List.take_append_of_le_length (by simp; omega), List.map_take]
    rw [hg_k, hg_km1, shiftUp_lt_iff, htake, List.countP_map]
    have hpred : (fun y => decide (shiftUp x (w.getD k 0) < y ∧ y < shiftUp x (w.getD (k - 1) 0))) ∘
        shiftUp x = fun y => decide (w.getD k 0 < y ∧ y < w.getD (k - 1) 0) := by
      funext y
      simp only [Function.comp_apply, shiftUp_lt_iff]
    rw [hpred]
    simp [h1, hk, hlen, show k ≤ w.length by omega]
  · simp [h1]

private lemma countP_between_of_perm (u : List ℕ) (m x y : ℕ)
    (hp : u.Perm (List.range' 1 (m + 1))) (hm : 1 ≤ m)
    (hlast : u.getD m 0 = x) (hprev : u.getD (m - 1) 0 = y + 1) (hxy : x ≤ y) :
    (u.take (m - 1)).countP (fun c => x < c ∧ c < y + 1) = y - x := by
  have hlen : u.length = m + 1 := by simpa using hp.length_eq
  have hnd : u.Nodup := hp.nodup_iff.mpr List.nodup_range'
  have hnd_take : (u.take (m - 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  have hx_mem : x ∈ List.range' 1 (m + 1) := by
    apply hp.subset
    have hm_lt : m < u.length := by omega
    rw [← hlast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
    exact List.getElem_mem hm_lt
  have hy_mem : y + 1 ∈ List.range' 1 (m + 1) := by
    apply hp.subset
    have hkm_lt : m - 1 < u.length := by omega
    rw [← hprev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm_lt, Option.getD_some]
    exact List.getElem_mem hkm_lt
  simp only [List.mem_range', one_mul] at hx_mem hy_mem
  have hx1 : 1 ≤ x := by omega
  have hym : y ≤ m := by omega
  let p : ℕ → Bool := fun c => decide (x < c ∧ c < y + 1)
  have hcount : (u.take (m - 1)).countP (fun c => decide (x < c ∧ c < y + 1)) =
      ((u.take (m - 1)).filter p).toFinset.card := by
    rw [List.countP_eq_length_filter]
    exact (List.toFinset_card_of_nodup (hnd_take.filter p)).symm
  have hset : ((u.take (m - 1)).filter p).toFinset = Finset.Ioo x (y + 1) := by
    ext c
    simp only [List.mem_toFinset, List.mem_filter, p, decide_eq_true_eq, Finset.mem_Ioo]
    constructor
    · exact fun h => h.2
    · intro hc
      refine ⟨?_, hc⟩
      have hc_mem : c ∈ u := by
        apply hp.symm.subset
        simp only [List.mem_range', one_mul]
        exact ⟨c - 1, by omega, by omega⟩
      rw [List.mem_iff_getElem] at hc_mem
      rcases hc_mem with ⟨t, ht, hct⟩
      have htm : t ≠ m := by
        intro h
        have h1 : u.getD m 0 = c := by
          rw [List.getD_eq_getElem?_getD, ← h, List.getElem?_eq_getElem ht, Option.getD_some, hct]
        omega
      have htm1 : t ≠ m - 1 := by
        intro h
        have h1 : u.getD (m - 1) 0 = c := by
          rw [List.getD_eq_getElem?_getD, ← h, List.getElem?_eq_getElem ht, Option.getD_some, hct]
        omega
      have hlt : t < m - 1 := by omega
      rw [List.mem_iff_getElem]
      exact ⟨t, by simp [hlen]; omega, by simpa [List.getElem_take] using hct⟩
  change (u.take (m - 1)).countP (fun c => decide (x < c ∧ c < y + 1)) = y - x
  rw [hcount, hset, Nat.card_Ioo]
  omega

private lemma isCut_hatmax_iff (d : ℕ) (a : List ℕ) (hv : ValidSeq a)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < a.length) :
    IsCut d (hatmax a) k ↔ ¬ (a.getD (k - 1) 0 < a.getD k 0 + d) := by
  induction a using List.reverseRecOn with
  | nil => simp at hk2
  | append_singleton a x ih =>
    have hv_a : ValidSeq a := by
      intro i hi
      have h := hv i (by simp; omega)
      have hg : (a ++ [x]).getD i 0 = a.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rwa [hg] at h
    have hx := hv a.length (by simp)
    have hxa : (a ++ [x]).getD a.length 0 = x := by
      simp [List.getD_eq_getElem?_getD]
    rw [hxa] at hx
    rw [hatmax_append_singleton]
    by_cases hlt : k < a.length
    · rw [isCut_hatStep_lt d (hatmax a) x k (by rw [hatmax_length]; exact hlt),
        ih hv_a hlt]
      have hgk : (a ++ [x]).getD k 0 = a.getD k 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hgkm1 : (a ++ [x]).getD (k - 1) 0 = a.getD (k - 1) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k - 1 < a.length)]
      rw [hgk, hgkm1]
    · have hkeq : k = a.length := by simp at hk2; omega
      subst hkeq
      set m := a.length with hm_def
      have hga_k : (a ++ [x]).getD m 0 = x := by
        simp [hm_def, List.getD_eq_getElem?_getD]
      have hkm1_lt : m - 1 < m := by omega
      have hga_km1 : (a ++ [x]).getD (m - 1) 0 = a.getD (m - 1) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkm1_lt]
      set y := a.getD (m - 1) 0 with hy_def
      have hw_last : (hatmax a).getD (m - 1) 0 = y := by
        have h1 := hatmax_getD_last_of_lt a (m - 1) hkm1_lt
        have h2 : m - 1 + 1 = m := by omega
        rw [h2, List.take_length] at h1
        exact h1
      have hu_last : (hatStep (hatmax a) x).getD m 0 = x := by
        rw [hm_def, ← hatmax_length a, getD_hatStep_last]
      have hu_prev : (hatStep (hatmax a) x).getD (m - 1) 0 = shiftUp x y := by
        rw [getD_hatStep_lt (hatmax a) x (m - 1) (by rw [hatmax_length]; exact hkm1_lt), hw_last]
      have hu_perm : (hatStep (hatmax a) x).Perm (List.range' 1 (m + 1)) := by
        rw [← hatmax_append_singleton]
        simpa [hm_def] using hatmax_perm_range' (a ++ [x]) hv
      have hu_len : (hatStep (hatmax a) x).length = m + 1 := by
        simp [hatStep, hatmax_length, hm_def]
      rw [hga_k, hga_km1]
      unfold IsCut
      rw [hu_last, hu_prev, hu_len]
      by_cases hxy : x ≤ y
      · have hsu : shiftUp x y = y + 1 := by simp [shiftUp, hxy]
        rw [hsu]
        have hcnt := countP_between_of_perm (hatStep (hatmax a) x) m x y hu_perm hk1
          hu_last (by rwa [hsu] at hu_prev) hxy
        rw [hcnt]
        simp only [hk1, Nat.lt_succ_self, true_and]
        omega
      · have hsu : shiftUp x y = y := by simp [shiftUp, hxy]
        rw [hsu]
        constructor
        · intro h; omega
        · intro h; omega

private lemma ascD_take_succ (d : ℕ) (a : List ℕ) (k : ℕ) (hk : k < a.length) :
    ascD d (a.take (k + 1)) =
      ascD d (a.take k) + if k = 0 ∨ a.getD (k - 1) 0 < a.getD k 0 + d then 1 else 0 := by
  unfold ascD
  have hl1 : (a.take (k + 1)).length = k + 1 := by
    rw [List.length_take_of_le (by omega)]
  have hl0 : (a.take k).length = k := by
    rw [List.length_take_of_le (Nat.le_of_lt hk)]
  rw [hl1, hl0, Finset.range_add_one, Finset.filter_insert]
  have hmem_eq : ∀ j ∈ Finset.range k,
      (j = 0 ∨ (a.take (k + 1)).getD (j - 1) 0 < (a.take (k + 1)).getD j 0 + d) ↔
      (j = 0 ∨ (a.take k).getD (j - 1) 0 < (a.take k).getD j 0 + d) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : (a.take (k + 1)).getD j 0 = a.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : j < k + 1)]
    have h2 : (a.take k).getD j 0 = a.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    have h3 : (a.take (k + 1)).getD (j - 1) 0 = a.getD (j - 1) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : j - 1 < k + 1)]
    have h4 : (a.take k).getD (j - 1) 0 = a.getD (j - 1) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : j - 1 < k)]
    rw [h1, h2, h3, h4]
  have hfilt : (Finset.range k).filter
      (fun j => j = 0 ∨ (a.take (k + 1)).getD (j - 1) 0 < (a.take (k + 1)).getD j 0 + d) =
    (Finset.range k).filter
      (fun j => j = 0 ∨ (a.take k).getD (j - 1) 0 < (a.take k).getD j 0 + d) :=
    Finset.filter_congr hmem_eq
  have hgk : (a.take (k + 1)).getD k 0 = a.getD k 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self k)]
  have hgkm1 : (a.take (k + 1)).getD (k - 1) 0 = a.getD (k - 1) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : k - 1 < k + 1)]
  rw [hgk, hgkm1, hfilt]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · omega

private lemma ascD_le_length (d : ℕ) (a : List ℕ) : ascD d a ≤ a.length := by
  unfold ascD
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma ascD_take_mono_step (d : ℕ) (a : List ℕ) (k : ℕ) (hk : k < a.length) :
    ascD d (a.take k) ≤ ascD d (a.take (k + 1)) ∧
    ascD d (a.take (k + 1)) ≤ ascD d (a.take k) + 1 := by
  rw [ascD_take_succ d a k hk]
  split_ifs <;> omega

private lemma ascD_take_le_add_diff (d : ℕ) (a : List ℕ) (k j : ℕ)
    (hkj : k ≤ j) (hj : j < a.length) :
    ascD d (a.take (j + 1)) ≤ ascD d (a.take (k + 1)) + (j - k) := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; omega
  | succ j ih =>
    by_cases h : k = j + 1
    · subst h; omega
    · have h1 := ih (by omega) (by omega)
      have h2 := (ascD_take_mono_step d a (j + 1) hj).2
      omega

private lemma blockIndex_add_ascD (d : ℕ) (a : List ℕ) (hv : ValidSeq a)
    (k : ℕ) (hk : k < a.length) :
    blockIndex d (hatmax a) k + ascD d (a.take (k + 1)) = k + 2 := by
  induction k with
  | zero =>
    have hb : blockIndex d (hatmax a) 0 = 1 := by
      unfold blockIndex IsCut
      simp
    have ha : ascD d (a.take 1) = 1 := by
      rw [ascD_take_succ d a 0 hk]
      simp [ascD]
    rw [hb, ha]
  | succ k ih =>
    have ih' := ih (by omega)
    have hbi : blockIndex d (hatmax a) (k + 1) =
        blockIndex d (hatmax a) k + if IsCut d (hatmax a) (k + 1) then 1 else 0 := by
      unfold blockIndex
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · omega
    have hcut := isCut_hatmax_iff d a hv (k + 1) (by omega) hk
    have hasc := ascD_take_succ d a (k + 1) hk
    rw [hbi, hasc]
    by_cases h : a.getD k 0 < a.getD (k + 1) 0 + d
    · have hnc : ¬ IsCut d (hatmax a) (k + 1) := by rw [hcut]; simpa using h
      rw [if_neg hnc, if_pos (Or.inr (by simpa using h))]
      omega
    · have hc : IsCut d (hatmax a) (k + 1) := by rw [hcut]; simpa using h
      rw [if_pos hc, if_neg (by simpa [List.getD_eq_getElem?_getD] using h)]
      omega

private lemma hatmax_entry_add_rightAsc (a : List ℕ) (k : ℕ) (hk : k < a.length) :
    (hatmax a).getD k 0 +
      ((Finset.Ioo k a.length).filter
        (fun j => (hatmax a).getD k 0 < (hatmax a).getD j 0)).card + k + 1 =
    a.getD k 0 + a.length := by
  induction a using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton a x ih =>
    rw [hatmax_append_singleton, List.length_append, List.length_singleton]
    by_cases hlt : k < a.length
    · have ih' := ih hlt
      have hgk : (hatStep (hatmax a) x).getD k 0 = shiftUp x ((hatmax a).getD k 0) :=
        getD_hatStep_lt (hatmax a) x k (by rw [hatmax_length]; exact hlt)
      have hga : (a ++ [x]).getD k 0 = a.getD k 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hIoo : Finset.Ioo k (a.length + 1) = insert a.length (Finset.Ioo k a.length) := by
        ext j
        simp only [Finset.mem_Ioo, Finset.mem_insert]
        omega
      have hfilt : (Finset.Ioo k a.length).filter
          (fun j => shiftUp x ((hatmax a).getD k 0) < (hatStep (hatmax a) x).getD j 0) =
        (Finset.Ioo k a.length).filter
          (fun j => (hatmax a).getD k 0 < (hatmax a).getD j 0) := by
        apply Finset.filter_congr
        intro j hj
        rw [Finset.mem_Ioo] at hj
        rw [getD_hatStep_lt (hatmax a) x j (by rw [hatmax_length]; exact hj.2), shiftUp_lt_iff]
      have hlast : (hatStep (hatmax a) x).getD a.length 0 = x := by
        rw [← hatmax_length a, getD_hatStep_last]
      rw [hgk, hga, hIoo, Finset.filter_insert, hfilt, hlast]
      by_cases hlt_x : (hatmax a).getD k 0 < x
      · have hsu_lt : shiftUp x ((hatmax a).getD k 0) < x :=
          (shiftUp_lt_self_iff x _).mpr hlt_x
        have hsu_eq : shiftUp x ((hatmax a).getD k 0) = (hatmax a).getD k 0 := by
          unfold shiftUp; split_ifs <;> omega
        rw [if_pos hsu_lt, hsu_eq, Finset.card_insert_of_notMem (by simp)]
        omega
      · have hsu_nlt : ¬ shiftUp x ((hatmax a).getD k 0) < x := by
          rw [shiftUp_lt_self_iff]; exact hlt_x
        have hsu_eq : shiftUp x ((hatmax a).getD k 0) = (hatmax a).getD k 0 + 1 := by
          unfold shiftUp; split_ifs <;> omega
        rw [if_neg hsu_nlt, hsu_eq]
        omega
    · have hkeq : k = a.length := by simp at hk; omega
      subst hkeq
      have hgk : (hatStep (hatmax a) x).getD a.length 0 = x := by
        rw [← hatmax_length a, getD_hatStep_last]
      have hga : (a ++ [x]).getD a.length 0 = x := by simp [List.getD_eq_getElem?_getD]
      have hIoo : Finset.Ioo a.length (a.length + 1) = ∅ := by
        ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hgk, hga, hIoo]
      simp; omega

private lemma subdiag_iff_rightAsc (d : ℕ) (a : List ℕ) (hv : ValidSeq a)
    (k : ℕ) (hk : k < a.length) :
    (hatmax a).getD k 0 + blockIndex d (hatmax a) k ≤ a.length + 1 ↔
      a.getD k 0 ≤ ascD d (a.take (k + 1)) +
        ((Finset.Ioo k a.length).filter
          (fun j => (hatmax a).getD k 0 < (hatmax a).getD j 0)).card := by
  have h1 := blockIndex_add_ascD d a hv k hk
  have h2 := hatmax_entry_add_rightAsc a k hk
  omega

private lemma isDAscentSeq_valid (d : ℕ) (a : List ℕ) (ha : IsDAscentSeq d a) : ValidSeq a := by
  intro i hi
  have h := ha i hi
  have hl : ascD d (a.take i) ≤ i :=
    (ascD_le_length d (a.take i)).trans (by simp [Nat.le_of_lt hi])
  omega

private lemma isDAscentSeq_strong (d : ℕ) (a : List ℕ) (ha : IsDAscentSeq d a)
    (k : ℕ) (hk : k < a.length) :
    a.getD k 0 ≤ ascD d (a.take (k + 1)) := by
  induction k with
  | zero =>
    have h := (ha 0 hk).2
    rw [ascD_take_succ d a 0 hk]
    simp [ascD] at h ⊢
    omega
  | succ k ih =>
    have h := (ha (k + 1) hk).2
    have hsucc := ascD_take_succ d a (k + 1) hk
    by_cases hasc : a.getD k 0 < a.getD (k + 1) 0 + d
    · rw [hsucc, if_pos (Or.inr (by simpa using hasc))]; omega
    · have ih' := ih (by omega)
      have hmono := (ascD_take_mono_step d a (k + 1) hk).1
      omega

private lemma subdiag_implies_strong (d : ℕ) (a : List ℕ) (hv : ValidSeq a)
    (hsub : IsBlockSubdiagonal d (hatmax a)) :
    ∀ k < a.length, a.getD k 0 ≤ ascD d (a.take (k + 1)) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i0, hi0, hbad⟩
  let defic : ℕ → ℕ := fun k => a.getD k 0 - ascD d (a.take (k + 1))
  have hne : (Finset.range a.length).Nonempty := ⟨i0, Finset.mem_range.mpr hi0⟩
  have hmax_ex := Finset.exists_max_image (Finset.range a.length) defic hne
  rcases hmax_ex with ⟨k0, hk0_mem, hk0_max⟩
  let m := defic k0
  have hm_pos : 1 ≤ m := by
    have hle := hk0_max i0 (Finset.mem_range.mpr hi0)
    change defic i0 ≤ m at hle
    dsimp [defic] at hle
    omega
  let maxSet := (Finset.range a.length).filter (fun k => defic k = m)
  have hmaxSet_ne : maxSet.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨hk0_mem, rfl⟩⟩
  let k := maxSet.max' hmaxSet_ne
  have hk_mem : k ∈ maxSet := Finset.max'_mem maxSet hmaxSet_ne
  have hk_lt : k < a.length := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_def : defic k = m := (Finset.mem_filter.mp hk_mem).2
  have hk_gt : ∀ j, k < j → j < a.length → defic j < m := by
    intro j hkj hj
    have hle := hk0_max j (Finset.mem_range.mpr hj)
    change defic j ≤ m at hle
    by_contra hge
    have heq : defic j = m := by omega
    have hj_in : j ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, heq⟩
    have hj_le_k : j ≤ k := Finset.le_max' maxSet j hj_in
    omega
  have hsub_k := hsub k (by rw [hatmax_length]; exact hk_lt)
  rw [hatmax_length] at hsub_k
  have hr_k := (subdiag_iff_rightAsc d a hv k hk_lt).mp hsub_k
  let S := (Finset.Ioo k a.length).filter
    (fun j => (hatmax a).getD k 0 < (hatmax a).getD j 0)
  have hS_ne : S.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [S]
    dsimp [defic] at hk_def
    omega
  let j := S.min' hS_ne
  have hj_mem : j ∈ S := Finset.min'_mem S hS_ne
  have hkj : k < j := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj_mem).1).1
  have hj_lt : j < a.length := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj_mem).1).2
  have hwk_lt_wj : (hatmax a).getD k 0 < (hatmax a).getD j 0 :=
    (Finset.mem_filter.mp hj_mem).2
  have hno_between : ∀ t ∈ Finset.Ioo k j,
      ¬ ((hatmax (a.take j)).getD k 0 < (hatmax (a.take j)).getD t 0) := by
    intro t ht hlt
    rw [Finset.mem_Ioo] at ht
    have ht_lt : t < a.length := by omega
    have hlt_full : (hatmax a).getD k 0 < (hatmax a).getD t 0 :=
      (hatmax_take_lt_iff a j k t hkj ht.2 (Nat.le_of_lt hj_lt)).mpr hlt
    have ht_in : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨ht.1, ht_lt⟩, hlt_full⟩
    have hj_le_t : j ≤ t := Finset.min'_le S t ht_in
    omega
  have hcard0 : ((Finset.Ioo k (a.take j).length).filter
      (fun t => (hatmax (a.take j)).getD k 0 < (hatmax (a.take j)).getD t 0)).card = 0 := by
    rw [List.length_take_of_le (Nat.le_of_lt hj_lt)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hno_between
  have hpos_j := hatmax_entry_add_rightAsc (a.take j) k (by simp [Nat.le_of_lt hj_lt]; exact hkj)
  rw [hcard0, List.length_take_of_le (Nat.le_of_lt hj_lt)] at hpos_j
  have hga_k : (a.take j).getD k 0 = a.getD k 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkj]
  rw [hga_k] at hpos_j
  have hwk_lt_aj : (hatmax (a.take j)).getD k 0 < a.getD j 0 := by
    have h1 : (hatmax (a.take (j + 1))).getD k 0 < (hatmax (a.take (j + 1))).getD j 0 :=
      (hatmax_take_lt_iff a (j + 1) k j (by omega) (Nat.lt_succ_self j) (by omega)).mp hwk_lt_wj
    have htake : a.take (j + 1) = a.take j ++ [a.getD j 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
    have hlast_j : (hatStep (hatmax (a.take j)) (a.getD j 0)).getD j 0 = a.getD j 0 := by
      have hlj : (hatmax (a.take j)).length = j := by
        rw [hatmax_length, List.length_take_of_le (Nat.le_of_lt hj_lt)]
      have hgl := getD_hatStep_last (hatmax (a.take j)) (a.getD j 0)
      rwa [hlj] at hgl
    rw [htake, hatmax_append_singleton,
      getD_hatStep_lt (hatmax (a.take j)) (a.getD j 0) k
        (by rw [hatmax_length, List.length_take_of_le (Nat.le_of_lt hj_lt)]; exact hkj),
      hlast_j, shiftUp_lt_self_iff] at h1
    exact h1
  have hasc_bound := ascD_take_le_add_diff d a k j (Nat.le_of_lt hkj) hj_lt
  have hdef_j := hk_gt j hkj hj_lt
  dsimp [defic] at hk_def hdef_j
  omega

private lemma strong_implies_isDAscentSeq (d : ℕ) (a : List ℕ) (hv : ValidSeq a)
    (hs : ∀ k < a.length, a.getD k 0 ≤ ascD d (a.take (k + 1))) :
    IsDAscentSeq d a := by
  intro i hi
  refine ⟨(hv i hi).1, ?_⟩
  have h1 := hs i hi
  have h2 := (ascD_take_mono_step d a i hi).2
  omega

end OMA.S_d_ascent_subdiagonal_proof

theorem OMA.solution : type_of% @OMA.S_d_ascent_subdiagonal.main := by
  intro d n w hw
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hv := OMA.S_d_ascent_subdiagonal_proof.isDAscentSeq_valid d a ha
    intro k hk
    rw [OMA.S_d_ascent_subdiagonal_proof.hatmax_length] at hk ⊢
    rw [OMA.S_d_ascent_subdiagonal_proof.subdiag_iff_rightAsc d a hv k hk]
    have h := OMA.S_d_ascent_subdiagonal_proof.isDAscentSeq_strong d a ha k hk
    omega
  · intro hsub
    rcases OMA.S_d_ascent_subdiagonal_proof.hatmax_surj n w hw with ⟨a, -, hv, rfl⟩
    refine ⟨a, ?_, rfl⟩
    have hs := OMA.S_d_ascent_subdiagonal_proof.subdiag_implies_strong d a hv hsub
    exact OMA.S_d_ascent_subdiagonal_proof.strong_implies_isDAscentSeq d a hv hs
