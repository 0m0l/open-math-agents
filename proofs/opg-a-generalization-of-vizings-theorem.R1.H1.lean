import OMAReductions.R_opg_a_generalization_of_vizings_theorem_R1

-- Step opg-a-generalization-of-vizings-theorem.R1.H1
-- Credit: @xor2k

open scoped Classical

namespace VizingProof

private def Proper {V : Type} [DecidableEq V] {r : ℕ}
    (F : Finset (Finset V)) (c : Finset V → Fin (r + 1)) : Prop :=
  ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ v, v ∈ e → v ∈ e' → c e ≠ c e'

private def Missing {V : Type} [DecidableEq V] {r : ℕ}
    (F : Finset (Finset V)) (c : Finset V → Fin (r + 1)) (v : V) (α : Fin (r + 1)) : Prop :=
  ∀ e ∈ F, v ∈ e → c e ≠ α

private lemma exists_missing {V : Type} [DecidableEq V] {r : ℕ}
    (F : Finset (Finset V)) (c : Finset V → Fin (r + 1)) (v : V)
    (hdeg : (F.filter (fun e => v ∈ e)).card ≤ r) :
    ∃ α : Fin (r + 1), Missing F c v α := by
  have hlt : ((F.filter (fun e => v ∈ e)).image c).card <
      (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt (Nat.lt_succ_of_le hdeg)
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨α, fun e he hv hce => hα ?_⟩
  rw [← hce]
  exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨he, hv⟩)

private def IsFan {V : Type} [DecidableEq V] {r : ℕ}
    (F : Finset (Finset V)) (c : Finset V → Fin (r + 1)) (x y : V) (L : List V) : Prop :=
  L.Nodup ∧ (∃ h : L ≠ [], L.head h = y) ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length),
    ({x, L[i + 1]} : Finset V) ∈ F ∧ Missing F c L[i] (c {x, L[i + 1]})

private lemma not_mem_fan_center {V : Type} [DecidableEq V] {r : ℕ}
    {F : Finset (Finset V)} {c : Finset V → Fin (r + 1)} {x y : V} {L : List V}
    (hcard : ∀ e ∈ F, e.card = 2) (hxy : x ≠ y) (hfan : IsFan F c x y L) :
    x ∉ L := by
  intro hx
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
  rcases i with _ | i
  · obtain ⟨hne, hhead⟩ := hfan.2.1
    have h0 : L[0] = y := by rw [← List.head_eq_getElem_zero hne]; exact hhead
    exact hxy (hxi.symm.trans h0)
  · have hmem := (hfan.2.2 i hi).1
    have hc2 := hcard _ hmem
    rw [hxi, Finset.pair_eq_singleton, Finset.card_singleton] at hc2
    omega

private lemma isFan_take {V : Type} [DecidableEq V] {r : ℕ}
    {F : Finset (Finset V)} {c : Finset V → Fin (r + 1)} {x y : V} {L : List V}
    (hfan : IsFan F c x y L) (m : ℕ) (hm : m < L.length) :
    IsFan F c x y (L.take (m + 1)) := by
  refine ⟨hfan.1.sublist (List.take_sublist _ _), ?_, ?_⟩
  · have hlen : (L.take (m + 1)).length = m + 1 := by simp [Nat.min_eq_left (Nat.succ_le_of_lt hm)]
    have hne : L.take (m + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    refine ⟨hne, ?_⟩
    rw [List.head_eq_getElem_zero hne]
    simp only [List.getElem_take]
    obtain ⟨hneL, hheadL⟩ := hfan.2.1
    rw [← List.head_eq_getElem_zero hneL]
    exact hheadL
  · intro i hi
    have hlen : (L.take (m + 1)).length = m + 1 := by simp [Nat.min_eq_left (Nat.succ_le_of_lt hm)]
    have hiL : i + 1 < L.length := by omega
    simpa [List.getElem_take] using hfan.2.2 i hiL

private lemma isFan_concat {V : Type} [DecidableEq V] {r : ℕ}
    {F : Finset (Finset V)} {c : Finset V → Fin (r + 1)} {x y w : V} {L : List V}
    (hfan : IsFan F c x y L) (hw : w ∉ L) (hedge : ({x, w} : Finset V) ∈ F)
    (hmiss : Missing F c (L[L.length - 1]'(by
      obtain ⟨hne, _⟩ := hfan.2.1
      have := List.length_pos_iff_ne_nil.mpr hne
      omega)) (c {x, w})) :
    IsFan F c x y (L ++ [w]) := by
  obtain ⟨hne, hhead⟩ := hfan.2.1
  have hLpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hne
  refine ⟨List.nodup_append.mpr ⟨hfan.1, List.nodup_singleton w, fun a ha b hb hab => by
    simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hw ha⟩, ?_, ?_⟩
  · refine ⟨by simp, ?_⟩
    rw [List.head_append_of_ne_nil hne]
    exact hhead
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < L.length
    · have hi' : i < L.length := by omega
      rw [List.getElem_append_left hi', List.getElem_append_left hlt]
      exact hfan.2.2 i hlt
    · have heq : i + 1 = L.length := by omega
      have hi_eq : i = L.length - 1 := by omega
      have hi' : i < L.length := by omega
      rw [List.getElem_append_left hi']
      have hget : (L ++ [w])[i + 1]'(by simp; omega) = w := by
        rw [List.getElem_append_right (by omega)]
        simp [heq]
      rw [hget]
      refine ⟨hedge, ?_⟩
      simpa [hi_eq] using hmiss

private lemma shiftFan {V : Type} [DecidableEq V] {r : ℕ}
    {F : Finset (Finset V)} {x y : V}
    (hcard : ∀ e ∈ F, e.card = 2) (hxy : x ≠ y) (hnotmem : ({x, y} : Finset V) ∉ F) :
    ∀ (n : ℕ) (L : List V) (c : Finset V → Fin (r + 1)) (β : Fin (r + 1))
      (hlen : L.length = n + 1),
      Proper F c →
      IsFan F c x y L →
      Missing F c x β →
      Missing F c (L[n]'(by omega)) β →
      ∃ c' : Finset V → Fin (r + 1), Proper (insert {x, y} F) c'
  | 0, L, c, β, hlen, hprop, hfan, hmx, hmL => by
    have hy0 : L[0]'(by omega) = y := by
      obtain ⟨hne, hhead⟩ := hfan.2.1
      rw [← List.head_eq_getElem_zero hne]
      exact hhead
    rw [hy0] at hmL
    refine ⟨Function.update c {x, y} β, ?_⟩
    intro e he e' he' hne v hve hve'
    by_cases he0 : e = {x, y}
    · subst he0
      have he'F : e' ∈ F := (Finset.mem_insert.mp he').resolve_left hne.symm
      rw [Function.update_self, Function.update_of_ne hne.symm]
      rcases Finset.mem_insert.mp hve with rfl | hvy
      · exact (hmx e' he'F hve').symm
      · rw [Finset.mem_singleton.mp hvy] at hve'
        exact (hmL e' he'F hve').symm
    · have heF : e ∈ F := (Finset.mem_insert.mp he).resolve_left he0
      by_cases he'0 : e' = {x, y}
      · subst he'0
        rw [Function.update_self, Function.update_of_ne he0]
        rcases Finset.mem_insert.mp hve' with rfl | hvy
        · exact hmx e heF hve
        · rw [Finset.mem_singleton.mp hvy] at hve
          exact hmL e heF hve
      · have he'F : e' ∈ F := (Finset.mem_insert.mp he').resolve_left he'0
        rw [Function.update_of_ne he0, Function.update_of_ne he'0]
        exact hprop e heF e' he'F hne v hve hve'
  | n + 1, L, c, β, hlen, hprop, hfan, hmx, hmL => by
    let u : V := L[n]'(by omega)
    let v : V := L[n + 1]'(by omega)
    have hstep := hfan.2.2 n (by omega)
    have hxvF : ({x, v} : Finset V) ∈ F := hstep.1
    set γ : Fin (r + 1) := c {x, v}
    have hmuγ : Missing F c u γ := hstep.2
    have hγneβ : γ ≠ β := hmx {x, v} hxvF (by simp)
    have hxnotL : x ∉ L := not_mem_fan_center hcard hxy hfan
    let c₁ : Finset V → Fin (r + 1) := Function.update c {x, v} β
    have hprop₁ : Proper F c₁ := by
      intro e he e' he' hne w hwe hwe'
      dsimp only [c₁]
      by_cases hexv : e = {x, v}
      · subst hexv
        rw [Function.update_self, Function.update_of_ne hne.symm]
        rcases Finset.mem_insert.mp hwe with rfl | hwv
        · exact (hmx e' he' hwe').symm
        · rw [Finset.mem_singleton.mp hwv] at hwe'
          exact (hmL e' he' hwe').symm
      · by_cases he'xv : e' = {x, v}
        · subst he'xv
          rw [Function.update_self, Function.update_of_ne hexv]
          rcases Finset.mem_insert.mp hwe' with rfl | hwv
          · exact hmx e he hwe
          · rw [Finset.mem_singleton.mp hwv] at hwe
            exact hmL e he hwe
        · rw [Function.update_of_ne hexv, Function.update_of_ne he'xv]
          exact hprop e he e' he' hne w hwe hwe'
    have hmxγ : Missing F c₁ x γ := by
      intro e he hxe
      dsimp only [c₁]
      by_cases hexv : e = {x, v}
      · subst hexv
        rw [Function.update_self]
        exact hγneβ.symm
      · rw [Function.update_of_ne hexv]
        exact hprop e he {x, v} hxvF hexv x hxe (by simp)
    have hnotmem_pair : ∀ j (hj : j < n + 1), L[j]'(by omega) ∉ ({x, v} : Finset V) := by
      intro j hj hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact hxnotL (h1 ▸ List.getElem_mem _)
      · have heq : L[j]'(by omega) = L[n + 1]'(by omega) := Finset.mem_singleton.mp h2
        have hidx := (List.Nodup.getElem_inj_iff hfan.1).mp heq
        omega
    have hmuγ₁ : Missing F c₁ u γ := by
      intro e he hue
      have hexv : e ≠ {x, v} := fun h => hnotmem_pair n (by omega) (h ▸ hue)
      dsimp only [c₁]
      rw [Function.update_of_ne hexv]
      exact hmuγ e he hue
    have hL'_len : (L.take (n + 1)).length = n + 1 := by simp [hlen]
    have hfan₁ : IsFan F c₁ x y (L.take (n + 1)) := by
      have hfan_base := isFan_take hfan n (by omega)
      refine ⟨hfan_base.1, hfan_base.2.1, ?_⟩
      intro i hi
      have hi' : i + 1 < n + 1 := by rw [hL'_len] at hi; exact hi
      have hbase := hfan_base.2.2 i hi
      have hget1 : (L.take (n + 1))[i + 1]'hi = L[i + 1]'(by omega) := List.getElem_take
      have hget0 : (L.take (n + 1))[i]'(by omega) = L[i]'(by omega) := List.getElem_take
      have hne_edge : ({x, (L.take (n + 1))[i + 1]'hi} : Finset V) ≠ {x, v} := by
        intro h
        have hmem : L[i + 1]'(by omega) ∈ ({x, v} : Finset V) := by
          rw [← hget1, ← h]; simp
        exact hnotmem_pair (i + 1) hi' hmem
      refine ⟨hbase.1, ?_⟩
      have hc₁_eq : c₁ {x, (L.take (n + 1))[i + 1]'hi} = c {x, (L.take (n + 1))[i + 1]'hi} :=
        Function.update_of_ne hne_edge β c
      rw [hc₁_eq]
      intro e he hmem
      have he_ne : e ≠ {x, v} := fun h => by
        rw [hget0] at hmem
        exact hnotmem_pair i (by omega) (h ▸ hmem)
      dsimp only [c₁]
      rw [Function.update_of_ne he_ne]
      exact hbase.2 e he hmem
    have hmL' : Missing F c₁ ((L.take (n + 1))[n]'(by omega)) γ := by
      simpa [List.getElem_take, u] using hmuγ₁
    exact shiftFan hcard hxy hnotmem n (L.take (n + 1)) c₁ γ hL'_len hprop₁ hfan₁ hmxγ hmL'

private lemma connected_edges_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (E_C : Finset (Finset V)) (C : Finset V) (x : V)
    (hC : ∀ v, v ∈ C ↔ H.Reachable x v)
    (hadj_mem : ∀ u v, u ∈ C → v ∈ C → H.Adj u v → ({u, v} : Finset V) ∈ E_C) :
    C.card - 1 ≤ E_C.card := by
  have hx : x ∈ C := (hC x).mpr (SimpleGraph.Reachable.refl x)
  suffices ∀ (k : ℕ) (S : Finset V) (T : Finset (Finset V)),
      S ⊆ C → T ⊆ E_C → x ∈ S →
      (∀ e ∈ T, ∀ w ∈ e, w ∈ S) →
      T.card + 1 = S.card →
      C.card - S.card = k →
      C.card - 1 ≤ E_C.card by
    exact this (C.card - 1) {x} ∅ (Finset.singleton_subset_iff.mpr hx) (Finset.empty_subset _)
      (Finset.mem_singleton_self x) (by simp) (by simp) (by simp)
  intro k
  induction k with
  | zero =>
    intro S T _ hTE _ _ hcard hdiff
    have hTle : T.card ≤ E_C.card := Finset.card_le_card hTE
    omega
  | succ k ih =>
    intro S T hSC hTE hxS hTS hcard hdiff
    have hne : (C \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hCS : C ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hCS
      omega
    obtain ⟨target, htarget⟩ := hne
    have htC : target ∈ C := (Finset.mem_sdiff.mp htarget).1
    have htS : target ∉ S := (Finset.mem_sdiff.mp htarget).2
    obtain ⟨w⟩ := (hC target).mp htC
    have hwalk_cross : ∀ {a b : V} (p : H.Walk a b), a ∈ S → b ∉ S →
        (∀ z ∈ p.support, z ∈ C) → ∃ u ∈ S, ∃ v ∉ S, v ∈ C ∧ H.Adj u v := by
      intro a b p
      induction p with
      | nil => intro ha hb _; exact absurd ha hb
      | @cons a z b hadj q ihq =>
        intro ha hb hsupp
        have hzC : z ∈ C := hsupp z (by simp)
        by_cases hzS : z ∈ S
        · exact ihq hzS hb (fun y hy => hsupp y (by simp [hy]))
        · exact ⟨a, ha, z, hzS, hzC, hadj⟩
    have hwC : ∀ z ∈ w.support, z ∈ C := fun z hz => (hC z).mpr ⟨w.takeUntil z hz⟩
    obtain ⟨u, huS, v, hvS, hvC, huv⟩ := hwalk_cross w hxS htS hwC
    have hpairE : ({u, v} : Finset V) ∈ E_C := hadj_mem u v (hSC huS) hvC huv
    have hpairT : ({u, v} : Finset V) ∉ T := fun h => hvS (hTS {u, v} h v (by simp))
    refine ih (insert v S) (insert {u, v} T)
      (Finset.insert_subset_iff.mpr ⟨hvC, hSC⟩)
      (Finset.insert_subset_iff.mpr ⟨hpairE, hTE⟩)
      (Finset.mem_insert_of_mem hxS) ?_ ?_ ?_
    · intro e he z hz
      rcases Finset.mem_insert.mp he with rfl | heT
      · rcases Finset.mem_insert.mp hz with rfl | hzv
        · exact Finset.mem_insert_of_mem huS
        · rw [Finset.mem_singleton.mp hzv]; exact Finset.mem_insert_self v S
      · exact Finset.mem_insert_of_mem (hTS e heT z hz)
    · rw [Finset.card_insert_of_notMem hpairT, Finset.card_insert_of_notMem hvS]
      omega
    · rw [Finset.card_insert_of_notMem hvS]
      have hSle : S.card ≤ C.card := Finset.card_le_card hSC
      omega

private lemma handshaking_finset {V : Type} [DecidableEq V]
    (C : Finset V) (E_C : Finset (Finset V))
    (hcard : ∀ e ∈ E_C, e.card = 2)
    (hsub : ∀ e ∈ E_C, e ⊆ C) :
    ∑ v ∈ C, (E_C.filter (fun e => v ∈ e)).card = 2 * E_C.card := by
  have h1 : ∀ v ∈ C, (E_C.filter (fun e => v ∈ e)).card = ∑ e ∈ E_C, if v ∈ e then 1 else 0 := by
    intro v _; rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ e ∈ E_C, (∑ v ∈ C, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [← Finset.card_filter]
    have heq : C.filter (fun v => v ∈ e) = e := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub e he h, h⟩⟩
    rw [heq, hcard e he]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma not_three_low_deg {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (E_C : Finset (Finset V)) (C : Finset V) (x u v : V)
    (hC : ∀ w, w ∈ C ↔ H.Reachable x w)
    (hcard : ∀ e ∈ E_C, e.card = 2)
    (hsub : ∀ e ∈ E_C, e ⊆ C)
    (hadj_mem : ∀ a b, a ∈ C → b ∈ C → H.Adj a b → ({a, b} : Finset V) ∈ E_C)
    (hdeg2 : ∀ w ∈ C, (E_C.filter (fun e => w ∈ e)).card ≤ 2)
    (huC : u ∈ C) (hvC : v ∈ C)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hdx : (E_C.filter (fun e => x ∈ e)).card ≤ 1)
    (hdu : (E_C.filter (fun e => u ∈ e)).card ≤ 1)
    (hdv : (E_C.filter (fun e => v ∈ e)).card ≤ 1) : False := by
  have hxC : x ∈ C := (hC x).mpr (SimpleGraph.Reachable.refl x)
  have hlb := connected_edges_lower_bound H E_C C x hC hadj_mem
  have hhs := handshaking_finset C E_C hcard hsub
  have hsum_add : (∑ w ∈ C, (2 - (E_C.filter (fun e => w ∈ e)).card)) +
      (∑ w ∈ C, (E_C.filter (fun e => w ∈ e)).card) = 2 * C.card := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ w ∈ C, (2 - (E_C.filter (fun e => w ∈ e)).card) +
        (E_C.filter (fun e => w ∈ e)).card = 2 := fun w hw => Nat.sub_add_cancel (hdeg2 w hw)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_le : ∑ w ∈ C, (2 - (E_C.filter (fun e => w ∈ e)).card) ≤ 2 := by
    have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hxC⟩
    omega
  have htriple_sub : ({x, u, v} : Finset V) ⊆ C := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have htriple_ge : 3 ≤ ∑ w ∈ ({x, u, v} : Finset V), (2 - (E_C.filter (fun e => w ∈ e)).card) := by
    have h1 : x ∉ ({u, v} : Finset V) := by simp [hxu, hxv]
    have h2 : u ∉ ({v} : Finset V) := by simp [huv]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    omega
  have hle_total : ∑ w ∈ ({x, u, v} : Finset V), (2 - (E_C.filter (fun e => w ∈ e)).card) ≤
      ∑ w ∈ C, (2 - (E_C.filter (fun e => w ∈ e)).card) :=
    Finset.sum_le_sum_of_subset htriple_sub
  omega

private lemma extend_edge {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (F : Finset (Finset V)) (x y : V) (hxy : x ≠ y) (hnotmem : ({x, y} : Finset V) ∉ F)
    (hcard : ∀ e ∈ F, e.card = 2)
    (hdeg : ∀ v : V, (F.filter (fun e => v ∈ e)).card ≤ r)
    (c : Finset V → Fin (r + 1)) (hprop : Proper F c) :
    ∃ c' : Finset V → Fin (r + 1), Proper (insert {x, y} F) c' := by
  -- Pick a fan of maximum length
  have hfan_nonempty : {k : ℕ | ∃ L : List V, L.length = k ∧ IsFan F c x y L}.Nonempty :=
    ⟨1, [y], rfl, List.nodup_singleton y, ⟨List.cons_ne_nil _ _, rfl⟩, fun i hi => by simp at hi⟩
  have hfan_bdd : BddAbove {k : ℕ | ∃ L : List V, L.length = k ∧ IsFan F c x y L} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨L, rfl, hfan⟩
    rw [← List.toFinset_card_of_nodup hfan.1]
    exact Finset.card_le_univ _
  obtain ⟨L, hLlen, hfan⟩ := Nat.sSup_mem hfan_nonempty hfan_bdd
  have hmax : ∀ L' : List V, IsFan F c x y L' → L'.length ≤ L.length := fun L' h' => by
    rw [hLlen]
    exact le_csSup hfan_bdd ⟨L', rfl, h'⟩
  obtain ⟨hneL, hheadL⟩ := hfan.2.1
  have hLpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hneL
  set k : ℕ := L.length - 1
  have hk_len : L.length = k + 1 := by omega
  have hxnotL : x ∉ L := not_mem_fan_center hcard hxy hfan
  obtain ⟨α, hmxα⟩ := exists_missing F c x (hdeg x)
  obtain ⟨β, hmkβ⟩ := exists_missing F c (L[k]'(by omega)) (hdeg _)
  by_cases hmxβ : Missing F c x β
  · exact shiftFan hcard hxy hnotmem k L c β hk_len hprop hfan hmxβ hmkβ
  · -- β is used on some edge {x, w} ∈ F
    have hαneβ : α ≠ β := fun h => hmxβ (h ▸ hmxα)
    unfold Missing at hmxβ
    push Not at hmxβ
    obtain ⟨eβ, heβF, hxeβ, hceβ⟩ := hmxβ
    obtain ⟨a, b, hab, heβ_eq⟩ := Finset.card_eq_two.mp (hcard eβ heβF)
    have hex_w : ∃ w : V, ({x, w} : Finset V) ∈ F ∧ c {x, w} = β := by
      rw [heβ_eq] at hxeβ
      rcases Finset.mem_insert.mp hxeβ with rfl | hxb
      · exact ⟨b, heβ_eq ▸ heβF, heβ_eq ▸ hceβ⟩
      · have hxb' : x = b := Finset.mem_singleton.mp hxb
        subst hxb'
        rw [Finset.pair_comm] at heβ_eq
        exact ⟨a, heβ_eq ▸ heβF, heβ_eq ▸ hceβ⟩
    obtain ⟨w, hxwF, hcxw⟩ := hex_w
    -- By maximality of L, w ∈ L
    have hwL : w ∈ L := by
      by_contra hwnot
      have hmiss_last : Missing F c (L[L.length - 1]'(by omega)) (c {x, w}) := by
        rw [hcxw]; exact hmkβ
      have hfan' := isFan_concat hfan hwnot hxwF hmiss_last
      have hle := hmax (L ++ [w]) hfan'
      simp at hle
    obtain ⟨j, hjlt, hwj⟩ := List.getElem_of_mem hwL
    have hj_pos : 0 < j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      subst hjz
      have hy0 : L[0]'hjlt = y := by rw [← List.head_eq_getElem_zero hneL]; exact hheadL
      rw [hy0] at hwj
      subst hwj
      exact hnotmem hxwF
    have hj_lt_k : j < k := by
      by_contra hge
      have hjk : j = k := by omega
      have hLw : L[k]'(by omega) = w := by simpa [hjk] using hwj
      have hmemw : L[k]'(by omega) ∈ ({x, w} : Finset V) := by rw [hLw]; simp
      exact hmkβ {x, w} hxwF hmemw hcxw
    -- Define the (α, β)-subgraph H and its component C containing x
    let H_edges : Finset (Finset V) := F.filter (fun e => c e = α ∨ c e = β)
    let H : SimpleGraph V := {
      Adj := fun u v => ({u, v} : Finset V) ∈ H_edges
      symm := ⟨fun u v h => by rwa [Finset.pair_comm]⟩
      loopless := ⟨fun u h => by
        have hF : ({u, u} : Finset V) ∈ F := (Finset.mem_filter.mp h).1
        have hc2 := hcard _ hF
        rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc2
        omega⟩
    }
    let C : Finset V := Finset.univ.filter (fun v => H.Reachable x v)
    have hC : ∀ v, v ∈ C ↔ H.Reachable x v := fun v => by simp [C]
    have hxC : x ∈ C := (hC x).mpr (SimpleGraph.Reachable.refl x)
    let E_C : Finset (Finset V) := H_edges.filter (fun e => ∃ v ∈ e, v ∈ C)
    have hEC_sub_F : ∀ e ∈ E_C, e ∈ F := fun e he =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hEC_sub_C : ∀ e ∈ E_C, e ⊆ C := by
      intro e he z hz
      obtain ⟨heH, v, hv, hvC⟩ := Finset.mem_filter.mp he
      by_cases hzv : z = v
      · exact hzv ▸ hvC
      · have heF : e ∈ F := (Finset.mem_filter.mp heH).1
        obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp (hcard e heF)
        have hpair : e = {v, z} := by
          rw [heq] at hv hz
          rcases Finset.mem_insert.mp hv with rfl | hvq <;>
            rcases Finset.mem_insert.mp hz with rfl | hzq
          · exact absurd rfl hzv
          · rw [Finset.mem_singleton.mp hzq]; exact heq
          · rw [Finset.mem_singleton.mp hvq]; rw [Finset.pair_comm]; exact heq
          · rw [Finset.mem_singleton.mp hvq, Finset.mem_singleton.mp hzq] at hzv
            exact absurd rfl hzv
        have hadj : H.Adj v z := by
          change ({v, z} : Finset V) ∈ H_edges
          rw [← hpair]; exact heH
        exact (hC z).mpr (((hC v).mp hvC).trans hadj.reachable)
    have hEC_deg2 : ∀ v ∈ C, (E_C.filter (fun e => v ∈ e)).card ≤ 2 := by
      intro v _
      have hinj : Set.InjOn c (E_C.filter (fun e => v ∈ e) : Set (Finset V)) := by
        intro e₁ he₁ e₂ he₂ heq
        by_contra hne
        obtain ⟨he₁E, hv₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨he₂E, hv₂⟩ := Finset.mem_filter.mp he₂
        exact hprop e₁ (hEC_sub_F e₁ he₁E) e₂ (hEC_sub_F e₂ he₂E) hne v hv₁ hv₂ heq
      have himg : (E_C.filter (fun e => v ∈ e)).image c ⊆ {α, β} := by
        intro γ hγ
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hγ
        have heH : e ∈ H_edges := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        rcases (Finset.mem_filter.mp heH).2 with h1 | h2
        · simp [h1]
        · simp [h2]
      calc (E_C.filter (fun e => v ∈ e)).card
          = ((E_C.filter (fun e => v ∈ e)).image c).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({α, β} : Finset (Fin (r + 1))).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    have hEC_deg1_of_miss : ∀ v ∈ C, Missing F c v α ∨ Missing F c v β →
        (E_C.filter (fun e => v ∈ e)).card ≤ 1 := by
      intro v _ hmiss
      have hinj : Set.InjOn c (E_C.filter (fun e => v ∈ e) : Set (Finset V)) := by
        intro e₁ he₁ e₂ he₂ heq
        by_contra hne
        obtain ⟨he₁E, hv₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨he₂E, hv₂⟩ := Finset.mem_filter.mp he₂
        exact hprop e₁ (hEC_sub_F e₁ he₁E) e₂ (hEC_sub_F e₂ he₂E) hne v hv₁ hv₂ heq
      rcases hmiss with hmα | hmβ
      · have himg : (E_C.filter (fun e => v ∈ e)).image c ⊆ {β} := by
          intro γ hγ
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hγ
          obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
          have heH : e ∈ H_edges := (Finset.mem_filter.mp heE).1
          rcases (Finset.mem_filter.mp heH).2 with h1 | h2
          · exact absurd h1 (hmα e (hEC_sub_F e heE) hve)
          · simp [h2]
        calc (E_C.filter (fun e => v ∈ e)).card
            = ((E_C.filter (fun e => v ∈ e)).image c).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({β} : Finset (Fin (r + 1))).card := Finset.card_le_card himg
          _ = 1 := Finset.card_singleton β
      · have himg : (E_C.filter (fun e => v ∈ e)).image c ⊆ {α} := by
          intro γ hγ
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hγ
          obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
          have heH : e ∈ H_edges := (Finset.mem_filter.mp heE).1
          rcases (Finset.mem_filter.mp heH).2 with h1 | h2
          · simp [h1]
          · exact absurd h2 (hmβ e (hEC_sub_F e heE) hve)
        calc (E_C.filter (fun e => v ∈ e)).card
            = ((E_C.filter (fun e => v ∈ e)).image c).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({α} : Finset (Fin (r + 1))).card := Finset.card_le_card himg
          _ = 1 := Finset.card_singleton α
    -- Swap α and β on E_C
    let c' : Finset V → Fin (r + 1) := fun e =>
      if e ∈ E_C then (if c e = α then β else α) else c e
    have hc'_notH : ∀ e, c e ≠ α → c e ≠ β → c' e = c e := by
      intro e h1 h2
      have hnotEC : e ∉ E_C := fun h => by
        have heH := (Finset.mem_filter.mp h).1
        rcases (Finset.mem_filter.mp heH).2 with ha | hb
        · exact h1 ha
        · exact h2 hb
      simp [c', hnotEC]
    have hc'_at_C : ∀ v ∈ C, ∀ e ∈ F, v ∈ e →
        c' e = if c e = α then β else if c e = β then α else c e := by
      intro v hvC e heF hve
      by_cases hα : c e = α
      · have heEC : e ∈ E_C := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨heF, Or.inl hα⟩, ⟨v, hve, hvC⟩⟩
        simp [c', heEC, hα]
      · by_cases hβ : c e = β
        · have heEC : e ∈ E_C := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨heF, Or.inr hβ⟩, ⟨v, hve, hvC⟩⟩
          simp [c', heEC, hα, hβ]
        · simp [hc'_notH e hα hβ, hα, hβ]
    have hc'_at_notC : ∀ v ∉ C, ∀ e ∈ F, v ∈ e → c' e = c e := by
      intro v hvC e heF hve
      have hnotEC : e ∉ E_C := fun h => hvC (hEC_sub_C e h hve)
      simp [c', hnotEC]
    have hprop' : Proper F c' := by
      let swap : Fin (r + 1) → Fin (r + 1) := fun γ =>
        if γ = α then β else if γ = β then α else γ
      have hswap_invol : Function.Involutive swap := by
        intro γ
        dsimp only [swap]
        split_ifs with h1 h2 <;> simp_all [hαneβ, hαneβ.symm]
      intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      by_cases hvC : v ∈ C
      · rw [hc'_at_C v hvC e₁ he₁ hv₁, hc'_at_C v hvC e₂ he₂ hv₂]
        exact hswap_invol.injective.ne (hprop e₁ he₁ e₂ he₂ hne v hv₁ hv₂)
      · rw [hc'_at_notC v hvC e₁ he₁ hv₁, hc'_at_notC v hvC e₂ he₂ hv₂]
        exact hprop e₁ he₁ e₂ he₂ hne v hv₁ hv₂
    have hmiss'_other : ∀ v γ, γ ≠ α → γ ≠ β → Missing F c v γ → Missing F c' v γ := by
      intro v γ hγα hγβ hmv e heF hve
      by_cases hvC : v ∈ C
      · rw [hc'_at_C v hvC e heF hve]
        split_ifs
        · exact hγβ.symm
        · exact hγα.symm
        · exact hmv e heF hve
      · rw [hc'_at_notC v hvC e heF hve]
        exact hmv e heF hve
    have hmiss'_notC : ∀ v ∉ C, ∀ γ, Missing F c v γ → Missing F c' v γ := by
      intro v hvC γ hmv e heF hve
      rw [hc'_at_notC v hvC e heF hve]
      exact hmv e heF hve
    have hmiss'_C_β : ∀ v ∈ C, Missing F c v α → Missing F c' v β := by
      intro v hvC hmv e heF hve
      rw [hc'_at_C v hvC e heF hve]
      have hneα : c e ≠ α := hmv e heF hve
      rw [if_neg hneα]
      split_ifs with hβ
      · exact hαneβ
      · exact hβ
    have hmiss'_C_α : ∀ v ∈ C, Missing F c v β → Missing F c' v α := by
      intro v hvC hmv e heF hve
      rw [hc'_at_C v hvC e heF hve]
      have hneβ : c e ≠ β := hmv e heF hve
      by_cases hα : c e = α
      · rw [if_pos hα]; exact hαneβ.symm
      · rw [if_neg hα, if_neg hneβ]; exact hα
    have hmx'β : Missing F c' x β := hmiss'_C_β x hxC hmxα
    -- Missing β at L[j - 1] in c
    have hstep_j := hfan.2.2 (j - 1) (by omega)
    have hidx_j : j - 1 + 1 = j := by omega
    have hm_jm1_β : Missing F c (L[j - 1]'(by omega)) β := by
      have h1 := hstep_j.2
      have h2 : L[j - 1 + 1]'(by omega) = w := by simpa [hidx_j] using hwj
      rw [h2, hcxw] at h1
      exact h1
    -- For i ≠ j - 1, c {x, L[i + 1]} ∉ {α, β}
    have hfan_other_color : ∀ (i : ℕ) (hi : i + 1 < L.length), i + 1 ≠ j →
        c {x, L[i + 1]} ≠ α ∧ c {x, L[i + 1]} ≠ β := by
      intro i hi hne
      have hedge : ({x, L[i + 1]} : Finset V) ∈ F := (hfan.2.2 i hi).1
      refine ⟨hmxα {x, L[i + 1]} hedge (by simp), ?_⟩
      intro heq
      have hed_ne : ({x, L[i + 1]} : Finset V) ≠ {x, w} := by
        intro h
        have hmem : L[i + 1] ∈ ({x, w} : Finset V) := by rw [← h]; simp
        rcases Finset.mem_insert.mp hmem with hx_eq | hw_eq
        · exact hxnotL (hx_eq ▸ List.getElem_mem hi)
        · have hL_eq : L[i + 1] = L[j]'hjlt := (Finset.mem_singleton.mp hw_eq).trans hwj.symm
          exact hne ((List.Nodup.getElem_inj_iff hfan.1).mp hL_eq)
      exact hprop {x, L[i + 1]} hedge {x, w} hxwF hed_ne x (by simp) (by simp) (heq.trans hcxw.symm)
    by_cases hjm1C : L[j - 1]'(by omega) ∈ C
    · -- Subcase B: L[j - 1] ∈ C, so L[k] ∉ C!
      have hk_notC : L[k]'(by omega) ∉ C := by
        intro hkC
        have hxu : x ≠ L[j - 1]'(by omega) := fun h => hxnotL (h ▸ List.getElem_mem _)
        have hxv : x ≠ L[k]'(by omega) := fun h => hxnotL (h ▸ List.getElem_mem _)
        have huv : L[j - 1]'(by omega) ≠ L[k]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hfan.1).mp h; omega
        exact not_three_low_deg H E_C C x (L[j - 1]'(by omega)) (L[k]'(by omega))
          hC (fun e he => hcard e (hEC_sub_F e he)) hEC_sub_C
          (fun a b ha _ hab => Finset.mem_filter.mpr ⟨hab, ⟨a, by simp, ha⟩⟩)
          hEC_deg2 hjm1C hkC hxu hxv huv
          (hEC_deg1_of_miss x hxC (Or.inl hmxα))
          (hEC_deg1_of_miss _ hjm1C (Or.inr hm_jm1_β))
          (hEC_deg1_of_miss _ hkC (Or.inr hmkβ))
      -- Full fan L is still a valid fan under c'!
      have hfan' : IsFan F c' x y L := by
        refine ⟨hfan.1, hfan.2.1, ?_⟩
        intro i hi
        have hbase := hfan.2.2 i hi
        refine ⟨hbase.1, ?_⟩
        by_cases hij : i + 1 = j
        · have heq_w : L[i + 1] = w := by simpa [hij] using hwj
          have heq_im1 : i = j - 1 := by omega
          have hc'xw : c' {x, w} = α := by
            rw [hc'_at_C x hxC {x, w} hxwF (by simp), hcxw, if_neg hαneβ.symm, if_pos rfl]
          rw [heq_w, hc'xw]
          have hm_α : Missing F c' (L[j - 1]'(by omega)) α :=
            hmiss'_C_α _ hjm1C hm_jm1_β
          simpa [heq_im1] using hm_α
        · obtain ⟨h1, h2⟩ := hfan_other_color i hi hij
          rw [hc'_notH _ h1 h2]
          exact hmiss'_other L[i] _ h1 h2 hbase.2
      have hmk'β : Missing F c' (L[k]'(by omega)) β := hmiss'_notC _ hk_notC β hmkβ
      exact shiftFan hcard hxy hnotmem k L c' β hk_len hprop' hfan' hmx'β hmk'β
    · -- Subcase A: L[j - 1] ∉ C! Prefix L.take j is a valid fan under c'!
      have hL'_len : (L.take j).length = (j - 1) + 1 := by
        rw [List.length_take, Nat.min_eq_left (le_of_lt hjlt)]; omega
      have hfan_base := isFan_take hfan (j - 1) (by omega)
      have htake_eq : L.take (j - 1 + 1) = L.take j := congrArg L.take (by omega)
      rw [htake_eq] at hfan_base
      have hfan' : IsFan F c' x y (L.take j) := by
        refine ⟨hfan_base.1, hfan_base.2.1, ?_⟩
        intro i hi
        have hbase := hfan_base.2.2 i hi
        have hi_lt_j : i + 1 < j := by rw [hL'_len] at hi; omega
        have hiL : i + 1 < L.length := by omega
        have hget1 : (L.take j)[i + 1]'hi = L[i + 1]'hiL := List.getElem_take
        have hget0 : (L.take j)[i]'(by omega) = L[i]'(by omega) := List.getElem_take
        obtain ⟨h1, h2⟩ := hfan_other_color i hiL (by omega)
        refine ⟨hbase.1, ?_⟩
        rw [hget1, hget0, hc'_notH _ h1 h2]
        exact hmiss'_other _ _ h1 h2 (by simpa [hget1, hget0] using hbase.2)
      have hm'_last : Missing F c' ((L.take j)[j - 1]'(by omega)) β := by
        have hget : (L.take j)[j - 1]'(by omega) = L[j - 1]'(by omega) := List.getElem_take
        rw [hget]
        exact hmiss'_notC _ hjm1C β hm_jm1_β
      exact shiftFan hcard hxy hnotmem (j - 1) (L.take j) c' β hL'_len hprop' hfan' hmx'β hm'_last

end VizingProof

theorem OMA.solution : OMA.R_opg_a_generalization_of_vizings_theorem_R1.H1 := by
  intro V _ _ r E hcard hdeg
  suffices ∃ c : Finset V → Fin (r + 1), VizingProof.Proper E c by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun e he e' he' hne hint => ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (e ∩ e').card)
    exact hc e he e' he' hne v (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, Nat.succ_pos r⟩, fun _ he => by simp at he⟩
  | @insert e₀ F hnotmem ih =>
    have hcardF : ∀ e ∈ F, e.card = 2 := fun e he => hcard e (Finset.mem_insert_of_mem he)
    have hdegF : ∀ v : V, (F.filter (fun e => v ∈ e)).card ≤ r := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀ F))).trans (hdeg v)
    obtain ⟨c, hc⟩ := ih hcardF hdegF
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hcard e₀ (Finset.mem_insert_self e₀ F))
    exact VizingProof.extend_edge F x y hxy hnotmem hcardF hdegF c hc
