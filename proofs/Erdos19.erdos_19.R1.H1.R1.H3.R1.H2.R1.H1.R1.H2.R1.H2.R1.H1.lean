import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`:
Reuses `E19EqCol2Delta` on the intersection graph of `L₃` together with the linearity identity
`∑ v ∈ b, dv(v) = 3 + dg(b)` for every triple `b ∈ L₃` (since `|a ∩ b| ≤ 1` for `a ≠ b`).
Because each color class `Fc` is pairwise disjoint, `∑ v ∈ Uc, dv(v) ≤ (3 + Δ) * |Fc|`,
contradicting `¬Opt-MCVC` without any vertex-degree bound `d`. -/

open Finset
open scoped Classical

namespace E19EqCol2Delta

variable {V : Type*} [Fintype V] [DecidableEq V]

private def Proper (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) : Prop :=
  ∀ u v : V, adj u v → f u ≠ f v

private def cls {k : ℕ} (f : V → Fin k) (c : Fin k) : Finset V :=
  univ.filter fun v => f v = c

private def phi {k : ℕ} (f : V → Fin k) : ℕ :=
  ∑ c : Fin k, (cls f c).card ^ 2

private lemma cls_update_eq {k : ℕ} (f : V → Fin k) (v : V) (c : Fin k) :
    cls (Function.update f v c) c = insert v (cls f c) := by
  ext x
  simp only [cls, mem_filter, mem_univ, true_and, mem_insert]
  by_cases h : x = v
  · subst h; simp
  · simp [h]

private lemma cls_update_old {k : ℕ} (f : V → Fin k) (v : V) {c : Fin k} (hne : c ≠ f v) :
    cls (Function.update f v c) (f v) = (cls f (f v)).erase v := by
  ext x
  simp only [cls, mem_filter, mem_univ, true_and, mem_erase]
  by_cases h : x = v
  · subst h; simp [hne]
  · simp [h]

private lemma cls_update_other {k : ℕ} (f : V → Fin k) (v : V) {c d : Fin k}
    (hdc : d ≠ c) (hdf : d ≠ f v) :
    cls (Function.update f v c) d = cls f d := by
  ext x
  simp only [cls, mem_filter, mem_univ, true_and]
  by_cases h : x = v
  · subst h; simp [hdc.symm, hdf.symm]
  · simp [h]

private lemma proper_update {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k : ℕ} {f : V → Fin k} (hprop : Proper adj f) {v : V} {c : Fin k}
    (hfree : ∀ w ∈ cls f c, ¬ adj v w) :
    Proper adj (Function.update f v c) := by
  intro x y hxy heq
  by_cases hx : x = v
  · rw [hx] at heq hxy
    by_cases hy : y = v
    · rw [hy] at hxy; exact hirr v hxy
    · rw [Function.update_self, Function.update_of_ne hy] at heq
      exact hfree y (mem_filter.mpr ⟨mem_univ y, heq.symm⟩) hxy
  · by_cases hy : y = v
    · subst hy
      rw [Function.update_self, Function.update_of_ne hx] at heq
      exact hfree x (mem_filter.mpr ⟨mem_univ x, heq⟩) (hsym x y hxy)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy] at heq
      exact hprop x y hxy heq

private lemma phi_update {k : ℕ} (f : V → Fin k) (v : V) {c : Fin k} (hne : c ≠ f v) :
    phi (Function.update f v c) + 2 * (cls f (f v)).card =
      phi f + 2 * (cls f c).card + 2 := by
  have hv_mem : v ∈ cls f (f v) := mem_filter.mpr ⟨mem_univ v, rfl⟩
  have hv_nmem : v ∉ cls f c := by
    simp only [cls, mem_filter, mem_univ, true_and]
    exact hne.symm
  have h1 : (cls (Function.update f v c) c).card = (cls f c).card + 1 := by
    rw [cls_update_eq, card_insert_of_notMem hv_nmem]
  have h2 : (cls (Function.update f v c) (f v)).card + 1 = (cls f (f v)).card := by
    rw [cls_update_old f v hne, card_erase_add_one hv_mem]
  have hpair : ({c, f v} : Finset (Fin k)) ⊆ univ := subset_univ _
  have hsum_old : phi f = (cls f c).card ^ 2 + (cls f (f v)).card ^ 2 +
      ∑ d ∈ univ \ {c, f v}, (cls f d).card ^ 2 := by
    rw [phi, ← sum_sdiff hpair, sum_pair hne]; ring
  have hsum_new : phi (Function.update f v c) =
      (cls (Function.update f v c) c).card ^ 2 +
      (cls (Function.update f v c) (f v)).card ^ 2 +
      ∑ d ∈ univ \ {c, f v}, (cls (Function.update f v c) d).card ^ 2 := by
    rw [phi, ← sum_sdiff hpair, sum_pair hne]; ring
  have hrest : ∑ d ∈ univ \ {c, f v}, (cls (Function.update f v c) d).card ^ 2 =
      ∑ d ∈ univ \ {c, f v}, (cls f d).card ^ 2 := by
    refine sum_congr rfl fun d hd => ?_
    have hnot : d ∉ ({c, f v} : Finset (Fin k)) := (mem_sdiff.mp hd).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    rw [cls_update_other f v hnot.1 hnot.2]
  rw [hsum_new, hsum_old, hrest, h1]
  have ha : (cls f (f v)).card = (cls (Function.update f v c) (f v)).card + 1 := h2.symm
  rw [ha]
  ring

private lemma exists_proper_coloring {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : Δ < k)
    (hdeg : ∀ v : V, (univ.filter (adj v)).card ≤ Δ) :
    ∃ f : V → Fin k, Proper adj f := by
  have haux : ∀ S : Finset V, ∃ f : V → Fin k,
      ∀ u ∈ S, ∀ v ∈ S, adj u v → f u ≠ f v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨f, hf⟩ := ih
      let used : Finset (Fin k) := (s.filter (adj x)).image f
      have hused_lt : used.card < (univ : Finset (Fin k)).card := by
        calc used.card ≤ (s.filter (adj x)).card := card_image_le
          _ ≤ (univ.filter (adj x)).card := card_le_card (filter_subset_filter _ (subset_univ _))
          _ ≤ Δ := hdeg x
          _ < k := hΔ
          _ = (univ : Finset (Fin k)).card := by simp
      obtain ⟨c, _, hc_not⟩ := exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨Function.update f x c, fun u hu v hv huv => ?_⟩
      simp only [mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (hirr _ huv).elim
      · have hne : v ≠ u := fun h => hx (h ▸ hv)
        rw [Function.update_self, Function.update_of_ne hne]
        intro hfeq
        exact hc_not (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, huv⟩, hfeq.symm⟩)
      · have hne : u ≠ v := fun h => hx (h ▸ hu)
        rw [Function.update_self, Function.update_of_ne hne]
        intro hfeq
        exact hc_not (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hsym u v huv⟩, hfeq⟩)
      · have hu' : u ≠ x := fun h => hx (h ▸ hu)
        have hv' : v ≠ x := fun h => hx (h ▸ hv)
        rw [Function.update_of_ne hu', Function.update_of_ne hv']
        exact hf u hu v hv huv
  obtain ⟨f, hf⟩ := haux univ
  exact ⟨f, fun u v huv => hf u (mem_univ u) v (mem_univ v) huv⟩

/-- Shift vertices along a `Nodup` chain from the small end `c0` (size `≤ M - 2`) through
size-`M - 1` classes in `l` to a top-size vertex `u ∈ cls f t` (`|V_t| = M`), strictly lowering `phi`. -/
private lemma improve_of_revChain {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k M : ℕ} :
    ∀ (l : List (Fin k)) (c0 : Fin k) (f : V → Fin k),
      Proper adj f →
      (c0 :: l).Nodup →
      (cls f c0).card + 2 ≤ M →
      (∀ c ∈ l, (cls f c).card + 1 = M) →
      (∀ i : ℕ, (hi : i < l.length) →
        ∃ v ∈ cls f (l[i]), ∀ w ∈ cls f ((c0 :: l)[i]'(by simp; omega)), ¬ adj v w) →
      ∀ (t : Fin k), (cls f t).card = M →
      ∀ u ∈ cls f t,
      (∀ w ∈ cls f ((c0 :: l)[l.length]'(by simp)), ¬ adj u w) →
      ∃ f' : V → Fin k, Proper adj f' ∧ phi f' < phi f := by
  intro l
  induction l with
  | nil =>
    intro c0 f hprop _ h0 _ _ t ht u hu hfree
    have hft : f u = t := (mem_filter.mp hu).2
    have hne : c0 ≠ f u := by intro h; rw [h, hft] at h0; omega
    refine ⟨Function.update f u c0, proper_update hsym hirr hprop hfree, ?_⟩
    have hphi := phi_update f u hne
    rw [hft] at hphi
    omega
  | cons c1 rest ih =>
    intro c0 f hprop hnd h0 hsz hstep t ht u hu hfree
    have hstep0 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero] at hstep0
    obtain ⟨v, hv, hvfree⟩ := hstep0
    have hfv : f v = c1 := (mem_filter.mp hv).2
    have hnd_cons := List.nodup_cons.mp hnd
    have hc0_ne_c1 : c0 ≠ c1 := fun h => hnd_cons.1 (by simp [h])
    let f1 : V → Fin k := Function.update f v c0
    have hf1_prop : Proper adj f1 := proper_update hsym hirr hprop hvfree
    have hphi1 : phi f1 ≤ phi f := by
      have hp := phi_update f v (by rw [hfv]; exact hc0_ne_c1)
      rw [hfv] at hp
      have hc1sz := hsz c1 (by simp)
      have h0le : (cls f c0).card + 2 ≤ M := h0
      have : phi f1 + 2 * (cls f c1).card = phi f + 2 * (cls f c0).card + 2 := hp
      omega
    have hc1_new : (cls f1 c1).card + 2 ≤ M := by
      have heq : cls f1 c1 = (cls f c1).erase v := by
        simpa [f1, hfv] using cls_update_old f v (by rw [hfv]; exact hc0_ne_c1)
      rw [heq]
      have hcard := card_erase_add_one hv
      have hc1sz := hsz c1 (by simp)
      omega
    have hother_eq : ∀ d : Fin k, d ≠ c0 → d ≠ c1 → cls f1 d = cls f d := by
      intro d hd0 hd1
      exact cls_update_other f v hd0 (by rw [hfv]; exact hd1)
    have hnd_tail : (c1 :: rest).Nodup := hnd_cons.2
    have hc0_nmem_tail : c0 ∉ (c1 :: rest) := hnd_cons.1
    have hsz_tail : ∀ c ∈ rest, (cls f1 c).card + 1 = M := by
      intro c hc
      have hnc0 : c ≠ c0 := fun h => hc0_nmem_tail (h ▸ List.mem_cons_of_mem c1 hc)
      have hnc1 : c ≠ c1 := fun h => (List.nodup_cons.mp hnd_tail).1 (h ▸ hc)
      rw [hother_eq c hnc0 hnc1]
      exact hsz c (by simp [hc])
    have hstep_tail : ∀ i : ℕ, (hi : i < rest.length) →
        ∃ w ∈ cls f1 (rest[i]),
          ∀ z ∈ cls f1 ((c1 :: rest)[i]'(by simp; omega)), ¬ adj w z := by
      intro i hi
      have hs := hstep (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hs
      obtain ⟨w, hw, hwfree⟩ := hs
      have hri_ne0 : rest[i] ≠ c0 := fun h => hc0_nmem_tail (by
        rw [← h]; exact List.mem_cons_of_mem c1 (List.getElem_mem hi))
      have hri_ne1 : rest[i] ≠ c1 := fun h => (List.nodup_cons.mp hnd_tail).1 (by
        rw [← h]; exact List.getElem_mem hi)
      refine ⟨w, by rwa [hother_eq _ hri_ne0 hri_ne1], ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hwfree ⊢
        intro z hz
        have hsub : cls f1 c1 ⊆ cls f c1 := by
          have heq : cls f1 c1 = (cls f c1).erase v := by
            simpa [f1, hfv] using cls_update_old f v (by rw [hfv]; exact hc0_ne_c1)
          rw [heq]; exact erase_subset _ _
        exact hwfree z (hsub hz)
      | succ j =>
        simp only [List.getElem_cons_succ] at hwfree ⊢
        have hj : j < rest.length := by omega
        have hrj_ne0 : rest[j] ≠ c0 := fun h => hc0_nmem_tail (by
          rw [← h]; exact List.mem_cons_of_mem c1 (List.getElem_mem hj))
        have hrj_ne1 : rest[j] ≠ c1 := fun h => (List.nodup_cons.mp hnd_tail).1 (by
          rw [← h]; exact List.getElem_mem hj)
        rw [hother_eq _ hrj_ne0 hrj_ne1]
        exact hwfree
    have ht_ne0 : t ≠ c0 := by intro h; rw [h] at ht; omega
    have ht_ne1 : t ≠ c1 := by
      have hc1sz := hsz c1 (by simp)
      intro h; rw [h] at ht; omega
    have ht1 : (cls f1 t).card = M := by rw [hother_eq t ht_ne0 ht_ne1]; exact ht
    have hu1 : u ∈ cls f1 t := by rwa [hother_eq t ht_ne0 ht_ne1]
    have hfree1 : ∀ w ∈ cls f1 ((c1 :: rest)[rest.length]'(by simp)), ¬ adj u w := by
      cases rest with
      | nil =>
        simp only [List.length_nil, List.getElem_cons_zero] at hfree ⊢
        intro w hw
        have hsub : cls f1 c1 ⊆ cls f c1 := by
          have heq : cls f1 c1 = (cls f c1).erase v := by
            simpa [f1, hfv] using cls_update_old f v (by rw [hfv]; exact hc0_ne_c1)
          rw [heq]; exact erase_subset _ _
        exact hfree w (hsub hw)
      | cons c2 rest2 =>
        have hmem_last : (c2 :: rest2)[rest2.length]'(by simp) ∈ (c2 :: rest2) :=
          List.getElem_mem (by simp)
        have hl_ne0 : (c2 :: rest2)[rest2.length]'(by simp) ≠ c0 := fun h =>
          hc0_nmem_tail (by rw [← h]; exact List.mem_cons_of_mem c1 hmem_last)
        have hl_ne1 : (c2 :: rest2)[rest2.length]'(by simp) ≠ c1 := fun h =>
          (List.nodup_cons.mp hnd_tail).1 (h ▸ hmem_last)
        have heq_f : cls f1 ((c1 :: c2 :: rest2)[(c2 :: rest2).length]'(by simp)) =
            cls f ((c0 :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp)) := by
          change cls f1 ((c2 :: rest2)[rest2.length]'(by simp)) =
            cls f ((c2 :: rest2)[rest2.length]'(by simp))
          exact hother_eq _ hl_ne0 hl_ne1
        change ∀ w ∈ cls f1 ((c1 :: c2 :: rest2)[(c2 :: rest2).length]'(by simp)), ¬ adj u w
        rw [heq_f]
        exact hfree
    obtain ⟨f', hf'p, hf'lt⟩ := ih c1 f1 hf1_prop hnd_tail hc1_new hsz_tail hstep_tail t ht1 u hu1 hfree1
    exact ⟨f', hf'p, lt_of_lt_of_le hf'lt hphi1⟩

private def Reachable {k : ℕ} (adj : V → V → Prop) (f : V → Fin k) (M : ℕ) (c : Fin k) : Prop :=
  ∃ (c0 : Fin k) (l : List (Fin k)),
    (c0 :: l).Nodup ∧
    (cls f c0).card + 2 ≤ M ∧
    (∀ d ∈ l, (cls f d).card + 1 = M) ∧
    (∀ i : ℕ, (hi : i < l.length) →
      ∃ v ∈ cls f (l[i]), ∀ w ∈ cls f ((c0 :: l)[i]'(by simp; omega)), ¬ adj v w) ∧
    ((c0 :: l)[l.length]'(by simp)) = c

omit [DecidableEq V] in
private lemma reachable_base {k : ℕ} {adj : V → V → Prop} {f : V → Fin k} {M : ℕ}
    {c : Fin k} (h : (cls f c).card + 2 ≤ M) : Reachable adj f M c :=
  ⟨c, [], by simp, h, by simp, fun _ hi => by simp at hi, by simp⟩

omit [DecidableEq V] in
private lemma reachable_step {k : ℕ} {adj : V → V → Prop} {f : V → Fin k} {M : ℕ}
    {c c' : Fin k} (hrc : Reachable adj f M c) (hsz : (cls f c').card + 1 = M)
    (hw : ∃ v ∈ cls f c', ∀ w ∈ cls f c, ¬ adj v w) : Reachable adj f M c' := by
  by_cases hc' : Reachable adj f M c'
  · exact hc'
  obtain ⟨c0, l, hnd, h0, hlsz, hstep, hlast⟩ := hrc
  have hc'_nmem : c' ∉ c0 :: l := by
    intro hmem
    apply hc'
    -- Find index of c' in (c0 :: l) and take prefix!
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    let l' := l.take idx
    have hl'_len : l'.length = idx := by
      have : idx ≤ l.length := by simp at hidx_lt; omega
      simp [l', List.length_take, Nat.min_eq_left this]
    refine ⟨c0, l', ?_, h0, ?_, ?_, ?_⟩
    · have hsub : List.Sublist (c0 :: l') (c0 :: l) :=
        List.Sublist.cons_cons c0 (List.take_sublist idx l)
      exact hsub.nodup hnd
    · intro d hd
      exact hlsz d (List.mem_of_mem_take hd)
    · intro i hi
      have hi_l : i < l.length := by simp [hl'_len] at hi; simp at hidx_lt; omega
      have hs := hstep i hi_l
      have h1 : l'[i] = l[i] := by simp [l', List.getElem_take]
      have h2 : (c0 :: l')[i]'(by simp; omega) = (c0 :: l)[i]'(by simp; omega) := by
        cases i with
        | zero => simp
        | succ j => simp [l', List.getElem_take]
      simpa [h1, h2] using hs
    · cases idx with
      | zero => simpa [l', hl'_len] using hidx_eq
      | succ j =>
        simp only [hl'_len, List.getElem_cons_succ, l', List.getElem_take]
        simpa [List.getElem_cons_succ] using hidx_eq
  refine ⟨c0, l ++ [c'], ?_, h0, ?_, ?_, ?_⟩
  · rw [← List.cons_append]
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton c', ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy; subst hy
    exact fun h => hc'_nmem (h ▸ hx)
  · intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hlsz d hd
    · exact hsz
  · intro i hi
    have hi' : i < l.length + 1 := by simpa using hi
    by_cases hlt : i < l.length
    · have hs := hstep i hlt
      have h1 : (l ++ [c'])[i] = l[i] := List.getElem_append_left hlt
      have h2 : (c0 :: (l ++ [c']))[i]'(by simp; omega) = (c0 :: l)[i]'(by simp; omega) := by
        have hcons : c0 :: (l ++ [c']) = (c0 :: l) ++ [c'] := by simp
        simp only [hcons]
        exact List.getElem_append_left (by simp; omega)
      simpa [h1, h2] using hs
    · have hieq : i = l.length := by omega
      subst hieq
      have h1 : (l ++ [c'])[l.length]'(by simp) = c' := by simp
      have h2 : (c0 :: (l ++ [c']))[l.length]'(by simp) = (c0 :: l)[l.length]'(by simp) := by
        have hcons : c0 :: (l ++ [c']) = (c0 :: l) ++ [c'] := by simp
        simp only [hcons]
        exact List.getElem_append_left (by simp)
      rw [h1, h2, hlast]
      exact hw
  · simp [List.getElem_append_right]

/-- Every finite simple graph with max degree `≤ Δ` and `k ≥ max(1, 2Δ)` admits an equitable
proper `k`-coloring (`∀ c, (cls f c).card ≤ (|V| + k - 1) / k`). -/
private theorem exists_equitable_two_delta_coloring {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k Δ : ℕ} (hk : 1 ≤ k) (hk2 : 2 * Δ ≤ k)
    (hdeg : ∀ v : V, (univ.filter (adj v)).card ≤ Δ) :
    ∃ f : V → Fin k, Proper adj f ∧
      ∀ c : Fin k, (cls f c).card ≤ (Fintype.card V + k - 1) / k := by
  have hΔ : Δ < k := by omega
  obtain ⟨f0, hf0⟩ := exists_proper_coloring hsym hirr hk hΔ hdeg
  let P : Finset (V → Fin k) := univ.filter (Proper adj)
  have hPne : P.Nonempty := ⟨f0, mem_filter.mpr ⟨mem_univ f0, hf0⟩⟩
  obtain ⟨f, hfP, hmin⟩ := exists_min_image P phi hPne
  have hfprop : Proper adj f := (mem_filter.mp hfP).2
  have hmin' : ∀ g : V → Fin k, Proper adj g → phi f ≤ phi g :=
    fun g hg => hmin g (mem_filter.mpr ⟨mem_univ g, hg⟩)
  -- Show f is equitable: no two classes differ in size by >= 2
  have heq : ∀ i j : Fin k, (cls f i).card ≤ (cls f j).card + 1 := by
    intro i j
    by_contra hbad
    have hgap : (cls f j).card + 2 ≤ (cls f i).card := by omega
    have hKne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨t, _, ht_eq⟩ := exists_mem_eq_sup univ hKne (fun c => (cls f c).card)
    let M : ℕ := univ.sup fun c => (cls f c).card
    have htM : (cls f t).card = M := ht_eq.symm
    have hMle : ∀ c : Fin k, (cls f c).card ≤ M := fun c => le_sup (f := fun c => (cls f c).card) (mem_univ c)
    have hMge2 : 2 ≤ M := by have := hMle i; omega
    have hj_small : (cls f j).card + 2 ≤ M := by have := hMle i; omega
    let R : Finset (Fin k) := univ.filter fun c => Reachable adj f M c
    have hjR : j ∈ R := mem_filter.mpr ⟨mem_univ j, reachable_base hj_small⟩
    have hR_lt : ∀ c ∈ R, (cls f c).card + 1 ≤ M := by
      intro c hc
      obtain ⟨c0, l, _, h0, hlsz, _, hlast⟩ := (mem_filter.mp hc).2
      cases l with
      | nil => simp at hlast; subst hlast; omega
      | cons c1 rest =>
        have hmem : c ∈ c1 :: rest := by
          rw [← hlast]
          exact List.getElem_mem (by simp)
        have := hlsz c (by simpa [List.getElem_cons_succ] using hmem)
        omega
    have ht_nR : t ∉ R := by
      intro htR
      have := hR_lt t htR; omega
    -- Every vertex outside R has a neighbor in every class of R
    have hhit : ∀ v : V, f v ∉ R → ∀ c ∈ R, ∃ w ∈ cls f c, adj v w := by
      intro v hv_nR c hcR
      by_contra hnone
      push Not at hnone
      have hrc := (mem_filter.mp hcR).2
      have hsz_fv := hMle (f v)
      by_cases htop : (cls f (f v)).card = M
      · obtain ⟨c0, l, hnd, h0, hlsz, hstep, hlast⟩ := hrc
        have hv_mem : v ∈ cls f (f v) := mem_filter.mpr ⟨mem_univ v, rfl⟩
        have hfree : ∀ w ∈ cls f ((c0 :: l)[l.length]'(by simp)), ¬ adj v w := by
          rw [hlast]; exact hnone
        obtain ⟨f', hf'p, hf'lt⟩ :=
          improve_of_revChain hsym hirr l c0 f hfprop hnd h0 hlsz hstep (f v) htop v hv_mem hfree
        have := hmin' f' hf'p; omega
      · by_cases hmid : (cls f (f v)).card + 1 = M
        · have hv_mem : v ∈ cls f (f v) := mem_filter.mpr ⟨mem_univ v, rfl⟩
          exact hv_nR (mem_filter.mpr ⟨mem_univ (f v), reachable_step hrc hmid ⟨v, hv_mem, hnone⟩⟩)
        · exact hv_nR (mem_filter.mpr ⟨mem_univ (f v), reachable_base (by omega)⟩)
    -- Case 1: |R| >= Δ + 1 contradicts deg(u) <= Δ for u in cls f t
    by_cases hRbig : Δ + 1 ≤ R.card
    · have htne : (cls f t).Nonempty := card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := htne
      have hfu : f u = t := (mem_filter.mp hu).2
      have hsub : R ⊆ (univ.filter (adj u)).image f := by
        intro c hcR
        obtain ⟨w, hw, hadj⟩ := hhit u (by rw [hfu]; exact ht_nR) c hcR
        exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hadj⟩, (mem_filter.mp hw).2⟩
      have hle : R.card ≤ Δ :=
        (card_le_card hsub).trans (card_image_le.trans (hdeg u))
      omega
    -- Case 2: |R| <= Δ => double-count edges between V_Rc and V_R
    · let Rc : Finset (Fin k) := univ \ R
      let VR : Finset V := univ.filter fun v => f v ∈ R
      let VRc : Finset V := univ.filter fun v => f v ∉ R
      have hR_le : R.card ≤ Δ := by omega
      have hR_pos : 0 < R.card := card_pos.mpr ⟨j, hjR⟩
      have hsum_card : R.card + Rc.card = k := by
        have := card_sdiff_add_card_eq_card (subset_univ R)
        simp only [card_univ, Fintype.card_fin] at this
        change Rc.card + R.card = k at this
        omega
      have hΔ_le_Rc : Δ ≤ Rc.card := by omega
      -- Size bounds on VR and VRc
      have hVR_eq : VR.card = ∑ c ∈ R, (cls f c).card := by
        rw [← card_biUnion]
        · congr 1; ext v; simp [VR, cls]
        · intro c1 _ c2 _ hne
          exact disjoint_left.mpr fun v h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hVRc_eq : VRc.card = ∑ c ∈ Rc, (cls f c).card := by
        rw [← card_biUnion]
        · congr 1; ext v; simp [VRc, Rc, cls]
        · intro c1 _ c2 _ hne
          exact disjoint_left.mpr fun v h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hVR_ub : VR.card + 1 ≤ R.card * (M - 1) := by
        rw [hVR_eq]
        have hsum_split : ∑ c ∈ R, (cls f c).card = (cls f j).card + ∑ c ∈ R.erase j, (cls f c).card :=
          (add_sum_erase R (fun c => (cls f c).card) hjR).symm
        have hrest_le : ∑ c ∈ R.erase j, (cls f c).card ≤ (R.erase j).card * (M - 1) := by
          calc ∑ c ∈ R.erase j, (cls f c).card
              ≤ ∑ _c ∈ R.erase j, (M - 1) := sum_le_sum fun c hc => by
                have := hR_lt c (mem_of_mem_erase hc); omega
            _ = (R.erase j).card * (M - 1) := by simp
        have hcer : (R.erase j).card + 1 = R.card := card_erase_add_one hjR
        have : (R.erase j).card * (M - 1) + (M - 1) = R.card * (M - 1) := by
          rw [← hcer]; ring
        omega
      have hRc_ge : ∀ c ∈ Rc, M - 1 ≤ (cls f c).card := by
        intro c hc
        have hnR : c ∉ R := (mem_sdiff.mp hc).2
        by_contra hlt
        exact hnR (mem_filter.mpr ⟨mem_univ c, reachable_base (by omega)⟩)
      have htRc : t ∈ Rc := mem_sdiff.mpr ⟨mem_univ t, ht_nR⟩
      have hVRc_lb : Rc.card * (M - 1) + 1 ≤ VRc.card := by
        rw [hVRc_eq]
        have hsum_split : ∑ c ∈ Rc, (cls f c).card = (cls f t).card + ∑ c ∈ Rc.erase t, (cls f c).card :=
          (add_sum_erase Rc (fun c => (cls f c).card) htRc).symm
        have hrest_ge : (Rc.erase t).card * (M - 1) ≤ ∑ c ∈ Rc.erase t, (cls f c).card := by
          calc (Rc.erase t).card * (M - 1)
              = ∑ _c ∈ Rc.erase t, (M - 1) := by simp
            _ ≤ ∑ c ∈ Rc.erase t, (cls f c).card := sum_le_sum fun c hc =>
                hRc_ge c (mem_of_mem_erase hc)
        have hcer : (Rc.erase t).card + 1 = Rc.card := card_erase_add_one htRc
        have : (Rc.erase t).card * (M - 1) + (M - 1) = Rc.card * (M - 1) := by
          rw [← hcer]; ring
        omega
      -- Double-count edges between VRc and VR
      let E : Finset (V × V) := (VRc ×ˢ VR).filter fun p => adj p.1 p.2
      have hE_lb : VRc.card * R.card ≤ E.card := by
        have h1 : E.card = ∑ v ∈ VRc, (VR.filter (adj v)).card := by
          simp only [E, card_eq_sum_ones, sum_filter, sum_product]
        rw [h1]
        calc VRc.card * R.card = ∑ _v ∈ VRc, R.card := by simp
          _ ≤ ∑ v ∈ VRc, (VR.filter (adj v)).card := by
            refine sum_le_sum fun v hv => ?_
            have hsub : R ⊆ (VR.filter (adj v)).image f := by
              intro c hcR
              obtain ⟨w, hw, hadj⟩ := hhit v (mem_filter.mp hv).2 c hcR
              have hwR : w ∈ VR := mem_filter.mpr ⟨mem_univ w, by rw [(mem_filter.mp hw).2]; exact hcR⟩
              exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hwR, hadj⟩, (mem_filter.mp hw).2⟩
            exact (card_le_card hsub).trans card_image_le
      have hE_ub : E.card ≤ VR.card * Δ := by
        have h1 : E.card = ∑ w ∈ VR, (VRc.filter (fun v => adj v w)).card := by
          simp only [E, card_eq_sum_ones, sum_filter, sum_product_right]
        rw [h1]
        calc ∑ w ∈ VR, (VRc.filter (fun v => adj v w)).card
            ≤ ∑ _w ∈ VR, Δ := by
              refine sum_le_sum fun w _ => ?_
              have hsub : VRc.filter (fun v => adj v w) ⊆ univ.filter (adj w) := by
                intro v hv
                exact mem_filter.mpr ⟨mem_univ v, hsym v w (mem_filter.mp hv).2⟩
              exact (card_le_card hsub).trans (hdeg w)
          _ = VR.card * Δ := by simp
      have hchain1 : R.card * (M - 1) * Δ + R.card ≤ VRc.card * R.card := by
        have hstep1 : Δ * (M - 1) + 1 ≤ Rc.card * (M - 1) + 1 := by
          nlinarith
        nlinarith
      have hchain2 : VR.card * Δ + Δ ≤ R.card * (M - 1) * Δ := by
        nlinarith
      omega
  -- Convert equitability (|V_i| <= |V_j| + 1) to |V_c| <= (|V| + k - 1) / k
  refine ⟨f, hfprop, fun c => ?_⟩
  have hsum : ∑ d : Fin k, (cls f d).card = Fintype.card V := by
    rw [← card_biUnion]
    · have : univ.biUnion (cls f) = (univ : Finset V) := by
        ext v; simp [cls]
      rw [this, card_univ]
    · intro d1 _ d2 _ hne
      exact disjoint_left.mpr fun v h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hmul : k * (cls f c).card ≤ Fintype.card V + k - 1 := by
    have hlb : ∑ d : Fin k, (cls f d).card ≥
        (cls f c).card + ∑ d ∈ univ.erase c, ((cls f c).card - 1) := by
      rw [← add_sum_erase univ (fun d => (cls f d).card) (mem_univ c)]
      have : ∀ d ∈ univ.erase c, (cls f c).card - 1 ≤ (cls f d).card := by
        intro d _
        have := heq c d; omega
      exact Nat.add_le_add_left (sum_le_sum this) _
    simp only [sum_const, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, smul_eq_mul] at hlb
    by_cases h0 : (cls f c).card = 0
    · simp [h0]
    · have hge1 : 1 ≤ (cls f c).card := by omega
      have hkm : k - 1 ≤ k * (cls f c).card := by
        have := Nat.le_mul_of_pos_right k (show 0 < (cls f c).card by omega); omega
      have h1 : (cls f c).card + (k - 1) * ((cls f c).card - 1) = k * (cls f c).card - (k - 1) := by
        zify [show 1 ≤ k by omega, hge1, hkm]
        ring
      have h2 : k * (cls f c).card - (k - 1) ≤ Fintype.card V := by
        rw [← h1, ← hsum]
        exact hlb
      omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [mul_comm]; exact hmul)

end E19EqCol2Delta

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n L
  dsimp only
  intro hn hlin htri heq hopt
  set L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨q, Δ, hq1, hΔ2, hdg, hcap, hex⟩ := heq
  let adj : L3 → L3 → Prop := fun A B => A ≠ B ∧ (A.1 ∩ B.1).Nonempty
  have hsym : ∀ A B : L3, adj A B → adj B A := fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hirr : ∀ A : L3, ¬ adj A A := fun _ ⟨hne, _⟩ => hne rfl
  have hdeg : ∀ A : L3, (Finset.univ.filter (adj A)).card ≤ Δ := by
    intro A
    have hcard_eq : (Finset.univ.filter (adj A)).card =
        ((L3.erase A.1).filter fun a => (A.1 ∩ a).Nonempty).card := by
      refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
      · intro B hB
        have ⟨hne, hinter⟩ := (Finset.mem_filter.mp hB).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), B.2⟩, hinter⟩
      · intro B₁ _ B₂ _ h; exact Subtype.ext h
      · intro a ha
        have ⟨ha_er, hinter⟩ := Finset.mem_filter.mp ha
        have ⟨hne, haL3⟩ := Finset.mem_erase.mp ha_er
        exact ⟨⟨a, haL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun h => hne (congrArg Subtype.val h).symm, hinter⟩⟩, rfl⟩
    rw [hcard_eq]
    exact hdg A.1 A.2
  have hlin_deg : ∀ b ∈ L3, ∑ v ∈ b, (L3.filter fun a => v ∈ a).card =
      3 + ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card := by
    intro b hb
    have hb_card : b.card = 3 := by
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := htri b (Finset.mem_filter.mp hb).1
      omega
    have hsplit : ∀ v ∈ b, (L3.filter fun a => v ∈ a).card =
        1 + ((L3.erase b).filter fun a => v ∈ a).card := by
      intro v hv
      have heq_s : L3.filter (fun a => v ∈ a) = insert b ((L3.erase b).filter fun a => v ∈ a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hab : a = b
        · subst hab; simp [hb, hv]
        · simp [hab]
      rw [heq_s, Finset.card_insert_of_notMem (by simp)]
      omega
    calc ∑ v ∈ b, (L3.filter fun a => v ∈ a).card
        = ∑ v ∈ b, (1 + ((L3.erase b).filter fun a => v ∈ a).card) :=
          Finset.sum_congr rfl hsplit
      _ = b.card + ∑ v ∈ b, ((L3.erase b).filter fun a => v ∈ a).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = 3 + ∑ a ∈ L3.erase b, (b ∩ a).card := by
          rw [hb_card]; congr 1
          calc ∑ v ∈ b, ((L3.erase b).filter fun a => v ∈ a).card
              = ∑ v ∈ b, ∑ a ∈ L3.erase b, (if v ∈ a then 1 else 0) :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            _ = ∑ a ∈ L3.erase b, ∑ v ∈ b, (if v ∈ a then 1 else 0) := Finset.sum_comm
            _ = ∑ a ∈ L3.erase b, (b ∩ a).card := Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
                congr 1
      _ = 3 + ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card := by
          congr 1
          have hterm : ∀ a ∈ L3.erase b, (b ∩ a).card = (if (b ∩ a).Nonempty then 1 else 0) := by
            intro a ha
            have hne : b ≠ a := (Finset.mem_erase.mp ha).1.symm
            have hle1 := hlin b (Finset.mem_filter.mp hb).1 a
              (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).1 hne
            by_cases hne_i : (b ∩ a).Nonempty
            · have hpos : 0 < (b ∩ a).card := Finset.card_pos.mpr hne_i
              rw [if_pos hne_i]; omega
            · rw [if_neg hne_i, Finset.not_nonempty_iff_eq_empty.mp hne_i, Finset.card_empty]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  obtain ⟨c3, hc3prop, hc3bal⟩ :=
    E19EqCol2Delta.exists_equitable_two_delta_coloring hsym hirr hq1 hΔ2
      (fun A => by
        have h := hdeg A
        have heq_f : @Finset.filter L3 (adj A) (fun a => Classical.propDecidable (adj A a)) Finset.univ =
            Finset.univ.filter (adj A) := by
          ext B; simp
        rwa [heq_f])
  exfalso
  apply hopt
  refine ⟨q, c3, hq1, fun A B hne hinter => hc3prop A B ⟨hne, hinter⟩, ?_, ?_⟩
  · intro c
    let Fc : Finset L3 := L3.attach.filter fun B => c3 B = c
    have hFc_card : Fc.card ≤ (L3.card + q - 1) / q := by
      have heq_f : Fc = E19EqCol2Delta.cls c3 c := by
        ext B; simp [Fc, E19EqCol2Delta.cls]
      rw [heq_f]
      simpa [Fintype.card_coe] using hc3bal c
    have hU_le : (Fc.biUnion fun B => B.1).card ≤ 3 * ((L3.card + q - 1) / q) := by
      calc (Fc.biUnion fun B => B.1).card
          ≤ ∑ B ∈ Fc, B.1.card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ Fc, 3 := Finset.sum_le_sum fun B _ => htri B.1 (Finset.mem_filter.mp B.2).1
        _ = Fc.card * 3 := by simp
        _ ≤ 3 * ((L3.card + q - 1) / q) := by omega
    have hcap' : 2 * q + (Fc.biUnion fun B => B.1).card + 1 ≤ n := by omega
    exact hcap'
  · intro c
    let Fc : Finset L3 := L3.attach.filter fun B => c3 B = c
    let Uc : Finset (Fin n) := Fc.biUnion fun B => B.1
    have hFc_card : Fc.card ≤ (L3.card + q - 1) / q := by
      have heq_f : Fc = E19EqCol2Delta.cls c3 c := by
        ext B; simp [Fc, E19EqCol2Delta.cls]
      rw [heq_f]
      simpa [Fintype.card_coe] using hc3bal c
    have hpw : (Fc : Set L3).PairwiseDisjoint (fun B => B.1) := by
      intro A hA B hB hne
      by_contra hnd
      rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      have hcol_ne := hc3prop A B ⟨hne, hnd⟩
      have hcA : c3 A = c := (Finset.mem_filter.mp hA).2
      have hcB : c3 B = c := (Finset.mem_filter.mp hB).2
      exact hcol_ne (hcA.trans hcB.symm)
    have hterm : ∀ v : Fin n, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) =
        (L3.filter fun b => v ∈ b).card := by
      intro v
      calc ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2)
          = ∑ _b ∈ L3.filter (fun b => v ∈ b), 1 := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hb3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have hble := htri b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
            omega
        _ = (L3.filter fun b => v ∈ b).card := by simp
    have hsum_all : ∑ v : Fin n, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) = 3 * L3.card := by
      simp_rw [hterm]
      calc ∑ v : Fin n, (L3.filter fun b => v ∈ b).card
          = ∑ v : Fin n, ∑ b ∈ L3, (if v ∈ b then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ b ∈ L3, ∑ v : Fin n, (if v ∈ b then 1 else 0) := Finset.sum_comm
        _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by
            simp [Finset.sum_ite_mem]
        _ = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => by
            have hb3 := (Finset.mem_filter.mp hb).2
            have hble := htri b (Finset.mem_filter.mp hb).1
            omega
        _ = 3 * L3.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_in : ∑ v ∈ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) ≤
        (3 + Δ) * ((L3.card + q - 1) / q) := by
      calc ∑ v ∈ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2)
          = ∑ v ∈ Uc, (L3.filter fun b => v ∈ b).card :=
            Finset.sum_congr rfl fun v _ => hterm v
        _ = ∑ B ∈ Fc, ∑ v ∈ B.1, (L3.filter fun b => v ∈ b).card := by
            exact Finset.sum_biUnion hpw
        _ ≤ ∑ _B ∈ Fc, (3 + Δ) := Finset.sum_le_sum fun B _ => by
            rw [hlin_deg B.1 B.2]
            have := hdg B.1 B.2
            omega
        _ = Fc.card * (3 + Δ) := by simp
        _ ≤ ((L3.card + q - 1) / q) * (3 + Δ) := Nat.mul_le_mul_right (3 + Δ) hFc_card
        _ = (3 + Δ) * ((L3.card + q - 1) / q) := by ring
    have hsplit : ∑ v ∈ Finset.univ \ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) +
        ∑ v ∈ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) =
        ∑ v : Fin n, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) :=
      Finset.sum_sdiff (Finset.subset_univ Uc)
    change q ≤ ∑ v ∈ Finset.univ \ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2)
    omega
