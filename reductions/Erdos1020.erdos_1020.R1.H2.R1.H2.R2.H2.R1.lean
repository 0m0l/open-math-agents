import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2
import Mathlib.Data.Finset.Preimage

/-!
# Boundary and crossover reduction for weighted shifted traces

The exact completion family identifies the weighted sum with a uniform
matching-free family. Averaging at the divisible boundary settles n = rk.
For rank three, the pair count is the slope of the weight. The shifted
Erdős–Gallai bound keeps this slope below the star increment, so only the
two consecutive crossover endpoints can remain. The higher-rank hypothesis
keeps only the strict middle interval.

Credit: @pRizz. Partition-averaging primitives are from
Erdos1020.erdos_1020.R1.H2.R1.H2.R1. The shifted graph bound and existence of
the crossover are from @aptimass's Erdos1020.erdos_1020.R2, which credits
the graph arguments to the Erdos1020.erdos_1020.R1.H2.R1.H1.R1 reduction.
The checked-reduction format permits only one OMAReductions import.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1

namespace PartitionSupport

open Finset

private theorem perm_maps_finset {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset V} (h : S.card = T.card) :
    ∃ e : Equiv.Perm V, S.map e.toEmbedding = T := by
  let f := (S.equivFinOfCardEq h).trans (T.equivFinOfCardEq rfl).symm
  refine ⟨f.extendSubtype, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact f.extendSubtype_mem y hy
  · intro hx
    obtain ⟨y, he⟩ := f.surjective ⟨x,hx⟩
    exact Finset.mem_map.mpr ⟨y, y.property,
      (f.extendSubtype_apply_of_mem y y.property).trans (congrArg Subtype.val he)⟩

private theorem sum_perm_hits_eq {V : Type*} [Fintype V] [DecidableEq V]
    (B S T : Finset V) (h : S.card = T.card) :
    (∑ e : Equiv.Perm V, if B.map e.toEmbedding = S then (1 : ℕ) else 0) =
    ∑ e : Equiv.Perm V, if B.map e.toEmbedding = T then (1 : ℕ) else 0 := by
  classical
  obtain ⟨p, hp⟩ := perm_maps_finset h
  let f : Equiv.Perm V ≃ Equiv.Perm V :=
    ⟨fun e => e.trans p, fun e => e.trans p.symm,
      fun e => by ext x; simp, fun e => by ext x; simp⟩
  apply Fintype.sum_equiv f
  intro e
  have he : B.map (f e).toEmbedding = (B.map e.toEmbedding).map p.toEmbedding := by
    rw [Finset.map_map]
    rfl
  rw [he, ← hp]
  simp


private theorem averaged_uniform_slots {E I X : Type*} [Fintype E] [Nonempty E] [Fintype I]
    [DecidableEq X] (slot : E → I → X) (H U : Finset X) (hHU : H ⊆ U)
    (slot_mem : ∀ e i, slot e i ∈ U) (x0 : X)
    (uniform : ∀ i x, x ∈ U →
      (∑ e, if slot e i = x then (1:ℕ) else 0) =
        ∑ e, if slot e i = x0 then (1:ℕ) else 0)
    (m : ℕ) (bound : ∀ e, (∑ i, if slot e i ∈ H then (1:ℕ) else 0) ≤ m) :
    H.card * Fintype.card I ≤ m * U.card := by
  classical
  let hits := ∑ i, ∑ e, if slot e i = x0 then (1:ℕ) else 0
  have count (T : Finset X) (hT : T ⊆ U) :
      (∑ e, ∑ i, if slot e i ∈ T then (1:ℕ) else 0) = T.card * hits := by
    calc
      _ = ∑ e, ∑ i, ∑ x ∈ T, if slot e i = x then (1:ℕ) else 0 := by
        simp only [Finset.sum_ite_eq]
      _ = ∑ e, ∑ x ∈ T, ∑ i, if slot e i = x then (1:ℕ) else 0 := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ T, ∑ e, ∑ i, if slot e i = x then (1:ℕ) else 0 := Finset.sum_comm
      _ = ∑ x ∈ T, ∑ i, ∑ e, if slot e i = x then (1:ℕ) else 0 := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = T.card * hits := by
        have heq : ∀ x ∈ T, (∑ i, ∑ e, if slot e i = x then (1:ℕ) else 0) = hits := by
          intro x hx
          exact Finset.sum_congr rfl fun i _ => uniform i x (hT hx)
        rw [Finset.sum_congr rfl heq]
        simp
  have hcU := count U (Subset.rfl)
  simp [slot_mem] at hcU
  have hcH := count H hHU
  have hsum : H.card * hits ≤ Fintype.card E * m := by
    rw [← hcH]
    calc
      _ ≤ ∑ _ : E, m := Finset.sum_le_sum fun e _ => bound e
      _ = _ := by simp
  have hmul := Nat.mul_le_mul_right U.card hsum
  have hleft : H.card * hits * U.card = H.card * Fintype.card I * Fintype.card E := by
    calc
      _ = H.card * (U.card * hits) := by ring
      _ = _ := by rw [← hcU]; ring
  rw [hleft] at hmul
  have hright : Fintype.card E * m * U.card = (m * U.card) * Fintype.card E := by ring
  rw [hright] at hmul
  exact Nat.le_of_mul_le_mul_right hmul Fintype.card_pos


theorem matching_boundary_double_count {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (H : Finset (Finset (Fin (r*k))))
    (hH : H ⊆ (Finset.univ : Finset (Fin (r*k))).powersetCard r)
    (hNo : ¬ H.HasHypergraphMatching k) :
    H.card * k ≤ (k-1) * (r*k).choose r := by
  classical
  let U := (Finset.univ : Finset (Fin (r*k))).powersetCard r
  let block (i : Fin k) : Finset (Fin (r*k)) :=
    Finset.univ.map
      ⟨fun j : Fin r => finProdFinEquiv (j,i), fun _ _ he =>
        congrArg Prod.fst (finProdFinEquiv.injective he)⟩
  have hb (i : Fin k) : (block i).card = r := by simp [block]
  let slot (e : Equiv.Perm (Fin (r*k))) (i : Fin k) := (block i).map e.toEmbedding
  have hs (e : Equiv.Perm (Fin (r*k))) (i : Fin k) : slot e i ∈ U := by
    simp [slot, U, hb]
  have hd (e : Equiv.Perm (Fin (r*k))) {i j : Fin k} (hij : i ≠ j) :
      Disjoint (slot e i) (slot e j) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, hx⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, hy⟩ := Finset.mem_map.mp hy
    have huv := e.injective (show e u = e v from hx.trans hy.symm)
    subst v
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hu
    obtain ⟨b, _, hb'⟩ := Finset.mem_map.mp hv
    have hPair : (a,i) = (b,j) :=
      finProdFinEquiv.injective (show finProdFinEquiv (a,i) = finProdFinEquiv (b,j)
        from ha.trans hb'.symm)
    exact hij (congrArg Prod.snd hPair)
  have hi (e : Equiv.Perm (Fin (r*k))) : Function.Injective (slot e) := by
    intro i j he
    by_contra hne
    have hdis := hd e hne
    rw [he, Finset.disjoint_self_iff_empty] at hdis
    have hpos : 0 < (slot e j).card := by simpa [slot, hb] using hr
    simp [hdis] at hpos
  have hbound (e : Equiv.Perm (Fin (r*k))) :
      (∑ i, if slot e i ∈ H then (1:ℕ) else 0) ≤ k-1 := by
    have hex : ∃ i : Fin k, slot e i ∉ H := by
      by_contra! hall
      let M := Finset.univ.image (slot e)
      apply hNo
      refine ⟨M, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hall i
      · simp [M, Finset.card_image_of_injective _ (hi e)]
      · intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact hd e (fun h => hxy (congrArg (slot e) h))
    obtain ⟨i, hni⟩ := hex
    have hsub : (Finset.univ.filter (fun j => slot e j ∈ H)) ⊆ Finset.univ.erase i := by
      intro j hj
      have hmem := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun he => hni (he ▸ hmem), Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hUniform : ∀ i x, x ∈ U →
      (∑ e, if slot e i = x then (1:ℕ) else 0) =
        ∑ e, if slot e i = block ⟨0,hk⟩ then (1:ℕ) else 0 := by
    intro i x hx
    apply sum_perm_hits_eq
    exact (Finset.mem_powersetCard.mp hx).2.trans (hb _).symm
  have h := averaged_uniform_slots slot H U hH hs (block ⟨0,hk⟩) hUniform (k-1) hbound
  simpa [U] using h


theorem matching_boundary_family_bound {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (H : Finset (Finset (Fin (r*k))))
    (hH : H ⊆ (Finset.univ : Finset (Fin (r*k))).powersetCard r)
    (hNo : ¬ H.HasHypergraphMatching k) :
    H.card ≤ (r*k-1).choose r := by
  have h := matching_boundary_double_count hr hk H hH hNo
  have hn : (r*k)-1+1 = r*k := Nat.sub_add_cancel (Nat.mul_pos hr hk)
  have hp := Nat.choose_mul_succ_eq (r*k-1) r
  have hn' : r*k - r = r*(k-1) := by rw [Nat.mul_sub, Nat.mul_one]
  rw [hn, hn'] at hp
  have hid : (r*k-1).choose r * k = (r*k).choose r * (k-1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * ((r*k-1).choose r * k) = (r*k-1).choose r * (r*k) := by ring
      _ = (r*k).choose r * (r*(k-1)) := hp
      _ = _ := by ring
  rw [Nat.mul_comm (k-1), ← hid] at h
  exact Nat.le_of_mul_le_mul_right h hk

end PartitionSupport

namespace GraphSupport

open Finset UV FinsetFamily

section Induct

variable {n : ℕ}

theorem card_lt (m : ℕ) (h : m ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).card = m := by
  rw [Fin.card_filter_val_lt]
  omega

theorem card_Ico (a b : ℕ) (hab : a ≤ b) (h : b ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b)).card = b - a := by
  have h1 : (univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b) =
      (univ.filter (fun x : Fin n => (x : ℕ) < b)) \ (univ.filter (fun x : Fin n => (x : ℕ) < a)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]
    tauto
  have h2 : (univ.filter (fun x : Fin n => (x : ℕ) < a)) ⊆ (univ.filter (fun x : Fin n => (x : ℕ) < b)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  rw [h1, card_sdiff_of_subset h2, card_lt b h, card_lt a (by omega)]

theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

theorem choose2_odd (d : ℕ) : (2 * d + 1).choose 2 = d * (2 * d + 1) := by
  rw [Nat.choose_two_right, show 2 * d + 1 - 1 = 2 * d by omega]
  rw [show (2 * d + 1) * (2 * d) = 2 * (d * (2 * d + 1)) by ring]
  omega

/-- pairs within [m] meeting [t] -/
theorem count_meet (m t : ℕ) (htm : t ≤ m) (hmn : m ≤ n) :
    ((((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).powersetCard 2).filter
      (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)).card + (m - t).choose 2 ≤ m.choose 2 := by
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set Q := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < m)
  have hQ : Q.card = m - t := card_Ico t m htm hmn
  have hQR : Q ⊆ Rm := by
    intro x hx
    simp only [Q, Rm, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.2
  have hdis : Disjoint ((Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t))
      (Q.powersetCard 2) := by
    rw [disjoint_left]
    intro e he he2
    obtain ⟨-, x, hx, hxt⟩ := mem_filter.mp he
    have := (mem_powersetCard.mp he2).1 hx
    simp only [Q, mem_filter, mem_univ, true_and] at this
    omega
  have hU := card_le_card (union_subset
    (filter_subset (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t) (Rm.powersetCard 2))
    (powersetCard_mono hQR (n := 2)))
  rw [card_union_of_disjoint hdis, card_powersetCard, card_powersetCard, hQ,
    card_lt m hmn] at hU
  exact hU

/-- Erdős–Gallai for shifted graphs inside [m], in the star regime. -/
theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m)
    (hsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L)
    (hM : ¬ L.HasHypergraphMatching (s + 1)) :
    L.card + (m - s).choose 2 ≤ m.choose 2 := by
  -- some pattern pair {t, 2s+1-t} is missing
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < n) (ht2 : 2 * s + 1 - t < n),
      ({⟨t, ht1⟩, ⟨2 * s + 1 - t, ht2⟩} : Finset (Fin n)) ∉ L := by
    by_contra hcon
    push Not at hcon
    choose h1 h2 hmem using hcon
    apply hM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t, h1 t (by omega)⟩, ⟨2 * s + 1 - t, h2 t (by omega)⟩}
    have hg : ∀ (t t' : Fin (s + 1)), t ≠ t' → Disjoint (g t) (g t') := by
      intro t t' htt
      have htt' : (t : ℕ) ≠ t' := fun h => htt (Fin.ext h)
      rw [disjoint_left]
      intro x hx hx'
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx hx'
      have := t.isLt
      have := t'.isLt
      omega
    have hginj : Function.Injective g := by
      intro t t' h
      by_contra hne
      have hd := hg t t' hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨(t' : ℕ), h1 t' (by omega)⟩ : Fin n) ∈ g t' := by simp [g]
      rw [hd] at this
      simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      exact hmem t (by omega)
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro x ⟨t, -, rfl⟩ y ⟨t', -, rfl⟩ hxy
      exact hg t t' (fun h => hxy (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  have htn : t < n := by omega
  have hqn : 2 * s + 1 - t < n := by omega
  -- every edge meets [t] or lies in [t, 2s+1-t)
  have hcover : ∀ e ∈ L, (∃ x ∈ e, (x : ℕ) < t) ∨
      ∀ x ∈ e, t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨hnot, y, hy, hyc⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL e he).1
    -- order the pair
    wlog hlt : a < b generalizing a b
    · exact this b a (Ne.symm hab) (by rw [pair_comm]; exact he) (by
        intro x hx; exact hnot x (by rw [pair_comm]; exact hx)) (by rw [pair_comm]; exact hy)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hat : t ≤ (a : ℕ) := hnot a (by simp)
    have hbt : t ≤ (b : ℕ) := hnot b (by simp)
    have hab' : (a : ℕ) < b := hlt
    have hbq : 2 * s + 1 - t ≤ (b : ℕ) := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · have := hyc (hnot y (by simp)); omega
      · exact hyc (hnot y (by simp))
    set p : Fin n := ⟨t, htn⟩
    set q : Fin n := ⟨2 * s + 1 - t, hqn⟩
    -- step 1: move a down to t
    have h1 : ({p, b} : Finset (Fin n)) ∈ L := by
      by_cases hap : (a : ℕ) = t
      · have : a = p := Fin.ext hap
        rw [← this]; exact he
      · have hpa : p < a := by
          show (t : ℕ) < a
          omega
        have := hsh {a, b} he p a hpa (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          constructor <;> simp [p] <;> omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p] at *
        omega
    -- step 2: move b down to 2s+1-t
    have h2 : ({p, q} : Finset (Fin n)) ∈ L := by
      by_cases hbq' : (b : ℕ) = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'
        rw [← this]; exact h1
      · have hqb : q < b := by
          show 2 * s + 1 - t < (b : ℕ)
          omega
        have := hsh {p, b} h1 q b hqb (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          simp only [p, q]
          omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p, q] at *
        omega
    exact hmiss htn hqn h2
  -- count
  have hX := count_meet m t (by omega) hmn
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set X := (Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)
  set I := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t)
  have hLXY : L ⊆ X ∪ I.powersetCard 2 := by
    intro e he
    rw [mem_union]
    rcases hcover e he with h | h
    · left
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, (hL e he).1⟩, h⟩
      intro x hx
      simp only [Rm, mem_filter, mem_univ, true_and]
      exact (hL e he).2 x hx
    · right
      rw [mem_powersetCard]
      refine ⟨?_, (hL e he).1⟩
      intro x hx
      simp only [I, mem_filter, mem_univ, true_and]
      exact h x hx
  have hI : I.card = 2 * (s - t) + 1 := by
    rw [card_Ico t (2 * s + 1 - t) (by omega) (by omega)]
    omega
  have hcardL := (card_le_card hLXY).trans (card_union_le _ _)
  rw [card_powersetCard, hI, choose2_odd] at hcardL
  have hstep := choose2_step (m - s) (2 * (s - t) + 1) (by omega) (s - t)
  rw [show m - s + (s - t) = m - t by omega] at hstep
  have e1 : (s - t) * (2 * (s - t) + 1) = (s - t) * (2 * (s - t) + 1) := rfl
  generalize (s - t) * (2 * (s - t) + 1) = P at hcardL hstep
  omega

end Induct

end GraphSupport

namespace CrossoverSupport

open Finset

lemma clique_identity (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r*k-1).choose r = (k-1) * (r*k-1).choose (r-1) := by
  let x := (r*k-1).choose (r-1)
  have hp := Nat.choose_succ_succ (r*k-1) (r-1)
  rw [show (r*k-1).succ = r*k from Nat.sub_add_cancel (Nat.mul_pos hr hk),
    show (r-1).succ = r from Nat.sub_add_cancel hr] at hp
  have hm := Nat.choose_mul_right (m := k) (n := r) hr.ne'
  rw [Nat.mul_comm k r] at hm
  have he : k * x = (k-1) * x + x :=
    (congrArg (fun z => z * x) (Nat.sub_add_cancel hk).symm).trans (Nat.succ_mul _ _)
  exact Nat.add_left_cancel (hp.symm.trans (hm.trans (he.trans (Nat.add_comm _ _))))

lemma choose_increments (a b p d : ℕ) (hab : a ≤ b) :
    (a+d).choose p + b.choose p ≤ a.choose p + (b+d).choose p := by
  cases p with
  | zero => simp
  | succ p =>
    induction d with
    | zero => simp
    | succ d ih =>
      have hp : ∀ x, (x+(d+1)).choose (p+1) = (x+d).choose p + (x+d).choose (p+1) :=
        fun x => Nat.choose_succ_succ (x+d) p
      rw [hp a, hp b]
      have h := Nat.choose_le_choose p (show a+d ≤ b+d by omega)
      change (a+d).choose (p+1) + b.choose (p+1) ≤ a.choose (p+1) + (b+d).choose (p+1) at ih
      change (a+d).choose p + (a+d).choose (p+1) + b.choose (p+1) ≤
        a.choose (p+1) + ((b+d).choose p + (b+d).choose (p+1))
      omega

lemma choose_balanced (a p d : ℕ) :
    a.choose (p+1) + (d+1) * (a+d/2).choose p ≤ (a+(d+1)).choose (p+1) := by
  induction d using Nat.twoStepInduction generalizing a with
  | zero => simp [Nat.choose_succ_succ, Nat.add_comm]
  | one =>
    have hp : a.choose p ≤ (a+1).choose p := Nat.choose_le_choose p (Nat.le_succ a)
    simp only [show 1 / 2 = 0 from rfl, Nat.add_zero]
    change a.choose (p+1) + 2 * a.choose p ≤ ((a+1)+1).choose (p+1)
    rw [Nat.choose_succ_succ (a+1) p, Nat.choose_succ_succ a p]
    change a.choose (p+1) + 2 * a.choose p ≤ (a+1).choose p + (a.choose p + a.choose (p+1))
    omega
  | more d ih _ =>
    have hi := ih (a+1)
    let m := (d+2)/2
    have he : a+1+d/2 = a+m := by dsimp [m]; omega
    have ht : a+1+(d+1) = a+d+2 := by omega
    rw [he, ht] at hi
    have pair := choose_increments a (a+m) p m (by omega)
    have hle := Nat.choose_le_choose p (show a+m+m ≤ a+d+2 by dsimp [m]; omega)
    have hfirst : (a+1).choose (p+1) = a.choose p + a.choose (p+1) := Nat.choose_succ_succ a p
    have hlast : (a+(d+2+1)).choose (p+1) = (a+d+2).choose p + (a+d+2).choose (p+1) := by
      rw [show a+(d+2+1) = (a+d+2)+1 by omega]
      exact Nat.choose_succ_succ _ _
    rw [hfirst] at hi
    rw [hlast]
    change a.choose (p+1) + (d+2+1) * (a+m).choose p ≤ _
    rw [show d+2+1 = (d+1)+2 by omega, Nat.add_mul]
    omega

lemma star_large (r k n : ℕ) (hr : 0 < r) (hk : 2 ≤ k)
    (hn : r*k + (k-1)/2 ≤ n) :
    (r*k-1).choose r ≤ n.choose r - (n-k+1).choose r := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p+1 := ⟨r-1, by omega⟩
  rw [clique_identity (p+1) k (by omega) (by omega), Nat.add_sub_cancel]
  have hkn : k ≤ (p+1)*k := Nat.le_mul_of_pos_left k (by omega)
  have hc := Nat.choose_le_choose p (show (p+1)*k-1 ≤ n-k+1+(k-2)/2 by omega)
  have hcomp := Nat.mul_le_mul_left (k-1) hc
  have hgap := choose_balanced (n-k+1) p (k-2)
  rw [show k-2+1 = k-1 by omega, show n-k+1+(k-1) = n by omega] at hgap
  omega

lemma crossover (r k : ℕ) (hr : 0 < r) (hk : 2 ≤ k) :
    ∃ t, r*k ≤ t ∧ t ≤ r*k + (k-1)/2 ∧
      (r*k-1).choose r ≤ t.choose r - (t-k+1).choose r ∧
      ∀ m, r*k ≤ m → m < t →
        m.choose r - (m-k+1).choose r < (r*k-1).choose r := by
  classical
  let P := fun m : ℕ => r*k ≤ m ∧ (r*k-1).choose r ≤ m.choose r - (m-k+1).choose r
  have htop : P (r*k+(k-1)/2) := ⟨by omega, star_large r k _ hr hk le_rfl⟩
  have he : ∃ t, P t := ⟨_, htop⟩
  obtain ⟨hge, hdom⟩ := Nat.find_spec he
  refine ⟨Nat.find he, hge, Nat.find_min' he htop, hdom, ?_⟩
  intro m hm hmt
  exact lt_of_not_ge fun h => Nat.find_min he hmt ⟨hm,h⟩

end CrossoverSupport

open Finset

namespace TraceExpansion

variable {n r k : ℕ} {B : Finset (Fin n)} {G : Finset (Finset (Fin n))}

private theorem split_tail {t u : Finset (Fin n)} (ht : t ⊆ B) (hu : u ⊆ Bᶜ) :
    (t ∪ u) ∩ B = t ∧ (t ∪ u) \ B = u := by
  classical
  constructor <;> ext x
  · simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · exact hx
      · exact (mem_compl.mp (hu hx) hb).elim
    · exact fun hx => ⟨Or.inl hx, ht hx⟩
  · simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · exact (hb (ht hx)).elim
      · exact hx
    · exact fun hx => ⟨Or.inr hx, mem_compl.mp (hu hx)⟩

theorem card_completions (hsub : ∀ t ∈ G, t ⊆ B) :
    ((G.sigma fun t => Bᶜ.powersetCard (r - t.card)).image fun z => z.1 ∪ z.2).card = ∑ t ∈ G, (n - B.card).choose (r - t.card) := by
  classical
  rw [card_image_of_injOn]
  · simp [card_sigma, card_compl]
  · rintro ⟨t,u⟩ hz ⟨t',u'⟩ hz' he
    change ⟨t,u⟩ ∈ G.sigma (fun a => Bᶜ.powersetCard (r - a.card)) at hz
    change ⟨t',u'⟩ ∈ G.sigma (fun a => Bᶜ.powersetCard (r - a.card)) at hz'
    obtain ⟨ht, hu⟩ := mem_sigma.mp hz
    obtain ⟨ht', hu'⟩ := mem_sigma.mp hz' 
    obtain ⟨htr, htl⟩ := split_tail (hsub t ht) (mem_powersetCard.mp hu).1
    obtain ⟨htr', htl'⟩ := split_tail (hsub t' ht') (mem_powersetCard.mp hu').1
    change t ∪ u = t' ∪ u' at he
    have h₁ : t = t' := htr.symm.trans (he ▸ htr')
    have h₂ : u = u' := htl.symm.trans (he ▸ htl')
    cases h₁
    cases h₂
    rfl

theorem completions_uniform (hsub : ∀ t ∈ G, t ⊆ B)
    (hle : ∀ t ∈ G, t.card ≤ r) :
    ((G.sigma fun t => Bᶜ.powersetCard (r - t.card)).image fun z => z.1 ∪ z.2) ⊆ (univ : Finset (Fin n)).powersetCard r := by
  classical
  intro e he
  obtain ⟨⟨t,u⟩, hz, rfl⟩ := mem_image.mp he
  obtain ⟨ht, hu⟩ := mem_sigma.mp hz
  obtain ⟨huB, hcard⟩ := mem_powersetCard.mp hu
  have hd : Disjoint t u :=
    disjoint_left.mpr fun x hxt hxu => mem_compl.mp (huB hxu) (hsub t ht hxt)
  exact mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_union_of_disjoint hd, hcard, Nat.add_sub_of_le (hle t ht)]⟩

theorem no_matching_completions (hsub : ∀ t ∈ G, t ⊆ B)
    (hnonempty : ∀ t ∈ G, t.Nonempty) (hno : ¬ G.HasHypergraphMatching k) :
    ¬ ((G.sigma fun t => Bᶜ.powersetCard (r - t.card)).image fun z => z.1 ∪ z.2).HasHypergraphMatching k := by
  classical
  rintro ⟨M,hM,hcard,hdis⟩
  have trace_mem : ∀ e ∈ M, e ∩ B ∈ G := by
    intro e he
    obtain ⟨⟨t,u⟩, hz, rfl⟩ := mem_image.mp (hM he)
    obtain ⟨ht, hu⟩ := mem_sigma.mp hz
    rwa [(split_tail (hsub t ht) (mem_powersetCard.mp hu).1).1]
  have project_dis {e e' : Finset (Fin n)} (he : e ∈ M) (he' : e' ∈ M) (hne : e ≠ e') :
      Disjoint (e ∩ B) (e' ∩ B) :=
    (hdis he he' hne).mono inter_subset_left inter_subset_left
  apply hno
  refine ⟨M.image (· ∩ B), image_subset_iff.mpr trace_mem, ?_, ?_⟩
  · rw [card_image_of_injOn, hcard]
    intro e he e' he' heq
    by_contra hne
    obtain ⟨x,hx⟩ := hnonempty _ (trace_mem e he)
    change e ∩ B = e' ∩ B at heq
    exact disjoint_left.mp (project_dis he he' hne) hx (heq ▸ hx)
  · intro t ht t' ht' hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    obtain ⟨e',he',rfl⟩ := mem_image.mp ht'
    exact project_dis he he' fun heq => hne (congrArg (· ∩ B) heq)

end TraceExpansion

open Finset

namespace TraceRankThree

theorem pair_bound {N k : ℕ} (hk : 3 ≤ k) (B : Finset (Fin N))
    (hB : B.card = 3*k-1) (G : Finset (Finset (Fin N)))
    (hsub : ∀ t ∈ G, t ⊆ B)
    (hshift : ∀ t ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ t → i ∉ t →
        insert i (t.erase j) ∈ G)
    (hno : ¬ G.HasHypergraphMatching k) :
    (G.filter fun t => t.card = 2).card ≤ ((3*k-1).choose 2 - ((3*k-1)-(k-1)).choose 2) := by
  classical
  let b := 3*k-1
  let o := B.orderEmbOfFin hB
  let f : Fin b ↪ Fin N := o.toEmbedding
  let pairs := G.filter fun t => t.card = 2
  let F := pairs.preimage (Finset.map f) (Finset.map_injective f).injOn
  have hCard : F.card = pairs.card := by
    dsimp only [F]
    rw [card_preimage, filter_eq_self.mpr]
    intro t ht
    refine ⟨t.preimage f f.injective.injOn, ?_⟩
    rw [map_eq_image, image_preimage]
    apply filter_eq_self.mpr
    intro x hx
    change x ∈ Set.range (B.orderEmbOfFin hB)
    rw [range_orderEmbOfFin]
    exact hsub t (mem_filter.mp ht).1 hx
  have hF (t : Finset (Fin b)) (ht : t ∈ F) :
      t.map f ∈ G ∧ t.card = 2 := by
    have h := mem_filter.mp (mem_preimage.mp ht)
    simpa only [card_map] using h
  have hFshift (t : Finset (Fin b)) (ht : t ∈ F) (i j : Fin b)
      (hij : i < j) (hi : i ∉ t) (hj : j ∈ t) : (t ∪ {i}) \ {j} ∈ F := by
    have hi' : f i ∉ t.map f := by simpa
    have hj' : f j ∈ t.map f := mem_map.mpr ⟨j, hj, rfl⟩
    have hnew := hshift (t.map f) (hF t ht).1 (f i) (f j)
      (B.orderEmbOfFin_mem hB i) (o.strictMono hij) hj' hi'
    apply mem_preimage.mpr
    rw [Finset.map_sdiff, Finset.map_union, map_singleton, map_singleton]
    have heq : (t.map f ∪ {f i}) \ {f j} = insert (f i) ((t.map f).erase (f j)) := by
      ext x
      simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
      by_cases hx : x = f i
      · subst x
        simp [f.injective.ne hij.ne]
      · simp [hx, and_comm]
    rw [heq]
    exact mem_filter.mpr ⟨hnew, by
      rw [card_insert_of_notMem (fun h => hi' (mem_erase.mp h).2),
        card_erase_of_mem hj', card_map, (hF t ht).2]⟩
  have hFno : ¬ F.HasHypergraphMatching ((k-1)+1) := by
    rw [show k-1+1 = k by omega]
    rintro ⟨M,hM,hm,hdis⟩
    apply hno
    refine ⟨M.map (Finset.mapEmbedding f).toEmbedding, ?_, by simpa using hm, ?_⟩
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
      exact (hF a (hM ha)).1
    · intro a ha c hc hac
      obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
      obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      exact (Finset.disjoint_map f).mpr (hdis ha' hc' fun h => hac (congrArg _ h))
  have h := GraphSupport.eg_shifted b (k-1)
    (by dsimp [b]; omega) le_rfl F
    (fun t ht => ⟨(hF t ht).2, fun i _ => i.isLt⟩) hFshift hFno
  rw [hCard] at h
  exact Nat.le_sub_of_add_le h

theorem weight_affine {a : Type*} (G : Finset (Finset a))
    (hsize : ∀ t ∈ G, 2 ≤ t.card ∧ t.card ≤ 3) (b n : ℕ) :
    (∑ edge ∈ G, (n-b).choose (3-edge.card)) = (G.filter fun t => t.card = 3).card +
      (n-b) * (G.filter fun t => t.card = 2).card := by
  classical
  have hsplit : (G.filter fun t => t.card = 3) ∪ (G.filter fun t => t.card = 2) = G := by
    ext t
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨ht,_⟩ | ⟨ht,_⟩) <;> exact ht
    · intro ht
      have h := hsize t ht
      by_cases he : t.card = 3
      · exact Or.inl ⟨ht,he⟩
      · exact Or.inr ⟨ht,by omega⟩
  have hdis : Disjoint (G.filter fun t => t.card = 3) (G.filter fun t => t.card = 2) := by
    apply disjoint_left.mpr
    intro t ht hu
    have h₁ := (mem_filter.mp ht).2
    have h₂ := (mem_filter.mp hu).2
    omega
  conv_lhs => rw [← hsplit, sum_union hdis]
  congr 1
  · calc
      _ = ∑ _ ∈ G.filter (fun t => t.card = 3), 1 := by
        apply sum_congr rfl
        intro t ht
        rw [(mem_filter.mp ht).2]
        simp
      _ = _ := by simp
  · calc
      _ = ∑ _ ∈ G.filter (fun t => t.card = 2), (n-b) := by
        apply sum_congr rfl
        intro t ht
        rw [(mem_filter.mp ht).2]
        simp
      _ = _ := by simp [Nat.mul_comm]

theorem star_succ (s r n : ℕ) (hs : s ≤ n) :
    ((n+1).choose (r+1) - ((n+1)-s).choose (r+1)) = (n.choose (r+1) - (n-s).choose (r+1)) + (n.choose r - (n-s).choose r) := by
  rw [show n+1-s = n-s+1 by omega, Nat.choose_succ_succ', Nat.choose_succ_succ']
  have h₁ := Nat.choose_le_choose r (Nat.sub_le n s)
  have h₂ := Nat.choose_le_choose (r+1) (Nat.sub_le n s)
  omega

theorem star_mono {s n m : ℕ} (r : ℕ) (hs : s ≤ n) (hn : n ≤ m) :
    (n.choose (r+1) - (n-s).choose (r+1)) ≤ (m.choose (r+1) - (m-s).choose (r+1)) := by
  induction m, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [star_succ s r m (hs.trans hm)]
    exact ih.trans (Nat.le_add_right _ _)

theorem propagate_star {a : Type*} (G : Finset (Finset a))
    (hsize : ∀ t ∈ G, 2 ≤ t.card ∧ t.card ≤ 3) {s b first n : ℕ}
    (hs : s ≤ b) (hb : b ≤ first) (hn : first ≤ n)
    (hp : (G.filter fun t => t.card = 2).card ≤ (b.choose 2 - (b-s).choose 2))
    (hfirst : (∑ edge ∈ G, (first-b).choose (3-edge.card)) ≤ (first.choose 3 - (first-s).choose 3)) :
    (∑ edge ∈ G, (n-b).choose (3-edge.card)) ≤ (n.choose 3 - (n-s).choose 3) := by
  induction n, hn using Nat.le_induction with
  | base => exact hfirst
  | succ n hn ih =>
    have hbn := hb.trans hn
    have hnp := hp.trans (star_mono 1 hs hbn)
    rw [weight_affine G hsize, show n+1-b = n-b+1 by omega, Nat.add_mul,
      one_mul, ← add_assoc, star_succ s 2 n (hs.trans hbn)]
    rw [weight_affine G hsize] at ih
    exact Nat.add_le_add ih hnp

end TraceRankThree

open Finset TraceExpansion TraceRankThree

open PartitionSupport (matching_boundary_family_bound)

theorem boundary {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (B : Finset (Fin (r*k))) (G : Finset (Finset (Fin (r*k))))
    (hsize : ∀ t ∈ G, t ⊆ B ∧ 2 ≤ t.card ∧ t.card ≤ r)
    (hno : ¬ G.HasHypergraphMatching k) :
    (∑ t ∈ G, (r*k - B.card).choose (r - t.card)) ≤ (r*k-1).choose r := by
  have hsub : ∀ t ∈ G, t ⊆ B := fun t ht => (hsize t ht).1
  rw [← card_completions hsub]
  apply matching_boundary_family_bound hr hk
  · exact completions_uniform hsub fun t ht => (hsize t ht).2.2
  · apply no_matching_completions hsub _ hno
    intro t ht
    exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hsize t ht).2.1)

/-- Last strictly clique-dominated point, when it lies beyond the exact boundary. -/
def H1 : Prop :=
  ∀ N k t : ℕ, 3 ≤ k → 3*k ≤ t → t ≤ 3*k + (k-1)/2 →
    (3*k-1).choose 3 ≤ t.choose 3 - (t-(k-1)).choose 3 →
    (∀ m, 3*k ≤ m → m < t → m.choose 3 - (m-(k-1)).choose 3 < (3*k-1).choose 3) → 3*k < t-1 →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*k-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching k →
    (∑ edge ∈ G, ((t-1)-B.card).choose (3-edge.card)) ≤ (3*k-1).choose 3

/-- First star-dominated point. -/
def H2 : Prop :=
  ∀ N k t : ℕ, 3 ≤ k → 3*k ≤ t → t ≤ 3*k + (k-1)/2 →
    (3*k-1).choose 3 ≤ t.choose 3 - (t-(k-1)).choose 3 →
    (∀ m, 3*k ≤ m → m < t → m.choose 3 - (m-(k-1)).choose 3 < (3*k-1).choose 3) →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*k-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching k →
    (∑ edge ∈ G, (t-B.card).choose (3-edge.card)) ≤ (t.choose 3 - (t-(k-1)).choose 3)

/-- At rank four or more only the strict middle interval remains. -/
def H3 : Prop :=
  ∀ r n k : ℕ, 4 ≤ r → 3 ≤ k → r*k < n → n < (2*k-1)*r-k+1 →
    ∀ (B : Finset (Fin n)) (G : Finset (Finset (Fin n))), B.card = r*k-1 →
    (∀ t ∈ G, t ⊆ B ∧ 2 ≤ t.card ∧ t.card ≤ r) →
    (∀ t ∈ G, ∀ i j : Fin n, i ∈ B → i < j → j ∈ t → i ∉ t →
      insert i (t.erase j) ∈ G) →
    (∀ t ∈ G, t.card < r → ∀ i ∈ B, i ∉ t → insert i t ∈ G) →
    ¬ G.HasHypergraphMatching k →
    (∑ t ∈ G, (n-B.card).choose (r-t.card)) ≤
      max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)

theorem rank_three (clique : H1) (starPoint : H2)
    {n k : ℕ} (hk : 3 ≤ k) (hn : 3*k < n)
    (B : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (hB : B.card = 3*k-1)
    (hsize : ∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3)
    (hshift : ∀ e ∈ G, ∀ i j : Fin n, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G)
    (hextend : ∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G)
    (hno : ¬ G.HasHypergraphMatching k) :
    (∑ edge ∈ G, (n-B.card).choose (3-edge.card)) ≤ max ((3*k-1).choose 3) ((n.choose 3 - (n-(k-1)).choose 3)) := by
  obtain ⟨t, hge, ht, hdom, hmin⟩ :=
    CrossoverSupport.crossover 3 k (by decide) (by omega)
  have hstarArg (m : ℕ) (hm : k ≤ m) :
      m-k+1 = m-(k-1) := by omega
  have htdom : (3*k-1).choose 3 ≤ t.choose 3 - (t-(k-1)).choose 3 := by
    rw [← hstarArg t (by omega)]
    exact hdom
  have hbefore (m : ℕ) (hm : 3*k ≤ m) (hmt : m < t) :
      m.choose 3 - (m-(k-1)).choose 3 < (3*k-1).choose 3 := by
    rw [← hstarArg m (by omega)]
    exact hmin m hm hmt
  have hh : ∀ t ∈ G, 2 ≤ t.card ∧ t.card ≤ 3 := fun t ht => (hsize t ht).2
  by_cases hnt : n < t
  · apply le_max_of_le_left
    refine le_trans ?_ (clique n k t hk hge ht htdom hbefore (by omega) B G hB hsize hshift hextend hno)
    rw [weight_affine G hh, weight_affine G hh]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · apply le_max_of_le_right
    have hp := pair_bound hk B hB G (fun t ht => (hsize t ht).1) hshift hno
    apply propagate_star G hh (first := t) (by omega) (by omega) (by omega)
    · simpa only [hB] using hp
    · exact starPoint n k t hk hge ht htdom hbefore B G hB hsize hshift hextend hno

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2.H2 := by
  intro clique starPoint higher r n k hr hk hn hmid B G hB hsize hshift hextend hno
  rcases lt_or_eq_of_le hn with hstrict | heq
  · by_cases hr3 : r = 3
    · subst r
      have hh := rank_three clique starPoint hk hstrict B G
        hB hsize hshift hextend hno
      simpa only [show n-(k-1) = n-k+1 by omega] using hh
    · exact higher r n k (by omega) hk hstrict hmid B G hB hsize hshift hextend hno
  · subst n
    exact le_max_of_le_left (boundary (by omega) (by omega) B G hsize hno)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
