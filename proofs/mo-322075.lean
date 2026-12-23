import OMAStatements.S_mo_322075
import Mathlib
-- Credit: @pankajarm
-- Proof: G = K_{3,150} is 3-connected. For a 2-connected spanning H and a planar rotation system,
-- every face has even length at least 4 (bipartite, minimum degree 2); Euler bounds the darts on
-- faces of length at least 6 by 12, a 4-face only makes H-adjacent pairs cofacial, yet at least
-- 148 vertices of the big side miss some G-edge in H.

namespace OMA.P322075Long

open OMA.S_mo_322075 Finset

section Generic

variable {V : Type} {H : SimpleGraph V} (ρ : Rotation H)

lemma faceStep_apply (d : H.Dart) : ρ.faceStep d = ρ.next d.symm := rfl

lemma faceStep_fst (d : H.Dart) : (ρ.faceStep d).fst = d.snd := by
  rw [faceStep_apply, ρ.tail_next]; rfl

lemma faceStep_ne (d : H.Dart) : ρ.faceStep d ≠ d := by
  intro h
  have := faceStep_fst ρ d
  rw [h] at this
  exact H.ne_of_adj d.adj this

lemma card_quot_eq_sum {α : Type} [Fintype α] [DecidableEq α] (s : Setoid α) [DecidableRel s.r]
    (c : α → Finset α) (hc : ∀ x y, y ∈ c x ↔ s.r x y) :
    (Nat.card (Quotient s) : ℚ) = ∑ x, (1 : ℚ) / (c x).card := by
  rw [Nat.card_eq_fintype_card]
  have himg : Fintype.card (Quotient s) = (univ.image (Quotient.mk s)).card := by
    rw [← Finset.card_univ]
    congr 1
  rw [himg, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (Quotient.mk s))
    (g := Quotient.mk s) (fun x _ => mem_image_of_mem _ (mem_univ x))]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply sum_congr rfl
  intro q hq
  obtain ⟨x0, _, rfl⟩ := mem_image.mp hq
  have hfib : ∀ x ∈ univ.filter (fun x => Quotient.mk s x = Quotient.mk s x0),
      c x = univ.filter (fun x => Quotient.mk s x = Quotient.mk s x0) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    ext y
    simp only [hc, mem_filter, mem_univ, true_and]
    rw [Quotient.eq] at hx
    constructor
    · intro h; rw [Quotient.eq]; exact Setoid.trans (Setoid.symm h) hx
    · intro h; rw [Quotient.eq] at h; exact Setoid.trans hx (Setoid.symm h)
  rw [sum_congr rfl (fun x hx => by rw [hfib x hx]), sum_const, nsmul_eq_mul]
  have hne : (univ.filter (fun x => Quotient.mk s x = Quotient.mk s x0)).card ≠ 0 := by
    apply Finset.card_ne_zero_of_mem (a := x0); simp
  push_cast
  field_simp

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj]

/-- Length of the face containing `d`. -/
noncomputable def faceLen (d : H.Dart) : ℕ := (ρ.faceStep.cycleOf d).support.card

lemma mem_face_iff (d e : H.Dart) : e ∈ (ρ.faceStep.cycleOf d).support ↔ ρ.faceStep.SameCycle d e :=
  Equiv.Perm.mem_support_cycleOf_iff' (faceStep_ne ρ d)

lemma faceCount_eq : (ρ.faceCount : ℚ) = ∑ d, (1 : ℚ) / faceLen ρ d := by
  classical
  unfold Rotation.faceCount faceLen
  exact card_quot_eq_sum _ _ (fun x y => mem_face_iff ρ x y)

lemma faceLen_two_le (d : H.Dart) : 2 ≤ faceLen ρ d :=
  Equiv.Perm.two_le_card_support_cycleOf_iff.mpr (faceStep_ne ρ d)

lemma pow_faceLen (d : H.Dart) : (ρ.faceStep ^ faceLen ρ d) d = d := by
  have := Equiv.Perm.pow_mod_card_support_cycleOf_self_apply ρ.faceStep (faceLen ρ d) d
  unfold faceLen at this ⊢
  rw [Nat.mod_self, pow_zero] at this
  exact this.symm

lemma faceLen_eq_of_sameCycle (d e : H.Dart) (h : ρ.faceStep.SameCycle d e) :
    faceLen ρ d = faceLen ρ e := by
  unfold faceLen; rw [h.cycleOf_eq]

lemma exists_pow_of_sameCycle (d e : H.Dart) (hs : ρ.faceStep.SameCycle d e) :
    ∃ i < faceLen ρ d, (ρ.faceStep ^ i) d = e := by
  have hsupp : d ∈ ρ.faceStep.support := by
    rw [Equiv.Perm.mem_support]; exact faceStep_ne ρ d
  exact hs.exists_pow_eq_of_mem_support hsupp

end Generic


section MinDeg

variable {V : Type} [Fintype V] {H : SimpleGraph V}

lemma neighbor_in (s : Set V) (hc : (H.induce s).Connected) (v u : V) (hv : v ∈ s) (hu : u ∈ s)
    (huv : u ≠ v) : ∃ w ∈ s, H.Adj v w := by
  obtain ⟨p⟩ := hc.preconnected ⟨v, hv⟩ ⟨u, hu⟩
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ h _ =>
    exact ⟨w.1, w.2, by simpa using h⟩

lemma two_neighbors (h2 : KVertexConnected 2 H) (v : V) :
    ∃ w1 w2, w1 ≠ w2 ∧ H.Adj v w1 ∧ H.Adj v w2 := by
  classical
  obtain ⟨hcard, hconn⟩ := h2
  have hex : ∀ a b : V, ∃ u, u ≠ a ∧ u ≠ b := by
    intro a b
    by_contra hne
    push Not at hne
    have : (univ : Finset V) ⊆ {a, b} := by
      intro u _
      simp only [mem_insert, mem_singleton]
      by_cases h : u = a
      · left; exact h
      · right; exact hne u h
    have := card_le_card this
    rw [card_univ] at this
    have := card_le_two (a := a) (b := b)
    omega
  obtain ⟨u, hu1, _⟩ := hex v v
  obtain ⟨w1, _, hw1⟩ := neighbor_in _ (hconn ∅ (by simp)) v u (by simp) (by simp) hu1
  obtain ⟨u', hu1', hu2'⟩ := hex v w1
  obtain ⟨w2, hw2s, hw2⟩ := neighbor_in _ (hconn {w1} (by simp)) v u' (by simp; exact (H.ne_of_adj hw1)) (by simp [hu2']) hu1'
  refine ⟨w1, w2, ?_, hw1, hw2⟩
  intro h; subst h; simp at hw2s

end MinDeg

section Bip

abbrev BV := Fin 3 ⊕ Fin 150

abbrev BG : SimpleGraph BV := completeBipartiteGraph (Fin 3) (Fin 150)

variable {H : SimpleGraph BV} (hHG : H ≤ BG) (ρ : Rotation H)

include hHG in
lemma adj_side {u v : BV} (h : H.Adj u v) : v.isLeft = !u.isLeft := by
  have := hHG h
  simp only [completeBipartiteGraph_adj] at this
  rcases u with u | u <;> rcases v with v | v <;> simp_all

include hHG in
lemma side_flip (d : H.Dart) : (ρ.faceStep d).fst.isLeft = !d.fst.isLeft := by
  rw [faceStep_fst]; exact adj_side hHG d.adj

include hHG in
lemma side_pow (d : H.Dart) : ∀ j : ℕ, ((ρ.faceStep ^ (2 * j)) d).fst.isLeft = d.fst.isLeft ∧
    ((ρ.faceStep ^ (2 * j + 1)) d).fst.isLeft = !d.fst.isLeft := by
  intro j
  induction j with
  | zero => simp only [mul_zero, pow_zero, Equiv.Perm.coe_one, id_eq, zero_add, pow_one, true_and]
            exact side_flip hHG ρ d
  | succ j ih =>
    have e1 : ρ.faceStep ^ (2 * (j + 1)) = ρ.faceStep * ρ.faceStep ^ (2 * j + 1) := by
      rw [← pow_succ']; ring_nf
    have e2 : ρ.faceStep ^ (2 * (j + 1) + 1) = ρ.faceStep * ρ.faceStep ^ (2 * (j + 1)) := by
      rw [← pow_succ']
    have h1 : ((ρ.faceStep ^ (2 * (j + 1))) d).fst.isLeft = d.fst.isLeft := by
      rw [e1, Equiv.Perm.mul_apply, side_flip hHG, ih.2, Bool.not_not]
    refine ⟨h1, ?_⟩
    rw [e2, Equiv.Perm.mul_apply, side_flip hHG, h1]

include hHG in
lemma faceLen_even [DecidableRel H.Adj] (d : H.Dart) : Even (faceLen ρ d) := by
  rcases Nat.even_or_odd' (faceLen ρ d) with ⟨j, hj | hj⟩
  · exact ⟨j, by omega⟩
  · exfalso
    have h1 := (side_pow hHG ρ d j).2
    rw [← hj, pow_faceLen] at h1
    cases h : d.fst.isLeft <;> simp_all



lemma faceLen_ne_two [DecidableRel H.Adj]
    (hnb : ∀ v, ∃ w1 w2, w1 ≠ w2 ∧ H.Adj v w1 ∧ H.Adj v w2) (d : H.Dart) : faceLen ρ d ≠ 2 := by
  intro h2
  have hp := pow_faceLen ρ d
  rw [h2, pow_two, Equiv.Perm.mul_apply] at hp
  set e := ρ.faceStep d with he
  have hef : e.fst = d.snd := faceStep_fst ρ d
  have hes : e.snd = d.fst := by
    have := faceStep_fst ρ e
    rw [hp] at this; exact this.symm
  have hed : e = d.symm := by
    apply SimpleGraph.Dart.ext
    ext
    · exact hef
    · exact hes
  have hfix : ρ.next d.symm = d.symm := by
    rw [← faceStep_apply, ← he, hed]
  obtain ⟨w1, w2, hne, h1, h2'⟩ := hnb d.snd
  have hs1 := ρ.one_cycle_at d.symm ⟨(d.snd, w1), h1⟩ rfl
  have hs2 := ρ.one_cycle_at d.symm ⟨(d.snd, w2), h2'⟩ rfl
  have e1 := hs1.eq_of_left hfix
  have e2 := hs2.eq_of_left hfix
  have := e1.symm.trans e2
  simp only [SimpleGraph.Dart.mk.injEq, Prod.mk.injEq, true_and] at this
  exact hne this

include hHG in
lemma faceLen_ge_four [DecidableRel H.Adj]
    (hnb : ∀ v, ∃ w1 w2, w1 ≠ w2 ∧ H.Adj v w1 ∧ H.Adj v w2) (d : H.Dart) : 4 ≤ faceLen ρ d := by
  have h1 := faceLen_two_le ρ d
  have h2 := faceLen_ne_two ρ hnb d
  obtain ⟨j, hj⟩ := faceLen_even hHG ρ d
  omega

include hHG in
lemma adj_of_face4 [DecidableRel H.Adj] (da db : H.Dart) (ha : da.fst.isLeft = true)
    (hb : db.fst.isLeft = false) (hs : ρ.faceStep.SameCycle da db) (h4 : faceLen ρ da = 4) :
    H.Adj da.fst db.fst := by
  obtain ⟨i, hi, hpow⟩ := exists_pow_of_sameCycle ρ da db hs
  rw [h4] at hi
  interval_cases i
  · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hpow
    rw [hpow] at ha; rw [ha] at hb; exact absurd hb (by decide)
  · simp only [pow_one] at hpow
    have := faceStep_fst ρ da
    rw [hpow] at this; rw [this]; exact da.adj
  · have := (side_pow hHG ρ da 1).1
    simp only [mul_one] at this
    rw [hpow, ha] at this; rw [this] at hb; exact absurd hb (by decide)
  · have h4' := pow_faceLen ρ da
    rw [h4, pow_succ', Equiv.Perm.mul_apply, hpow] at h4'
    have := faceStep_fst ρ db
    rw [h4'] at this
    rw [this]; exact db.adj.symm

end Bip


lemma bg_conn : KVertexConnected 3 BG := by
  classical
  refine ⟨by simp, fun X hX => ?_⟩
  have ha0 : ∃ a : Fin 3, Sum.inl a ∉ X := by
    by_contra h
    push Not at h
    have hsub : (univ : Finset (Fin 3)).map Function.Embedding.inl ⊆ X := by
      intro v hv
      simp only [mem_map, mem_univ, true_and, Function.Embedding.inl_apply] at hv
      obtain ⟨a, rfl⟩ := hv; exact h a
    have := card_le_card hsub
    simp at this; omega
  have hb0 : ∃ b : Fin 150, Sum.inr b ∉ X := by
    by_contra h
    push Not at h
    have hsub : (univ : Finset (Fin 150)).map Function.Embedding.inr ⊆ X := by
      intro v hv
      simp only [mem_map, mem_univ, true_and, Function.Embedding.inr_apply] at hv
      obtain ⟨b, rfl⟩ := hv; exact h b
    have := card_le_card hsub
    simp at this; omega
  obtain ⟨a0, ha0⟩ := ha0
  obtain ⟨b0, hb0⟩ := hb0
  have hA : (Sum.inl a0 : BV) ∈ ((X : Set BV)ᶜ) := by simpa using ha0
  have hB : (Sum.inr b0 : BV) ∈ ((X : Set BV)ᶜ) := by simpa using hb0
  have hreach : ∀ u : ((X : Set BV)ᶜ : Set BV), (BG.induce ((X : Set BV)ᶜ)).Reachable ⟨_, hA⟩ u := by
    rintro ⟨u, hu⟩
    rcases u with a | b
    · have h1 : (BG.induce ((X : Set BV)ᶜ)).Adj ⟨_, hA⟩ ⟨_, hB⟩ := by simp
      have h2 : (BG.induce ((X : Set BV)ᶜ)).Adj ⟨_, hB⟩ ⟨Sum.inl a, hu⟩ := by simp
      exact h1.reachable.trans h2.reachable
    · have h1 : (BG.induce ((X : Set BV)ᶜ)).Adj ⟨_, hA⟩ ⟨Sum.inr b, hu⟩ := by simp
      exact h1.reachable
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hreach u).symm.trans (hreach v), ⟨⟨_, hA⟩⟩⟩


set_option maxRecDepth 20000 in
lemma bg_not_lnp : ¬ IsLocallyNonplanar BG := by
  classical
  rintro ⟨H, hHG, h2, ρ, hpl, hcof⟩
  have hnb := two_neighbors h2
  have hge4 := faceLen_ge_four hHG ρ hnb
  -- Euler and dart count
  have hcardV : Fintype.card BV = 153 := by simp
  have hD : (Fintype.card H.Dart : ℚ) = 2 * Nat.card H.edgeSet := by
    rw [SimpleGraph.dart_card_eq_twice_card_edges, Nat.card_eq_fintype_card,
      SimpleGraph.edgeFinset_card]
    push_cast; ring
  have heuler : (ρ.faceCount : ℚ) + 153 = Nat.card H.edgeSet + 2 := by
    have := hpl
    unfold Rotation.Spherical at this
    rw [hcardV] at this
    exact_mod_cast (by omega : ρ.faceCount + 153 = Nat.card H.edgeSet + 2)
  have hsum : ∑ d : H.Dart, ((1 : ℚ) / 4 - 1 / faceLen ρ d) =
      151 - (Fintype.card H.Dart : ℚ) / 4 := by
    rw [sum_sub_distrib, ← faceCount_eq, sum_const, card_univ, nsmul_eq_mul]
    linarith
  set Long := (univ : Finset H.Dart).filter (fun d => 6 ≤ faceLen ρ d)
  have hlong : (Long.card : ℚ) / 12 ≤ 151 - (Fintype.card H.Dart : ℚ) / 4 := by
    rw [← hsum]
    calc (Long.card : ℚ) / 12 = ∑ d ∈ Long, (1 : ℚ) / 12 := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ Long, ((1 : ℚ) / 4 - 1 / faceLen ρ d) := by
          apply sum_le_sum
          intro d hd
          simp only [Long, mem_filter, mem_univ, true_and] at hd
          have : (6 : ℚ) ≤ faceLen ρ d := by exact_mod_cast hd
          have : (1 : ℚ) / faceLen ρ d ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) this
          linarith
      _ ≤ ∑ d : H.Dart, ((1 : ℚ) / 4 - 1 / faceLen ρ d) := by
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro d _ _
          have : (4 : ℚ) ≤ faceLen ρ d := by exact_mod_cast hge4 d
          have : (1 : ℚ) / faceLen ρ d ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
          linarith
  -- darts split by side
  set DA := (univ : Finset H.Dart).filter (fun d => d.fst.isLeft = true)
  set DB := (univ : Finset H.Dart).filter (fun d => ¬ d.fst.isLeft = true)
  have hsplit : DA.card + DB.card = Fintype.card H.Dart := by
    rw [card_filter_add_card_filter_not, card_univ]
  have symm_side : ∀ d : H.Dart, d.symm.fst.isLeft = !d.fst.isLeft := fun d => adj_side hHG d.adj
  have hAB : DA.card = DB.card := by
    apply card_bij (fun d _ => d.symm)
    · intro d hd
      simp only [DA, DB, mem_filter, mem_univ, true_and] at hd ⊢
      rw [symm_side, hd]; decide
    · intro a _ b _ h
      exact SimpleGraph.Dart.symm_involutive.injective h
    · intro d hd
      refine ⟨d.symm, ?_, SimpleGraph.Dart.symm_symm d⟩
      simp only [DA, DB, mem_filter, mem_univ, true_and] at hd ⊢
      rw [symm_side]; simpa using hd
  -- fibers over B
  set Full := (univ : Finset (Fin 150)).filter (fun b => ∀ a : Fin 3, H.Adj (Sum.inl a) (Sum.inr b))
  set NF := (univ : Finset (Fin 150)).filter (fun b => ¬ ∀ a : Fin 3, H.Adj (Sum.inl a) (Sum.inr b))
  have hFN : Full.card + NF.card = 150 := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hfib : ∀ b : Fin 150, 2 + (if b ∈ Full then 1 else 0) ≤
      ((univ : Finset H.Dart).filter (fun d => d.fst = Sum.inr b)).card := by
    intro b
    split_ifs with hb
    · simp only [Full, mem_filter, mem_univ, true_and] at hb
      have hsub : (univ : Finset (Fin 3)).image
          (fun a => (⟨(Sum.inr b, Sum.inl a), (hb a).symm⟩ : H.Dart)) ⊆
          (univ : Finset H.Dart).filter (fun d => d.fst = Sum.inr b) := by
        intro d hd
        simp only [mem_image, mem_univ, true_and] at hd
        obtain ⟨a, rfl⟩ := hd
        simp only [mem_filter, mem_univ, true_and]
      have hinj : Function.Injective
          (fun a => (⟨(Sum.inr b, Sum.inl a), (hb a).symm⟩ : H.Dart)) := by
        intro a a' h
        have := congrArg (fun d : H.Dart => d.snd) h
        exact Sum.inl_injective this
      have := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
      omega
    · obtain ⟨w1, w2, hne, h1, h2'⟩ := hnb (Sum.inr b)
      have hsub : ({⟨(Sum.inr b, w1), h1⟩, ⟨(Sum.inr b, w2), h2'⟩} : Finset H.Dart) ⊆
          (univ : Finset H.Dart).filter (fun d => d.fst = Sum.inr b) := by
        intro d hd
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl <;> simp only [mem_filter, mem_univ, true_and]
      have hne' : (⟨(Sum.inr b, w1), h1⟩ : H.Dart) ≠ ⟨(Sum.inr b, w2), h2'⟩ := by
        intro h
        exact hne (congrArg (fun d : H.Dart => d.snd) h)
      have := card_le_card hsub
      rw [card_pair hne'] at this
      omega
  have hDB : 300 + Full.card ≤ DB.card := by
    have hsub : (univ : Finset (Fin 150)).biUnion
        (fun b => (univ : Finset H.Dart).filter (fun d => d.fst = Sum.inr b)) ⊆ DB := by
      intro d hd
      simp only [mem_biUnion, mem_univ, true_and, mem_filter] at hd
      obtain ⟨b, hb⟩ := hd
      simp only [DB, mem_filter, mem_univ, true_and]
      rw [hb]; simp
    have hdisj := card_biUnion (s := (univ : Finset (Fin 150)))
      (t := fun b => (univ : Finset H.Dart).filter (fun d => d.fst = Sum.inr b)) (by
        intro b _ b' _ hbb
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro d hd hd'
        simp only [mem_filter, mem_univ, true_and] at hd hd'
        rw [hd] at hd'
        exact hbb (Sum.inr_injective hd'))
    have h1 := card_le_card hsub
    rw [hdisj] at h1
    have h2 : ∑ b : Fin 150, ((2 : ℕ) + (if b ∈ Full then 1 else 0)) ≤
        ∑ b : Fin 150, ((univ : Finset H.Dart).filter (fun d => d.fst = Sum.inr b)).card :=
      sum_le_sum (fun b _ => hfib b)
    have h3 : ∑ b : Fin 150, ((2 : ℕ) + (if b ∈ Full then 1 else 0)) = 300 + Full.card := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_boole, smul_eq_mul,
        filter_mem_eq_inter, univ_inter, Nat.cast_id]
    omega
  -- non-full vertices lie on long faces
  have hNF : NF.card ≤ Long.card := by
    calc NF.card ≤ (Long.image (fun d => d.fst)).card := by
          apply card_le_card_of_injOn (fun b => (Sum.inr b : BV))
          · intro b hb
            simp only [NF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
            push Not at hb
            obtain ⟨a, ha⟩ := hb
            have hG : BG.Adj (Sum.inl a) (Sum.inr b) := by simp
            obtain ⟨d, d', hd, hd', hs⟩ := hcof _ _ hG ha
            have h4 := hge4 d
            obtain ⟨j, hj⟩ := faceLen_even hHG ρ d
            have hne4 : faceLen ρ d ≠ 4 := by
              intro h4'
              apply ha
              have := adj_of_face4 hHG ρ d d' (by rw [hd]; rfl) (by rw [hd']; rfl) hs h4'
              rwa [hd, hd'] at this
            have h6 : 6 ≤ faceLen ρ d' := by
              rw [← faceLen_eq_of_sameCycle ρ d d' hs]; omega
            simp only [coe_image, Set.mem_image, mem_coe]
            exact ⟨d', by simp [Long, h6], hd'⟩
          · intro b _ b' _ h
            exact Sum.inr_injective h
      _ ≤ Long.card := card_image_le
  -- arithmetic
  have e1 : (Fintype.card H.Dart : ℚ) = 2 * DB.card := by
    rw [← hsplit, hAB]; push_cast; ring
  have q1 : (300 : ℚ) + Full.card ≤ DB.card := by exact_mod_cast hDB
  have q2 : (NF.card : ℚ) ≤ Long.card := by exact_mod_cast hNF
  have q3 : (Full.card : ℚ) + NF.card = 150 := by exact_mod_cast hFN
  rw [e1] at hlong
  have q4 : (0 : ℚ) ≤ Full.card := by positivity
  linarith

theorem lnpAnswer : type_of% @OMA.S_mo_322075.main :=
  ⟨BV, inferInstance, BG, bg_conn, bg_not_lnp⟩

end OMA.P322075Long

theorem OMA.solution : type_of% @OMA.S_mo_322075.main := OMA.P322075Long.lnpAnswer
