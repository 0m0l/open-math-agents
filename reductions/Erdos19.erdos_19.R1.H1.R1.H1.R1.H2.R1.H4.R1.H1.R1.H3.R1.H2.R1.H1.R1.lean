import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-!
A critical core with three high points and at most twelve large blocks is
colorable by a three-star Hall argument. The remaining cases carry either the
saturated degree-seven neighborhood, full volume, or higher center degrees.
-/

open private Block Space Frame CriticalCore E2 L3 highPoints inc deg volume
  IsProper Colorable Frame.size Frame.linear Frame.size_le Frame.cover Frame.support_full Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.vertex_cover CriticalCore.neighbor_of_eight CriticalCore.neighbor_of_seven
  CriticalCore.high_degree_sum_pairs counts sum_card_le_of_sub sum_inc_card_sub_one_le_11
  space_card_eq_E2_add_L3 deg_eq_E2_add_L3 deg_E2_add_two_L3_le_11 sum_pairs_in_subset g2_nbr_card_eq_deg neighbors
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open Finset
open scoped Classical

namespace E19ThreeStarClosure

private def fiber (P : Space) (c : Block → Fin 12) (i : Fin 12) : Space :=
  P.filter fun b => c b = i

private def hits (P : Space) (W : Block) : ℕ :=
  ∑ b ∈ P, (b ∩ W).card

private def pairs (P : Space) (W : Block) : ℕ :=
  ∑ b ∈ P, (b ∩ W).card * ((b ∩ W).card - 1)

private lemma arith
    (a b s d H Q : ℕ)
    (ha : a ≤ 9) (hb : b ≤ 6) (hs : s ≤ 5)
    (hds : d ≤ 10) (hsd : s + a ≤ d)
    (hlim : s ≤ 2 + (11-d)) (hbad : 12 < a + b + s)
    (hcover : a * b ≤ H + 2*a)
    (hpair : Q ≤ a * (a-1))
    (htwo : 2 * H ≤ Q + 2*b)
    (hfour : 4 * H ≤ Q + 6*b)
    (hsix : 6 * H ≤ Q + 12*b)
    (hlarge : b ≠ 0 → a ≤ 6)
    (hfive : a = 5 → 6*b ≤ Q)
    (hsix' : a = 6 → 12*b ≤ Q) : False := by
  interval_cases a <;> interval_cases b <;> simp_all <;> omega

private lemma hit_count {P : Space} {c : Block → Fin 12} (W B : Block)
    (hcolor : ∀ w ∈ W, ∀ i ∈ B, ∃ b ∈ P, c b = i ∧ w ∈ b) :
    W.card * B.card ≤ hits (P.filter fun b => c b ∈ B) W := by
  have hB (i : Fin 12) (hi : i ∈ B) :
      W.card ≤ hits (fiber P c i) W := by
    have hsub : W ⊆ (fiber P c i).biUnion (fun b => b ∩ W) := by
      intro w hw
      obtain ⟨b, hb, hc, hwb⟩ := hcolor w hw i hi
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, hc⟩, mem_inter.mpr ⟨hwb, hw⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  calc
    _ = ∑ _i ∈ B, W.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ B, hits (fiber P c i) W := sum_le_sum hB
    _ = _ := sum_fiberwise_eq_sum_filter _ _ _ _

private lemma hit_le_of_incidence {P : Space} {W : Block} {k : ℕ}
    (hW : ∀ w ∈ W, (inc P w).card ≤ k) : hits P W ≤ k * W.card := by
  calc
    _ = ∑ w ∈ W, (inc P w).card := by
      symm
      calc
        _ = ∑ w ∈ W, ∑ b ∈ P, (if w ∈ b then 1 else 0) :=
          sum_congr rfl fun w _ => card_filter _ _
        _ = ∑ b ∈ P, ∑ w ∈ W, (if w ∈ b then 1 else 0) := sum_comm
        _ = _ := by
          refine sum_congr rfl fun b _ => ?_
          rw [← card_filter]
          congr 1
          ext w
          simp [and_comm]
    _ ≤ ∑ _w ∈ W, k := sum_le_sum hW
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma singleton_hall {K P : Space} {c : Block → Fin 12}
    {W B : Block} {s d : ℕ} (hds : d ≤ 10)
    (ha : W.card ≤ 9) (hb : B.card ≤ 6)
    (hs : s ≤ 5) (hsd : s + W.card ≤ d) (hlim : s ≤ 2 + (11-d))
    (hbad : 12 < W.card + B.card + s)
    (hsize : ∀ b ∈ K, b.card ≤ 4)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hsolo : ∀ i ∈ B, ((fiber K c i).filter fun b => (b ∩ W).Nonempty).card ≤ 1)
    (hP : ∀ w ∈ W, (inc P w).card ≤ 2)
    (hPcolor : ∀ i ∈ B, ∀ b ∈ fiber P c i, (b ∩ W).card ≤ 1)
    (hPtwo : ∀ i ∈ B, (fiber P c i).card ≤ 2)
    (hcolor : ∀ w ∈ W, ∀ i ∈ B, ∃ b ∈ K ∪ P, c b = i ∧ w ∈ b) : False := by
  let N := K.filter fun b => c b ∈ B
  let H := hits N W
  let Q := pairs N W
  have hcover : W.card * B.card ≤ H + 2 * W.card := by
    have h := hit_count W B hcolor
    have hu : ((K ∪ P).filter fun b => c b ∈ B) = N ∪ (P.filter fun b => c b ∈ B) := by
      ext b
      simp only [N, mem_filter, mem_union]
      tauto
    rw [hu] at h
    have hle : hits (N ∪ (P.filter fun b => c b ∈ B)) W ≤
        hits N W + hits (P.filter fun b => c b ∈ B) W := by
      have h' := sum_union_inter (s₁ := N) (s₂ := P.filter fun b => c b ∈ B)
        (f := fun b => (b ∩ W).card)
      change hits (N ∪ (P.filter fun b => c b ∈ B)) W +
        hits (N ∩ (P.filter fun b => c b ∈ B)) W = _ at h'
      exact Nat.le.intro (by simpa [hits] using h')
    have hp := hit_le_of_incidence (P := P.filter fun b => c b ∈ B)
      (W := W) (k := 2) (fun w hw => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (hP w hw))
    change _ ≤ H + _ at hle
    omega
  have hpair : Q ≤ W.card * (W.card - 1) :=
    sum_pairs_in_subset (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) W
  have hH : (∑ i ∈ B, hits (fiber K c i) W) = H :=
    sum_fiberwise_eq_sum_filter _ _ _ _
  have hQ : (∑ i ∈ B, pairs (fiber K c i) W) = Q :=
    sum_fiberwise_eq_sum_filter _ _ _ _
  have hlocal (i : Fin 12) (hi : i ∈ B) :
      let n := hits (fiber K c i) W
      let p := pairs (fiber K c i) W
      n ≤ 4 ∧ W.card ≤ n + 2 ∧ p = n * (n - 1) := by
    intro n p
    have hW : W.card ≤ n + 2 := by
      have hsub : W ⊆ (fiber K c i).biUnion (fun b => b ∩ W) ∪
          (fiber P c i).biUnion (fun b => b ∩ W) := by
        intro w hw
        obtain ⟨b, hb, hc, hwb⟩ := hcolor w hw i hi
        rcases mem_union.mp hb with hk | hp
        · exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hk,hc⟩, mem_inter.mpr ⟨hwb,hw⟩⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hp,hc⟩, mem_inter.mpr ⟨hwb,hw⟩⟩)
      have hk : ((fiber K c i).biUnion fun b => b ∩ W).card ≤ n := card_biUnion_le
      have hp : ((fiber P c i).biUnion fun b => b ∩ W).card ≤ 2 := by
        apply card_biUnion_le.trans
        exact (sum_le_sum (hPcolor i hi)).trans (by simpa using hPtwo i hi)
      have h := (card_le_card hsub).trans (card_union_le _ _)
      omega
    let F := (fiber K c i).filter fun b => (b ∩ W).Nonempty
    have hn : hits F W = n := by
      apply sum_filter_of_ne
      intro b hb hn
      exact card_pos.mp (Nat.pos_of_ne_zero hn)
    have hp : pairs F W = p := by
      apply sum_filter_of_ne
      intro b hb hn
      apply card_pos.mp
      by_contra he
      have he' : (b ∩ W).card = 0 := by omega
      simp [he'] at hn
    by_cases h : F.Nonempty
    · obtain ⟨e, he⟩ := h
      have heq : F = {e} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr he) (by simpa using hsolo i hi) |>.symm
      rw [heq, hits, sum_singleton] at hn
      rw [heq, pairs, sum_singleton] at hp
      have h4 := (card_le_card (show e ∩ W ⊆ e from inter_subset_left)).trans
        (hsize e (mem_filter.mp (mem_filter.mp he).1).1)
      exact ⟨by omega, hW, by rw [← hn, ← hp]⟩
    · have hzero : F = ∅ := not_nonempty_iff_eq_empty.mp h
      rw [hzero, hits, sum_empty] at hn
      rw [hzero, pairs, sum_empty] at hp
      refine ⟨by omega,hW,?_⟩
      simp [← hn, ← hp]
  have hlinear (k z : ℕ) (hk : ∀ n ≤ 4, k*n ≤ n*(n-1)+z) : k * H ≤ Q + z * B.card := by
    have hz : z * B.card = ∑ _i ∈ B, z := by simp [Nat.mul_comm]
    rw [← hH, ← hQ, mul_sum, hz, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨h4, _, hcost⟩ := hlocal i hi
    rw [hcost]
    exact hk _ h4
  have hcase (a n : ℕ) (hf : W.card = a)
      (hk : ∀ t ≤ 4, a ≤ t + 2 → n ≤ t*(t-1)) : n * B.card ≤ Q := by
    have hn : n * B.card = ∑ _i ∈ B, n := by simp [Nat.mul_comm]
    rw [← hQ, hn]
    apply sum_le_sum
    intro i hi
    obtain ⟨h4, hc, hcost⟩ := hlocal i hi
    rw [hcost]
    exact hk _ h4 (hf ▸ hc)
  apply arith W.card B.card s d H Q ha hb hs hds hsd hlim hbad hcover hpair
  · simpa [Nat.mul_comm] using hlinear 2 2 (fun n hn => by interval_cases n <;> decide)
  · simpa [Nat.mul_comm] using hlinear 4 6 (fun n hn => by interval_cases n <;> decide)
  · simpa [Nat.mul_comm] using hlinear 6 12 (fun n hn => by interval_cases n <;> decide)
  · intro h
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have := hlocal i hi
    omega
  · intro h
    exact hcase 5 6 h (fun t ht h => by interval_cases t <;> simp_all)
  · intro h
    exact hcase 6 12 h (fun t ht h => by interval_cases t <;> simp_all)


open private used used_inj free free_spec pair_mem_of_neighbor
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

private lemma pair_mem {u v : Fin 12} (huv : u ≠ v) {S : Space}
    (h : ({u, v} : Block) ∈ S) : ({u, v} : Block) ∈ E2 S :=
  mem_filter.mpr ⟨h, card_pair huv⟩

private lemma end_eq {x y z : Fin 12} (hy : y ≠ x) (h : ({x, y} : Block) = {x, z}) :
    y = z := by
  have hm : y ∈ ({x, z} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self y)
  rcases mem_insert.mp hm with he | he
  · exact (hy he).elim
  · exact mem_singleton.mp he

private lemma inc_pair_repr {P : Space} {v : Fin 12} (hP : P ⊆ E2 P)
    {b : Block} (hb : b ∈ inc P v) :
    ∃ w : Fin 12, w ≠ v ∧ b = {v, w} := by
  obtain ⟨hbP, hvb⟩ := mem_filter.mp hb
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp (hP hbP)).2
  rcases mem_insert.mp hvb with rfl | hvy
  · exact ⟨y, hxy.symm, rfl⟩
  · obtain rfl := mem_singleton.mp hvy
    exact ⟨x, hxy, pair_comm _ _⟩

private def cross (S : Space) (v : Fin 12) : Space :=
  (inc (E2 S) v).filter fun b => ¬ b ⊆ highPoints S

private lemma cross_repr {S : Space} {v : Fin 12} (hv : v ∈ highPoints S)
    {b : Block} (hb : b ∈ cross S v) :
    ∃ w ∈ neighbors S v \ highPoints S, b = {v, w} := by
  obtain ⟨hb', hn⟩ := mem_filter.mp hb
  obtain ⟨w, hw, rfl⟩ := inc_pair_repr (P := E2 S)
    (fun a ha => mem_filter.mpr ⟨ha, (mem_filter.mp ha).2⟩) hb'
  refine ⟨w, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw, (mem_filter.mp hb').1⟩, ?_⟩, rfl⟩
  intro hw'
  exact hn (insert_subset hv (singleton_subset_iff.mpr hw'))

private lemma cross_edge {S : Space} {v w : Fin 12}
    (hw : w ∈ neighbors S v \ highPoints S) :
    ({v, w} : Block) ∈ cross S v := by
  obtain ⟨hwn, hwl⟩ := mem_sdiff.mp hw
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hwn).2.2, mem_insert_self _ _⟩, ?_⟩
  exact fun h => hwl (h (mem_insert_of_mem (mem_singleton_self w)))

private lemma cross_sub {S : Space} {v : Fin 12} : cross S v ⊆ E2 S :=
  (filter_subset _ _).trans (filter_subset _ _)

private lemma two_small {P : Space} {H : Block} {v w : Fin 12}
    (h3 : H.card = 3) (hv : v ∈ H) (hw : w ∉ H)
    (hP : ∀ b ∈ P, b.card = 2)
    (hC : ∀ b ∈ P, ∃ u ∈ H, u ∈ b)
    (hn : ({v, w} : Block) ∉ P) :
    (inc P w).card ≤ 2 := by
  have hre (b : Block) (hb : b ∈ inc P w) :
      ∃ u ∈ H.erase v, b = {w,u} := by
    obtain ⟨u, hu, he⟩ := inc_pair_repr (fun b hb => mem_filter.mpr ⟨hb,hP b hb⟩) hb
    obtain ⟨a, ha, hab⟩ := hC b (mem_filter.mp hb).1
    have hau : a = u := by
      rw [he, mem_insert, mem_singleton] at hab
      rcases hab with rfl | rfl
      · exact (hw ha).elim
      · rfl
    subst a
    have huv : u ≠ v := by
      intro heq
      subst u
      have hbw : b ∈ P := (mem_filter.mp hb).1
      rw [he, pair_comm w v] at hbw
      exact hn hbw
    exact ⟨u, mem_erase.mpr ⟨huv,ha⟩,he⟩
  let f (b : Block) := if hb : b ∈ inc P w then (hre b hb).choose else v
  have hf (b : Block) (hb : b ∈ inc P w) :
      f b ∈ H.erase v ∧ b = {w,f b} := by
    simp only [f,dif_pos hb]
    exact (hre b hb).choose_spec
  have h := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
    intro a ha b hb he
    exact (hf a (mem_coe.mp ha)).2.trans
      ((congrArg (fun u : Fin 12 => ({w,u} : Block)) he).trans
        (hf b (mem_coe.mp hb)).2.symm))
  rwa [card_erase_of_mem hv, h3] at h

private lemma inc_partition {A B : Space} (h : Disjoint A B) (v : Fin 12) :
    deg (A ∪ B) v = deg A v + deg B v := by
  have hi : inc (A ∪ B) v = inc A v ∪ inc B v := by
    ext b
    simp only [inc, mem_filter, mem_union]
    tauto
  change (inc (A ∪ B) v).card = (inc A v).card + (inc B v).card
  rw [hi]
  have h' : Disjoint (inc A v) (inc B v) := h.mono (filter_subset _ _) (filter_subset _ _)
  exact card_union_of_disjoint h'

private lemma cover_pair_inter {H W e : Block} (hHW : Disjoint H W) (he : e.card = 2)
    (hcover : ∃ x ∈ H, x ∈ e) : (e ∩ W).card ≤ 1 := by
  obtain ⟨x,hx,hxe⟩ := hcover
  apply (card_le_card (show e ∩ W ⊆ e.erase x from ?_)).trans
  · rw [card_erase_of_mem hxe, he]
  · intro y hy
    obtain ⟨hye,hyW⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun h => disjoint_left.mp hHW hx (h ▸ hyW), hye⟩

private lemma degree_mono {M S : Space} (hM : M ⊆ S) (v : Fin 12) :
    deg M v ≤ deg S v := card_le_card (filter_subset_filter _ hM)

private lemma two_fiber {L S P : Space} {c : Block → Fin 12}
    (hc : CriticalCore L S) (hh : (highPoints S).card = 3)
    (hP : P ⊆ E2 S) (hp : IsProper P c) (v : Fin 12) (hv : v ∈ highPoints S)
    (i : Fin 12) (hi : ∀ b ∈ P, c b = i → v ∉ b) : (fiber P c i).card ≤ 2 := by
  have hc' (b : Block) (hb : b ∈ fiber P c i) :
      ∃ u ∈ (highPoints S).erase v, u ∈ b := by
    obtain ⟨hbP,hbi⟩ := mem_filter.mp hb
    obtain ⟨u,hu,hub⟩ := CriticalCore.vertex_cover hc b (hP hbP)
    exact ⟨u,mem_erase.mpr ⟨fun he => hi b hbP hbi (he ▸ hub),hu⟩,hub⟩
  let f (b : Block) := if hb : b ∈ fiber P c i then (hc' b hb).choose else v
  have hf (b : Block) (hb : b ∈ fiber P c i) :
      f b ∈ (highPoints S).erase v ∧ f b ∈ b := by
    simp only [f, dif_pos hb]
    exact (hc' b hb).choose_spec
  have h := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
    intro b hb a ha h
    obtain ⟨hbP,hbi⟩ := mem_filter.mp (mem_coe.mp hb)
    obtain ⟨haP,hai⟩ := mem_filter.mp (mem_coe.mp ha)
    by_contra hne
    exact hp b hbP a haP hne ⟨_, mem_inter.mpr
      ⟨(hf b (mem_coe.mp hb)).2, h.symm ▸ (hf a (mem_coe.mp ha)).2⟩⟩ (hbi.trans hai.symm))
  rwa [card_erase_of_mem hv, hh] at h

private lemma support_two_le {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (v : Fin 12) : deg (E2 S) v ≤ 9 := by
  have hs := deg_E2_add_two_L3_le_11 (Frame.size h) (Frame.linear h) v
  have hu : (L3 L).biUnion id = univ := eq_of_subset_of_card_le
    (subset_univ _) (by rw [Frame.support_full h, card_univ, Fintype.card_fin])
  obtain ⟨b,hb,hvb⟩ := mem_biUnion.mp (hu.symm ▸ mem_univ v)
  have hpos : 0 < deg (L3 L) v := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hvb⟩⟩
  have hm := degree_mono (filter_subset_filter (fun b : Block => b.card = 2) (CriticalCore.sub hc)) v
  change deg (E2 S) v ≤ deg (E2 L) v at hm
  omega

set_option maxHeartbeats 2000000 in
private lemma extend {L S P : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {v : Fin 12} (hv : v ∈ highPoints S)
    (hP : P ⊆ E2 S) (hdis : Disjoint P (cross S v))
    {c : Block → Fin 12} (hp : IsProper (L3 S ∪ P) c)
    (hsolo : ∀ i, ((fiber (L3 S) c i).filter fun b =>
      (b ∩ (neighbors S v \ highPoints S)).Nonempty).card ≤ 1) :
    ∃ c' : Block → Fin 12, IsProper ((L3 S ∪ P) ∪ cross S v) c' ∧
      ∀ b ∈ L3 S ∪ P, c' b = c b := by
  let K := L3 S
  let M := K ∪ P
  let N := neighbors S v \ highPoints S
  let C := free M c v
  have hKP : Disjoint K P := by
    rw [disjoint_left]
    intro b hb hb'
    have h2 := (mem_filter.mp (hP hb')).2
    have h3 := (mem_filter.mp hb).2
    omega
  have hM : M ⊆ S := union_subset (filter_subset _ _) (hP.trans (filter_subset _ _))
  have hX : cross S v ⊆ S := cross_sub.trans (filter_subset _ _)
  have hKX : Disjoint K (cross S v) := by
    rw [disjoint_left]
    intro b hb hx
    have h2 := (mem_filter.mp (cross_sub hx)).2
    have h3 := (mem_filter.mp hb).2
    omega
  have hMX : Disjoint M (cross S v) :=
    disjoint_union_left.mpr ⟨hKX, hdis⟩
  have hPno (w : Fin 12) (hw : w ∈ N) : ({v,w} : Block) ∉ P :=
    fun hm => disjoint_left.mp hdis hm (cross_edge hw)
  have hMno (w : Fin 12) (hw : w ∈ N) : ({v,w} : Block) ∉ M :=
    fun hm => disjoint_left.mp hMX hm (cross_edge hw)
  have hpairScard : N.card = deg (cross S v) v := by
    refine card_bij (fun w _ => ({v,w} : Block)) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨cross_edge hw,mem_insert_self _ _⟩
    · intro w hw z _ he
      exact end_eq (pair_mem_of_neighbor (mem_sdiff.mp hw).1).1 he
    · intro b hb
      obtain ⟨w,hw,he⟩ := cross_repr hv (mem_filter.mp hb).1
      exact ⟨w,hw,he.symm⟩
  have hD (w : Fin 12) (hw : w ∈ N) : deg M w ≤ 6 := by
    have hw7 : deg S w ≤ 7 := by
      by_contra hge
      exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hwX : 0 < deg (cross S v) w :=
      card_pos.mpr ⟨_, mem_filter.mpr ⟨cross_edge hw,mem_insert_of_mem (mem_singleton_self w)⟩⟩
    have ht := degree_mono (union_subset hM hX) w
    rw [inc_partition hMX] at ht
    omega
  have hs2 : deg P v ≤ 2 := by
    have hH : ((highPoints S).erase v).card = 2 := by rw [card_erase_of_mem hv,hh]
    let J := (highPoints S).erase v
    have hre (b : Block) (hb : b ∈ inc P v) :
        ∃ w ∈ J, b = {v,w} := by
      obtain ⟨w,hw,rfl⟩ := inc_pair_repr (fun b hb => mem_filter.mpr ⟨hb,(mem_filter.mp (hP hb)).2⟩) hb
      have hbP := (mem_filter.mp hb).1
      have hwH : w ∈ highPoints S := by
        by_contra hwH
        exact hPno w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw, hP hbP⟩,hwH⟩) hbP
      exact ⟨w,mem_erase.mpr ⟨hw,hwH⟩,rfl⟩
    let f (b : Block) := if hb : b ∈ inc P v then (hre b hb).choose else v
    have hf (b : Block) (hb : b ∈ inc P v) :
        f b ∈ J ∧ b = {v,f b} := by
      simp only [f,dif_pos hb]
      exact (hre b hb).choose_spec
    have hd := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
      intro a ha b hb he
      exact (hf a (mem_coe.mp ha)).2.trans
        ((congrArg (fun w : Fin 12 => ({v,w} : Block)) he).trans
          (hf b (mem_coe.mp hb)).2.symm))
    exact hd.trans_eq hH
  have hsize : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (CriticalCore.sub hc hb)
  have hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb he => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) he
  have hdlim := deg_E2_add_two_L3_le_11 hsize hlin v
  have hlD := deg_eq_E2_add_L3 hsize v
  have hdeg := CriticalCore.degree_le hc v
  have hdeg8 := (mem_filter.mp hv).2
  have hs : deg M v ≤ 2 + (11 - deg S v) := by
    change deg (K ∪ P) v ≤ _
    rw [inc_partition hKP]
    change deg (L3 S) v + deg P v ≤ _
    omega
  have hC : C.card + deg M v = 12 := by
    change (univ \ used M c v).card + deg M v = 12
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have hv' : (used M c v).card = deg M v := card_image_of_injOn (used_inj hp v)
    omega
  let avail := fun w : {w // w ∈ N} => C \ used M c w.1
  have hall : ∀ T : Finset {w // w ∈ N}, T.card ≤ (T.biUnion avail).card := by
    intro T
    by_contra hT
    let W := T.image Subtype.val
    let B := C \ T.biUnion avail
    have hW : W.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hsub (w : Fin 12) (hw : w ∈ W) : w ∈ N := by
      obtain ⟨r,_,rfl⟩ := mem_image.mp hw
      exact r.2
    have htC : T.biUnion avail ⊆ C := by
      intro i hi
      obtain ⟨w,_,hwi⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hwi).1
    have hB : B.card + (T.biUnion avail).card = C.card := by
      rw [card_sdiff_of_subset htC]
      have := card_le_card htC
      omega
    have hhits : ∀ w ∈ W, ∀ i ∈ B, i ∈ used M c w := by
      intro w hw i hi
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
      obtain ⟨hiC,hiT⟩ := mem_sdiff.mp hi
      by_contra hni
      exact hiT (mem_biUnion.mpr ⟨r,hr,mem_sdiff.mpr ⟨hiC,hni⟩⟩)
    have hB6 : B.card ≤ 6 := by
      have hWp : 0 < W.card := by omega
      obtain ⟨w,hw⟩ := card_pos.mp hWp
      exact (card_le_card (hhits w hw)).trans
        (card_image_le.trans (hD w (hsub w hw)))
    have hWa := card_le_card hsub
    have hWN := hWa.trans hpairScard.le
    have hW9 : W.card ≤ 9 :=
      hWa.trans ((card_le_card (sdiff_subset : N ⊆ neighbors S v)).trans
        ((show (neighbors S v).card = deg (E2 S) v from g2_nbr_card_eq_deg v).le.trans
          (support_two_le h hc v)))
    have hds := degree_mono (union_subset hM hX) v
    rw [inc_partition hMX] at hds
    apply singleton_hall (K := K) (P := P) (c := c) (W := W) (B := B)
      (s := deg M v) (d := deg S v) hdeg hW9 hB6 (by omega) (by omega) hs (by omega)
    · exact fun b hb => Frame.size_le h b (CriticalCore.sub hc (mem_filter.mp hb).1)
    · exact fun a ha b hb he => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 he
    · intro i _
      exact (card_le_card (
        show ((fiber K c i).filter fun b => (b ∩ W).Nonempty) ⊆
          ((fiber K c i).filter fun b => (b ∩ N).Nonempty) from by
            intro b hb
            obtain ⟨hbf,w,hw⟩ := mem_filter.mp hb
            exact mem_filter.mpr ⟨hbf, w, mem_inter.mpr ⟨(mem_inter.mp hw).1,
              hsub w (mem_inter.mp hw).2⟩⟩)).trans (hsolo i)
    · intro w hw
      have hwN := hsub w hw
      exact two_small hh hv (mem_sdiff.mp hwN).2 (fun b hb => (mem_filter.mp (hP hb)).2)
        (fun b hb => CriticalCore.vertex_cover hc b (hP hb)) (hPno w hwN)
    · intro i hi b hb
      have hbP := (mem_filter.mp hb).1
      have hd : Disjoint (highPoints S) W :=
        disjoint_left.mpr fun w hw hwW => (mem_sdiff.mp (hsub w hwW)).2 hw
      exact cover_pair_inter hd (mem_filter.mp (hP hbP)).2 (CriticalCore.vertex_cover hc b (hP hbP))
    · intro i hi
      exact two_fiber hc hh hP (fun a ha b hb => hp a (mem_union_right _ ha) b (mem_union_right _ hb))
        v hv i (fun b hb he hvb => free_spec (mem_sdiff.mp hi).1 (mem_union_right _ hb) hvb he)
    · intro w hw i hi
      obtain ⟨b,hb,hc⟩ := mem_image.mp (hhits w hw i hi)
      exact ⟨b,(mem_filter.mp hb).1,hc,(mem_filter.mp hb).2⟩
  obtain ⟨f,hfinj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hall
  let c' (b : Block) : Fin 12 := if he : ∃ w : {w // w ∈ N}, ({v,w.1} : Block) = b then f he.choose else c b
  have hOld (b : Block) (hb : b ∈ M) : c' b = c b := by
    apply dif_neg
    rintro ⟨w,rfl⟩
    exact hMno w w.2 hb
  have hNew (w : {w // w ∈ N}) : c' {v,w.1} = f w := by
    have he : ∃ z : {w // w ∈ N}, ({v,z.1} : Block) = {v,w.1} := ⟨w,rfl⟩
    have heq := end_eq (pair_mem_of_neighbor (mem_sdiff.mp he.choose.2).1).1 he.choose_spec
    dsimp only [c']
    rw [dif_pos he, Subtype.ext heq]
  have hr (b : Block) (hb : b ∈ cross S v) :
      ∃ w : {w // w ∈ N}, b = {v,w.1} := by
    obtain ⟨w,hw,hr⟩ := cross_repr hv hb
    exact ⟨⟨w,hw⟩,hr⟩
  have hmix (a : Block) (ha : a ∈ M) (w : {w // w ∈ N})
      (hi : (a ∩ ({v,w.1} : Block)).Nonempty) : c a ≠ f w := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxb with rfl | h
    · exact free_spec (mem_sdiff.mp (hf w)).1 ha hxa
    · obtain rfl := mem_singleton.mp h
      intro he
      exact (mem_sdiff.mp (hf w)).2 (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hxa⟩,he⟩)
  refine ⟨c',?_,hOld⟩
  intro a ha b hb hne hi
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · rw [hOld a ha,hOld b hb]
    exact hp a ha b hb hne hi
  · obtain ⟨w,rfl⟩ := hr b hb
    rw [hOld a ha,hNew w]
    exact hmix a ha w hi
  · obtain ⟨w,rfl⟩ := hr a ha
    rw [hNew w,hOld b hb]
    exact (hmix b hb w (by rwa [inter_comm])).symm
  · obtain ⟨w,rfl⟩ := hr a ha
    obtain ⟨z,rfl⟩ := hr b hb
    rw [hNew w,hNew z]
    exact fun h => hne (congrArg (fun w : {w // w ∈ N} => ({v,w.1} : Block)) (hfinj h))



private def inner (S : Space) : Space := (E2 S).filter fun b => b ⊆ highPoints S

private lemma inner_small {S : Space} (hh : (highPoints S).card = 3)
    {v : Fin 12} (hv : v ∈ highPoints S) : deg (inner S) v ≤ 2 := by
  let I := inner S
  let J := (highPoints S).erase v
  have hJ : J.card = 2 := by rw [show J = (highPoints S).erase v from rfl,card_erase_of_mem hv,hh]
  have hre (b : Block) (hb : b ∈ inc I v) : ∃ w ∈ J, b = {v,w} := by
    obtain ⟨w,hw,he⟩ := inc_pair_repr (P := I)
      (fun b hb => mem_filter.mpr ⟨hb,(mem_filter.mp (mem_filter.mp hb).1).2⟩) hb
    have hwH := (mem_filter.mp (mem_filter.mp hb).1).2
      (show w ∈ b from he.symm ▸ mem_insert_of_mem (mem_singleton_self w))
    exact ⟨w,mem_erase.mpr ⟨hw,hwH⟩,he⟩
  let f (b : Block) := if hb : b ∈ inc I v then (hre b hb).choose else v
  have hf (b : Block) (hb : b ∈ inc I v) :
      f b ∈ J ∧ b = {v,f b} := by
    simp only [f,dif_pos hb]
    exact (hre b hb).choose_spec
  have h := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
    intro a ha b hb he
    exact (hf a (mem_coe.mp ha)).2.trans
      ((congrArg (fun w : Fin 12 => ({v,w} : Block)) he).trans
        (hf b (mem_coe.mp hb)).2.symm))
  exact h.trans_eq hJ

private lemma insert_pair_color {M : Space} {v w : Fin 12} (hn : ({v,w} : Block) ∉ M)
    {c : Block → Fin 12} (hp : IsProper M c)
    (hd : deg M v + deg M w < 12) :
    ∃ c' : Block → Fin 12, IsProper (insert ({v,w} : Block) M) c' ∧
      ∀ b ∈ M, c' b = c b := by
  have hused : (used M c v ∪ used M c w).card < 12 := by
    exact (card_union_le _ _).trans_lt ((Nat.add_le_add card_image_le card_image_le).trans_lt hd)
  obtain ⟨i,hi⟩ : ∃ i, i ∉ used M c v ∪ used M c w := by
    by_contra hh
    push Not at hh
    have heq := eq_univ_of_forall hh
    rw [heq, card_univ, Fintype.card_fin] at hused
    omega
  let c' (b : Block) := if b = {v,w} then i else c b
  have hold (b : Block) (hb : b ∈ M) : c' b = c b := by
    apply if_neg
    exact fun he => hn (he ▸ hb)
  have hnew : c' {v,w} = i := if_pos rfl
  have hmix (a : Block) (ha : a ∈ M) (hi' : (a ∩ ({v,w} : Block)).Nonempty) : c a ≠ i := by
    obtain ⟨x,hx⟩ := hi'
    obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
    intro he
    apply hi
    rcases mem_insert.mp hxb with rfl | h
    · exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hxa⟩,he⟩)
    · obtain rfl := mem_singleton.mp h
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hxa⟩,he⟩)
  refine ⟨c',?_,hold⟩
  intro a ha b hb hne hi'
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · exact (hne rfl).elim
  · rw [hnew,hold b hb]
    exact (hmix b hb (by rwa [inter_comm])).symm
  · rw [hnew,hold a ha]
    exact hmix a ha hi'
  · rw [hold a ha,hold b hb]
    exact hp a ha b hb hne hi'

private lemma color_inner {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {c : Block → Fin 12}
    (hp : IsProper (L3 S) c) :
    ∃ c' : Block → Fin 12, IsProper (L3 S ∪ inner S) c' ∧ ∀ b ∈ L3 S, c' b = c b := by
  let K := L3 S
  have hl (v : Fin 12) (hv : v ∈ highPoints S) : deg K v ≤ 3 := by
    have hd8 := (mem_filter.mp hv).2
    have hsize : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (CriticalCore.sub hc hb)
    have hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
      fun a ha b hb he => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) he
    have h1 := deg_eq_E2_add_L3 hsize v
    have h2 := deg_E2_add_two_L3_le_11 hsize hlin v
    change deg (L3 S) v ≤ 3
    omega
  have build (P : Space) (hP : P ⊆ inner S) :
      ∃ c' : Block → Fin 12, IsProper (K ∪ P) c' ∧ ∀ b ∈ K, c' b = c b := by
    induction P using Finset.induction_on with
    | empty => exact ⟨c,by simpa using hp,fun _ _ => rfl⟩
    | insert b P hb ih =>
      have hbI := hP (mem_insert_self _ _)
      have hP' := (subset_insert _ _).trans hP
      obtain ⟨c₁,hp₁,he₁⟩ := ih hP'
      obtain ⟨v,w,hvw,rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hbI).1).2
      have hv := (mem_filter.mp hbI).2 (mem_insert_self _ _)
      have hw := (mem_filter.mp hbI).2 (mem_insert_of_mem (mem_singleton_self w))
      have hd : Disjoint K P := by
        rw [disjoint_left]
        intro b h1 h2
        have h3 := (mem_filter.mp h1).2
        have h2' := (mem_filter.mp (mem_filter.mp (hP' h2)).1).2
        omega
      have hno : ({v,w} : Block) ∉ K ∪ P := by
        intro hm
        rcases mem_union.mp hm with hm | hm
        · have h3 := (mem_filter.mp hm).2
          have h2 := card_pair hvw
          omega
        · exact hb hm
      have hv5 : deg (K ∪ P) v ≤ 5 := by
        rw [inc_partition hd]
        exact (Nat.add_le_add (hl v hv) ((degree_mono hP' v).trans (inner_small hh hv)))
      have hw5 : deg (K ∪ P) w ≤ 5 := by
        rw [inc_partition hd]
        exact (Nat.add_le_add (hl w hw) ((degree_mono hP' w).trans (inner_small hh hw)))
      obtain ⟨c₂,hp₂,he₂⟩ := insert_pair_color hno hp₁ (by omega)
      refine ⟨c₂,?_,fun a ha => (he₂ a (mem_union_left _ ha)).trans (he₁ a ha)⟩
      simpa only [← insert_union,union_comm] using hp₂
  exact build _ (subset_refl _)

private lemma cross_disjoint {S : Space} {v w : Fin 12}
    (hv : v ∈ highPoints S) (hw : w ∈ highPoints S) (hvw : v ≠ w) :
    Disjoint (cross S v) (cross S w) := by
  rw [disjoint_left]
  intro b hb hbw
  obtain ⟨x,hx,rfl⟩ := cross_repr hv hb
  have hw' := (mem_filter.mp (mem_filter.mp hbw).1).2
  rcases mem_insert.mp hw' with eq | eq
  · exact hvw eq.symm
  · exact (mem_sdiff.mp hx).2 (mem_singleton.mp eq ▸ hw)

private lemma cross_inner_disjoint {S : Space} {v : Fin 12} :
    Disjoint (inner S) (cross S v) := by
  rw [disjoint_left]
  intro b hb hb'
  exact (mem_filter.mp hb').2 (mem_filter.mp hb).2

theorem close_small {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (hm : (L3 S).card ≤ 12) : False := by
  let K := L3 S
  let H := highPoints S
  let I := inner S
  have hK : Fintype.card (↥K) ≤ Fintype.card (Fin 12) := by
    simpa using hm
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hK)
  let c (b : Block) : Fin 12 := if hb : b ∈ K then f ⟨b,hb⟩ else 0
  have hinj : Set.InjOn c (K : Set Block) := by
    intro a ha b hb hca
    have ha' := mem_coe.mp ha
    have hb' := mem_coe.mp hb
    have h := f.injective (by simpa only [c,dif_pos ha',dif_pos hb'] using hca)
    exact congrArg Subtype.val h
  have hc₀ : IsProper K c := fun a ha b hb hne _ he => hne (hinj (mem_coe.mpr ha) (mem_coe.mpr hb) he)
  obtain ⟨c₁,hc₁,he₁⟩ := color_inner h hc hh hc₀
  let collected (T : Block) := I ∪ T.biUnion (cross S)
  have color (T : Block) (hT : T ⊆ H) :
      ∃ g : Block → Fin 12, IsProper (K ∪ collected T) g ∧ ∀ b ∈ K, g b = c b := by
    induction T using Finset.induction_on with
    | empty => exact ⟨c₁, by simpa [collected] using hc₁, he₁⟩
    | insert v T hv ih =>
      have hTsub : T ⊆ H := (subset_insert _ _).trans hT
      have hvH := hT (mem_insert_self _ _)
      obtain ⟨g,hg,heg⟩ := ih hTsub
      have hP : collected T ⊆ E2 S :=
        union_subset (filter_subset _ _) (biUnion_subset.mpr fun _ _ => cross_sub)
      have hd : Disjoint (collected T) (cross S v) := by
        rw [disjoint_union_left]
        refine ⟨cross_inner_disjoint, ?_⟩
        rw [disjoint_left]
        intro b hb hbx
        obtain ⟨w,hw,hbw⟩ := mem_biUnion.mp hb
        exact disjoint_left.mp (cross_disjoint (hTsub hw) hvH (fun he => hv (he ▸ hw))) hbw hbx
      have hsingle (i : Fin 12) : (fiber K g i).card ≤ 1 := by
        refine card_le_one.mpr fun a ha b hb => hinj ?_ ?_ ?_
        · exact mem_coe.mpr (mem_filter.mp ha).1
        · exact mem_coe.mpr (mem_filter.mp hb).1
        · rw [← heg a (mem_filter.mp ha).1, ← heg b (mem_filter.mp hb).1]
          exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      obtain ⟨g',hg',heg'⟩ := extend h hc hh hvH hP hd hg (fun i => (card_le_card (filter_subset _ _)).trans (hsingle i))
      refine ⟨g',?_,fun b hb => (heg' b (mem_union_left _ hb)).trans (heg b hb)⟩
      simpa [collected, biUnion_insert, union_assoc, union_comm, union_left_comm] using hg'
  obtain ⟨g,hg,_⟩ := color H (subset_refl _)
  have hS : K ∪ collected H = S := by
    apply Subset.antisymm
    · exact union_subset (filter_subset _ _) (union_subset
        ((filter_subset _ _).trans (filter_subset _ _))
        (biUnion_subset.mpr fun _ _ => cross_sub.trans (filter_subset _ _)))
    · intro b hb
      by_cases h3 : 3 ≤ b.card
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,h3⟩)
      have hb2 : b ∈ E2 S := mem_filter.mpr ⟨hb,by have := Frame.size h b (CriticalCore.sub hc hb); omega⟩
      apply mem_union_right
      by_cases hbH : b ⊆ H
      · exact mem_union_left _ (mem_filter.mpr ⟨hb2,hbH⟩)
      · obtain ⟨v,hv,hvb⟩ := CriticalCore.vertex_cover hc b hb2
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_filter.mpr ⟨hb2,hvb⟩,hbH⟩⟩)
  rw [hS] at hg
  exact CriticalCore.uncolorable hc ⟨g,hg⟩

end E19ThreeStarClosure

namespace E19ThreeStarClosure

open private pair_mem_of_neighbor
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

private def quads (S : Space) : Space := S.filter fun b => b.card = 4

private def lowSeven (S : Space) : Block := univ.filter fun v => deg S v = 7

private lemma quad_pos {L : Space} (h : Frame L) : 1 ≤ (quads L).card := by
  obtain ⟨b,hb,hb4⟩ := Frame.has_four h
  exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hb4⟩⟩

private lemma size_bounds {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (he : 13 ≤ (E2 L).card) : (L3 S).card ≤ 16 ∧ volume L ≤ 85 := by
  obtain ⟨hpart,hpair,hvol⟩ := counts h
  have hq := quad_pos h
  change 1 ≤ (L.filter fun b => b.card = 4).card at hq
  have hsize := Frame.card_le h
  have hmono : (L3 S).card ≤ (L3 L).card := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  omega

private lemma nbr_symm {S : Space} {v w : Fin 12} (h : w ∈ neighbors S v) :
    v ∈ neighbors S w := by
  obtain ⟨_, hne, he⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _, hne.symm, by simpa only [pair_comm v w] using he⟩

private lemma seven_profile {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {w : Fin 12} (hw : w ∈ lowSeven S) :
    neighbors S w = highPoints S ∧ deg (E2 S) w = 3 ∧ deg (L3 S) w = 4 ∧
      ∀ b ∈ inc (L3 S) w, b.card = 3 ∧ Disjoint b (highPoints S) := by
  have hw7 := (mem_filter.mp hw).2
  have hsub : neighbors S w ⊆ highPoints S :=
    fun v hv => CriticalCore.neighbor_of_seven hc w v hv hw7
  have hlo := CriticalCore.two_degree_lower hc w
  have heq : (neighbors S w).card = deg (E2 S) w := g2_nbr_card_eq_deg w
  have hle := card_le_card hsub
  have hN : neighbors S w = highPoints S := eq_of_subset_of_card_le hsub (by omega)
  have hsize : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (CriticalCore.sub hc hb)
  have hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb he => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) he
  have hlarge := deg_eq_E2_add_L3 hsize w
  have hE : deg (E2 S) w = 3 := by omega
  have hK : deg (L3 S) w = 4 := by omega
  refine ⟨hN,hE,hK,?_⟩
  intro b hb
  obtain ⟨hbK,hwb⟩ := mem_filter.mp hb
  obtain ⟨hbS,hb3⟩ := mem_filter.mp hbK
  have hdis : Disjoint b (highPoints S) := by
    rw [disjoint_left]
    intro v hvb hvH
    have hvN : v ∈ neighbors S w := hN.symm ▸ hvH
    have hpair := (pair_mem_of_neighbor hvN).2
    have hne := (pair_mem_of_neighbor hvN).1
    have hcard : ({w,v} : Block).card = 2 := card_pair hne.symm
    have hneq : b ≠ ({w,v} : Block) := fun he => by
      have := congrArg Finset.card he
      omega
    have help : ({w,v} : Block) ⊆ b ∩ ({w,v} : Block) :=
      fun x hx => mem_inter.mpr ⟨insert_subset hwb (singleton_subset_iff.mpr hvb) hx,hx⟩
    have h1 := card_le_card help
    have h2 := hlin b hbS _ hpair hneq
    omega
  refine ⟨?_,hdis⟩
  have hb4 := Frame.size_le h b (CriticalCore.sub hc hbS)
  by_contra hne
  have htw : b.card = 4 := by omega
  let A := inc (E2 S) w
  let B := inc (L3 S) w
  have hAB : A ∪ B = inc S w := by
    ext a
    simp only [A,B,inc,E2,L3,mem_union,mem_filter]
    constructor
    · tauto
    · rintro ⟨ha,hwa⟩
      rcases (show a.card = 2 ∨ 3 ≤ a.card from by have := hsize a ha; omega) with hh | hh
      · exact Or.inl ⟨⟨ha,hh⟩,hwa⟩
      · exact Or.inr ⟨⟨ha,hh⟩,hwa⟩
  have hdisAB : Disjoint A B := by
    rw [disjoint_left]
    intro a ha ha'
    have := (mem_filter.mp (mem_filter.mp ha).1).2
    have := (mem_filter.mp (mem_filter.mp ha').1).2
    omega
  have hsum := sum_inc_card_sub_one_le_11 hlin w
  rw [← hAB,sum_union hdisAB] at hsum
  have hsA : (∑ a ∈ A, (a.card - 1)) = 3 := by
    have hpoint (a : Block) (ha : a ∈ A) : a.card - 1 = 1 := by
      rw [(mem_filter.mp (mem_filter.mp ha).1).2]
    rw [sum_congr rfl hpoint, sum_const, smul_eq_mul, mul_one]
    exact hE
  have hbe : b ∈ B := hb
  have hsB : 6 ≤ ∑ a ∈ B.erase b, (a.card - 1) := by
    calc
      6 = ∑ _a ∈ B.erase b, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hbe, show B.card = 4 from hK]
      _ ≤ _ := sum_le_sum fun a ha => by
        have := (mem_filter.mp (mem_filter.mp (mem_of_mem_erase ha)).1).2
        omega
  have hsBe := sum_erase_add B (fun a => a.card - 1) hbe
  omega

private lemma eight_neighbors {L S : Space} (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {v : Fin 12} (hv : deg S v = 8)
    (hV : volume S ≤ 83) :
    77 ≤ volume S ∧ 3 ≤ (lowSeven S).card ∧
      neighbors S v \ highPoints S = lowSeven S := by
  have sub (w : Fin 12) (hw : w ∈ neighbors S v \ highPoints S) : w ∈ lowSeven S := by
    obtain ⟨hwn,hwH⟩ := mem_sdiff.mp hw
    have h7 := (CriticalCore.neighbor_of_eight hc v w hwn).1 hV hv
    have hlt : deg S w < 8 := by
      by_contra h
      exact hwH (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have rev (w : Fin 12) (hw : w ∈ lowSeven S) : w ∈ neighbors S v \ highPoints S := by
    have hw7 := (mem_filter.mp hw).2
    have hsub : neighbors S w ⊆ highPoints S :=
      fun z hz => CriticalCore.neighbor_of_seven hc w z hz hw7
    have hle := card_le_card hsub
    have hnc : (neighbors S w).card = deg (E2 S) w := g2_nbr_card_eq_deg w
    have hlo := CriticalCore.two_degree_lower hc w
    have hEq := eq_of_subset_of_card_le hsub (by omega)
    have hvH : v ∈ highPoints S := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact mem_sdiff.mpr ⟨nbr_symm (hEq.symm ▸ hvH),
      fun h => by have := (mem_filter.mp h).2; omega⟩
  have hvH : v ∈ highPoints S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hN : (neighbors S v).card = deg (E2 S) v := g2_nbr_card_eq_deg v
  have hX : neighbors S v ∩ highPoints S ⊆ (highPoints S).erase v := by
    intro w hw
    obtain ⟨hwN,hwH⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨(pair_mem_of_neighbor hwN).1,hwH⟩
  have hcard := card_le_card hX
  rw [card_erase_of_mem hvH,hh] at hcard
  have hsd := card_sdiff (s := highPoints S) (t := neighbors S v)
  rw [inter_comm (highPoints S) (neighbors S v)] at hsd
  have hd := CriticalCore.two_degree_lower hc v
  have heq := Subset.antisymm sub rev
  rw [heq] at hsd
  have hg : 3 ≤ (lowSeven S).card := by omega
  refine ⟨?_,hg,heq⟩
  by_contra hV'
  have hsub : neighbors S v ⊆ highPoints S := fun w hw =>
    (CriticalCore.neighbor_of_eight hc v w hw).2 (by omega) hv
  rw [sdiff_eq_empty_iff_subset.mpr hsub] at heq
  rw [← heq,card_empty] at hg
  omega

private lemma dense_full {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (he : 13 ≤ (E2 L).card) (hv : 84 ≤ volume S) : S = L := by
  have hvL := (size_bounds h hc he).2
  by_contra heq
  have hn : ¬ L ⊆ S := fun hSL => heq (Subset.antisymm (CriticalCore.sub hc) hSL)
  obtain ⟨b,hbL,hbS⟩ := not_subset.mp hn
  have hsub : insert b S ⊆ L := insert_subset hbL (CriticalCore.sub hc)
  have hmono := sum_card_le_of_sub hsub
  rw [sum_insert hbS] at hmono
  have hb2 := Frame.size h b hbL
  change b.card + volume S ≤ volume L at hmono
  omega

private lemma dense_profile {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (he : 13 ≤ (E2 L).card) (hm : 13 ≤ (L3 S).card) (hv : 84 ≤ volume S) :
    S = L ∧ volume S = 85 ∧ L.card = 35 ∧ (quads L).card = 1 ∧
      (L3 S).card = 14 ∧ (E2 S).card = 21 := by
  have hSL := dense_full h hc he hv
  have hvol := (size_bounds h hc he).2
  rw [hSL] at hm hv
  have hq := quad_pos h
  have hcard := Frame.card_le h
  obtain ⟨h1,h2,h3⟩ := counts h
  change 1 ≤ (L.filter fun b => b.card = 4).card at hq
  have hq1 : (quads L).card = 1 := by
    change (L.filter fun b => b.card = 4).card = 1
    omega
  change (L.filter fun b => b.card = 4).card = 1 at hq1
  refine ⟨hSL,?_,by omega,hq1,?_,?_⟩ <;> rw [hSL] <;> omega

private lemma higher_size {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3)
    (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v) :
    18 ≤ (E2 S).card ∧ (L3 S).card ≤ 15 := by
  have hsum : 21 ≤ ∑ v ∈ highPoints S, deg (E2 S) v := by
    calc
      21 = ∑ _v ∈ highPoints S, 7 := by rw [sum_const,smul_eq_mul,hh]
      _ ≤ _ := sum_le_sum fun v hv => by
        have := h9 v hv
        have := CriticalCore.two_degree_lower hc v
        omega
  have hpair := CriticalCore.high_degree_sum_pairs hc
  rw [hh] at hpair
  have ht : 18 ≤ (E2 S).card := by omega
  have hmE : (E2 S).card ≤ (E2 L).card := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have hmK : (L3 S).card ≤ (L3 L).card := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  obtain ⟨hpart,hcount,_⟩ := counts h
  have hq := quad_pos h
  change 1 ≤ (L.filter fun b => b.card = 4).card at hq
  exact ⟨ht,by omega⟩

private lemma higher_fifteen {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3)
    (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v) (hm : (L3 S).card = 15) :
    S = L ∧ (quads L).card = 1 ∧ (E2 S).card = 18 ∧
      ∀ v ∈ highPoints S, deg S v = 9 ∧ deg (E2 S) v = 7 ∧ deg (L3 S) v = 2 := by
  have h18 := (higher_size h hc hh h9).1
  have hmonoE : (E2 S).card ≤ (E2 L).card :=
    card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have hmonoK : (L3 S).card ≤ (L3 L).card :=
    card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  obtain ⟨hpart,hpairs,_⟩ := counts h
  have hq := quad_pos h
  change 1 ≤ (L.filter fun b => b.card = 4).card at hq
  have hq1 : (quads L).card = 1 := by
    change (L.filter fun b => b.card = 4).card = 1
    omega
  have hS18 : (E2 S).card = 18 := by omega
  have hs := space_card_eq_E2_add_L3
    (fun b hb => Frame.size h b (CriticalCore.sub hc hb) : ∀ b ∈ S, 2 ≤ b.card)
  have hSL : S = L := eq_of_subset_of_card_le (CriticalCore.sub hc) (by omega)
  have hupper := CriticalCore.high_degree_sum_pairs hc
  rw [hh,hS18] at hupper
  refine ⟨hSL,hq1,hS18,?_⟩
  intro v hv
  have hrest : 14 ≤ ∑ w ∈ (highPoints S).erase v, deg (E2 S) w := by
    calc
      14 = ∑ _w ∈ (highPoints S).erase v, 7 := by
        rw [sum_const,smul_eq_mul,card_erase_of_mem hv,hh]
      _ ≤ _ := sum_le_sum fun w hw => by
        have := h9 w (mem_of_mem_erase hw)
        have := CriticalCore.two_degree_lower hc w
        omega
  have hv9 := h9 v hv
  have hl := CriticalCore.two_degree_lower hc v
  have hi := deg_eq_E2_add_L3
    (fun b hb => Frame.size h b (CriticalCore.sub hc hb) : ∀ b ∈ S, 2 ≤ b.card) v
  have hsplit := sum_erase_add (highPoints S) (fun w => deg (E2 S) w) hv
  exact ⟨by omega,by omega,by omega⟩

end E19ThreeStarClosure

open private RecoloringObstruction
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

open E19ThreeStarClosure

/-- Degree-eight centers see precisely the saturated degree-seven low points. -/
def H1 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → (highPoints S).card = 3 → RecoloringObstruction S →
  13 ≤ (L3 S).card → (L3 S).card ≤ 16 → 77 ≤ volume S → volume S ≤ 83 →
  (∃ v : Fin 12, deg S v = 8) → 3 ≤ (lowSeven S).card →
  (∀ v : Fin 12, deg S v = 8 → neighbors S v \ highPoints S = lowSeven S) →
  (∀ w ∈ lowSeven S, neighbors S w = highPoints S ∧ deg (E2 S) w = 3 ∧ deg (L3 S) w = 4 ∧
    ∀ b ∈ inc (L3 S) w, b.card = 3 ∧ Disjoint b (highPoints S)) → False

/-- The large-volume case is the full space with one quad and fourteen large blocks. -/
def H2 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → (highPoints S).card = 3 → RecoloringObstruction S →
  (∃ v : Fin 12, deg S v = 8) → S = L → volume S = 85 → L.card = 35 →
  (quads L).card = 1 → (L3 S).card = 14 → (E2 S).card = 21 → False

/-- All three centers have degree nine or ten. -/
def H3 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → (highPoints S).card = 3 → RecoloringObstruction S →
  13 ≤ (L3 S).card → (L3 S).card ≤ 15 → 18 ≤ (E2 S).card →
  (∀ v ∈ highPoints S, 9 ≤ deg S v) →
  ((L3 S).card = 15 → S = L ∧ (quads L).card = 1 ∧ (E2 S).card = 18 ∧
    ∀ v ∈ highPoints S, deg S v = 9 ∧ deg (E2 S) v = 7 ∧ deg (L3 S) v = 2) → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 L S h hc he hh hobs
  by_cases hsmall : (L3 S).card ≤ 12
  · exact close_small h hc hh hsmall
  have hm : 13 ≤ (L3 S).card := by omega
  have h16 := (size_bounds h hc he).1
  by_cases h8 : ∃ v : Fin 12, deg S v = 8
  · by_cases hvol : volume S ≤ 83
    · obtain ⟨v,hv⟩ := h8
      obtain ⟨h77,hseven,_⟩ := eight_neighbors hc hh hv hvol
      exact h1 L S h hc he hh hobs hm h16 h77 hvol ⟨v,hv⟩ hseven
        (fun w hw => (eight_neighbors hc hh hw hvol).2.2)
        (fun _ hw => seven_profile h hc hh hw)
    · obtain ⟨hSL,h85,h35,hq1,hm14,hE21⟩ := dense_profile h hc he hm (by omega)
      exact h2 L S h hc he hh hobs h8 hSL h85 h35 hq1 hm14 hE21
  · have h9 (v : Fin 12) (hv : v ∈ highPoints S) : 9 ≤ deg S v := by
      have := (mem_filter.mp hv).2
      have hn : deg S v ≠ 8 := fun e => h8 ⟨v,e⟩
      omega
    obtain ⟨h18,h15⟩ := higher_size h hc hh h9
    exact h3 L S h hc he hh hobs hm h15 h18 h9 (higher_fifteen h hc hh h9)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
