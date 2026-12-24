import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2

open SimpleGraph Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
      (a b : Fin n),
    a ∈ S → b ∈ S → a ≠ b → ¬ G.Adj a b →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card +
        (if a ∈ T ↔ b ∈ T then 0 else 1)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1.H3 := by
  intro hClosed hMarked n G _ _ hdeg htri hpair no5 no6 no8 _ _ hn
  classical
  let edges (A B : Finset (Fin n)) :=
    (A.product B).filter (fun p => G.Adj p.1 p.2)
  let cut (A : Finset (Fin n)) := edges A (univ \ A)

  have memEdges {A B : Finset (Fin n)} {x y : Fin n} :
      (x, y) ∈ edges A B ↔ x ∈ A ∧ y ∈ B ∧ G.Adj x y := by
    simp [edges, and_assoc]
  have memCut {A : Finset (Fin n)} {x y : Fin n} :
      (x, y) ∈ cut A ↔ x ∈ A ∧ y ∉ A ∧ G.Adj x y := by
    simp [cut, memEdges]
  have swapEdges (A B : Finset (Fin n)) : (edges A B).card = (edges B A).card := by
    have he : (edges A B).image Prod.swap = edges B A := by
      ext p
      rcases p with ⟨x, y⟩
      constructor
      · intro hp
        obtain ⟨⟨u, v⟩, huv, heq⟩ := mem_image.mp hp
        have hv : v = x := congrArg Prod.fst heq
        have hu : u = y := congrArg Prod.snd heq
        subst v
        subst u
        obtain ⟨hy, hx, hyx⟩ := memEdges.mp huv
        exact memEdges.mpr ⟨hx, hy, hyx.symm⟩
      · intro hp
        obtain ⟨hx, hy, hxy⟩ := memEdges.mp hp
        exact mem_image.mpr ⟨(y, x), memEdges.mpr ⟨hy, hx, hxy.symm⟩, rfl⟩
    have hi : Function.Injective (Prod.swap : Fin n × Fin n → Fin n × Fin n) := by
      intro p q hpq
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      exact congrArg Prod.swap hpq
    rw [← he, Finset.card_image_of_injective _ hi]

  have hex : ∃ m : ℕ, ∃ A : Finset (Fin n),
      A.Nonempty ∧ (cut A).card ≤ 2 ∧ A.card = m := by
    let x : Fin n := ⟨0, by omega⟩
    refine ⟨n, univ, ⟨x, mem_univ x⟩, ?_, ?_⟩
    · simp [cut, edges]
    · simp
  obtain ⟨S, hS, hSle, hSc⟩ := Nat.find_spec hex
  have lower {T : Finset (Fin n)} (hT : T.Nonempty) (hlt : T.card < S.card) :
      3 ≤ (cut T).card := by
    by_contra h
    have hlt' : T.card < Nat.find hex := by simpa only [← hSc] using hlt
    exact (Nat.find_min hex hlt') ⟨T, hT, by omega, rfl⟩
  have splitCut (T : Finset (Fin n)) (hTS : T ⊆ S) :
      (cut T).card = (edges T (S \ T)).card +
        ((cut S).filter (fun p => p.1 ∈ T)).card := by
    have he : cut T = edges T (S \ T) ∪ (cut S).filter (fun p => p.1 ∈ T) := by
      ext p
      rcases p with ⟨x, y⟩
      simp only [mem_union, mem_filter, memCut, memEdges, mem_sdiff]
      constructor
      · rintro ⟨hx, hy, hxy⟩
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨hx, ⟨hyS, hy⟩, hxy⟩
        · exact Or.inr ⟨⟨hTS hx, hyS, hxy⟩, hx⟩
      · rintro (⟨hx, ⟨_, hy⟩, hxy⟩ | ⟨⟨_, hy, hxy⟩, hx⟩)
        · exact ⟨hx, hy, hxy⟩
        · exact ⟨hx, fun hyT => hy (hTS hyT), hxy⟩
    have hd : Disjoint (edges T (S \ T)) ((cut S).filter (fun p => p.1 ∈ T)) := by
      refine Finset.disjoint_left.mpr ?_
      rintro ⟨x, y⟩ hp hq
      exact (memCut.mp (mem_filter.mp hq).1).2.1
        (mem_sdiff.mp (memEdges.mp hp).2.1).1
    rw [he, Finset.card_union_of_disjoint hd]
  have degreeParts (a : Fin n) :
      ((G.neighborFinset a) ∩ S).card + ((G.neighborFinset a) \ S).card = 3 := by
    have hi : ((G.neighborFinset a) ∩ S).card ≤ (G.neighborFinset a).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hd : (G.neighborFinset a).card = 3 := by
      rw [G.card_neighborFinset_eq_degree, hdeg a]
    rw [Finset.card_sdiff, Finset.inter_comm S (G.neighborFinset a)]
    omega
  have row {a : Fin n} (ha : a ∈ S) :
      ((G.neighborFinset a) \ S).card = ((cut S).filter (fun p => p.1 = a)).card := by
    have he : (((G.neighborFinset a) \ S).image (fun y => (a, y))) =
        (cut S).filter (fun p => p.1 = a) := by
      ext p
      rcases p with ⟨x, y⟩
      simp only [mem_image, mem_sdiff, G.mem_neighborFinset, Prod.mk.injEq, mem_filter, memCut]
      constructor
      · rintro ⟨z, ⟨haz, hz⟩, hx, hy⟩
        subst x
        subst y
        exact ⟨⟨ha, hz, haz⟩, rfl⟩
      · rintro ⟨⟨_, hy, hxy⟩, rfl⟩
        exact ⟨y, ⟨hxy, hy⟩, rfl, rfl⟩
    have hi : Function.Injective (fun y : Fin n => (a, y)) :=
      fun _ _ h => congrArg Prod.snd h
    rw [← he, Finset.card_image_of_injective _ hi]
  have column (T : Finset (Fin n)) (a : Fin n) :
      (edges T {a}).card = ((G.neighborFinset a) ∩ T).card := by
    have he : (((G.neighborFinset a) ∩ T).image (fun x => (x, a))) = edges T {a} := by
      ext p
      rcases p with ⟨x, y⟩
      simp only [mem_image, mem_inter, G.mem_neighborFinset, Prod.mk.injEq, memEdges,
        mem_singleton]
      constructor
      · rintro ⟨z, ⟨haz, hz⟩, hx, hy⟩
        subst x
        subst y
        exact ⟨hz, rfl, haz.symm⟩
      · rintro ⟨hx, rfl, hxy⟩
        exact ⟨x, ⟨hxy.symm, hx⟩, rfl, rfl⟩
    have hi : Function.Injective (fun x : Fin n => (x, a)) :=
      fun _ _ h => congrArg Prod.fst h
    rw [← he, Finset.card_image_of_injective _ hi]

  have noConcentrated {a b : Fin n} (hab : (a, b) ∈ cut S)
      (hall : ∀ p ∈ cut S, p.1 = a) : False := by
    obtain ⟨ha, hb, hab'⟩ := memCut.mp hab
    have hp : 0 < ((G.neighborFinset a) \ S).card :=
      Finset.card_pos.mpr ⟨b, mem_sdiff.mpr ⟨(G.mem_neighborFinset a b).mpr hab', hb⟩⟩
    have hu : ((G.neighborFinset a) \ S).card ≤ 2 := by
      rw [row ha]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hSle
    have hd := degreeParts a
    obtain ⟨x, hx⟩ := Finset.card_pos.mp
      (show 0 < ((G.neighborFinset a) ∩ S).card by omega)
    let T := S.erase a
    have hT : T.Nonempty := ⟨x, mem_erase.mpr
      ⟨((G.mem_neighborFinset a x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩⟩
    have hTS : T ⊆ S := Finset.erase_subset _ _
    have hlt : T.card < S.card := by
      change (S.erase a).card < S.card
      rw [Finset.card_erase_of_mem ha]
      have hspos := Finset.card_pos.mpr hS
      omega
    have hrest : S \ T = {a} := by
      ext u
      simp only [T, mem_sdiff, mem_erase, mem_singleton]
      constructor
      · rintro ⟨hu, hn⟩
        by_contra hne
        exact hn ⟨hne, hu⟩
      · rintro rfl
        exact ⟨ha, fun h => h.1 rfl⟩
    have hempty : (cut S).filter (fun p => p.1 ∈ T) = ∅ := by
      ext p
      constructor
      · intro hm
        obtain ⟨hpCut, hpT⟩ := mem_filter.mp hm
        exact ((mem_erase.mp hpT).1 (hall p hpCut)).elim
      · intro hm
        simp at hm
    have hle : ((G.neighborFinset a) ∩ T).card ≤ ((G.neighborFinset a) ∩ S).card :=
      Finset.card_le_card fun v hv =>
        mem_inter.mpr ⟨(mem_inter.mp hv).1, hTS (mem_inter.mp hv).2⟩
    have hg := lower hT hlt
    rw [splitCut T hTS, hrest, hempty, Finset.card_empty, Nat.add_zero, column] at hg
    omega

  have localTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      G.Adj a b → G.Adj b c → ¬ G.Adj c a :=
    fun a _ b _ c _ => htri a b c
  have localPair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1 :=
    fun a _ b _ hab => (Finset.card_le_card Finset.inter_subset_left).trans (hpair a b hab)
  have localCopies : ∀ m ∈ ({5, 6, 8} : Finset ℕ),
      ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S := by
    intro m hm c
    exfalso
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact no5 ⟨c⟩
    · exact no6 ⟨c⟩
    · exact no8 ⟨c⟩

  have localized : ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S := by
    have hcases : (cut S).card = 0 ∨ (cut S).card = 1 ∨ (cut S).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have he := Finset.card_eq_zero.mp h0
      refine hClosed n G S hS ?_ localTri localPair localCopies ?_
      · intro v hv
        have hvout := row hv
        have hd := degreeParts v
        rw [he, Finset.filter_empty, Finset.card_empty] at hvout
        omega
      · intro T hTS hT hlt
        have hg := lower hT hlt
        rw [splitCut T hTS, he, Finset.filter_empty, Finset.card_empty, Nat.add_zero] at hg
        exact hg
    · obtain ⟨⟨a, b⟩, he⟩ := Finset.card_eq_one.mp h1
      have hab : (a, b) ∈ cut S := by rw [he]; simp
      exfalso
      apply noConcentrated hab
      intro p hp
      have hp' : p = (a, b) := by simpa only [he, mem_singleton] using hp
      exact congrArg Prod.fst hp'
    · obtain ⟨⟨a, b⟩, ⟨c, d⟩, hpq, he⟩ := Finset.card_eq_two.mp h2
      have hab : (a, b) ∈ cut S := by rw [he]; simp
      have hcd : (c, d) ∈ cut S := by rw [he]; simp
      have ha := (memCut.mp hab).1
      have hc := (memCut.mp hcd).1
      have hac : a ≠ c := by
        intro h
        apply noConcentrated hab
        intro p hp
        have hp' : p = (a, b) ∨ p = (c, d) := by
          simpa only [he, mem_insert, mem_singleton] using hp
        rcases hp' with hp' | hp'
        · exact congrArg Prod.fst hp'
        · exact (congrArg Prod.fst hp').trans h.symm

      have marks (T : Finset (Fin n)) :
          ((cut S).filter (fun p => p.1 ∈ T)).card =
            (if a ∈ T then 1 else 0) + (if c ∈ T then 1 else 0) := by
        have hpNot : (a, b) ∉ ({(c, d)} : Finset (Fin n × Fin n)) :=
          fun h => hpq (mem_singleton.mp h)
        calc
          ((cut S).filter (fun p => p.1 ∈ T)).card =
              ∑ p ∈ cut S, if p.1 ∈ T then (1 : ℕ) else 0 := by
                rw [Finset.sum_boole] <;> simp
          _ = _ := by
            rw [he, Finset.sum_insert hpNot, Finset.sum_singleton]

      have degrees (v : Fin n) (hv : v ∈ S) :
          ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = c then 2 else 3 := by
        have hout : ((G.neighborFinset v) \ S).card =
            (if a = v then 1 else 0) + (if c = v then 1 else 0) := by
          rw [row hv]
          simpa only [mem_singleton] using marks ({v} : Finset (Fin n))
        have hd := degreeParts v
        rw [hout] at hd
        by_cases hva : v = a
        · have hvc : v ≠ c := fun h => hac (hva.symm.trans h)
          rw [if_pos hva.symm, if_neg (Ne.symm hvc)] at hd
          rw [if_pos (show v = a ∨ v = c from Or.inl hva)]
          omega
        · by_cases hvc : v = c
          · rw [if_neg (Ne.symm hva), if_pos hvc.symm] at hd
            rw [if_pos (show v = a ∨ v = c from Or.inr hvc)]
            omega
          · rw [if_neg (Ne.symm hva), if_neg (Ne.symm hvc)] at hd
            rw [if_neg (show ¬ (v = a ∨ v = c) from fun h => h.elim hva hvc)]
            omega

      have da : ((G.neighborFinset a) ∩ S).card = 2 := by simpa using degrees a ha
      have dc : ((G.neighborFinset c) ∩ S).card = 2 := by simpa using degrees c hc
      have hnonadj : ¬ G.Adj a c := by
        intro hadj
        let T : Finset (Fin n) := S \ {a, c}
        have hTS : T ⊆ S := fun _ hx => (mem_sdiff.mp hx).1
        have hpairS : ({a, c} : Finset (Fin n)) ⊆ S := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have hlt : T.card < S.card := by
          have hs := Finset.card_le_card hpairS
          rw [Finset.card_pair hac] at hs
          change (S \ {a, c}).card < S.card
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpairS, Finset.card_pair hac]
          omega
        have hcmem : c ∈ (G.neighborFinset a) ∩ S :=
          mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr hadj, hc⟩
        have hpos : 0 < (((G.neighborFinset a) ∩ S).erase c).card := by
          rw [Finset.card_erase_of_mem hcmem, da]
          decide
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        obtain ⟨hxc, hx'⟩ := mem_erase.mp hx
        have hxa := ((G.mem_neighborFinset a x).mp (mem_inter.mp hx').1).ne.symm
        have hT : T.Nonempty := ⟨x, mem_sdiff.mpr
          ⟨(mem_inter.mp hx').2, by simp [hxa, hxc]⟩⟩
        have oneColumn {v w : Fin n} (hv : ((G.neighborFinset v) ∩ S).card = 2)
            (hw : w ∈ S) (hvw : G.Adj v w) (hwT : w ∉ T) : (edges T {v}).card ≤ 1 := by
          have hw' : w ∈ (G.neighborFinset v) ∩ S :=
            mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, hw⟩
          have hsub : (G.neighborFinset v) ∩ T ⊆ ((G.neighborFinset v) ∩ S).erase w := by
            intro z hz
            obtain ⟨hzn, hzT⟩ := mem_inter.mp hz
            exact mem_erase.mpr ⟨fun h => hwT (h ▸ hzT), mem_inter.mpr ⟨hzn, hTS hzT⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hw', hv] at hle
          rw [column]
          exact hle
        have hcover : edges T (S \ T) ⊆ edges T {a} ∪ edges T {c} := by
          rintro ⟨u, v⟩ hv
          obtain ⟨hu, hv', huv⟩ := memEdges.mp hv
          have hvpair : v ∈ ({a, c} : Finset (Fin n)) := by
            by_contra hn'
            exact (mem_sdiff.mp hv').2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv').1, hn'⟩)
          simp only [mem_insert, mem_singleton] at hvpair
          rcases hvpair with rfl | rfl
          · exact mem_union.mpr (Or.inl (memEdges.mpr ⟨hu, by simp, huv⟩))
          · exact mem_union.mpr (Or.inr (memEdges.mpr ⟨hu, by simp, huv⟩))
        have hcap := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
        have haT : a ∉ T := by simp [T, mem_sdiff]
        have hcT : c ∉ T := by simp [T, mem_sdiff]
        have hA := oneColumn da hc hadj hcT
        have hC := oneColumn dc ha hadj.symm haT
        have hg := lower hT hlt
        rw [splitCut T hTS, marks T, if_neg haT, if_neg hcT] at hg
        omega

      refine hMarked n G S a c ha hc hac hnonadj degrees localTri localPair localCopies ?_
      intro T hTS hT hlt
      change 3 ≤ (edges T (S \ T)).card + (if a ∈ T ↔ c ∈ T then 0 else 1)
      have hg := lower hT hlt
      rw [splitCut T hTS, marks T] at hg
      by_cases haT : a ∈ T <;> by_cases hcT : c ∈ T
      · let U := S \ T
        have hUS : U ⊆ S := fun _ h => (mem_sdiff.mp h).1
        have hcardU : U.card = S.card - T.card := by
          change (S \ T).card = S.card - T.card
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
        have hTpos := Finset.card_pos.mpr hT
        have hU : U.Nonempty := Finset.card_pos.mp (by omega)
        have hUlt : U.card < S.card := by omega
        have hUT : S \ U = T := by
          ext z
          simp only [U, mem_sdiff]
          constructor
          · rintro ⟨hz, hn⟩
            by_contra hm
            exact hn ⟨hz, hm⟩
          · intro hz
            exact ⟨hTS hz, fun hx => hx.2 hz⟩
        have haU : a ∉ U := fun h => (mem_sdiff.mp h).2 haT
        have hcU : c ∉ U := fun h => (mem_sdiff.mp h).2 hcT
        have hgU := lower hU hUlt
        rw [splitCut U hUS, marks U, hUT, ← swapEdges T U] at hgU
        simpa [haU, hcU, haT, hcT] using hgU
      · simpa [haT, hcT] using hg
      · simpa [haT, hcT] using hg
      · simpa [haT, hcT] using hg

  obtain ⟨k, v, c, hk, hc, hlen, _⟩ := localized
  exact ⟨k, v, c, hk, hc, hlen⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2
