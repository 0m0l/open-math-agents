import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths

-- Proof of Erdos64.erdos_64.R3.H2.R3.H2.R1.H1
-- Credit: @longvvy

/-! Proof of Theorem D3' (Erdos64.erdos_64.R3.H2.R3.H2.R1.H1). -/

namespace D3PrimeProof

open SimpleGraph
open scoped Classical

lemma exists_cycle4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (w : G.Walk a a), w.IsCycle ∧ w.length = 4 := by
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · simp only [Walk.tail_cons]
    simp [Walk.support_cons, List.mem_cons,
      hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  · simp only [Walk.length_cons, Walk.length_nil]; decide

lemma exists_cycle8_nodup {V : Type*} {G : SimpleGraph V} {a b c d e f g h : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h) (hha : G.Adj h a)
    (hnodup : [a, b, c, d, e, f, g, h].Nodup) :
    ∃ (w : G.Walk a a), w.IsCycle ∧ w.length = 8 := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hgh (.cons hha .nil)))))))
  refine ⟨w, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [w]⟩
  rw [Walk.isPath_def]
  have hperm : [a, b, c, d, e, f, g, h].Perm [b, c, d, e, f, g, h, a] := by
    simpa using (List.perm_append_singleton a [b, c, d, e, f, g, h]).symm
  simpa [w, Walk.tail_cons, Walk.support_cons, Walk.support_nil] using hperm.nodup_iff.mp hnodup

lemma bipartite_star_of_no_M2 {α β : Type*} (a0 : α) (R : α → β → Prop)
    (hno : ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 → R a1 b1 → ¬ R a2 b2) :
    (∃ a1 : α, ∀ a b, R a b → a = a1) ∨ (∃ b1 : β, ∀ a b, R a b → b = b1) := by
  by_cases h1 : ∃ a b, R a b
  · obtain ⟨a1, b1, hab1⟩ := h1
    by_cases h2 : ∃ a2 b2, R a2 b2 ∧ a2 ≠ a1
    · obtain ⟨a2, b2, hab2, hne⟩ := h2
      have hb2 : b2 = b1 := by
        by_contra hbne
        exact hno a1 a2 b1 b2 hne.symm (Ne.symm hbne) hab1 hab2
      rw [hb2] at hab2
      right
      refine ⟨b1, fun a b hab => ?_⟩
      by_contra hbb
      by_cases haa : a = a1
      · rw [haa] at hab
        exact hno a2 a1 b1 b hne (Ne.symm hbb) hab2 hab
      · exact hno a1 a b1 b (Ne.symm haa) (Ne.symm hbb) hab1 hab
    · push Not at h2
      left
      exact ⟨a1, fun a b hab => h2 a b hab⟩
  · push Not at h1
    left
    exact ⟨a0, fun a b hab => absurd hab (h1 a b)⟩

lemma common_eq {V : Type*} {G : SimpleGraph V}
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {u a b c : V} (huc : u ≠ c)
    (hua : G.Adj u a) (hac : G.Adj a c) (hub : G.Adj u b) (hbc : G.Adj b c) : a = b := by
  rcases hc4 u a c b hua hac hbc.symm hub.symm with h | h
  · exact absurd h huc
  · exact h

lemma exists_clean_non_tri_edge {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hr : G.degree r = 2) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ u v : V, u ≠ r ∧ v ≠ r ∧ G.Adj u v ∧ ∀ w, ¬ (G.Adj u w ∧ G.Adj v w) := by
  classical
  by_cases ht : ∀ a b : V, G.Adj a b → a ≠ r → b ≠ r → ∃ z, z ≠ r ∧ G.Adj a z ∧ G.Adj b z
  · exact absurd (OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1.tri_avoiding G r hr hdeg ht) hno
  push Not at ht
  obtain ⟨a, b, hab, har, hbr, hnoz⟩ := ht
  by_cases hrtri : G.Adj a r ∧ G.Adj b r
  · have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset r := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hrtri.1.symm
      · exact hrtri.2.symm
    have hcard : (G.neighborFinset r).card ≤ ({a, b} : Finset V).card := by
      rw [G.card_neighborFinset_eq_degree, hr, Finset.card_pair hab.ne]
    have hNr_eq : G.neighborFinset r = {a, b} :=
      (Finset.eq_of_subset_of_card_le hsub hcard).symm
    have hNr : ∀ w, G.Adj r w → w = a ∨ w = b := by
      intro w hw
      have hw' : w ∈ ({a, b} : Finset V) := by
        rw [← hNr_eq, G.mem_neighborFinset]
        exact hw
      simpa using hw'
    by_cases hex2 : ∃ a' b' : V, G.Adj a' b' ∧ a' ≠ r ∧ b' ≠ r ∧ s(a', b') ≠ s(a, b) ∧
        ∀ z, z ≠ r → G.Adj a' z → ¬ G.Adj b' z
    · obtain ⟨a', b', ha'b', ha'r, hb'r, hne_e, hnoz'⟩ := hex2
      refine ⟨a', b', ha'r, hb'r, ha'b', fun z ⟨h1, h2⟩ => ?_⟩
      by_cases hzr : z = r
      · subst hzr
        rcases hNr a' h1.symm with rfl | rfl <;> rcases hNr b' h2.symm with rfl | rfl
        · exact ha'b'.ne rfl
        · exact hne_e rfl
        · exact hne_e (Sym2.eq_swap)
        · exact ha'b'.ne rfl
      · exact hnoz' z hzr h1 h2
    · push Not at hex2
      let G'' : SimpleGraph V :=
        { Adj := fun x y => G.Adj x y ∧ x ≠ r ∧ y ≠ r ∧ s(x, y) ≠ s(a, b)
          symm := ⟨fun x y ⟨hxy, hxr, hyr, hne⟩ =>
            ⟨hxy.symm, hyr, hxr, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun x h => h.1.ne rfl⟩ }
      have hle : G'' ≤ G := fun _ _ h => h.1
      have : DecidableRel G''.Adj := fun x y =>
        inferInstanceAs (Decidable (G.Adj x y ∧ x ≠ r ∧ y ≠ r ∧ s(x, y) ≠ s(a, b)))
      have htri'' : ∀ x y, G''.Adj x y → ∃ z, G''.Adj x z ∧ G''.Adj y z := by
        rintro x y ⟨hxy, hxr, hyr, hne⟩
        obtain ⟨z, hzr, hxz, hyz⟩ := hex2 x y hxy hxr hyr hne
        have hne1 : s(x, z) ≠ s(a, b) := by
          intro he
          have hmem : y ≠ r ∧ G.Adj a y ∧ G.Adj b y := by
            rcases (Sym2.mk_eq_mk_iff (p := (x, z)) (q := (a, b))).mp he with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact ⟨hyr, hxy, hyz.symm⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact ⟨hyr, hyz.symm, hxy⟩
          exact hnoz y hmem.1 hmem.2.1 hmem.2.2
        have hne2 : s(y, z) ≠ s(a, b) := by
          intro he
          have hmem : x ≠ r ∧ G.Adj a x ∧ G.Adj b x := by
            rcases (Sym2.mk_eq_mk_iff (p := (y, z)) (q := (a, b))).mp he with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact ⟨hxr, hxy.symm, hxz.symm⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact ⟨hxr, hxz.symm, hxy.symm⟩
          exact hnoz x hmem.1 hmem.2.1 hmem.2.2
        exact ⟨z, ⟨hxz, hxr, hzr, hne1⟩, ⟨hyz, hyr, hzr, hne2⟩⟩
      obtain ⟨w, haw, hwr, hwb⟩ :=
        OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1.exists_nbr_ne (hdeg a har) r b
      have hu'' : ∃ w, G''.Adj a w := ⟨w, haw, har, hwr, fun he => by
        rcases (Sym2.mk_eq_mk_iff (p := (a, w)) (q := (a, b))).mp he with h | h
        · exact hwb (Prod.mk.inj h).2
        · exact hab.ne (Prod.mk.inj h).1⟩
      have hdeg'' : ∀ v, G''.Reachable a v → v ≠ a → v ≠ b → 3 ≤ G''.degree v := by
        intro v hv hva hvb
        have hvr : v ≠ r := by
          intro he
          rw [he] at hv
          obtain ⟨p⟩ := hv
          have hq : ∀ q : G''.Walk r a, False := fun q => by
            cases q with
            | nil => exact har rfl
            | cons h _ => exact h.2.1 rfl
          exact hq p.reverse
        have hnr : ∀ n, G.Adj v n → n ≠ r := fun n hn he => by
          rw [he] at hn
          rcases hNr v hn.symm with h' | h'
          · exact hva h'
          · exact hvb h'
        obtain ⟨n1, n2, n3, h1, h2, h3, h12, h13, h23⟩ :=
          OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1.three_nbrs (hdeg v hvr)
        have hns : ∀ n, G.Adj v n → s(v, n) ≠ s(a, b) := fun n hn he => by
          rcases (Sym2.mk_eq_mk_iff (p := (v, n)) (q := (a, b))).mp he with h | h
          · exact hva (Prod.mk.inj h).1
          · exact hvb (Prod.mk.inj h).1
        rw [← G''.card_neighborFinset_eq_degree]
        refine Finset.two_lt_card.mpr ⟨n1, ?_, n2, ?_, n3, ?_, h12, h13, h23⟩
        · rw [G''.mem_neighborFinset]
          exact ⟨h1, hvr, hnr n1 h1, hns n1 h1⟩
        · rw [G''.mem_neighborFinset]
          exact ⟨h2, hvr, hnr n2 h2, hns n2 h2⟩
        · rw [G''.mem_neighborFinset]
          exact ⟨h3, hvr, hnr n3 h3, hns n3 h3⟩
      obtain ⟨k, v, c, hk, hc, hl⟩ :=
        OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1.lemmaTstar (G := G'') htri'' a a b hu'' hdeg''
      exact absurd ⟨k, v, c.mapLe hle, hk, hc.mapLe hle, by rw [Walk.length_mapLe, hl]⟩ hno
  · refine ⟨a, b, har, hbr, hab, fun w ⟨haw, hbw⟩ => ?_⟩
    by_cases hwr : w = r
    · exact hrtri ⟨hwr ▸ haw, hwr ▸ hbw⟩
    · exact hnoz w hwr haw hbw

lemma no_diam_le_three_away {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r u v a2 : V)
    (hr : G.degree r = 2)
    (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hdiam : ∀ x y : V, x = y ∨ G.Adj x y ∨ (∃ w, G.Adj x w ∧ G.Adj w y) ∨
      (∃ w z, G.Adj x w ∧ G.Adj w z ∧ G.Adj z y))
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno8 : ∀ a b c d e f g h : V,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
      G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      [a, b, c, d, e, f, g, h].Nodup → False)
    (hv_ne : v ≠ r) (ha2_ne : a2 ≠ r)
    (huv : G.Adj u v) (hnt : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w))
    (ha2 : a2 ∈ (G.neighborFinset u).erase v)
    (hstar : ∃ a1 ∈ (G.neighborFinset u).erase v, ∀ a ∈ (G.neighborFinset u).erase v, a ≠ a1 →
      ∀ b ∈ (G.neighborFinset v).erase u,
        ∀ x, G.Adj a x → x ≠ u → x ∉ (G.neighborFinset u).erase v →
          ¬ (G.Adj b x ∧ x ≠ v ∧ x ∉ (G.neighborFinset v).erase u))
    (hunbridged : ∀ b ∈ (G.neighborFinset v).erase u,
      ∀ x, G.Adj a2 x → x ≠ u → x ∉ (G.neighborFinset u).erase v →
        ¬ (G.Adj b x ∧ x ≠ v ∧ x ∉ (G.neighborFinset v).erase u))
    (hr_B1 : (∃ a' ∈ (G.neighborFinset u).erase v, G.Adj a2 a') →
      r ∉ (G.neighborFinset v).erase u ∨ 3 ≤ ((G.neighborFinset v).erase u).card)
    (hr_B2a : (∀ a' ∈ (G.neighborFinset u).erase v, ¬ G.Adj a2 a') →
      ∀ c1 ∈ (G.neighborFinset v).erase u, ∀ c2 ∈ (G.neighborFinset v).erase u, G.Adj c1 c2 → c2 ≠ r)
    (hno_r_tri : ¬ (G.Adj a2 r ∧
      ∃ x1 ∈ (G.neighborFinset a2).filter (fun x => x ≠ u ∧ x ∉ (G.neighborFinset u).erase v),
        G.Adj r x1 ∧ ∃ b1 b2, b1 ∈ (G.neighborFinset v).erase u ∧ b2 ∈ (G.neighborFinset v).erase u ∧
          b1 ≠ b2 ∧
          (∃ y1 ∈ (G.neighborFinset b1).filter (fun y => y ≠ v ∧ y ∉ (G.neighborFinset v).erase u), G.Adj x1 y1) ∧
          (∃ y2 ∈ (G.neighborFinset b2).filter (fun y => y ≠ v ∧ y ∉ (G.neighborFinset v).erase u), G.Adj x1 y2))) :
    False := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  let NstarA : V → Finset V := fun a => (G.neighborFinset a).filter (fun x => x ≠ u ∧ x ∉ A)
  let NstarB : V → Finset V := fun b => (G.neighborFinset b).filter (fun y => y ≠ v ∧ y ∉ B)
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hmemA : ∀ a ∈ A, G.Adj u a ∧ a ≠ v ∧ a ≠ u := by
    intro a ha
    have h1 := Finset.mem_erase.mp ha
    have h2 := (G.mem_neighborFinset u a).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hmemB : ∀ b ∈ B, G.Adj v b ∧ b ≠ u ∧ b ≠ v := by
    intro b hb
    have h1 := Finset.mem_erase.mp hb
    have h2 := (G.mem_neighborFinset v b).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hB_ge2 : 2 ≤ B.card := by
    have hv_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have h3 := hdeg v hv_ne
    rw [← G.card_neighborFinset_eq_degree] at h3
    change 2 ≤ ((G.neighborFinset v).erase u).card
    rw [Finset.card_erase_of_mem hv_mem]
    omega
  have hAB_disj : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    hnt a ⟨(hmemA a ha).1, (hmemB a hb).1⟩
  have hAB_nadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    rcases hc4 u a b v (hmemA a ha).1 hab (hmemB b hb).1.symm huv.symm with h | h
    · exact (hmemB b hb).2.1 h.symm
    · exact (hmemA a ha).2.1 h
  have hNstarA_out : ∀ a ∈ A, ∀ x ∈ NstarA a,
      G.Adj a x ∧ x ≠ u ∧ x ≠ v ∧ x ∉ A ∧ x ∉ B := by
    intro a ha x hx
    simp only [NstarA, Finset.mem_filter, mem_neighborFinset] at hx
    refine ⟨hx.1, hx.2.1, ?_, hx.2.2, ?_⟩
    · intro hxv; subst hxv; exact hnt a ⟨(hmemA a ha).1, hx.1.symm⟩
    · intro hxB; exact hAB_nadj a ha x hxB hx.1
  have hNstarB_out : ∀ b ∈ B, ∀ y ∈ NstarB b,
      G.Adj b y ∧ y ≠ u ∧ y ≠ v ∧ y ∉ A ∧ y ∉ B := by
    intro b hb y hy
    simp only [NstarB, Finset.mem_filter, mem_neighborFinset] at hy
    refine ⟨hy.1, ?_, hy.2.1, ?_, hy.2.2⟩
    · intro hyu; subst hyu; exact hnt b ⟨hy.1.symm, (hmemB b hb).1⟩
    · intro hyA; exact hAB_nadj y hyA b hb hy.1.symm
  have hNstarB_disj : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → ∀ y, y ∈ NstarB b1 → y ∉ NstarB b2 := by
    intro b1 hb1 b2 hb2 hne y hy1 hy2
    have h1 := hNstarB_out b1 hb1 y hy1
    have h2 := hNstarB_out b2 hb2 y hy2
    rcases hc4 v b1 y b2 (hmemB b1 hb1).1 h1.1 h2.1.symm (hmemB b2 hb2).1.symm with h | h
    · exact h1.2.2.1 h.symm
    · exact hne h
  have hA_max1 : ∀ a ∈ A, ((G.neighborFinset a).filter (fun z => z ∈ A)).card ≤ 1 := by
    intro a ha
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    simp only [Finset.mem_filter, mem_neighborFinset] at hz1 hz2
    exact common_eq hc4 (hmemA a ha).2.2.symm (hmemA z1 hz1.2).1 hz1.1.symm (hmemA z2 hz2.2).1 hz2.1.symm
  have hB_max1 : ∀ b ∈ B, ((G.neighborFinset b).filter (fun z => z ∈ B)).card ≤ 1 := by
    intro b hb
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    simp only [Finset.mem_filter, mem_neighborFinset] at hz1 hz2
    exact common_eq hc4 (hmemB b hb).2.2.symm (hmemB z1 hz1.2).1 hz1.1.symm (hmemB z2 hz2.2).1 hz2.1.symm
  have hNstarA_card_ge : ∀ a ∈ A, a ≠ r →
      2 ≤ (NstarA a).card + ((G.neighborFinset a).filter (fun z => z ∈ A)).card := by
    intro a ha hne
    have hu_mem : u ∈ G.neighborFinset a := (G.mem_neighborFinset a u).mpr (hmemA a ha).1.symm
    have hpart : (G.neighborFinset a).erase u = NstarA a ∪ (G.neighborFinset a).filter (fun z => z ∈ A) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, NstarA, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨hxu, hax⟩
        by_cases hxA : x ∈ A
        · right; exact ⟨hax, hxA⟩
        · left; exact ⟨hax, hxu, hxA⟩
      · rintro (⟨hax, hxu, _⟩ | ⟨hax, hxA⟩)
        · exact ⟨hxu, hax⟩
        · exact ⟨(hmemA x hxA).2.2, hax⟩
    have hdisj : Disjoint (NstarA a) ((G.neighborFinset a).filter (fun z => z ∈ A)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2.2 (Finset.mem_filter.mp hx2).2
    have h3 := hdeg a hne
    rw [← G.card_neighborFinset_eq_degree] at h3
    have hc := congrArg Finset.card hpart
    rw [Finset.card_erase_of_mem hu_mem, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hNstarB_card_ge : ∀ b ∈ B, b ≠ r →
      2 ≤ (NstarB b).card + ((G.neighborFinset b).filter (fun z => z ∈ B)).card := by
    intro b hb hne
    have hv_mem : v ∈ G.neighborFinset b := (G.mem_neighborFinset b v).mpr (hmemB b hb).1.symm
    have hpart : (G.neighborFinset b).erase v = NstarB b ∪ (G.neighborFinset b).filter (fun z => z ∈ B) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, NstarB, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨hxv, hbx⟩
        by_cases hxB : x ∈ B
        · right; exact ⟨hbx, hxB⟩
        · left; exact ⟨hbx, hxv, hxB⟩
      · rintro (⟨hbx, hxv, _⟩ | ⟨hbx, hxB⟩)
        · exact ⟨hxv, hbx⟩
        · exact ⟨(hmemB x hxB).2.2, hbx⟩
    have hdisj : Disjoint (NstarB b) ((G.neighborFinset b).filter (fun z => z ∈ B)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2.2 (Finset.mem_filter.mp hx2).2
    have h3 := hdeg b hne
    rw [← G.card_neighborFinset_eq_degree] at h3
    have hc := congrArg Finset.card hpart
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hx_no_u : ∀ x ∈ NstarA a2, ¬ G.Adj x u := by
    intro x hx hxu
    have hxo := hNstarA_out a2 ha2 x hx
    exact hxo.2.2.2.1 (Finset.mem_erase.mpr ⟨hxo.2.2.1, (G.mem_neighborFinset u x).mpr hxu.symm⟩)
  have hx_no_v : ∀ x ∈ NstarA a2, ¬ G.Adj x v := by
    intro x hx hxv
    have hxo := hNstarA_out a2 ha2 x hx
    rcases hc4 u a2 x v (hmemA a2 ha2).1 hxo.1 hxv huv.symm with h | h
    · exact hxo.2.1 h.symm
    · exact (hmemA a2 ha2).2.1 h
  have hx_no_B : ∀ x ∈ NstarA a2, ∀ b ∈ B, ¬ G.Adj x b := by
    intro x hx b hb hxb
    have hxo := hNstarA_out a2 ha2 x hx
    exact hunbridged b hb x hxo.1 hxo.2.1 hxo.2.2.2.1 ⟨hxb.symm, hxo.2.2.1, hxo.2.2.2.2⟩
  have hx_no_otherA : ∀ x ∈ NstarA a2, ∀ a ∈ A, G.Adj x a → a = a2 := by
    intro x hx a ha hxa
    have hxo := hNstarA_out a2 ha2 x hx
    rcases hc4 u a2 x a (hmemA a2 ha2).1 hxo.1 hxa (hmemA a ha).1.symm with h | h
    · exact absurd h.symm hxo.2.1
    · exact h.symm
  have hx_not_NstarB : ∀ x ∈ NstarA a2, ∀ b ∈ B, x ∉ NstarB b := fun x hx b hb hxb =>
    hx_no_B x hx b hb (hNstarB_out b hb x hxb).1.symm
  have hshort : ∀ x ∈ NstarA a2, ∀ b ∈ B,
      (∃ y ∈ NstarB b, G.Adj x y) ∨
      (∃ b' ∈ B, G.Adj b' b ∧ ∃ y' ∈ NstarB b', G.Adj x y') ∨
      (∃ w y, w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧ y ∈ NstarB b ∧ G.Adj x w ∧ G.Adj w y) := by
    intro x hx b hb
    have hxo := hNstarA_out a2 ha2 x hx
    rcases hdiam x b with rfl | h1 | ⟨y, hxy, hyb⟩ | ⟨w, y, hxw, hwy, hyb⟩
    · exact absurd hb hxo.2.2.2.2
    · exact absurd h1 (hx_no_B x hx b hb)
    · have hyv : y ≠ v := fun h => hx_no_v x hx (h ▸ hxy)
      have hyB : y ∉ B := fun h => hx_no_B x hx y h hxy
      exact Or.inl ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b y).mpr hyb.symm, hyv, hyB⟩, hxy⟩
    · by_cases hyv : y = v
      · rw [hyv] at hwy
        have hwu : w ≠ u := fun h => hx_no_u x hx (h ▸ hxw)
        have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr hwy.symm⟩
        exact absurd hxw (hx_no_B x hx w hwB)
      · by_cases hyB : y ∈ B
        · have hwv : w ≠ v := fun h => hx_no_v x hx (h ▸ hxw)
          have hwB : w ∉ B := fun h => hx_no_B x hx w h hxw
          exact Or.inr (Or.inl ⟨y, hyB, hyb, w,
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y w).mpr hwy.symm, hwv, hwB⟩, hxw⟩)
        · have hyN : y ∈ NstarB b :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b y).mpr hyb.symm, hyv, hyB⟩
          have hwu : w ≠ u := fun h => hx_no_u x hx (h ▸ hxw)
          have hwv : w ≠ v := fun h => hx_no_v x hx (h ▸ hxw)
          have hwB : w ∉ B := fun h => hx_no_B x hx w h hxw
          have hwA : w ∉ A := by
            intro hwA
            have hwa2 : w = a2 := hx_no_otherA x hx w hwA hxw
            subst hwa2
            have hyo := hNstarB_out b hb y hyN
            exact hunbridged b hb y hwy hyo.2.1 hyo.2.2.2.1 ⟨hyo.1, hyo.2.2.1, hyo.2.2.2.2⟩
          exact Or.inr (Or.inr ⟨w, y, hwu, hwv, hwA, hwB, hyN, hxw, hwy⟩)
  have hsame_funnel : ∀ x1 ∈ NstarA a2, ∀ x2 ∈ NstarA a2, x1 ≠ x2 →
      ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
      (∃ y1 ∈ NstarB b1, G.Adj x1 y1) → ¬ (∃ y2 ∈ NstarB b2, G.Adj x2 y2) := by
    intro x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne ⟨y1, hy1, hxy1⟩ ⟨y2, hy2, hxy2⟩
    have hx1o := hNstarA_out a2 ha2 x1 hx1
    have hx2o := hNstarA_out a2 ha2 x2 hx2
    have hy1o := hNstarB_out b1 hb1 y1 hy1
    have hy2o := hNstarB_out b2 hb2 y2 hy2
    have hyne : y1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hy2)
    have hx1y2 : x1 ≠ y2 := fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2)
    have hx2y1 : x2 ≠ y1 := fun h => hx_not_NstarB x2 hx2 b1 hb1 (h ▸ hy1)
    have hma2 := hmemA a2 ha2
    have hmb1 := hmemB b1 hb1
    have hmb2 := hmemB b2 hb2
    apply hno8 a2 x1 y1 b1 v b2 y2 x2
      hx1o.1 hxy1 hy1o.1.symm hmb1.1.symm hmb2.1 hy2o.1 hxy2.symm hx2o.1.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨fun h => hx1o.2.2.2.1 (h ▸ ha2), fun h => hy1o.2.2.2.1 (h ▸ ha2),
        fun h => hAB_disj a2 ha2 (h ▸ hb1), hma2.2.1, fun h => hAB_disj a2 ha2 (h ▸ hb2),
        fun h => hy2o.2.2.2.1 (h ▸ ha2), fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩,
      ⟨G.ne_of_adj hxy1, fun h => hx1o.2.2.2.2 (h ▸ hb1), hx1o.2.2.1,
        fun h => hx1o.2.2.2.2 (h ▸ hb2), hx1y2, hxne⟩,
      ⟨fun h => hy1o.2.2.2.2 (h ▸ hb1), hy1o.2.2.1, fun h => hy1o.2.2.2.2 (h ▸ hb2),
        hyne, hx2y1.symm⟩,
      ⟨hmb1.2.2, hbne, fun h => hy2o.2.2.2.2 (h ▸ hb1), fun h => hx2o.2.2.2.2 (h ▸ hb1)⟩,
      ⟨hmb2.2.2.symm, hy2o.2.2.1.symm, hx2o.2.2.1.symm⟩,
      ⟨fun h => hy2o.2.2.2.2 (h ▸ hb2), fun h => hx2o.2.2.2.2 (h ▸ hb2)⟩,
      (G.ne_of_adj hxy2).symm⟩
  have hfun_y : ∀ x1 ∈ NstarA a2, ∀ x2 ∈ NstarA a2, x1 ≠ x2 →
      ∀ b ∈ B, (¬ ∃ y ∈ NstarB b, G.Adj x1 y) → (¬ ∃ y ∈ NstarB b, G.Adj x2 y) →
      ∀ w1 y1 w2 y2, w1 ∉ A → w1 ∉ B → w2 ∉ A → w2 ∉ B →
      y1 ∈ NstarB b → y2 ∈ NstarB b →
      G.Adj x1 w1 → G.Adj w1 y1 → G.Adj x2 w2 → G.Adj w2 y2 → y1 = y2 := by
    intro x1 hx1 x2 hx2 hxne b hb hn1 hn2 w1 y1 w2 y2 hw1A hw1B hw2A hw2B hy1 hy2 h1a h1b h2a h2b
    by_contra hyne
    have hx1o := hNstarA_out a2 ha2 x1 hx1
    have hx2o := hNstarA_out a2 ha2 x2 hx2
    have hy1o := hNstarB_out b hb y1 hy1
    have hy2o := hNstarB_out b hb y2 hy2
    have hmb := hmemB b hb
    have hw12 : w1 ≠ w2 := fun h =>
      hxne (common_eq hc4 (show a2 ≠ w1 from fun h' => hw1A (h'.symm ▸ ha2)) hx1o.1 h1a hx2o.1 (h.symm ▸ h2a))
    have hw1x2 : w1 ≠ x2 := fun h => hn2 ⟨y1, hy1, h ▸ h1b⟩
    have hw2x1 : w2 ≠ x1 := fun h => hn1 ⟨y2, hy2, h ▸ h2b⟩
    have hw1y2 : w1 ≠ y2 := fun h => hn1 ⟨y2, hy2, h ▸ h1a⟩
    have hw2y1 : w2 ≠ y1 := fun h => hn2 ⟨y1, hy1, h ▸ h2a⟩
    apply hno8 a2 x1 w1 y1 b y2 w2 x2
      hx1o.1 h1a h1b hy1o.1.symm hy2o.1 h2b.symm h2a.symm hx2o.1.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨fun h => hx1o.2.2.2.1 (h ▸ ha2), fun h => hw1A (h ▸ ha2), fun h => hy1o.2.2.2.1 (h ▸ ha2),
        fun h => hAB_disj a2 ha2 (h ▸ hb), fun h => hy2o.2.2.2.1 (h ▸ ha2),
        fun h => hw2A (h ▸ ha2), fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩,
      ⟨G.ne_of_adj h1a, fun h => hx_not_NstarB x1 hx1 b hb (h ▸ hy1),
        fun h => hx1o.2.2.2.2 (h ▸ hb), fun h => hx_not_NstarB x1 hx1 b hb (h ▸ hy2),
        hw2x1.symm, hxne⟩,
      ⟨G.ne_of_adj h1b, fun h => hw1B (h ▸ hb), hw1y2, hw12, hw1x2⟩,
      ⟨fun h => hy1o.2.2.2.2 (h ▸ hb), hyne, hw2y1.symm,
        fun h => hx_not_NstarB x2 hx2 b hb (h ▸ hy1)⟩,
      ⟨fun h => hy2o.2.2.2.2 (h ▸ hb), fun h => hw2B (h ▸ hb), fun h => hx2o.2.2.2.2 (h ▸ hb)⟩,
      ⟨(G.ne_of_adj h2b).symm, fun h => hx_not_NstarB x2 hx2 b hb (h ▸ hy2)⟩,
      (G.ne_of_adj h2a).symm⟩
  have hfun_w : ∀ x ∈ NstarA a2,
      ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
      (¬ ∃ y ∈ NstarB b1, G.Adj x y) → (¬ ∃ y ∈ NstarB b2, G.Adj x y) →
      ∀ wa ya wb yb, wa ≠ v → wa ∉ B → wb ≠ v → wb ∉ B →
      ya ∈ NstarB b1 → yb ∈ NstarB b2 →
      G.Adj x wa → G.Adj wa ya → G.Adj x wb → G.Adj wb yb → wa = wb := by
    intro x hx b1 hb1 b2 hb2 hbne hn1 hn2 wa ya wb yb hwav hwaB hwbv hwbB hya hyb hxa1 hwa1 hxb1 hwb1
    by_contra hwne
    have hxo := hNstarA_out a2 ha2 x hx
    have hyao := hNstarB_out b1 hb1 ya hya
    have hybo := hNstarB_out b2 hb2 yb hyb
    have hmb1 := hmemB b1 hb1
    have hmb2 := hmemB b2 hb2
    have hyne : ya ≠ yb := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne ya hya (h ▸ hyb)
    have hwayb : wa ≠ yb := fun h => hn2 ⟨yb, hyb, h ▸ hxa1⟩
    have hwbya : wb ≠ ya := fun h => hn1 ⟨ya, hya, h ▸ hxb1⟩
    apply hno8 ya wa x wb yb b2 v b1
      hwa1.symm hxa1.symm hxb1 hwb1 hybo.1.symm hmb2.1.symm hmb1.1 hyao.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨(G.ne_of_adj hwa1).symm, fun h => hx_not_NstarB x hx b1 hb1 (h ▸ hya),
        hwbya.symm, hyne, fun h => hyao.2.2.2.2 (h ▸ hb2), hyao.2.2.1, fun h => hyao.2.2.2.2 (h ▸ hb1)⟩,
      ⟨(G.ne_of_adj hxa1).symm, hwne, hwayb, fun h => hwaB (h ▸ hb2), hwav, fun h => hwaB (h ▸ hb1)⟩,
      ⟨G.ne_of_adj hxb1, fun h => hx_not_NstarB x hx b2 hb2 (h ▸ hyb),
        fun h => hxo.2.2.2.2 (h ▸ hb2), hxo.2.2.1, fun h => hxo.2.2.2.2 (h ▸ hb1)⟩,
      ⟨G.ne_of_adj hwb1, fun h => hwbB (h ▸ hb2), hwbv, fun h => hwbB (h ▸ hb1)⟩,
      ⟨fun h => hybo.2.2.2.2 (h ▸ hb2), hybo.2.2.1, fun h => hybo.2.2.2.2 (h ▸ hb1)⟩,
      ⟨hmb2.2.2, hbne.symm⟩, hmb1.2.2.symm⟩
  -- Case split on whether a2 has a neighbor in A
  by_cases ha2_nbrA : ∃ a' ∈ A, G.Adj a2 a'
  · obtain ⟨a', ha', ha2a'⟩ := ha2_nbrA
    have hrB1 := hr_B1 ⟨a', ha', ha2a'⟩
    have ha2_ne_a' : a2 ≠ a' := G.ne_of_adj ha2a'
    have hma' := hmemA a' ha'
    have hma2 := hmemA a2 ha2
    have hno_d3out : ∀ x ∈ NstarA a2, ∀ b ∈ B,
        ¬ ∃ w y, w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧ y ∈ NstarB b ∧ G.Adj x w ∧ G.Adj w y := by
      intro x hx b hb ⟨w, y, hwu, hwv, hwA, hwB, hy, hxw, hwy⟩
      have hxo := hNstarA_out a2 ha2 x hx
      have hyo := hNstarB_out b hb y hy
      have hmb := hmemB b hb
      apply hno8 u a' a2 x w y b v
        hma'.1 ha2a'.symm hxo.1 hxw hwy hyo.1.symm hmb.1.symm huv.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      refine ⟨⟨hma'.2.2.symm, hma2.2.2.symm, hxo.2.1.symm, hwu.symm, hyo.2.1.symm, hmb.2.1.symm, huv_ne⟩,
        ⟨ha2_ne_a'.symm, fun h => hxo.2.2.2.1 (h ▸ ha'), fun h => hwA (h ▸ ha'),
          fun h => hyo.2.2.2.1 (h ▸ ha'), fun h => hAB_disj a' ha' (h ▸ hb), hma'.2.1⟩,
        ⟨fun h => hxo.2.2.2.1 (h ▸ ha2), fun h => hwA (h ▸ ha2), fun h => hyo.2.2.2.1 (h ▸ ha2),
          fun h => hAB_disj a2 ha2 (h ▸ hb), hma2.2.1⟩,
        ⟨G.ne_of_adj hxw, fun h => hx_not_NstarB x hx b hb (h ▸ hy),
          fun h => hxo.2.2.2.2 (h ▸ hb), hxo.2.2.1⟩,
        ⟨G.ne_of_adj hwy, fun h => hwB (h ▸ hb), hwv⟩,
        ⟨fun h => hyo.2.2.2.2 (h ▸ hb), hyo.2.2.1⟩, hmb.2.2⟩
    have hno_tri_tri : ∀ x ∈ NstarA a2, ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → G.Adj b1 b2 →
        ¬ ∃ y ∈ NstarB b1, G.Adj x y := by
      intro x hx b1 hb1 b2 hb2 hbne hb12 ⟨y, hy, hxy⟩
      have hxo := hNstarA_out a2 ha2 x hx
      have hyo := hNstarB_out b1 hb1 y hy
      have hmb1 := hmemB b1 hb1
      have hmb2 := hmemB b2 hb2
      apply hno8 u a' a2 x y b1 b2 v
        hma'.1 ha2a'.symm hxo.1 hxy hyo.1.symm hb12 hmb2.1.symm huv.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      refine ⟨⟨hma'.2.2.symm, hma2.2.2.symm, hxo.2.1.symm, hyo.2.1.symm, hmb1.2.1.symm, hmb2.2.1.symm, huv_ne⟩,
        ⟨ha2_ne_a'.symm, fun h => hxo.2.2.2.1 (h ▸ ha'), fun h => hyo.2.2.2.1 (h ▸ ha'),
          fun h => hAB_disj a' ha' (h ▸ hb1), fun h => hAB_disj a' ha' (h ▸ hb2), hma'.2.1⟩,
        ⟨fun h => hxo.2.2.2.1 (h ▸ ha2), fun h => hyo.2.2.2.1 (h ▸ ha2),
          fun h => hAB_disj a2 ha2 (h ▸ hb1), fun h => hAB_disj a2 ha2 (h ▸ hb2), hma2.2.1⟩,
        ⟨G.ne_of_adj hxy, fun h => hxo.2.2.2.2 (h ▸ hb1), fun h => hxo.2.2.2.2 (h ▸ hb2), hxo.2.2.1⟩,
        ⟨fun h => hyo.2.2.2.2 (h ▸ hb1), fun h => hyo.2.2.2.2 (h ▸ hb2), hyo.2.2.1⟩,
        ⟨hbne, hmb1.2.2⟩, hmb2.2.2⟩
    have hB_indep : ∀ b1 ∈ B, ∀ b2 ∈ B, ¬ G.Adj b1 b2 := by
      intro b1 hb1 b2 hb2 hb12
      have hx_pos : 0 < (NstarA a2).card := by
        have h1 := hNstarA_card_ge a2 ha2 ha2_ne
        have h2 := hA_max1 a2 ha2
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hx_pos
      rcases hshort x hx b1 hb1 with h | ⟨b', hb', hbb', hy'⟩ | h
      · exact hno_tri_tri x hx b1 hb1 b2 hb2 (G.ne_of_adj hb12) hb12 h
      · exact hno_tri_tri x hx b' hb' b1 hb1 (G.ne_of_adj hbb') hbb' hy'
      · exact hno_d3out x hx b1 hb1 h
    have hall_hit : ∀ x ∈ NstarA a2, ∀ b ∈ B, ∃ y ∈ NstarB b, G.Adj x y := by
      intro x hx b hb
      rcases hshort x hx b hb with h | ⟨b', hb', hbb', _⟩ | h
      · exact h
      · exact absurd hbb' (hB_indep b' hb' b hb)
      · exact absurd h (hno_d3out x hx b hb)
    have hNstarA_le1 : (NstarA a2).card ≤ 1 := by
      by_contra hlt
      have h1lt : 1 < (NstarA a2).card := by omega
      obtain ⟨x1, hx1, x2, hx2, hxne⟩ := Finset.one_lt_card.mp h1lt
      obtain ⟨b1, hb1, b2, hb2, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      exact hsame_funnel x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne
        (hall_hit x1 hx1 b1 hb1) (hall_hit x2 hx2 b2 hb2)
    have hNstarA_eq1 : (NstarA a2).card = 1 := by
      have h1 := hNstarA_card_ge a2 ha2 ha2_ne
      have h2 := hA_max1 a2 ha2
      omega
    obtain ⟨x, hNx_eq⟩ := Finset.card_eq_one.mp hNstarA_eq1
    have hx : x ∈ NstarA a2 := by rw [hNx_eq]; simp
    have hxo := hNstarA_out a2 ha2 x hx
    have ha2_nbrs : ∀ t, G.Adj a2 t → t = u ∨ t = a' ∨ t = x := by
      intro t ht
      by_cases htu : t = u
      · exact Or.inl htu
      by_cases htA : t ∈ A
      · right; left
        exact common_eq hc4 hma2.2.2.symm (hmemA t htA).1 ht.symm hma'.1 ha2a'.symm
      · right; right
        have htN : t ∈ NstarA a2 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a2 t).mpr ht, htu, htA⟩
        rw [hNx_eq, Finset.mem_singleton] at htN
        exact htN
    have hb_pair : ∃ b1 b2, b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧ b1 ≠ r ∧ b2 ≠ r := by
      rcases hrB1 with hr_not_B | hB_ge3
      · obtain ⟨b1, hb1, b2, hb2, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
        exact ⟨b1, b2, hb1, hb2, hbne, fun h => hr_not_B (h ▸ hb1), fun h => hr_not_B (h ▸ hb2)⟩
      · have h_lt : 1 < (B.erase r).card := by
          change 3 ≤ B.card at hB_ge3
          have hsub : B.card - 1 ≤ (B.erase r).card := Finset.pred_card_le_card_erase
          omega
        obtain ⟨b1, hb1', b2, hb2', hbne⟩ := Finset.one_lt_card.mp h_lt
        have h1 := Finset.mem_erase.mp hb1'
        have h2 := Finset.mem_erase.mp hb2'
        exact ⟨b1, b2, h1.2, h2.2, hbne, h1.1, h2.1⟩
    obtain ⟨b1, b2, hb1, hb2, hbne, hb1_ne_r, hb2_ne_r⟩ := hb_pair
    obtain ⟨y1, hy1, hxy1⟩ := hall_hit x hx b1 hb1
    obtain ⟨y2, hy2, hxy2⟩ := hall_hit x hx b2 hb2
    have hy1o := hNstarB_out b1 hb1 y1 hy1
    have hy2o := hNstarB_out b2 hb2 y2 hy2
    have hyne : y1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hy2)
    have hmb1 := hmemB b1 hb1
    have hmb2 := hmemB b2 hb2
    obtain ⟨a1, ha1, hstar_prop⟩ := hstar
    have hnot_a'_y1 : ¬ G.Adj a' y1 := by
      intro ha'y1
      by_cases ha'1 : a' = a1
      · apply hno8 u v b2 y2 x y1 a' a2
          huv hmb2.1 hy2o.1 hxy2.symm hxy1 ha'y1.symm ha2a'.symm hma2.1.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        refine ⟨⟨huv_ne, hmb2.2.1.symm, hy2o.2.1.symm, hxo.2.1.symm, hy1o.2.1.symm, hma'.2.2.symm, hma2.2.2.symm⟩,
          ⟨hmb2.2.2.symm, hy2o.2.2.1.symm, hxo.2.2.1.symm, hy1o.2.2.1.symm, hma'.2.1.symm, hma2.2.1.symm⟩,
          ⟨fun h => hy2o.2.2.2.2 (h ▸ hb2), fun h => hxo.2.2.2.2 (h ▸ hb2), fun h => hy1o.2.2.2.2 (h ▸ hb2),
            fun h => hAB_disj a' ha' (h ▸ hb2), fun h => hAB_disj a2 ha2 (h ▸ hb2)⟩,
          ⟨(G.ne_of_adj hxy2).symm, hyne.symm, fun h => hy2o.2.2.2.1 (h ▸ ha'), fun h => hy2o.2.2.2.1 (h ▸ ha2)⟩,
          ⟨G.ne_of_adj hxy1, fun h => hxo.2.2.2.1 (h ▸ ha'), fun h => hxo.2.2.2.1 (h ▸ ha2)⟩,
          ⟨G.ne_of_adj ha'y1.symm, fun h => hy1o.2.2.2.1 (h ▸ ha2)⟩, ha2_ne_a'.symm⟩
      · exact hstar_prop a' ha' ha'1 b1 hb1 y1 ha'y1 hy1o.2.1
          (fun h => hy1o.2.2.2.1 h) ⟨hy1o.1, hy1o.2.2.1, hy1o.2.2.2.2⟩
    have hnot_a'_y2 : ¬ G.Adj a' y2 := by
      intro ha'y2
      by_cases ha'1 : a' = a1
      · apply hno8 u v b1 y1 x y2 a' a2
          huv hmb1.1 hy1o.1 hxy1.symm hxy2 ha'y2.symm ha2a'.symm hma2.1.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        refine ⟨⟨huv_ne, hmb1.2.1.symm, hy1o.2.1.symm, hxo.2.1.symm, hy2o.2.1.symm, hma'.2.2.symm, hma2.2.2.symm⟩,
          ⟨hmb1.2.2.symm, hy1o.2.2.1.symm, hxo.2.2.1.symm, hy2o.2.2.1.symm, hma'.2.1.symm, hma2.2.1.symm⟩,
          ⟨fun h => hy1o.2.2.2.2 (h ▸ hb1), fun h => hxo.2.2.2.2 (h ▸ hb1), fun h => hy2o.2.2.2.2 (h ▸ hb1),
            fun h => hAB_disj a' ha' (h ▸ hb1), fun h => hAB_disj a2 ha2 (h ▸ hb1)⟩,
          ⟨(G.ne_of_adj hxy1).symm, hyne, fun h => hy1o.2.2.2.1 (h ▸ ha'), fun h => hy1o.2.2.2.1 (h ▸ ha2)⟩,
          ⟨G.ne_of_adj hxy2, fun h => hxo.2.2.2.1 (h ▸ ha'), fun h => hxo.2.2.2.1 (h ▸ ha2)⟩,
          ⟨G.ne_of_adj ha'y2.symm, fun h => hy2o.2.2.2.1 (h ▸ ha2)⟩, ha2_ne_a'.symm⟩
      · exact hstar_prop a' ha' ha'1 b2 hb2 y2 ha'y2 hy2o.2.1
          (fun h => hy2o.2.2.2.1 h) ⟨hy2o.1, hy2o.2.2.1, hy2o.2.2.2.2⟩
    have hother_nbr : ∀ b ∈ B, b ≠ r → ∀ y ∈ NstarB b, G.Adj x y → ¬ G.Adj a' y →
        ∃ y' ∈ (NstarB b).erase y, G.Adj a1 y' := by
      intro b hb hb_ne_r y hy hxy hna'y
      have hN_ge2 : 2 ≤ (NstarB b).card := by
        have h1 := hNstarB_card_ge b hb hb_ne_r
        have hzero : ((G.neighborFinset b).filter (fun z => z ∈ B)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz hzB
          exact hB_indep b hb z hzB ((G.mem_neighborFinset b z).mp hz)
        omega
      obtain ⟨y', hy'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy]; omega : 0 < ((NstarB b).erase y).card)
      refine ⟨y', hy', ?_⟩
      have hy'e := Finset.mem_erase.mp hy'
      have hyo := hNstarB_out b hb y hy
      have hy'o := hNstarB_out b hb y' hy'e.2
      have hmb := hmemB b hb
      have hxy' : ¬ G.Adj x y' := fun h =>
        hy'e.1.symm (common_eq hc4 (show x ≠ b from fun h' => hxo.2.2.2.2 (h' ▸ hb))
          hxy hyo.1.symm h hy'o.1.symm)
      rcases hdiam a2 y' with rfl | h1 | ⟨t, hat, hty'⟩ | ⟨t, s, hat, hts, hsy'⟩
      · exact absurd ha2 hy'o.2.2.2.1
      · exact absurd ⟨hy'o.1, hy'o.2.2.1, hy'o.2.2.2.2⟩
          (hunbridged b hb y' h1 hy'o.2.1 hy'o.2.2.2.1)
      · rcases ha2_nbrs t hat with htu | hta' | htx
        · rw [htu] at hty'
          exact absurd (Finset.mem_erase.mpr ⟨hy'o.2.2.1, (G.mem_neighborFinset u y').mpr hty'⟩) hy'o.2.2.2.1
        · rw [hta'] at hty'
          by_cases ha'1 : a' = a1
          · exact ha'1 ▸ hty'
          · exact absurd ⟨hy'o.1, hy'o.2.2.1, hy'o.2.2.2.2⟩
              (hstar_prop a' ha' ha'1 b hb y' hty' hy'o.2.1 hy'o.2.2.2.1)
        · rw [htx] at hty'
          exact absurd hty' hxy'
      · rcases ha2_nbrs t hat with htu | hta' | htx
        · rw [htu] at hts
          by_cases hsv : s = v
          · exact absurd (Finset.mem_erase.mpr ⟨hy'o.2.1, (G.mem_neighborFinset v y').mpr (hsv ▸ hsy')⟩) hy'o.2.2.2.2
          · have hsA : s ∈ A := Finset.mem_erase.mpr ⟨hsv, (G.mem_neighborFinset u s).mpr hts⟩
            by_cases hs1 : s = a1
            · exact hs1 ▸ hsy'
            · exact absurd ⟨hy'o.1, hy'o.2.2.1, hy'o.2.2.2.2⟩
                (hstar_prop s hsA hs1 b hb y' hsy' hy'o.2.1 hy'o.2.2.2.1)
        · exfalso
          rw [hta'] at hts
          have hsu : s ≠ u := fun h => hy'o.2.2.2.1 (Finset.mem_erase.mpr ⟨hy'o.2.2.1, (G.mem_neighborFinset u y').mpr (h ▸ hsy')⟩)
          have hsa2 : s ≠ a2 := fun h =>
            hunbridged b hb y' (h ▸ hsy') hy'o.2.1 hy'o.2.2.2.1 ⟨hy'o.1, hy'o.2.2.1, hy'o.2.2.2.2⟩
          have hsx : s ≠ x := fun h => hxy' (h ▸ hsy')
          have hsy : s ≠ y := fun h => hna'y (h ▸ hts)
          have hsb : s ≠ b := fun h => hAB_nadj a' ha' b hb (h ▸ hts)
          apply hno8 u a2 x y b y' s a'
            hma2.1 hxo.1 hxy hyo.1.symm hy'o.1 hsy'.symm hts.symm hma'.1.symm
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨hma2.2.2.symm, hxo.2.1.symm, hyo.2.1.symm, hmb.2.1.symm, hy'o.2.1.symm, hsu.symm, hma'.2.2.symm⟩,
            ⟨fun h => hxo.2.2.2.1 (h ▸ ha2), fun h => hyo.2.2.2.1 (h ▸ ha2),
              fun h => hAB_disj a2 ha2 (h ▸ hb), fun h => hy'o.2.2.2.1 (h ▸ ha2), hsa2.symm, ha2_ne_a'⟩,
            ⟨G.ne_of_adj hxy, fun h => hxo.2.2.2.2 (h ▸ hb),
              fun h => hx_not_NstarB x hx b hb (h ▸ hy'e.2), hsx.symm, fun h => hxo.2.2.2.1 (h ▸ ha')⟩,
            ⟨fun h => hyo.2.2.2.2 (h ▸ hb), hy'e.1.symm, hsy.symm, fun h => hyo.2.2.2.1 (h ▸ ha')⟩,
            ⟨fun h => hy'o.2.2.2.2 (h ▸ hb), hsb.symm, fun h => hAB_disj a' ha' (h ▸ hb)⟩,
            ⟨(G.ne_of_adj hsy').symm, fun h => hy'o.2.2.2.1 (h ▸ ha')⟩,
            (G.ne_of_adj hts).symm⟩
        · exfalso
          rw [htx] at hts
          have hsu : s ≠ u := fun h => hx_no_u x hx (h ▸ hts)
          have hsa' : s ≠ a' := fun h =>
            ha2_ne_a' (common_eq hc4 hxo.2.1.symm hma2.1 hxo.1 hma'.1 (h ▸ hts.symm))
          have hsa2 : s ≠ a2 := fun h =>
            hunbridged b hb y' (h ▸ hsy') hy'o.2.1 hy'o.2.2.2.1 ⟨hy'o.1, hy'o.2.2.1, hy'o.2.2.2.2⟩
          have hsb : s ≠ b := fun h => hx_no_B x hx b hb (h ▸ hts)
          have hsv : s ≠ v := fun h => hx_no_v x hx (h ▸ hts)
          apply hno8 u a' a2 x s y' b v
            hma'.1 ha2a'.symm hxo.1 hts hsy' hy'o.1.symm hmb.1.symm huv.symm
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨hma'.2.2.symm, hma2.2.2.symm, hxo.2.1.symm, hsu.symm, hy'o.2.1.symm, hmb.2.1.symm, huv_ne⟩,
            ⟨ha2_ne_a'.symm, fun h => hxo.2.2.2.1 (h ▸ ha'), hsa'.symm,
              fun h => hy'o.2.2.2.1 (h ▸ ha'), fun h => hAB_disj a' ha' (h ▸ hb), hma'.2.1⟩,
            ⟨fun h => hxo.2.2.2.1 (h ▸ ha2), hsa2.symm, fun h => hy'o.2.2.2.1 (h ▸ ha2),
              fun h => hAB_disj a2 ha2 (h ▸ hb), hma2.2.1⟩,
            ⟨G.ne_of_adj hts, fun h => hx_not_NstarB x hx b hb (h ▸ hy'e.2),
              fun h => hxo.2.2.2.2 (h ▸ hb), hxo.2.2.1⟩,
            ⟨G.ne_of_adj hsy', hsb, hsv⟩,
            ⟨fun h => hy'o.2.2.2.2 (h ▸ hb), hy'o.2.2.1⟩, hmb.2.2⟩
    obtain ⟨y1', hy1', ha1y1'⟩ := hother_nbr b1 hb1 hb1_ne_r y1 hy1 hxy1 hnot_a'_y1
    obtain ⟨y2', hy2', ha1y2'⟩ := hother_nbr b2 hb2 hb2_ne_r y2 hy2 hxy2 hnot_a'_y2
    have hy1'e := Finset.mem_erase.mp hy1'
    have hy2'e := Finset.mem_erase.mp hy2'
    have hy1'o := hNstarB_out b1 hb1 y1' hy1'e.2
    have hy2'o := hNstarB_out b2 hb2 y2' hy2'e.2
    have hy12' : y1 ≠ y2' := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hy2'e.2)
    have hy1'2 : y1' ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1' hy1'e.2 (h ▸ hy2)
    have hy1'2' : y1' ≠ y2' := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1' hy1'e.2 (h ▸ hy2'e.2)
    have hx1y1' : x ≠ y1' := fun h => hx_not_NstarB x hx b1 hb1 (h ▸ hy1'e.2)
    have hx1y2' : x ≠ y2' := fun h => hx_not_NstarB x hx b2 hb2 (h ▸ hy2'e.2)
    have hx1y2 : x ≠ y2 := G.ne_of_adj hxy2
    apply hno8 x y1 b1 y1' a1 y2' b2 y2
      hxy1 hy1o.1.symm hy1'o.1 ha1y1'.symm ha1y2' hy2'o.1.symm hy2o.1 hxy2.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨G.ne_of_adj hxy1, fun h => hxo.2.2.2.2 (h ▸ hb1), hx1y1',
        fun h => hxo.2.2.2.1 (h ▸ ha1), hx1y2', fun h => hxo.2.2.2.2 (h ▸ hb2), hx1y2⟩,
      ⟨fun h => hy1o.2.2.2.2 (h ▸ hb1), hy1'e.1.symm, fun h => hy1o.2.2.2.1 (h ▸ ha1), hy12',
        fun h => hy1o.2.2.2.2 (h ▸ hb2), hyne⟩,
      ⟨fun h => hy1'o.2.2.2.2 (h ▸ hb1), fun h => hAB_disj a1 ha1 (h ▸ hb1),
        fun h => hy2'o.2.2.2.2 (h ▸ hb1), hbne, fun h => hy2o.2.2.2.2 (h ▸ hb1)⟩,
      ⟨G.ne_of_adj ha1y1'.symm, hy1'2', fun h => hy1'o.2.2.2.2 (h ▸ hb2), hy1'2⟩,
      ⟨G.ne_of_adj ha1y2', fun h => hAB_disj a1 ha1 (h ▸ hb2),
        fun h => hy2o.2.2.2.1 (h ▸ ha1)⟩,
      ⟨fun h => hy2'o.2.2.2.2 (h ▸ hb2), hy2'e.1⟩, fun h => hy2o.2.2.2.2 (h ▸ hb2)⟩
  · have ha2_indep : ∀ a' ∈ A, ¬ G.Adj a2 a' := fun a' ha' h => ha2_nbrA ⟨a', ha', h⟩
    have hNstarA_ge2 : 2 ≤ (NstarA a2).card := by
      have h1 := hNstarA_card_ge a2 ha2 ha2_ne
      have hzero : ((G.neighborFinset a2).filter (fun z => z ∈ A)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hzA
        exact ha2_indep z hzA ((G.mem_neighborFinset a2 z).mp hz)
      omega
    have hpair_c4 : ∀ x1 ∈ NstarA a2, ∀ x2 ∈ NstarA a2, x1 ≠ x2 →
        ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
        (¬ ∃ y ∈ NstarB b1, G.Adj x1 y) → (¬ ∃ y ∈ NstarB b2, G.Adj x1 y) →
        (¬ ∃ y ∈ NstarB b1, G.Adj x2 y) → (¬ ∃ y ∈ NstarB b2, G.Adj x2 y) →
        (∀ b' ∈ B, ¬ G.Adj b' b1) → (∀ b' ∈ B, ¬ G.Adj b' b2) → False := by
      intro x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne hn11 hn12 hn21 hn22 hbi1 hbi2
      have hd3 : ∀ x ∈ NstarA a2, ∀ b ∈ B, (¬ ∃ y ∈ NstarB b, G.Adj x y) →
          (∀ b' ∈ B, ¬ G.Adj b' b) →
          ∃ w y, w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧ y ∈ NstarB b ∧ G.Adj x w ∧ G.Adj w y := by
        intro x hx b hb hno hbi
        rcases hshort x hx b hb with h | ⟨b', hb', hbb', _⟩ | h
        · exact absurd h hno
        · exact absurd hbb' (hbi b' hb')
        · exact h
      obtain ⟨w11, y11, hw11u, hw11v, hw11A, hw11B, hy11, hxw11, hwy11⟩ := hd3 x1 hx1 b1 hb1 hn11 hbi1
      obtain ⟨w12, y12, hw12u, hw12v, hw12A, hw12B, hy12, hxw12, hwy12⟩ := hd3 x1 hx1 b2 hb2 hn12 hbi2
      obtain ⟨w21, y21, hw21u, hw21v, hw21A, hw21B, hy21, hxw21, hwy21⟩ := hd3 x2 hx2 b1 hb1 hn21 hbi1
      obtain ⟨w22, y22, hw22u, hw22v, hw22A, hw22B, hy22, hxw22, hwy22⟩ := hd3 x2 hx2 b2 hb2 hn22 hbi2
      have hy1_eq : y11 = y21 := hfun_y x1 hx1 x2 hx2 hxne b1 hb1 hn11 hn21
        w11 y11 w21 y21 hw11A hw11B hw21A hw21B hy11 hy21 hxw11 hwy11 hxw21 hwy21
      have hy2_eq : y12 = y22 := hfun_y x1 hx1 x2 hx2 hxne b2 hb2 hn12 hn22
        w12 y12 w22 y22 hw12A hw12B hw22A hw22B hy12 hy22 hxw12 hwy12 hxw22 hwy22
      have hw1_eq : w11 = w12 := hfun_w x1 hx1 b1 hb1 b2 hb2 hbne hn11 hn12
        w11 y11 w12 y12 hw11v hw11B hw12v hw12B hy11 hy12 hxw11 hwy11 hxw12 hwy12
      have hw2_eq : w21 = w22 := hfun_w x2 hx2 b1 hb1 b2 hb2 hbne hn21 hn22
        w21 y21 w22 y22 hw21v hw21B hw22v hw22B hy21 hy22 hxw21 hwy21 hxw22 hwy22
      have hx1o := hNstarA_out a2 ha2 x1 hx1
      have hx2o := hNstarA_out a2 ha2 x2 hx2
      have hw_ne : w11 ≠ w21 := fun h =>
        hxne (common_eq hc4 (show a2 ≠ w11 from fun h' => hw11A (h' ▸ ha2)) hx1o.1 hxw11 hx2o.1 (h.symm ▸ hxw21))
      have hy_ne : y11 ≠ y12 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y11 hy11 (h ▸ hy12)
      have hwy21' : G.Adj w21 y11 := hy1_eq ▸ hwy21
      have hwy22' : G.Adj w21 y12 := by rw [hw2_eq, hy2_eq]; exact hwy22
      have hwy12' : G.Adj w11 y12 := hw1_eq ▸ hwy12
      rcases hc4 w11 y11 w21 y12 hwy11 hwy21'.symm hwy22' hwy12'.symm with h | h
      · exact hw_ne h
      · exact hy_ne h
    by_cases hB_edge : ∃ b1 ∈ B, ∃ b2 ∈ B, G.Adj b1 b2
    · obtain ⟨b1, hb1, b2, hb2, hb12⟩ := hB_edge
      have hb12_ne : b1 ≠ b2 := G.ne_of_adj hb12
      have hno_d3out : ∀ x ∈ NstarA a2, ∀ c1 ∈ B, ∀ c2 ∈ B, G.Adj c1 c2 →
          ¬ ∃ w y, w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧ y ∈ NstarB c1 ∧ G.Adj x w ∧ G.Adj w y := by
        intro x hx c1 hc1 c2 hc2 hc12 ⟨w, y, hwu, hwv, hwA, hwB, hy, hxw, hwy⟩
        have hxo := hNstarA_out a2 ha2 x hx
        have hyo := hNstarB_out c1 hc1 y hy
        have hma2 := hmemA a2 ha2
        have hmc1 := hmemB c1 hc1
        have hmc2 := hmemB c2 hc2
        apply hno8 u a2 x w y c1 c2 v
          hma2.1 hxo.1 hxw hwy hyo.1.symm hc12 hmc2.1.symm huv.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        refine ⟨⟨hma2.2.2.symm, hxo.2.1.symm, hwu.symm, hyo.2.1.symm, hmc1.2.1.symm, hmc2.2.1.symm, huv_ne⟩,
          ⟨fun h => hxo.2.2.2.1 (h ▸ ha2), fun h => hwA (h ▸ ha2), fun h => hyo.2.2.2.1 (h ▸ ha2),
            fun h => hAB_disj a2 ha2 (h ▸ hc1), fun h => hAB_disj a2 ha2 (h ▸ hc2), hma2.2.1⟩,
          ⟨G.ne_of_adj hxw, fun h => hx_not_NstarB x hx c1 hc1 (h ▸ hy),
            fun h => hxo.2.2.2.2 (h ▸ hc1), fun h => hxo.2.2.2.2 (h ▸ hc2), hxo.2.2.1⟩,
          ⟨G.ne_of_adj hwy, fun h => hwB (h ▸ hc1), fun h => hwB (h ▸ hc2), hwv⟩,
          ⟨fun h => hyo.2.2.2.2 (h ▸ hc1), fun h => hyo.2.2.2.2 (h ▸ hc2), hyo.2.2.1⟩,
          ⟨G.ne_of_adj hc12, hmc1.2.2⟩, hmc2.2.2⟩
      have hhit : ∀ x ∈ NstarA a2, (∃ y ∈ NstarB b1, G.Adj x y) ∨ (∃ y ∈ NstarB b2, G.Adj x y) := by
        intro x hx
        rcases hshort x hx b1 hb1 with h | ⟨b', hb', hb'1, y', hy', hxy'⟩ | h
        · exact Or.inl h
        · have hb'eq : b' = b2 :=
            common_eq hc4 (hmemB b1 hb1).2.2.symm (hmemB b' hb').1 hb'1 (hmemB b2 hb2).1 hb12.symm
          exact Or.inr ⟨y', hb'eq ▸ hy', hxy'⟩
        · exact absurd h (hno_d3out x hx b1 hb1 b2 hb2 hb12)
      have hall_one : (∀ x ∈ NstarA a2, ∃ y ∈ NstarB b1, G.Adj x y) ∨
          (∀ x ∈ NstarA a2, ∃ y ∈ NstarB b2, G.Adj x y) := by
        by_cases h1 : ∀ x ∈ NstarA a2, ∃ y ∈ NstarB b1, G.Adj x y
        · exact Or.inl h1
        · push Not at h1
          obtain ⟨x0, hx0, hno1⟩ := h1
          have hx0_2 : ∃ y ∈ NstarB b2, G.Adj x0 y :=
            (hhit x0 hx0).resolve_left (fun ⟨y, hy, hxy⟩ => hno1 y hy hxy)
          right
          intro x hx
          by_cases hxx0 : x = x0
          · exact hxx0 ▸ hx0_2
          · rcases hhit x hx with hx1 | hx2
            · exact absurd hx0_2 (hsame_funnel x hx x0 hx0 hxx0 b1 hb1 b2 hb2 hb12_ne hx1)
            · exact hx2
      have hgap4 : ∀ c1 ∈ B, ∀ c2 ∈ B, c1 ≠ c2 → G.Adj c1 c2 →
          (∀ x ∈ NstarA a2, ∃ y ∈ NstarB c1, G.Adj x y) → False := by
        intro c1 hc1 c2 hc2 hcne hc12 hallc1
        have hc2_ne_r : c2 ≠ r := hr_B2a ha2_indep c1 hc1 c2 hc2 hc12
        have hNc2_pos : 0 < (NstarB c2).card := by
          have h1 := hNstarB_card_ge c2 hc2 hc2_ne_r
          have h2 := hB_max1 c2 hc2
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hNc2_pos
        have hzo := hNstarB_out c2 hc2 z hz
        have hmc1 := hmemB c1 hc1
        have hmc2 := hmemB c2 hc2
        have hma2 := hmemA a2 ha2
        have hno_x_z : ∀ x ∈ NstarA a2, ¬ G.Adj x z := by
          intro x hx hxz
          obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by
            have h1 := hNstarA_ge2
            have hc := Finset.card_erase_add_one hx
            omega : 0 < ((NstarA a2).erase x).card)
          have hx2e := Finset.mem_erase.mp hx2
          exact hsame_funnel x hx x2 hx2e.2 hx2e.1.symm c2 hc2 c1 hc1 hcne.symm
            ⟨z, hz, hxz⟩ (hallc1 x2 hx2e.2)
        rcases hdiam a2 z with rfl | h1 | ⟨t, hat, htz⟩ | ⟨t1, t2, hat1, ht12, ht2z⟩
        · exact absurd ha2 hzo.2.2.2.1
        · exact absurd ⟨hzo.1, hzo.2.2.1, hzo.2.2.2.2⟩
            (hunbridged c2 hc2 z h1 hzo.2.1 hzo.2.2.2.1)
        · by_cases htu : t = u
          · exact absurd (Finset.mem_erase.mpr ⟨hzo.2.2.1, (G.mem_neighborFinset u z).mpr (htu ▸ htz)⟩) hzo.2.2.2.1
          · by_cases htA : t ∈ A
            · exact absurd hat (ha2_indep t htA)
            · have htN : t ∈ NstarA a2 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a2 t).mpr hat, htu, htA⟩
              exact hno_x_z t htN htz
        · by_cases ht1u : t1 = u
          · rw [ht1u] at ht12
            by_cases ht2v : t2 = v
            · exact absurd (Finset.mem_erase.mpr ⟨hzo.2.1, (G.mem_neighborFinset v z).mpr (ht2v ▸ ht2z)⟩) hzo.2.2.2.2
            · have ht2A : t2 ∈ A := Finset.mem_erase.mpr ⟨ht2v, (G.mem_neighborFinset u t2).mpr ht12⟩
              have ht2_ne_a2 : t2 ≠ a2 := fun h =>
                hunbridged c2 hc2 z (h ▸ ht2z) hzo.2.1 hzo.2.2.2.1 ⟨hzo.1, hzo.2.2.1, hzo.2.2.2.2⟩
              obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (NstarA a2).card)
              obtain ⟨y1, hy1, hxy1⟩ := hallc1 x1 hx1
              have hx1o := hNstarA_out a2 ha2 x1 hx1
              have hy1o := hNstarB_out c1 hc1 y1 hy1
              have hmt2 := hmemA t2 ht2A
              have hy1_ne_z : y1 ≠ z := fun h =>
                hNstarB_disj c1 hc1 c2 hc2 hcne y1 hy1 (h ▸ hz)
              have hx1_ne_z : x1 ≠ z := fun h =>
                hunbridged c2 hc2 x1 hx1o.1 hx1o.2.1 hx1o.2.2.2.1 ⟨h ▸ hzo.1, hx1o.2.2.1, hx1o.2.2.2.2⟩
              apply hno8 u t2 z c2 c1 y1 x1 a2
                hmt2.1 ht2z hzo.1.symm hc12.symm hy1o.1 hxy1.symm hx1o.1.symm hma2.1.symm
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨hmt2.2.2.symm, hzo.2.1.symm, hmc2.2.1.symm, hmc1.2.1.symm, hy1o.2.1.symm,
                  hx1o.2.1.symm, hma2.2.2.symm⟩,
                ⟨G.ne_of_adj ht2z, fun h => hAB_disj t2 ht2A (h ▸ hc2), fun h => hAB_disj t2 ht2A (h ▸ hc1),
                  fun h => hy1o.2.2.2.1 (h ▸ ht2A), fun h => hx1o.2.2.2.1 (h ▸ ht2A), ht2_ne_a2⟩,
                ⟨fun h => hzo.2.2.2.2 (h ▸ hc2), fun h => hzo.2.2.2.2 (h ▸ hc1), hy1_ne_z.symm,
                  hx1_ne_z.symm, fun h => hzo.2.2.2.1 (h ▸ ha2)⟩,
                ⟨hcne.symm, fun h => hy1o.2.2.2.2 (h ▸ hc2), fun h => hx1o.2.2.2.2 (h ▸ hc2),
                  fun h => hAB_disj a2 ha2 (h ▸ hc2)⟩,
                ⟨fun h => hy1o.2.2.2.2 (h ▸ hc1), fun h => hx1o.2.2.2.2 (h ▸ hc1), fun h => hAB_disj a2 ha2 (h ▸ hc1)⟩,
                ⟨(G.ne_of_adj hxy1).symm, fun h => hy1o.2.2.2.1 (h ▸ ha2)⟩,
                fun h => hx1o.2.2.2.1 (h ▸ ha2)⟩
          · have ht1A : t1 ∉ A := fun h => ha2_indep t1 h hat1
            have ht1N : t1 ∈ NstarA a2 :=
              Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a2 t1).mpr hat1, ht1u, ht1A⟩
            have ht1o := hNstarA_out a2 ha2 t1 ht1N
            obtain ⟨x2, hx2'⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem ht1N]; omega : 0 < ((NstarA a2).erase t1).card)
            have hx2e := Finset.mem_erase.mp hx2'
            obtain ⟨y2, hy2, hxy2⟩ := hallc1 x2 hx2e.2
            have hx2o := hNstarA_out a2 ha2 x2 hx2e.2
            have hy2o := hNstarB_out c1 hc1 y2 hy2
            have ht2_ne_x2 : t2 ≠ x2 := fun h => hno_x_z x2 hx2e.2 (h ▸ ht2z)
            have ht2_ne_y2 : t2 ≠ y2 := fun h => by
              rcases hc4 c1 y2 z c2 hy2o.1 (h ▸ ht2z) hzo.1.symm hc12.symm with h' | h'
              · exact hzo.2.2.2.2 (h' ▸ hc1)
              · exact hy2o.2.2.2.2 (h' ▸ hc2)
            have ht2_ne_z : t2 ≠ z := G.ne_of_adj ht2z
            have ht2_ne_c2 : t2 ≠ c2 := fun h =>
              hunbridged c2 hc2 t1 ht1o.1 ht1o.2.1 ht1o.2.2.2.1 ⟨(h ▸ ht12).symm, ht1o.2.2.1, ht1o.2.2.2.2⟩
            have ht2_ne_c1 : t2 ≠ c1 := fun h =>
              hunbridged c1 hc1 t1 ht1o.1 ht1o.2.1 ht1o.2.2.2.1 ⟨(h ▸ ht12).symm, ht1o.2.2.1, ht1o.2.2.2.2⟩
            have hy2_ne_z : y2 ≠ z := fun h =>
              hNstarB_disj c1 hc1 c2 hc2 hcne y2 hy2 (h ▸ hz)
            have ht1_ne_z : t1 ≠ z := fun h =>
              hunbridged c2 hc2 t1 ht1o.1 ht1o.2.1 ht1o.2.2.2.1 ⟨h ▸ hzo.1, ht1o.2.2.1, ht1o.2.2.2.2⟩
            have hx2_ne_z : x2 ≠ z := fun h =>
              hunbridged c2 hc2 x2 hx2o.1 hx2o.2.1 hx2o.2.2.2.1 ⟨h ▸ hzo.1, hx2o.2.2.1, hx2o.2.2.2.2⟩
            have ht2_ne_a2 : t2 ≠ a2 := fun h =>
              hunbridged c2 hc2 z (h ▸ ht2z) hzo.2.1 hzo.2.2.2.1 ⟨hzo.1, hzo.2.2.1, hzo.2.2.2.2⟩
            apply hno8 a2 t1 t2 z c2 c1 y2 x2
              ht1o.1 ht12 ht2z hzo.1.symm hc12.symm hy2o.1 hxy2.symm hx2o.1.symm
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              not_false_eq_true, and_true]
            refine ⟨⟨fun h => ht1o.2.2.2.1 (h ▸ ha2), ht2_ne_a2.symm, fun h => hzo.2.2.2.1 (h ▸ ha2),
                fun h => hAB_disj a2 ha2 (h ▸ hc2), fun h => hAB_disj a2 ha2 (h ▸ hc1),
                fun h => hy2o.2.2.2.1 (h ▸ ha2), fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩,
              ⟨G.ne_of_adj ht12, ht1_ne_z, fun h => ht1o.2.2.2.2 (h ▸ hc2),
                fun h => ht1o.2.2.2.2 (h ▸ hc1), fun h => hx_not_NstarB t1 ht1N c1 hc1 (h ▸ hy2),
                hx2e.1.symm⟩,
              ⟨ht2_ne_z, ht2_ne_c2, ht2_ne_c1, ht2_ne_y2, ht2_ne_x2⟩,
              ⟨fun h => hzo.2.2.2.2 (h ▸ hc2), fun h => hzo.2.2.2.2 (h ▸ hc1),
                hy2_ne_z.symm, hx2_ne_z.symm⟩,
              ⟨hcne.symm, fun h => hy2o.2.2.2.2 (h ▸ hc2), fun h => hx2o.2.2.2.2 (h ▸ hc2)⟩,
              ⟨fun h => hy2o.2.2.2.2 (h ▸ hc1), fun h => hx2o.2.2.2.2 (h ▸ hc1)⟩,
              (G.ne_of_adj hxy2).symm⟩
      rcases hall_one with h1 | h2
      · exact hgap4 b1 hb1 b2 hb2 hb12_ne hb12 h1
      · exact hgap4 b2 hb2 b1 hb1 hb12_ne.symm hb12.symm h2
    · push Not at hB_edge
      have hB_indep : ∀ b1 ∈ B, ∀ b2 ∈ B, ¬ G.Adj b1 b2 := fun b1 hb1 b2 hb2 h => hB_edge b1 hb1 b2 hb2 h
      let R : V → V → Prop := fun x b => ∃ y ∈ NstarB b, G.Adj x y
      have hd3 : ∀ x ∈ NstarA a2, ∀ b ∈ B, ¬ R x b →
          ∃ w y, w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧ y ∈ NstarB b ∧ G.Adj x w ∧ G.Adj w y := by
        intro x hx b hb hno
        rcases hshort x hx b hb with h | ⟨b', hb', hbb', _⟩ | h
        · exact absurd h hno
        · exact absurd hbb' (hB_indep b' hb' b hb)
        · exact h
      have hres1 : ∀ x1 ∈ NstarA a2, ∀ x2 ∈ NstarA a2, x1 ≠ x2 →
          ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → ¬ R x2 b1 → ¬ R x2 b2 → ¬ R x1 b2 → False := by
        intro x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne h21 h22 h12
        by_cases h11 : R x1 b1
        · obtain ⟨z1, hz1, hx1z1⟩ := h11
          obtain ⟨w1, y2', hw1u, hw1v, hw1A, hw1B, hy2', hxw1, hwy2'⟩ := hd3 x1 hx1 b2 hb2 h12
          obtain ⟨w, y1, hwu, hwv, hwA, hwB, hy1, hxw, hwy1⟩ := hd3 x2 hx2 b1 hb1 h21
          obtain ⟨w', y2, hw'u, hw'v, hw'A, hw'B, hy2, hxw', hwy2⟩ := hd3 x2 hx2 b2 hb2 h22
          have hw'eq : w' = w := hfun_w x2 hx2 b2 hb2 b1 hb1 hbne.symm h22 h21 w' y2 w y1
            hw'v hw'B hwv hwB hy2 hy1 hxw' hwy2 hxw hwy1
          rw [hw'eq] at hxw' hwy2
          have hy2eq : y2' = y2 := hfun_y x1 hx1 x2 hx2 hxne b2 hb2 h12 h22 w1 y2' w y2
            hw1A hw1B hwA hwB hy2' hy2 hxw1 hwy2' hxw hwy2
          rw [hy2eq] at hy2' hwy2'
          have hx1o := hNstarA_out a2 ha2 x1 hx1
          have hx2o := hNstarA_out a2 ha2 x2 hx2
          have hz1o := hNstarB_out b1 hb1 z1 hz1
          have hy1o := hNstarB_out b1 hb1 y1 hy1
          have hy2o := hNstarB_out b2 hb2 y2 hy2
          have hma2 := hmemA a2 ha2
          have hmb1 := hmemB b1 hb1
          have hmb2 := hmemB b2 hb2
          have hw_ne : w1 ≠ w := fun h =>
            hxne (common_eq hc4 (show a2 ≠ w1 from fun h' => hw1A (h' ▸ ha2)) hx1o.1 hxw1 hx2o.1 (h.symm ▸ hxw))
          have hy_ne : y1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hy2)
          have hz1_ne_y1 : z1 ≠ y1 := by
            intro h; subst h
            have hx1y2 : x1 ≠ y2 := fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2)
            have hwy1' : w ≠ z1 := G.ne_of_adj hwy1
            apply hno8 u a2 x1 z1 w y2 b2 v
              hma2.1 hx1o.1 hx1z1 hwy1.symm hwy2 hy2o.1.symm hmb2.1.symm huv.symm
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              not_false_eq_true, and_true]
            refine ⟨⟨hma2.2.2.symm, hx1o.2.1.symm, hz1o.2.1.symm, hwu.symm, hy2o.2.1.symm, hmb2.2.1.symm, huv_ne⟩,
              ⟨fun h => hx1o.2.2.2.1 (h ▸ ha2), fun h => hz1o.2.2.2.1 (h ▸ ha2), fun h => hwA (h ▸ ha2),
                fun h => hy2o.2.2.2.1 (h ▸ ha2), fun h => hAB_disj a2 ha2 (h ▸ hb2), hma2.2.1⟩,
              ⟨G.ne_of_adj hx1z1, fun h => h12 ⟨y2, hy2, h ▸ hwy2⟩, hx1y2,
                fun h => hx1o.2.2.2.2 (h ▸ hb2), hx1o.2.2.1⟩,
              ⟨hwy1'.symm, hy_ne, fun h => hz1o.2.2.2.2 (h ▸ hb2), hz1o.2.2.1⟩,
              ⟨G.ne_of_adj hwy2, fun h => hwB (h ▸ hb2), hwv⟩,
              ⟨fun h => hy2o.2.2.2.2 (h ▸ hb2), hy2o.2.2.1⟩, hmb2.2.2⟩
          have hz1_ne_w1 : z1 ≠ w1 := by
            intro h; subst h
            have hwz1 : z1 ≠ w := hw_ne
            have hx2z1 : x2 ≠ z1 := fun h => hx_not_NstarB x2 hx2 b1 hb1 (h ▸ hz1)
            apply hno8 u v b1 z1 y2 w x2 a2
              huv hmb1.1 hz1o.1 hwy2' hwy2.symm hxw.symm hx2o.1.symm hma2.1.symm
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              not_false_eq_true, and_true]
            refine ⟨⟨huv_ne, hmb1.2.1.symm, hz1o.2.1.symm, hy2o.2.1.symm, hwu.symm, hx2o.2.1.symm, hma2.2.2.symm⟩,
              ⟨hmb1.2.2.symm, hz1o.2.2.1.symm, hy2o.2.2.1.symm, hwv.symm, hx2o.2.2.1.symm, hma2.2.1.symm⟩,
              ⟨fun h => hz1o.2.2.2.2 (h ▸ hb1), fun h => hy2o.2.2.2.2 (h ▸ hb1), fun h => hwB (h ▸ hb1),
                fun h => hx2o.2.2.2.2 (h ▸ hb1), fun h => hAB_disj a2 ha2 (h ▸ hb1)⟩,
              ⟨G.ne_of_adj hwy2', hwz1, hx2z1.symm, fun h => hz1o.2.2.2.1 (h ▸ ha2)⟩,
              ⟨(G.ne_of_adj hwy2).symm, fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2),
                fun h => hy2o.2.2.2.1 (h ▸ ha2)⟩,
              ⟨(G.ne_of_adj hxw).symm, fun h => hwA (h ▸ ha2)⟩, fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩
          have hz1_ne_w : z1 ≠ w := fun h => h21 ⟨z1, hz1, h ▸ hxw⟩
          have hz1_ne_y2 : z1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne z1 hz1 (h ▸ hy2)
          have hw_ne_x1 : w ≠ x1 := fun h => h12 ⟨y2, hy2, h ▸ hwy2⟩
          have hw1_ne_x2 : w1 ≠ x2 := fun h => h22 ⟨y2, hy2, h ▸ hwy2'⟩
          by_cases hb2r : b2 = r
          · have hx2_ne_r : x2 ≠ r := fun h => hx2o.2.2.2.2 (h ▸ hb2r ▸ hb2)
            have ha2_ne_w : a2 ≠ w := fun h => hwA (h ▸ ha2)
            have ha2_mem_x2 : a2 ∈ G.neighborFinset x2 := (G.mem_neighborFinset x2 a2).mpr hx2o.1.symm
            have hw_mem_x2 : w ∈ G.neighborFinset x2 := (G.mem_neighborFinset x2 w).mpr hxw
            have hcard_x2 : 1 ≤ (((G.neighborFinset x2).erase a2).erase w).card := by
              have h3 := hdeg x2 hx2_ne_r
              rw [← G.card_neighborFinset_eq_degree] at h3
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha2_ne_w.symm, hw_mem_x2⟩),
                  Finset.card_erase_of_mem ha2_mem_x2]
              omega
            obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp hcard_x2
            have ht1 := Finset.mem_erase.mp ht_mem
            have ht2 := Finset.mem_erase.mp ht1.2
            have htw : t ≠ w := ht1.1
            have hta2 : t ≠ a2 := ht2.1
            have hx2t : G.Adj x2 t := (G.mem_neighborFinset x2 t).mp ht2.2
            have hsub_r : ({v, y2} : Finset V) ⊆ G.neighborFinset b2 := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rw [G.mem_neighborFinset]
              rcases hq with rfl | rfl
              · exact hmb2.1.symm
              · exact hy2o.1
            have hcard_r : (G.neighborFinset b2).card ≤ ({v, y2} : Finset V).card := by
              rw [G.card_neighborFinset_eq_degree, hb2r, hr, Finset.card_pair hy2o.2.2.1.symm]
            have hNr_eq : G.neighborFinset b2 = {v, y2} :=
              (Finset.eq_of_subset_of_card_le hsub_r hcard_r).symm
            have hNr : ∀ q, G.Adj q b2 → q = v ∨ q = y2 := by
              intro q hq
              have hqm : q ∈ ({v, y2} : Finset V) := by
                rw [← hNr_eq, G.mem_neighborFinset]
                exact hq.symm
              simpa using hqm
            have htu : t ≠ u := fun h => hx_no_u x2 hx2 (h ▸ hx2t)
            have htv : t ≠ v := fun h => hx_no_v x2 hx2 (h ▸ hx2t)
            have htB : t ∉ B := fun h => hx_no_B x2 hx2 t h hx2t
            have hty2 : t ≠ y2 := fun h => h22 ⟨y2, hy2, h ▸ hx2t⟩
            have htb2 : ¬ G.Adj t b2 := fun h => by
              rcases hNr t h with h' | h'
              · exact htv h'
              · exact hty2 h'
            have htb2_ne : t ≠ b2 := fun h => htB (h ▸ hb2)
            rcases hdiam t b2 with h | h | ⟨s, hts, hsb2⟩ | ⟨q, s, htq, hqs, hsb2⟩
            · exact absurd h htb2_ne
            · exact absurd h htb2
            · rcases hNr s hsb2 with hsv | hsy2
              · rw [hsv] at hts
                exact absurd (Finset.mem_erase.mpr ⟨htu, (G.mem_neighborFinset v t).mpr hts.symm⟩) htB
              · rw [hsy2] at hts
                exact htw (common_eq hc4 (show x2 ≠ y2 from fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2))
                  hx2t hts hxw hwy2)
            · rcases hNr s hsb2 with hsv | hsy2
              · rw [hsv] at hqs
                have hqu : q ≠ u := fun h => by
                  have htA : t ∈ A := Finset.mem_erase.mpr ⟨htv, (G.mem_neighborFinset u t).mpr (h ▸ htq).symm⟩
                  exact hta2 (hx_no_otherA x2 hx2 t htA hx2t)
                have hqB : q ∈ B := Finset.mem_erase.mpr ⟨hqu, (G.mem_neighborFinset v q).mpr hqs.symm⟩
                by_cases hqb1 : q = b1
                · have htq' : G.Adj t b1 := hqb1 ▸ htq
                  have htx1 : t ≠ x1 := fun h => hx_no_B x1 hx1 b1 hb1 (h ▸ htq')
                  have htz1 : t ≠ z1 := fun h => h21 ⟨z1, hz1, h ▸ hx2t⟩
                  have htw1 : t ≠ w1 := fun h => by
                    rw [h] at hx2t
                    exact hw_ne (common_eq hc4
                      (show x2 ≠ y2 from fun h' => hx_not_NstarB x2 hx2 b2 hb2 (h' ▸ hy2))
                      hx2t hwy2' hxw hwy2)
                  have hb1_x1 : b1 ≠ x1 := fun h => hx1o.2.2.2.2 (h ▸ hb1)
                  have hw1y2 : w1 ≠ y2 := G.ne_of_adj hwy2'
                  have hx1w : x1 ≠ w := hw_ne_x1.symm
                  have hx2w1 : x2 ≠ w1 := hw1_ne_x2.symm
                  apply hno8 x1 z1 b1 t x2 w y2 w1
                    hx1z1 hz1o.1.symm htq'.symm hx2t.symm hxw hwy2 hwy2'.symm hxw1.symm
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                    not_false_eq_true, and_true]
                  refine ⟨⟨G.ne_of_adj hx1z1, hb1_x1.symm, htx1.symm, hxne, hx1w,
                      fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2), G.ne_of_adj hxw1⟩,
                    ⟨fun h => hz1o.2.2.2.2 (h ▸ hb1), htz1.symm, fun h => hx_not_NstarB x2 hx2 b1 hb1 (h ▸ hz1),
                      hz1_ne_w, hz1_ne_y2, hz1_ne_w1⟩,
                    ⟨(G.ne_of_adj htq').symm, fun h => hx2o.2.2.2.2 (h ▸ hb1),
                      fun h => hwB (h ▸ hb1), fun h => hy2o.2.2.2.2 (h ▸ hb1),
                      fun h => hw1B (h ▸ hb1)⟩,
                    ⟨G.ne_of_adj hx2t.symm, htw, hty2, htw1⟩,
                    ⟨G.ne_of_adj hxw, fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2), hx2w1⟩,
                    ⟨G.ne_of_adj hwy2, hw_ne.symm⟩, hw1y2.symm⟩
                · have htN : t ∈ NstarB q := Finset.mem_filter.mpr
                    ⟨(G.mem_neighborFinset q t).mpr htq.symm, htv, htB⟩
                  exact hsame_funnel x1 hx1 x2 hx2 hxne b1 hb1 q hqB (Ne.symm hqb1)
                    ⟨z1, hz1, hx1z1⟩ ⟨t, htN, hx2t⟩
              · rw [hsy2] at hqs
                have hqb2 : q ≠ b2 := fun h => htb2 (h ▸ htq)
                have hqv : q ≠ v := fun h => hy2o.2.2.2.2 (Finset.mem_erase.mpr
                  ⟨hy2o.2.1, (G.mem_neighborFinset v y2).mpr (h ▸ hqs)⟩)
                have hqu : q ≠ u := fun h => hy2o.2.2.2.1 (Finset.mem_erase.mpr
                  ⟨hy2o.2.2.1, (G.mem_neighborFinset u y2).mpr (h ▸ hqs)⟩)
                have hqa2 : q ≠ a2 := fun h =>
                  hunbridged b2 hb2 y2 (h ▸ hqs) hy2o.2.1 hy2o.2.2.2.1 ⟨hy2o.1, hy2o.2.2.1, hy2o.2.2.2.2⟩
                have hqx2 : q ≠ x2 := fun h => h22 ⟨y2, hy2, h ▸ hqs⟩
                apply hno8 u v b2 y2 q t x2 a2
                  huv hmb2.1 hy2o.1 hqs.symm htq.symm hx2t.symm hx2o.1.symm hma2.1.symm
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨huv_ne, hmb2.2.1.symm, hy2o.2.1.symm, hqu.symm, htu.symm,
                    hx2o.2.1.symm, hma2.2.2.symm⟩,
                  ⟨hmb2.2.2.symm, hy2o.2.2.1.symm, hqv.symm, htv.symm, hx2o.2.2.1.symm, hma2.2.1.symm⟩,
                  ⟨fun h => hy2o.2.2.2.2 (h ▸ hb2), hqb2.symm, htb2_ne.symm, fun h => hx2o.2.2.2.2 (h ▸ hb2),
                    fun h => hAB_disj a2 ha2 (h ▸ hb2)⟩,
                  ⟨(G.ne_of_adj hqs).symm, hty2.symm, fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2),
                    fun h => hy2o.2.2.2.1 (h ▸ ha2)⟩,
                  ⟨G.ne_of_adj htq.symm, hqx2, hqa2⟩,
                  ⟨G.ne_of_adj hx2t.symm, hta2⟩, fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩
          · have hNb2_ge2 : 2 ≤ (NstarB b2).card := by
              have h1 := hNstarB_card_ge b2 hb2 hb2r
              have hzero : ((G.neighborFinset b2).filter (fun z => z ∈ B)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro z hz hzB
                exact hB_indep b2 hb2 z hzB ((G.mem_neighborFinset b2 z).mp hz)
              omega
            obtain ⟨y2'', hy2''_mem⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy2]; omega : 0 < ((NstarB b2).erase y2).card)
            have hy2''e := Finset.mem_erase.mp hy2''_mem
            have hy2''o := hNstarB_out b2 hb2 y2'' hy2''e.2
            have hx2_nadj_y2'' : ¬ G.Adj x2 y2'' := fun h => h22 ⟨y2'', hy2''e.2, h⟩
            have hx1_nadj_y2'' : ¬ G.Adj x1 y2'' := fun h => h12 ⟨y2'', hy2''e.2, h⟩
            have hy2''_ne_x2 : x2 ≠ y2'' := fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2''e.2)
            have hy2''_ne_x1 : x1 ≠ y2'' := fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2''e.2)
            have hy2''_ne_w : w ≠ y2'' := fun h => hx2_nadj_y2'' (h ▸ hxw)
            have hy2''_ne_w1 : w1 ≠ y2'' := fun h => hx1_nadj_y2'' (h ▸ hxw1)
            rcases hdiam x2 y2'' with h | h | ⟨t, hx2t, hty2''⟩ | ⟨t, s, hx2t, hts, hsy2''⟩
            · exact absurd h hy2''_ne_x2
            · exact absurd h hx2_nadj_y2''
            · have hta2 : t ≠ a2 := fun h =>
                hunbridged b2 hb2 y2'' (h ▸ hty2'') hy2''o.2.1 hy2''o.2.2.2.1 ⟨hy2''o.1, hy2''o.2.2.1, hy2''o.2.2.2.2⟩
              have htx1 : t ≠ x1 := fun h => hx1_nadj_y2'' (h ▸ hty2'')
              have htw1 : t ≠ w1 := fun h => by
                rcases hc4 a2 x1 w1 x2 hx1o.1 hxw1 (h ▸ hx2t).symm hx2o.1.symm with h' | h'
                · exact hw1A (h'.symm ▸ ha2)
                · exact hxne h'
              have hty2 : t ≠ y2 := fun h => h22 ⟨y2, hy2, h ▸ hx2t⟩
              have htb2 : t ≠ b2 := fun h => hx_no_B x2 hx2 b2 hb2 (h ▸ hx2t)
              have hw1x2 : w1 ≠ x2 := hw1_ne_x2
              apply hno8 a2 x1 w1 y2 b2 y2'' t x2
                hx1o.1 hxw1 hwy2' hy2o.1.symm hy2''o.1 hty2''.symm hx2t.symm hx2o.1.symm
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨fun h => hx1o.2.2.2.1 (h ▸ ha2), fun h => hw1A (h ▸ ha2), fun h => hy2o.2.2.2.1 (h ▸ ha2),
                  fun h => hAB_disj a2 ha2 (h ▸ hb2), fun h => hy2''o.2.2.2.1 (h ▸ ha2), hta2.symm,
                  fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩,
                ⟨G.ne_of_adj hxw1, fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2),
                  fun h => hx1o.2.2.2.2 (h ▸ hb2), hy2''_ne_x1, htx1.symm, hxne⟩,
                ⟨G.ne_of_adj hwy2', fun h => hw1B (h ▸ hb2), hy2''_ne_w1, htw1.symm, hw1x2⟩,
                ⟨fun h => hy2o.2.2.2.2 (h ▸ hb2), hy2''e.1.symm, hty2.symm, fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2)⟩,
                ⟨fun h => hy2''o.2.2.2.2 (h ▸ hb2), htb2.symm, fun h => hx2o.2.2.2.2 (h ▸ hb2)⟩,
                ⟨(G.ne_of_adj hty2'').symm, hy2''_ne_x2.symm⟩, G.ne_of_adj hx2t.symm⟩
            · by_cases hta2 : t = a2
              · rw [hta2] at hts
                have hsu : s ≠ u := fun h => hy2''o.2.2.2.1 (Finset.mem_erase.mpr
                  ⟨hy2''o.2.2.1, (G.mem_neighborFinset u y2'').mpr (h ▸ hsy2'')⟩)
                have hsA : s ∉ A := fun h => ha2_indep s h hts
                have hsN : s ∈ NstarA a2 := Finset.mem_filter.mpr
                  ⟨(G.mem_neighborFinset a2 s).mpr hts, hsu, hsA⟩
                have hsx1 : s ≠ x1 := fun h => hx1_nadj_y2'' (h ▸ hsy2'')
                exact hsame_funnel x1 hx1 s hsN hsx1.symm b1 hb1 b2 hb2 hbne
                  ⟨z1, hz1, hx1z1⟩ ⟨y2'', hy2''e.2, hsy2''⟩
              · by_cases htx1 : t = x1
                · rw [htx1] at hts
                  have hsu : s ≠ u := fun h => hy2''o.2.2.2.1 (Finset.mem_erase.mpr
                    ⟨hy2''o.2.2.1, (G.mem_neighborFinset u y2'').mpr (h ▸ hsy2'')⟩)
                  have hsa2 : s ≠ a2 := fun h =>
                    hunbridged b2 hb2 y2'' (h ▸ hsy2'') hy2''o.2.1 hy2''o.2.2.2.1 ⟨hy2''o.1, hy2''o.2.2.1, hy2''o.2.2.2.2⟩
                  have hsx2 : s ≠ x2 := fun h => hx2_nadj_y2'' (h ▸ hsy2'')
                  have hsb2 : s ≠ b2 := fun h => hx_no_B x1 hx1 b2 hb2 (h ▸ hts)
                  have hsv : s ≠ v := fun h => hx_no_v x1 hx1 (h ▸ hts)
                  have hx1t' : G.Adj x2 x1 := htx1 ▸ hx2t
                  apply hno8 u a2 x2 x1 s y2'' b2 v
                    hma2.1 hx2o.1 hx1t' hts hsy2'' hy2''o.1.symm hmb2.1.symm huv.symm
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                    not_false_eq_true, and_true]
                  refine ⟨⟨hma2.2.2.symm, hx2o.2.1.symm, hx1o.2.1.symm, hsu.symm, hy2''o.2.1.symm,
                      hmb2.2.1.symm, huv_ne⟩,
                    ⟨fun h => hx2o.2.2.2.1 (h ▸ ha2), fun h => hx1o.2.2.2.1 (h ▸ ha2), hsa2.symm,
                      fun h => hy2''o.2.2.2.1 (h ▸ ha2), fun h => hAB_disj a2 ha2 (h ▸ hb2), hma2.2.1⟩,
                    ⟨hxne.symm, hsx2.symm, hy2''_ne_x2,
                      fun h => hx2o.2.2.2.2 (h ▸ hb2), hx2o.2.2.1⟩,
                    ⟨G.ne_of_adj hts, hy2''_ne_x1, fun h => hx1o.2.2.2.2 (h ▸ hb2), hx1o.2.2.1⟩,
                    ⟨G.ne_of_adj hsy2'', hsb2, hsv⟩,
                    ⟨fun h => hy2''o.2.2.2.2 (h ▸ hb2), hy2''o.2.2.1⟩, hmb2.2.2⟩
                · by_cases htw : t = w
                  · rw [htw] at hts hx2t
                    have hsu : s ≠ u := fun h => hy2''o.2.2.2.1 (Finset.mem_erase.mpr
                      ⟨hy2''o.2.2.1, (G.mem_neighborFinset u y2'').mpr (h ▸ hsy2'')⟩)
                    have hsa2 : s ≠ a2 := fun h =>
                      hunbridged b2 hb2 y2'' (h ▸ hsy2'') hy2''o.2.1 hy2''o.2.2.2.1 ⟨hy2''o.1, hy2''o.2.2.1, hy2''o.2.2.2.2⟩
                    have hsx2 : s ≠ x2 := fun h => hx2_nadj_y2'' (h ▸ hsy2'')
                    have hsb2 : s ≠ b2 := fun h => h22 ⟨w, Finset.mem_filter.mpr
                      ⟨(G.mem_neighborFinset b2 w).mpr (h ▸ hts).symm, hwv, hwB⟩, hx2t⟩
                    have hsv : s ≠ v := fun h => hy2''o.2.2.2.2 (Finset.mem_erase.mpr
                      ⟨hy2''o.2.1, (G.mem_neighborFinset v y2'').mpr (h ▸ hsy2'')⟩)
                    apply hno8 u a2 x2 w s y2'' b2 v
                      hma2.1 hx2o.1 hx2t hts hsy2'' hy2''o.1.symm hmb2.1.symm huv.symm
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨hma2.2.2.symm, hx2o.2.1.symm, hwu.symm, hsu.symm, hy2''o.2.1.symm,
                        hmb2.2.1.symm, huv_ne⟩,
                      ⟨fun h => hx2o.2.2.2.1 (h ▸ ha2), fun h => hwA (h ▸ ha2), hsa2.symm,
                        fun h => hy2''o.2.2.2.1 (h ▸ ha2), fun h => hAB_disj a2 ha2 (h ▸ hb2), hma2.2.1⟩,
                      ⟨G.ne_of_adj hx2t, hsx2.symm, hy2''_ne_x2,
                        fun h => hx2o.2.2.2.2 (h ▸ hb2), hx2o.2.2.1⟩,
                      ⟨G.ne_of_adj hts, hy2''_ne_w, fun h => hwB (h ▸ hb2), hwv⟩,
                      ⟨G.ne_of_adj hsy2'', hsb2, hsv⟩,
                      ⟨fun h => hy2''o.2.2.2.2 (h ▸ hb2), hy2''o.2.2.1⟩, hmb2.2.2⟩
                  · have htu : t ≠ u := fun h => hx_no_u x2 hx2 (h ▸ hx2t)
                    have htv : t ≠ v := fun h => hx_no_v x2 hx2 (h ▸ hx2t)
                    have htB : t ∉ B := fun h => hx_no_B x2 hx2 t h hx2t
                    have htA : t ∉ A := fun h => hta2 (hx_no_otherA x2 hx2 t h hx2t)
                    have htb2 : t ≠ b2 := fun h => htB (h ▸ hb2)
                    have hsu : s ≠ u := fun h => hy2''o.2.2.2.1 (Finset.mem_erase.mpr
                      ⟨hy2''o.2.2.1, (G.mem_neighborFinset u y2'').mpr (h ▸ hsy2'')⟩)
                    have hsa2 : s ≠ a2 := fun h =>
                      hunbridged b2 hb2 y2'' (h ▸ hsy2'') hy2''o.2.1 hy2''o.2.2.2.1 ⟨hy2''o.1, hy2''o.2.2.1, hy2''o.2.2.2.2⟩
                    have hsx2 : s ≠ x2 := fun h => hx2_nadj_y2'' (h ▸ hsy2'')
                    have hsb2 : s ≠ b2 := fun h => h22 ⟨t, Finset.mem_filter.mpr
                      ⟨(G.mem_neighborFinset b2 t).mpr (h ▸ hts).symm, htv, htB⟩, hx2t⟩
                    have hsv : s ≠ v := fun h => hy2''o.2.2.2.2 (Finset.mem_erase.mpr
                      ⟨hy2''o.2.1, (G.mem_neighborFinset v y2'').mpr (h ▸ hsy2'')⟩)
                    apply hno8 u a2 x2 t s y2'' b2 v
                      hma2.1 hx2o.1 hx2t hts hsy2'' hy2''o.1.symm hmb2.1.symm huv.symm
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨hma2.2.2.symm, hx2o.2.1.symm, htu.symm, hsu.symm, hy2''o.2.1.symm,
                        hmb2.2.1.symm, huv_ne⟩,
                      ⟨fun h => hx2o.2.2.2.1 (h ▸ ha2), fun h => htA (h ▸ ha2), hsa2.symm,
                        fun h => hy2''o.2.2.2.1 (h ▸ ha2), fun h => hAB_disj a2 ha2 (h ▸ hb2), hma2.2.1⟩,
                      ⟨G.ne_of_adj hx2t, hsx2.symm, hy2''_ne_x2,
                        fun h => hx2o.2.2.2.2 (h ▸ hb2), hx2o.2.2.1⟩,
                      ⟨G.ne_of_adj hts, fun h => hx2_nadj_y2'' (h ▸ hx2t), htb2, htv⟩,
                      ⟨G.ne_of_adj hsy2'', hsb2, hsv⟩,
                      ⟨fun h => hy2''o.2.2.2.2 (h ▸ hb2), hy2''o.2.2.1⟩, hmb2.2.2⟩
        · exact hpair_c4 x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne h11 h12 h21 h22
            (fun b' hb' => hB_indep b' hb' b1 hb1) (fun b' hb' => hB_indep b' hb' b2 hb2)
      have hbase3b : ∀ x1 ∈ NstarA a2, ∀ x2 ∈ NstarA a2, x1 ≠ x2 →
          ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
          R x1 b1 → R x1 b2 → ¬ R x2 b1 → ¬ R x2 b2 → False := by
        intro x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne ⟨z1, hz1, hx1z1⟩ ⟨z2, hz2, hx1z2⟩ h21 h22
        obtain ⟨w, y1, hwu, hwv, hwA, hwB, hy1, hxw, hwy1⟩ := hd3 x2 hx2 b1 hb1 h21
        obtain ⟨w', y2, hw'u, hw'v, hw'A, hw'B, hy2, hxw', hwy2⟩ := hd3 x2 hx2 b2 hb2 h22
        have hw'eq : w' = w := hfun_w x2 hx2 b2 hb2 b1 hb1 hbne.symm h22 h21 w' y2 w y1
          hw'v hw'B hwv hwB hy2 hy1 hxw' hwy2 hxw hwy1
        rw [hw'eq] at hxw' hwy2
        have hx1o := hNstarA_out a2 ha2 x1 hx1
        have hx2o := hNstarA_out a2 ha2 x2 hx2
        have hz1o := hNstarB_out b1 hb1 z1 hz1
        have hz2o := hNstarB_out b2 hb2 z2 hz2
        have hy1o := hNstarB_out b1 hb1 y1 hy1
        have hy2o := hNstarB_out b2 hb2 y2 hy2
        have hma2 := hmemA a2 ha2
        have hmb1 := hmemB b1 hb1
        have hmb2 := hmemB b2 hb2
        have hz_ne : z1 ≠ z2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne z1 hz1 (h ▸ hz2)
        have hy_ne : y1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hy2)
        have hw_ne_z1 : w ≠ z1 := fun h => h21 ⟨z1, hz1, h ▸ hxw⟩
        have hw_ne_z2 : w ≠ z2 := fun h => h22 ⟨z2, hz2, h ▸ hxw⟩
        by_cases hwx1 : w = x1
        · subst hwx1
          by_cases hx2r : x2 = r
          · subst hx2r
            exact hno_r_tri ⟨hx2o.1, w, hx1, hxw, b1, b2, hb1, hb2, hbne, ⟨z1, hz1, hx1z1⟩, ⟨z2, hz2, hx1z2⟩⟩
          · have ha2_mem_x2 : a2 ∈ G.neighborFinset x2 := (G.mem_neighborFinset x2 a2).mpr hx2o.1.symm
            have hw_mem_x2 : w ∈ G.neighborFinset x2 := (G.mem_neighborFinset x2 w).mpr hxw
            have ha2_ne_w : a2 ≠ w := fun h => hx1o.2.2.2.1 (h ▸ ha2)
            have hcard_x2 : 1 ≤ (((G.neighborFinset x2).erase a2).erase w).card := by
              have h3 := hdeg x2 hx2r
              rw [← G.card_neighborFinset_eq_degree] at h3
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha2_ne_w.symm, hw_mem_x2⟩),
                  Finset.card_erase_of_mem ha2_mem_x2]
              omega
            obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp hcard_x2
            have ht1 := Finset.mem_erase.mp ht_mem
            have ht2 := Finset.mem_erase.mp ht1.2
            have htw : t ≠ w := ht1.1
            have hta2 : t ≠ a2 := ht2.1
            have hx2t : G.Adj x2 t := (G.mem_neighborFinset x2 t).mp ht2.2
            have htu : t ≠ u := fun h => hx_no_u x2 hx2 (h ▸ hx2t)
            have htv : t ≠ v := fun h => hx_no_v x2 hx2 (h ▸ hx2t)
            have htB : t ∉ B := fun h => hx_no_B x2 hx2 t h hx2t
            have hty1 : t ≠ y1 := fun h => h21 ⟨y1, hy1, h ▸ hx2t⟩
            have hty2 : t ≠ y2 := fun h => h22 ⟨y2, hy2, h ▸ hx2t⟩
            have htb1 : ¬ G.Adj t b1 := fun h => h21 ⟨t, Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset b1 t).mpr h.symm, htv, htB⟩, hx2t⟩
            have htb2 : ¬ G.Adj t b2 := fun h => h22 ⟨t, Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset b2 t).mpr h.symm, htv, htB⟩, hx2t⟩
            have ht_nadj_w : ¬ G.Adj t w := fun h => by
              apply hno8 u a2 x2 t w y1 b1 v
                hma2.1 hx2o.1 hx2t h hwy1 hy1o.1.symm hmb1.1.symm huv.symm
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨hma2.2.2.symm, hx2o.2.1.symm, htu.symm, hx1o.2.1.symm, hy1o.2.1.symm,
                  hmb1.2.1.symm, huv_ne⟩,
                ⟨fun h' => hx2o.2.2.2.1 (h' ▸ ha2), hta2.symm, fun h' => hx1o.2.2.2.1 (h' ▸ ha2),
                  fun h' => hy1o.2.2.2.1 (h' ▸ ha2), fun h' => hAB_disj a2 ha2 (h' ▸ hb1), hma2.2.1⟩,
                ⟨G.ne_of_adj hx2t, hxne.symm, fun h' => hx_not_NstarB x2 hx2 b1 hb1 (h' ▸ hy1),
                  fun h' => hx2o.2.2.2.2 (h' ▸ hb1), hx2o.2.2.1⟩,
                ⟨htw, hty1, fun h' => htB (h' ▸ hb1), htv⟩,
                ⟨G.ne_of_adj hwy1, fun h' => hwB (h' ▸ hb1), hwv⟩,
                ⟨fun h' => hy1o.2.2.2.2 (h' ▸ hb1), hy1o.2.2.1⟩, hmb1.2.2⟩
            have hr_b_contra : ∀ br ∈ B, br = r →
                ∀ yr ∈ NstarB br, G.Adj w yr → ¬ R x2 br → False := by
              intro br hbr hbr_r yr hyr hwyr hx2no
              subst hbr_r
              have hyro := hNstarB_out br hbr yr hyr
              have hmbro := hmemB br hbr
              have hsub_r : ({v, yr} : Finset V) ⊆ G.neighborFinset br := by
                intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rw [G.mem_neighborFinset]
                rcases hq with rfl | rfl
                · exact hmbro.1.symm
                · exact hyro.1
              have hcard_r : (G.neighborFinset br).card ≤ ({v, yr} : Finset V).card := by
                rw [G.card_neighborFinset_eq_degree, hr, Finset.card_pair hyro.2.2.1.symm]
              have hNr_eq : G.neighborFinset br = {v, yr} :=
                (Finset.eq_of_subset_of_card_le hsub_r hcard_r).symm
              have hNr : ∀ q, G.Adj q br → q = v ∨ q = yr := by
                intro q hq
                have hqm : q ∈ ({v, yr} : Finset V) := by
                  rw [← hNr_eq, G.mem_neighborFinset]
                  exact hq.symm
                simpa using hqm
              have ht_ne_yr : t ≠ yr := fun h => hx2no ⟨yr, hyr, h ▸ hx2t⟩
              have ht_nbr_br : ¬ G.Adj t br := fun h => by
                rcases hNr t h with h' | h'
                · exact htv h'
                · exact ht_ne_yr h'
              have ht_ne_br : t ≠ br := fun h => htB (h ▸ hbr)
              rcases hdiam t br with h | h | ⟨s, hts, hsbr⟩ | ⟨q, s, htq, hqs, hsbr⟩
              · exact absurd h ht_ne_br
              · exact absurd h ht_nbr_br
              · rcases hNr s hsbr with hsv | hsyr
                · rw [hsv] at hts
                  exact absurd (Finset.mem_erase.mpr ⟨htu, (G.mem_neighborFinset v t).mpr hts.symm⟩) htB
                · rw [hsyr] at hts
                  exact htw (common_eq hc4 (show x2 ≠ yr from fun h => hx_not_NstarB x2 hx2 br hbr (h ▸ hyr))
                    hx2t hts hxw hwyr)
              · rcases hNr s hsbr with hsv | hsyr
                · rw [hsv] at hqs
                  have hqu : q ≠ u := fun h => by
                    have htA : t ∈ A := Finset.mem_erase.mpr ⟨htv, (G.mem_neighborFinset u t).mpr (h ▸ htq).symm⟩
                    exact hta2 (hx_no_otherA x2 hx2 t htA hx2t)
                  have hqB : q ∈ B := Finset.mem_erase.mpr ⟨hqu, (G.mem_neighborFinset v q).mpr hqs.symm⟩
                  have htN : t ∈ NstarB q := Finset.mem_filter.mpr
                    ⟨(G.mem_neighborFinset q t).mpr htq.symm, htv, htB⟩
                  by_cases hqb1 : q = b1
                  · have hb1_ne_b2 : b2 ≠ q := hqb1 ▸ hbne.symm
                    exact hsame_funnel w hx1 x2 hx2 hxne b2 hb2 q hqB hb1_ne_b2
                      ⟨z2, hz2, hx1z2⟩ ⟨t, htN, hx2t⟩
                  · exact hsame_funnel w hx1 x2 hx2 hxne b1 hb1 q hqB (Ne.symm hqb1)
                      ⟨z1, hz1, hx1z1⟩ ⟨t, htN, hx2t⟩
                · rw [hsyr] at hqs
                  have hqbr : q ≠ br := fun h => ht_nbr_br (h ▸ htq)
                  have hqv : q ≠ v := fun h => hyro.2.2.2.2 (Finset.mem_erase.mpr
                    ⟨hyro.2.1, (G.mem_neighborFinset v yr).mpr (h ▸ hqs)⟩)
                  have hqu : q ≠ u := fun h => hyro.2.2.2.1 (Finset.mem_erase.mpr
                    ⟨hyro.2.2.1, (G.mem_neighborFinset u yr).mpr (h ▸ hqs)⟩)
                  have hqa2 : q ≠ a2 := fun h =>
                    hunbridged br hbr yr (h ▸ hqs) hyro.2.1 hyro.2.2.2.1 ⟨hyro.1, hyro.2.2.1, hyro.2.2.2.2⟩
                  have hqx2 : q ≠ x2 := fun h => hx2no ⟨yr, hyr, h ▸ hqs⟩
                  apply hno8 u v br yr q t x2 a2
                    huv hmbro.1 hyro.1 hqs.symm htq.symm hx2t.symm hx2o.1.symm hma2.1.symm
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                    not_false_eq_true, and_true]
                  refine ⟨⟨huv_ne, hmbro.2.1.symm, hyro.2.1.symm, hqu.symm, htu.symm,
                      hx2o.2.1.symm, hma2.2.2.symm⟩,
                    ⟨hmbro.2.2.symm, hyro.2.2.1.symm, hqv.symm, htv.symm, hx2o.2.2.1.symm, hma2.2.1.symm⟩,
                    ⟨fun h => hyro.2.2.2.2 (h ▸ hbr), hqbr.symm, ht_ne_br.symm, fun h => hx2o.2.2.2.2 (h ▸ hbr),
                      fun h => hAB_disj a2 ha2 (h ▸ hbr)⟩,
                    ⟨(G.ne_of_adj hqs).symm, ht_ne_yr.symm, fun h => hx_not_NstarB x2 hx2 br hbr (h ▸ hyr),
                      fun h => hyro.2.2.2.1 (h ▸ ha2)⟩,
                    ⟨G.ne_of_adj htq.symm, hqx2, hqa2⟩,
                    ⟨G.ne_of_adj hx2t.symm, hta2⟩, fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩
            have ht_hit : ∀ b ∈ B, b ≠ r → ∀ y ∈ NstarB b, G.Adj w y → ¬ R x2 b →
                ∃ y' ∈ (NstarB b).erase y, G.Adj t y' := by
              intro b hb hb_ne_r y hy hwy hx2nb
              have hyo := hNstarB_out b hb y hy
              have hmb := hmemB b hb
              have hty : t ≠ y := fun h => hx2nb ⟨y, hy, h ▸ hx2t⟩
              have htb : ¬ G.Adj t b := fun h => hx2nb ⟨t, Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset b t).mpr h.symm, htv, htB⟩, hx2t⟩
              have htb_ne : t ≠ b := fun h => htB (h ▸ hb)
              rcases hdiam t b with h | h | ⟨y', hty', hy'b⟩ | ⟨s, y', hts, hsy', hy'b⟩
              · exact absurd h htb_ne
              · exact absurd h htb
              · by_cases hy'v' : y' = v
                · exact absurd (Finset.mem_erase.mpr ⟨htu, (G.mem_neighborFinset v t).mpr (hy'v' ▸ hty').symm⟩) htB
                · by_cases hy'B : y' ∈ B
                  · exact absurd hy'b (hB_indep y' hy'B b hb)
                  · have hy'N : y' ∈ NstarB b := Finset.mem_filter.mpr
                      ⟨(G.mem_neighborFinset b y').mpr hy'b.symm, hy'v', hy'B⟩
                    have hy'ne : y' ≠ y := fun h =>
                      htw (common_eq hc4 (show x2 ≠ y from fun h' => hx_not_NstarB x2 hx2 b hb (h' ▸ hy))
                        hx2t (h ▸ hty') hxw hwy)
                    exact ⟨y', Finset.mem_erase.mpr ⟨hy'ne, hy'N⟩, hty'⟩
              · exfalso
                by_cases hy'v : y' = v
                · rw [hy'v] at hsy'
                  have hsu : s ≠ u := fun h => by
                    have htA : t ∈ A := Finset.mem_erase.mpr ⟨htv, (G.mem_neighborFinset u t).mpr (h ▸ hts).symm⟩
                    exact hta2 (hx_no_otherA x2 hx2 t htA hx2t)
                  have hsB : s ∈ B := Finset.mem_erase.mpr ⟨hsu, (G.mem_neighborFinset v s).mpr hsy'.symm⟩
                  have htN : t ∈ NstarB s := Finset.mem_filter.mpr
                    ⟨(G.mem_neighborFinset s t).mpr hts.symm, htv, htB⟩
                  by_cases hsb1 : s = b1
                  · exact hsame_funnel w hx1 x2 hx2 hxne b2 hb2 s hsB (hsb1 ▸ hbne.symm)
                      ⟨z2, hz2, hx1z2⟩ ⟨t, htN, hx2t⟩
                  · exact hsame_funnel w hx1 x2 hx2 hxne b1 hb1 s hsB (Ne.symm hsb1)
                      ⟨z1, hz1, hx1z1⟩ ⟨t, htN, hx2t⟩
                · by_cases hy'B : y' ∈ B
                  · exact hB_indep y' hy'B b hb hy'b
                  · have hy'N : y' ∈ NstarB b := Finset.mem_filter.mpr
                      ⟨(G.mem_neighborFinset b y').mpr hy'b.symm, hy'v, hy'B⟩
                    have hy'o := hNstarB_out b hb y' hy'N
                    have hsa2 : s ≠ a2 := fun h =>
                      hunbridged b hb y' (h ▸ hsy') hy'o.2.1 hy'o.2.2.2.1 ⟨hy'o.1, hy'o.2.2.1, hy'o.2.2.2.2⟩
                    have hsw : s ≠ w := fun h => ht_nadj_w (h ▸ hts)
                    have hsx2 : s ≠ x2 := fun h => hx2nb ⟨y', hy'N, h ▸ hsy'⟩
                    have hsu : s ≠ u := fun h => hy'o.2.2.2.1 (Finset.mem_erase.mpr
                      ⟨hy'o.2.2.1, (G.mem_neighborFinset u y').mpr (h ▸ hsy')⟩)
                    have hsb : s ≠ b := fun h => htb (h ▸ hts)
                    have hsv : s ≠ v := fun h => hy'o.2.2.2.2 (Finset.mem_erase.mpr
                      ⟨hy'o.2.1, (G.mem_neighborFinset v y').mpr (h ▸ hsy')⟩)
                    have hy't : t ≠ y' := fun h => hx2nb ⟨y', hy'N, h ▸ hx2t⟩
                    have hy'x2 : x2 ≠ y' := fun h => hx_not_NstarB x2 hx2 b hb (h ▸ hy'N)
                    apply hno8 u a2 x2 t s y' b v
                      hma2.1 hx2o.1 hx2t hts hsy' hy'o.1.symm hmb.1.symm huv.symm
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨hma2.2.2.symm, hx2o.2.1.symm, htu.symm, hsu.symm, hy'o.2.1.symm,
                        hmb.2.1.symm, huv_ne⟩,
                      ⟨fun h => hx2o.2.2.2.1 (h ▸ ha2), hta2.symm, hsa2.symm,
                        fun h => hy'o.2.2.2.1 (h ▸ ha2), fun h => hAB_disj a2 ha2 (h ▸ hb), hma2.2.1⟩,
                      ⟨G.ne_of_adj hx2t, hsx2.symm, hy'x2,
                        fun h => hx2o.2.2.2.2 (h ▸ hb), hx2o.2.2.1⟩,
                      ⟨G.ne_of_adj hts, hy't, htb_ne, htv⟩,
                      ⟨G.ne_of_adj hsy', hsb, hsv⟩,
                      ⟨fun h => hy'o.2.2.2.2 (h ▸ hb), hy'o.2.2.1⟩, hmb.2.2⟩
            by_cases hb1r : b1 = r
            · exact hr_b_contra b1 hb1 hb1r y1 hy1 hwy1 h21
            · by_cases hb2r : b2 = r
              · exact hr_b_contra b2 hb2 hb2r y2 hy2 hwy2 h22
              · obtain ⟨y1', hy1', hty1'⟩ := ht_hit b1 hb1 hb1r y1 hy1 hwy1 h21
                obtain ⟨y2', hy2', hty2'⟩ := ht_hit b2 hb2 hb2r y2 hy2 hwy2 h22
                have hy2'e := Finset.mem_erase.mp hy2'
                have hy2'o := hNstarB_out b2 hb2 y2' hy2'e.2
                have hy1_ne_y2' : y1 ≠ y2' := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hy2'e.2)
                have hwx2 : w ≠ x2 := hxne
                have hwy2' : w ≠ y2' := fun h => hx_not_NstarB w hx1 b2 hb2 (h ▸ hy2'e.2)
                have hy2'x2 : y2' ≠ x2 := fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2'e.2)
                have hty2'ne : t ≠ y2' := G.ne_of_adj hty2'
                apply hno8 w y1 b1 v b2 y2' t x2
                  hwy1 hy1o.1.symm hmb1.1.symm hmb2.1 hy2'o.1 hty2'.symm hx2t.symm hxw
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨G.ne_of_adj hwy1, fun h => hwB (h ▸ hb1), hwv, fun h => hwB (h ▸ hb2),
                    hwy2', htw.symm, hwx2⟩,
                  ⟨fun h => hy1o.2.2.2.2 (h ▸ hb1), hy1o.2.2.1, fun h => hy1o.2.2.2.2 (h ▸ hb2), hy1_ne_y2',
                    hty1.symm, fun h => hx_not_NstarB x2 hx2 b1 hb1 (h ▸ hy1)⟩,
                  ⟨hmb1.2.2, hbne, fun h => hy2'o.2.2.2.2 (h ▸ hb1),
                    fun h => htB (h ▸ hb1), fun h => hx2o.2.2.2.2 (h ▸ hb1)⟩,
                  ⟨hmb2.2.2.symm, hy2'o.2.2.1.symm, htv.symm, hx2o.2.2.1.symm⟩,
                  ⟨fun h => hy2'o.2.2.2.2 (h ▸ hb2), fun h => htB (h ▸ hb2), fun h => hx2o.2.2.2.2 (h ▸ hb2)⟩,
                  ⟨hty2'ne.symm, hy2'x2⟩, G.ne_of_adj hx2t.symm⟩
        · have hx1_ne_y1 : x1 ≠ y1 := fun h => hx_not_NstarB x1 hx1 b1 hb1 (h ▸ hy1)
          have hx1_ne_y2 : x1 ≠ y2 := fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2)
          by_cases hzy1 : z1 = y1
          · subst hzy1
            apply hno8 u v b2 y2 w z1 x1 a2
              huv hmb2.1 hy2o.1 hwy2.symm hwy1 hx1z1.symm hx1o.1.symm hma2.1.symm
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              not_false_eq_true, and_true]
            refine ⟨⟨huv_ne, hmb2.2.1.symm, hy2o.2.1.symm, hwu.symm, hz1o.2.1.symm, hx1o.2.1.symm, hma2.2.2.symm⟩,
              ⟨hmb2.2.2.symm, hy2o.2.2.1.symm, hwv.symm, hz1o.2.2.1.symm, hx1o.2.2.1.symm, hma2.2.1.symm⟩,
              ⟨fun h => hy2o.2.2.2.2 (h ▸ hb2), fun h => hwB (h ▸ hb2), fun h => hz1o.2.2.2.2 (h ▸ hb2),
                fun h => hx1o.2.2.2.2 (h ▸ hb2), fun h => hAB_disj a2 ha2 (h ▸ hb2)⟩,
              ⟨(G.ne_of_adj hwy2).symm, hy_ne.symm, hx1_ne_y2.symm, fun h => hy2o.2.2.2.1 (h ▸ ha2)⟩,
              ⟨G.ne_of_adj hwy1, hwx1, fun h => hwA (h ▸ ha2)⟩,
              ⟨(G.ne_of_adj hx1z1).symm, fun h => hz1o.2.2.2.1 (h ▸ ha2)⟩,
              fun h => hx1o.2.2.2.1 (h ▸ ha2)⟩
          · by_cases hzy2 : z2 = y2
            · subst hzy2
              apply hno8 u v b1 y1 w z2 x1 a2
                huv hmb1.1 hy1o.1 hwy1.symm hwy2 hx1z2.symm hx1o.1.symm hma2.1.symm
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨huv_ne, hmb1.2.1.symm, hy1o.2.1.symm, hwu.symm, hz2o.2.1.symm, hx1o.2.1.symm, hma2.2.2.symm⟩,
                ⟨hmb1.2.2.symm, hy1o.2.2.1.symm, hwv.symm, hz2o.2.2.1.symm, hx1o.2.2.1.symm, hma2.2.1.symm⟩,
                ⟨fun h => hy1o.2.2.2.2 (h ▸ hb1), fun h => hwB (h ▸ hb1), fun h => hz2o.2.2.2.2 (h ▸ hb1),
                  fun h => hx1o.2.2.2.2 (h ▸ hb1), fun h => hAB_disj a2 ha2 (h ▸ hb1)⟩,
                ⟨(G.ne_of_adj hwy1).symm, hy_ne, hx1_ne_y1.symm, fun h => hy1o.2.2.2.1 (h ▸ ha2)⟩,
                ⟨G.ne_of_adj hwy2, hwx1, fun h => hwA (h ▸ ha2)⟩,
                ⟨(G.ne_of_adj hx1z2).symm, fun h => hz2o.2.2.2.1 (h ▸ ha2)⟩,
                fun h => hx1o.2.2.2.1 (h ▸ ha2)⟩
            · have hz1_ne_y2 : z1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne z1 hz1 (h ▸ hy2)
              have hz2_ne_y1 : z2 ≠ y1 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hz2)
              apply hno8 w y1 b1 z1 x1 z2 b2 y2
                hwy1 hy1o.1.symm hz1o.1 hx1z1.symm hx1z2 hz2o.1.symm hy2o.1 hwy2.symm
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨G.ne_of_adj hwy1, fun h => hwB (h ▸ hb1), hw_ne_z1, hwx1, hw_ne_z2,
                  fun h => hwB (h ▸ hb2), G.ne_of_adj hwy2⟩,
                ⟨fun h => hy1o.2.2.2.2 (h ▸ hb1), fun h => hzy1 h.symm, hx1_ne_y1.symm, hz2_ne_y1.symm,
                  fun h => hy1o.2.2.2.2 (h ▸ hb2), hy_ne⟩,
                ⟨fun h => hz1o.2.2.2.2 (h ▸ hb1), fun h => hx1o.2.2.2.2 (h ▸ hb1),
                  fun h => hz2o.2.2.2.2 (h ▸ hb1), hbne, fun h => hy2o.2.2.2.2 (h ▸ hb1)⟩,
                ⟨(G.ne_of_adj hx1z1).symm, hz_ne, fun h => hz1o.2.2.2.2 (h ▸ hb2), hz1_ne_y2⟩,
                ⟨G.ne_of_adj hx1z2, fun h => hx1o.2.2.2.2 (h ▸ hb2), hx1_ne_y2⟩,
                ⟨fun h => hz2o.2.2.2.2 (h ▸ hb2), hzy2⟩, fun h => hy2o.2.2.2.2 (h ▸ hb2)⟩
      have hbase3a : ∀ x1 ∈ NstarA a2, ∀ x2 ∈ NstarA a2, x1 ≠ x2 →
          ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
          R x1 b1 → R x2 b1 → ¬ R x1 b2 → ¬ R x2 b2 → False := by
        intro x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne ⟨z1, hz1, hx1z1⟩ ⟨z2, hz2, hx2z2⟩ h12 h22
        obtain ⟨w1, y2', hw1u, hw1v, hw1A, hw1B, hy2', hxw1, hwy2'⟩ := hd3 x1 hx1 b2 hb2 h12
        obtain ⟨w2, y2, hw2u, hw2v, hw2A, hw2B, hy2, hxw2, hwy2⟩ := hd3 x2 hx2 b2 hb2 h22
        have hy2_eq : y2' = y2 := hfun_y x1 hx1 x2 hx2 hxne b2 hb2 h12 h22 w1 y2' w2 y2
          hw1A hw1B hw2A hw2B hy2' hy2 hxw1 hwy2' hxw2 hwy2
        rw [hy2_eq] at hy2' hwy2'
        have hx1o := hNstarA_out a2 ha2 x1 hx1
        have hx2o := hNstarA_out a2 ha2 x2 hx2
        have hz1o := hNstarB_out b1 hb1 z1 hz1
        have hz2o := hNstarB_out b1 hb1 z2 hz2
        have hy2o := hNstarB_out b2 hb2 y2 hy2
        have hma2 := hmemA a2 ha2
        have hmb1 := hmemB b1 hb1
        have hz_ne : z1 ≠ z2 := fun h =>
          hxne (common_eq hc4 (show a2 ≠ z1 from fun h' => hz1o.2.2.2.1 (h'.symm ▸ ha2)) hx1o.1 hx1z1 hx2o.1 (h ▸ hx2z2))
        have hw_ne : w1 ≠ w2 := fun h =>
          hxne (common_eq hc4 (show a2 ≠ w1 from fun h' => hw1A (h'.symm ▸ ha2)) hx1o.1 hxw1 hx2o.1 (h.symm ▸ hxw2))
        have hz1_ne_y2 : z1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne z1 hz1 (h ▸ hy2)
        have hz2_ne_y2 : z2 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne z2 hz2 (h ▸ hy2)
        have hw1_ne_z2 : w1 ≠ z2 := fun h =>
          hxne (common_eq hc4 (show a2 ≠ w1 from fun h' => hw1A (h'.symm ▸ ha2)) hx1o.1 hxw1 hx2o.1 (h ▸ hx2z2))
        have hw2_ne_z1 : w2 ≠ z1 := fun h =>
          hxne (common_eq hc4 (show a2 ≠ z1 from fun h' => hz1o.2.2.2.1 (h'.symm ▸ ha2)) hx1o.1 hx1z1 hx2o.1 (h ▸ hxw2))
        have hw1_ne_z1 : w1 ≠ z1 := fun h => by
          have hx2z1 : x2 ≠ z1 := fun h' => hx_not_NstarB x2 hx2 b1 hb1 (h' ▸ hz1)
          have hwy2'' : G.Adj z1 y2 := h ▸ hwy2'
          have hxw1' : G.Adj x1 z1 := h ▸ hxw1
          have hzu : z1 ≠ u := hz1o.2.1
          have hzv : z1 ≠ v := hz1o.2.2.1
          have hzA : z1 ∉ A := hz1o.2.2.2.1
          have hzB : z1 ∉ B := hz1o.2.2.2.2
          apply hno8 u v b1 z1 y2 w2 x2 a2
            huv hmb1.1 hz1o.1 hwy2'' hwy2.symm hxw2.symm hx2o.1.symm hma2.1.symm
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨huv_ne, hmb1.2.1.symm, hzu.symm, hy2o.2.1.symm, hw2u.symm, hx2o.2.1.symm, hma2.2.2.symm⟩,
            ⟨hmb1.2.2.symm, hzv.symm, hy2o.2.2.1.symm, hw2v.symm, hx2o.2.2.1.symm, hma2.2.1.symm⟩,
            ⟨fun h' => hzB (h' ▸ hb1), fun h' => hy2o.2.2.2.2 (h' ▸ hb1), fun h' => hw2B (h' ▸ hb1),
              fun h' => hx2o.2.2.2.2 (h' ▸ hb1), fun h' => hAB_disj a2 ha2 (h' ▸ hb1)⟩,
            ⟨G.ne_of_adj hwy2'', hw2_ne_z1.symm, hx2z1.symm, fun h' => hzA (h' ▸ ha2)⟩,
            ⟨(G.ne_of_adj hwy2).symm, fun h' => hx_not_NstarB x2 hx2 b2 hb2 (h' ▸ hy2),
              fun h' => hy2o.2.2.2.1 (h' ▸ ha2)⟩,
            ⟨(G.ne_of_adj hxw2).symm, fun h' => hw2A (h' ▸ ha2)⟩, fun h' => hx2o.2.2.2.1 (h' ▸ ha2)⟩
        have hw2_ne_z2 : w2 ≠ z2 := fun h => by
          have hx1z2 : x1 ≠ z2 := fun h' => hx_not_NstarB x1 hx1 b1 hb1 (h' ▸ hz2)
          have hwy2'' : G.Adj z2 y2 := h ▸ hwy2
          have hxw2' : G.Adj x2 z2 := h ▸ hxw2
          have hzu : z2 ≠ u := hz2o.2.1
          have hzv : z2 ≠ v := hz2o.2.2.1
          have hzA : z2 ∉ A := hz2o.2.2.2.1
          have hzB : z2 ∉ B := hz2o.2.2.2.2
          apply hno8 u v b1 z2 y2 w1 x1 a2
            huv hmb1.1 hz2o.1 hwy2'' hwy2'.symm hxw1.symm hx1o.1.symm hma2.1.symm
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨huv_ne, hmb1.2.1.symm, hzu.symm, hy2o.2.1.symm, hw1u.symm, hx1o.2.1.symm, hma2.2.2.symm⟩,
            ⟨hmb1.2.2.symm, hzv.symm, hy2o.2.2.1.symm, hw1v.symm, hx1o.2.2.1.symm, hma2.2.1.symm⟩,
            ⟨fun h' => hzB (h' ▸ hb1), fun h' => hy2o.2.2.2.2 (h' ▸ hb1), fun h' => hw1B (h' ▸ hb1),
              fun h' => hx1o.2.2.2.2 (h' ▸ hb1), fun h' => hAB_disj a2 ha2 (h' ▸ hb1)⟩,
            ⟨G.ne_of_adj hwy2'', hw1_ne_z2.symm, hx1z2.symm, fun h' => hzA (h' ▸ ha2)⟩,
            ⟨(G.ne_of_adj hwy2').symm, fun h' => hx_not_NstarB x1 hx1 b2 hb2 (h' ▸ hy2),
              fun h' => hy2o.2.2.2.1 (h' ▸ ha2)⟩,
            ⟨(G.ne_of_adj hxw1).symm, fun h' => hw1A (h' ▸ ha2)⟩, fun h' => hx1o.2.2.2.1 (h' ▸ ha2)⟩
        have hw1_ne_x2 : w1 ≠ x2 := fun h => h22 ⟨y2, hy2, h ▸ hwy2'⟩
        have hw2_ne_x1 : w2 ≠ x1 := fun h => h12 ⟨y2, hy2, h ▸ hwy2⟩
        apply hno8 z1 x1 w1 y2 w2 x2 z2 b1
          hx1z1.symm hxw1 hwy2' hwy2.symm hxw2.symm hx2z2 hz2o.1.symm hz1o.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        refine ⟨⟨(G.ne_of_adj hx1z1).symm, hw1_ne_z1.symm, hz1_ne_y2, hw2_ne_z1.symm,
            fun h => hx_not_NstarB x2 hx2 b1 hb1 (h ▸ hz1), hz_ne, fun h => hz1o.2.2.2.2 (h ▸ hb1)⟩,
          ⟨G.ne_of_adj hxw1, fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2), hw2_ne_x1.symm,
            hxne, fun h => hx_not_NstarB x1 hx1 b1 hb1 (h ▸ hz2), fun h => hx1o.2.2.2.2 (h ▸ hb1)⟩,
          ⟨G.ne_of_adj hwy2', hw_ne, hw1_ne_x2, hw1_ne_z2, fun h => hw1B (h ▸ hb1)⟩,
          ⟨(G.ne_of_adj hwy2).symm, fun h => hx_not_NstarB x2 hx2 b2 hb2 (h ▸ hy2),
            hz2_ne_y2.symm, fun h => hy2o.2.2.2.2 (h ▸ hb1)⟩,
          ⟨(G.ne_of_adj hxw2).symm, hw2_ne_z2, fun h => hw2B (h ▸ hb1)⟩,
          ⟨G.ne_of_adj hx2z2, fun h => hx2o.2.2.2.2 (h ▸ hb1)⟩,
          fun h => hz2o.2.2.2.2 (h ▸ hb1)⟩
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (NstarA a2).card)
      have hstarR := bipartite_star_of_no_M2 (⟨x0, hx0⟩ : {x // x ∈ NstarA a2})
        (fun (x : {x // x ∈ NstarA a2}) (b : {b // b ∈ B}) => R x.1 b.1)
        (fun x1 x2 b1 b2 hxne hbne h1 h2 =>
          hsame_funnel x1.1 x1.2 x2.1 x2.2 (fun h => hxne (Subtype.ext h))
            b1.1 b1.2 b2.1 b2.2 (fun h => hbne (Subtype.ext h)) h1 h2)
      rcases hstarR with ⟨x1, hx1_star⟩ | ⟨b1, hb1_star⟩
      · obtain ⟨x2, hx2_mem⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem x1.2]; omega : 0 < ((NstarA a2).erase x1.1).card)
        have hx2e := Finset.mem_erase.mp hx2_mem
        obtain ⟨b1, hb1, b2, hb2, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
        have h21 : ¬ R x2 b1 := fun h => hx2e.1 (congrArg Subtype.val (hx1_star ⟨x2, hx2e.2⟩ ⟨b1, hb1⟩ h))
        have h22 : ¬ R x2 b2 := fun h => hx2e.1 (congrArg Subtype.val (hx1_star ⟨x2, hx2e.2⟩ ⟨b2, hb2⟩ h))
        by_cases h11 : R x1.1 b1
        · by_cases h12 : R x1.1 b2
          · exact hbase3b x1.1 x1.2 x2 hx2e.2 hx2e.1.symm b1 hb1 b2 hb2 hbne h11 h12 h21 h22
          · exact hres1 x1.1 x1.2 x2 hx2e.2 hx2e.1.symm b1 hb1 b2 hb2 hbne h21 h22 h12
        · by_cases h12 : R x1.1 b2
          · exact hres1 x1.1 x1.2 x2 hx2e.2 hx2e.1.symm b2 hb2 b1 hb1 hbne.symm h22 h21 h11
          · exact hres1 x1.1 x1.2 x2 hx2e.2 hx2e.1.symm b1 hb1 b2 hb2 hbne h21 h22 h12
      · obtain ⟨b2, hb2_mem⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem b1.2]; omega : 0 < (B.erase b1.1).card)
        have hb2e := Finset.mem_erase.mp hb2_mem
        obtain ⟨x1, hx1, x2, hx2, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < (NstarA a2).card)
        have h12 : ¬ R x1 b2 := fun h => hb2e.1 (congrArg Subtype.val (hb1_star ⟨x1, hx1⟩ ⟨b2, hb2e.2⟩ h))
        have h22 : ¬ R x2 b2 := fun h => hb2e.1 (congrArg Subtype.val (hb1_star ⟨x2, hx2⟩ ⟨b2, hb2e.2⟩ h))
        by_cases h11 : R x1 b1.1
        · by_cases h21 : R x2 b1.1
          · exact hbase3a x1 hx1 x2 hx2 hxne b1.1 b1.2 b2 hb2e.2 hb2e.1.symm h11 h21 h12 h22
          · exact hres1 x1 hx1 x2 hx2 hxne b1.1 b1.2 b2 hb2e.2 hb2e.1.symm h21 h22 h12
        · by_cases h21 : R x2 b1.1
          · exact hres1 x2 hx2 x1 hx1 hxne.symm b1.1 b1.2 b2 hb2e.2 hb2e.1.symm h11 h12 h22
          · exact hres1 x1 hx1 x2 hx2 hxne b1.1 b1.2 b2 hb2e.2 hb2e.1.symm h21 h22 h12

lemma a2_nbrA_info {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r u v a2 a' : V)
    (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hdiam : ∀ x y : V, x = y ∨ G.Adj x y ∨ (∃ w, G.Adj x w ∧ G.Adj w y) ∨
      (∃ w z, G.Adj x w ∧ G.Adj w z ∧ G.Adj z y))
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno8 : ∀ a b c d e f g h : V,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
      G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      [a, b, c, d, e, f, g, h].Nodup → False)
    (hv_ne : v ≠ r) (ha2_ne : a2 ≠ r)
    (huv : G.Adj u v) (hnt : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w))
    (ha2 : a2 ∈ (G.neighborFinset u).erase v)
    (ha' : a' ∈ (G.neighborFinset u).erase v) (ha2a' : G.Adj a2 a')
    (hunbridged : ∀ b ∈ (G.neighborFinset v).erase u,
      ∀ x, G.Adj a2 x → x ≠ u → x ∉ (G.neighborFinset u).erase v →
        ¬ (G.Adj b x ∧ x ≠ v ∧ x ∉ (G.neighborFinset v).erase u)) :
    (∀ b1 ∈ (G.neighborFinset v).erase u, ∀ b2 ∈ (G.neighborFinset v).erase u, ¬ G.Adj b1 b2) ∧
    ∃ x ∈ (G.neighborFinset a2).filter (fun x => x ≠ u ∧ x ∉ (G.neighborFinset u).erase v),
      ((G.neighborFinset a2).filter (fun x => x ≠ u ∧ x ∉ (G.neighborFinset u).erase v) = {x}) ∧
      (∀ t, G.Adj a2 t → t = u ∨ t = a' ∨ t = x) ∧
      (∀ b ∈ (G.neighborFinset v).erase u, ∃ y ∈ (G.neighborFinset b).filter (fun y => y ≠ v ∧ y ∉ (G.neighborFinset v).erase u), G.Adj x y) := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  let NstarA : V → Finset V := fun a => (G.neighborFinset a).filter (fun x => x ≠ u ∧ x ∉ A)
  let NstarB : V → Finset V := fun b => (G.neighborFinset b).filter (fun y => y ≠ v ∧ y ∉ B)
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have ha2_ne_a' : a2 ≠ a' := G.ne_of_adj ha2a'
  have hmemA : ∀ a ∈ A, G.Adj u a ∧ a ≠ v ∧ a ≠ u := by
    intro a ha
    have h1 := Finset.mem_erase.mp ha
    have h2 := (G.mem_neighborFinset u a).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hmemB : ∀ b ∈ B, G.Adj v b ∧ b ≠ u ∧ b ≠ v := by
    intro b hb
    have h1 := Finset.mem_erase.mp hb
    have h2 := (G.mem_neighborFinset v b).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hma' := hmemA a' ha'
  have hma2 := hmemA a2 ha2
  have hB_ge2 : 2 ≤ B.card := by
    have hv_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have h3 := hdeg v hv_ne
    rw [← G.card_neighborFinset_eq_degree] at h3
    change 2 ≤ ((G.neighborFinset v).erase u).card
    rw [Finset.card_erase_of_mem hv_mem]
    omega
  have hAB_disj : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    hnt a ⟨(hmemA a ha).1, (hmemB a hb).1⟩
  have hAB_nadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    rcases hc4 u a b v (hmemA a ha).1 hab (hmemB b hb).1.symm huv.symm with h | h
    · exact (hmemB b hb).2.1 h.symm
    · exact (hmemA a ha).2.1 h
  have hNstarA_out : ∀ a ∈ A, ∀ x ∈ NstarA a,
      G.Adj a x ∧ x ≠ u ∧ x ≠ v ∧ x ∉ A ∧ x ∉ B := by
    intro a ha x hx
    simp only [NstarA, Finset.mem_filter, mem_neighborFinset] at hx
    refine ⟨hx.1, hx.2.1, ?_, hx.2.2, ?_⟩
    · intro hxv; subst hxv; exact hnt a ⟨(hmemA a ha).1, hx.1.symm⟩
    · intro hxB; exact hAB_nadj a ha x hxB hx.1
  have hNstarB_out : ∀ b ∈ B, ∀ y ∈ NstarB b,
      G.Adj b y ∧ y ≠ u ∧ y ≠ v ∧ y ∉ A ∧ y ∉ B := by
    intro b hb y hy
    simp only [NstarB, Finset.mem_filter, mem_neighborFinset] at hy
    refine ⟨hy.1, ?_, hy.2.1, ?_, hy.2.2⟩
    · intro hyu; subst hyu; exact hnt b ⟨hy.1.symm, (hmemB b hb).1⟩
    · intro hyA; exact hAB_nadj y hyA b hb hy.1.symm
  have hNstarB_disj : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → ∀ y, y ∈ NstarB b1 → y ∉ NstarB b2 := by
    intro b1 hb1 b2 hb2 hne y hy1 hy2
    have h1 := hNstarB_out b1 hb1 y hy1
    have h2 := hNstarB_out b2 hb2 y hy2
    rcases hc4 v b1 y b2 (hmemB b1 hb1).1 h1.1 h2.1.symm (hmemB b2 hb2).1.symm with h | h
    · exact h1.2.2.1 h.symm
    · exact hne h
  have hA_max1 : ∀ a ∈ A, ((G.neighborFinset a).filter (fun z => z ∈ A)).card ≤ 1 := by
    intro a ha
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    simp only [Finset.mem_filter, mem_neighborFinset] at hz1 hz2
    exact common_eq hc4 (hmemA a ha).2.2.symm (hmemA z1 hz1.2).1 hz1.1.symm (hmemA z2 hz2.2).1 hz2.1.symm
  have hNstarA_card_ge : ∀ a ∈ A, a ≠ r →
      2 ≤ (NstarA a).card + ((G.neighborFinset a).filter (fun z => z ∈ A)).card := by
    intro a ha hne
    have hu_mem : u ∈ G.neighborFinset a := (G.mem_neighborFinset a u).mpr (hmemA a ha).1.symm
    have hpart : (G.neighborFinset a).erase u = NstarA a ∪ (G.neighborFinset a).filter (fun z => z ∈ A) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, NstarA, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨hxu, hax⟩
        by_cases hxA : x ∈ A
        · right; exact ⟨hax, hxA⟩
        · left; exact ⟨hax, hxu, hxA⟩
      · rintro (⟨hax, hxu, _⟩ | ⟨hax, hxA⟩)
        · exact ⟨hxu, hax⟩
        · exact ⟨(hmemA x hxA).2.2, hax⟩
    have hdisj : Disjoint (NstarA a) ((G.neighborFinset a).filter (fun z => z ∈ A)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2.2 (Finset.mem_filter.mp hx2).2
    have h3 := hdeg a hne
    rw [← G.card_neighborFinset_eq_degree] at h3
    have hc := congrArg Finset.card hpart
    rw [Finset.card_erase_of_mem hu_mem, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hx_no_u : ∀ x ∈ NstarA a2, ¬ G.Adj x u := by
    intro x hx hxu
    have hxo := hNstarA_out a2 ha2 x hx
    exact hxo.2.2.2.1 (Finset.mem_erase.mpr ⟨hxo.2.2.1, (G.mem_neighborFinset u x).mpr hxu.symm⟩)
  have hx_no_v : ∀ x ∈ NstarA a2, ¬ G.Adj x v := by
    intro x hx hxv
    have hxo := hNstarA_out a2 ha2 x hx
    rcases hc4 u a2 x v (hmemA a2 ha2).1 hxo.1 hxv huv.symm with h | h
    · exact hxo.2.1 h.symm
    · exact (hmemA a2 ha2).2.1 h
  have hx_no_B : ∀ x ∈ NstarA a2, ∀ b ∈ B, ¬ G.Adj x b := by
    intro x hx b hb hxb
    have hxo := hNstarA_out a2 ha2 x hx
    exact hunbridged b hb x hxo.1 hxo.2.1 hxo.2.2.2.1 ⟨hxb.symm, hxo.2.2.1, hxo.2.2.2.2⟩
  have hx_no_otherA : ∀ x ∈ NstarA a2, ∀ a ∈ A, G.Adj x a → a = a2 := by
    intro x hx a ha hxa
    have hxo := hNstarA_out a2 ha2 x hx
    rcases hc4 u a2 x a (hmemA a2 ha2).1 hxo.1 hxa (hmemA a ha).1.symm with h | h
    · exact absurd h.symm hxo.2.1
    · exact h.symm
  have hx_not_NstarB : ∀ x ∈ NstarA a2, ∀ b ∈ B, x ∉ NstarB b := fun x hx b hb hxb =>
    hx_no_B x hx b hb (hNstarB_out b hb x hxb).1.symm
  have hshort : ∀ x ∈ NstarA a2, ∀ b ∈ B,
      (∃ y ∈ NstarB b, G.Adj x y) ∨
      (∃ b' ∈ B, G.Adj b' b ∧ ∃ y' ∈ NstarB b', G.Adj x y') ∨
      (∃ w y, w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧ y ∈ NstarB b ∧ G.Adj x w ∧ G.Adj w y) := by
    intro x hx b hb
    have hxo := hNstarA_out a2 ha2 x hx
    rcases hdiam x b with rfl | h1 | ⟨y, hxy, hyb⟩ | ⟨w, y, hxw, hwy, hyb⟩
    · exact absurd hb hxo.2.2.2.2
    · exact absurd h1 (hx_no_B x hx b hb)
    · have hyv : y ≠ v := fun h => hx_no_v x hx (h ▸ hxy)
      have hyB : y ∉ B := fun h => hx_no_B x hx y h hxy
      exact Or.inl ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b y).mpr hyb.symm, hyv, hyB⟩, hxy⟩
    · by_cases hyv : y = v
      · rw [hyv] at hwy
        have hwu : w ≠ u := fun h => hx_no_u x hx (h ▸ hxw)
        have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr hwy.symm⟩
        exact absurd hxw (hx_no_B x hx w hwB)
      · by_cases hyB : y ∈ B
        · have hwv : w ≠ v := fun h => hx_no_v x hx (h ▸ hxw)
          have hwB : w ∉ B := fun h => hx_no_B x hx w h hxw
          exact Or.inr (Or.inl ⟨y, hyB, hyb, w,
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y w).mpr hwy.symm, hwv, hwB⟩, hxw⟩)
        · have hyN : y ∈ NstarB b :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b y).mpr hyb.symm, hyv, hyB⟩
          have hwu : w ≠ u := fun h => hx_no_u x hx (h ▸ hxw)
          have hwv : w ≠ v := fun h => hx_no_v x hx (h ▸ hxw)
          have hwB : w ∉ B := fun h => hx_no_B x hx w h hxw
          have hwA : w ∉ A := by
            intro hwA
            have hwa2 : w = a2 := hx_no_otherA x hx w hwA hxw
            subst hwa2
            have hyo := hNstarB_out b hb y hyN
            exact hunbridged b hb y hwy hyo.2.1 hyo.2.2.2.1 ⟨hyo.1, hyo.2.2.1, hyo.2.2.2.2⟩
          exact Or.inr (Or.inr ⟨w, y, hwu, hwv, hwA, hwB, hyN, hxw, hwy⟩)
  have hsame_funnel : ∀ x1 ∈ NstarA a2, ∀ x2 ∈ NstarA a2, x1 ≠ x2 →
      ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
      (∃ y1 ∈ NstarB b1, G.Adj x1 y1) → ¬ (∃ y2 ∈ NstarB b2, G.Adj x2 y2) := by
    intro x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne ⟨y1, hy1, hxy1⟩ ⟨y2, hy2, hxy2⟩
    have hx1o := hNstarA_out a2 ha2 x1 hx1
    have hx2o := hNstarA_out a2 ha2 x2 hx2
    have hy1o := hNstarB_out b1 hb1 y1 hy1
    have hy2o := hNstarB_out b2 hb2 y2 hy2
    have hyne : y1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1 (h ▸ hy2)
    have hx1y2 : x1 ≠ y2 := fun h => hx_not_NstarB x1 hx1 b2 hb2 (h ▸ hy2)
    have hx2y1 : x2 ≠ y1 := fun h => hx_not_NstarB x2 hx2 b1 hb1 (h ▸ hy1)
    have hmb1 := hmemB b1 hb1
    have hmb2 := hmemB b2 hb2
    apply hno8 a2 x1 y1 b1 v b2 y2 x2
      hx1o.1 hxy1 hy1o.1.symm hmb1.1.symm hmb2.1 hy2o.1 hxy2.symm hx2o.1.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨fun h => hx1o.2.2.2.1 (h ▸ ha2), fun h => hy1o.2.2.2.1 (h ▸ ha2),
        fun h => hAB_disj a2 ha2 (h ▸ hb1), hma2.2.1, fun h => hAB_disj a2 ha2 (h ▸ hb2),
        fun h => hy2o.2.2.2.1 (h ▸ ha2), fun h => hx2o.2.2.2.1 (h ▸ ha2)⟩,
      ⟨G.ne_of_adj hxy1, fun h => hx1o.2.2.2.2 (h ▸ hb1), hx1o.2.2.1,
        fun h => hx1o.2.2.2.2 (h ▸ hb2), hx1y2, hxne⟩,
      ⟨fun h => hy1o.2.2.2.2 (h ▸ hb1), hy1o.2.2.1, fun h => hy1o.2.2.2.2 (h ▸ hb2),
        hyne, hx2y1.symm⟩,
      ⟨hmb1.2.2, hbne, fun h => hy2o.2.2.2.2 (h ▸ hb1), fun h => hx2o.2.2.2.2 (h ▸ hb1)⟩,
      ⟨hmb2.2.2.symm, hy2o.2.2.1.symm, hx2o.2.2.1.symm⟩,
      ⟨fun h => hy2o.2.2.2.2 (h ▸ hb2), fun h => hx2o.2.2.2.2 (h ▸ hb2)⟩,
      (G.ne_of_adj hxy2).symm⟩
  have hno_d3out : ∀ x ∈ NstarA a2, ∀ b ∈ B,
      ¬ ∃ w y, w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧ y ∈ NstarB b ∧ G.Adj x w ∧ G.Adj w y := by
    intro x hx b hb ⟨w, y, hwu, hwv, hwA, hwB, hy, hxw, hwy⟩
    have hxo := hNstarA_out a2 ha2 x hx
    have hyo := hNstarB_out b hb y hy
    have hmb := hmemB b hb
    apply hno8 u a' a2 x w y b v
      hma'.1 ha2a'.symm hxo.1 hxw hwy hyo.1.symm hmb.1.symm huv.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨hma'.2.2.symm, hma2.2.2.symm, hxo.2.1.symm, hwu.symm, hyo.2.1.symm, hmb.2.1.symm, huv_ne⟩,
      ⟨ha2_ne_a'.symm, fun h => hxo.2.2.2.1 (h ▸ ha'), fun h => hwA (h ▸ ha'),
        fun h => hyo.2.2.2.1 (h ▸ ha'), fun h => hAB_disj a' ha' (h ▸ hb), hma'.2.1⟩,
      ⟨fun h => hxo.2.2.2.1 (h ▸ ha2), fun h => hwA (h ▸ ha2), fun h => hyo.2.2.2.1 (h ▸ ha2),
        fun h => hAB_disj a2 ha2 (h ▸ hb), hma2.2.1⟩,
      ⟨G.ne_of_adj hxw, fun h => hx_not_NstarB x hx b hb (h ▸ hy),
        fun h => hxo.2.2.2.2 (h ▸ hb), hxo.2.2.1⟩,
      ⟨G.ne_of_adj hwy, fun h => hwB (h ▸ hb), hwv⟩,
      ⟨fun h => hyo.2.2.2.2 (h ▸ hb), hyo.2.2.1⟩, hmb.2.2⟩
  have hno_tri_tri : ∀ x ∈ NstarA a2, ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → G.Adj b1 b2 →
      ¬ ∃ y ∈ NstarB b1, G.Adj x y := by
    intro x hx b1 hb1 b2 hb2 hbne hb12 ⟨y, hy, hxy⟩
    have hxo := hNstarA_out a2 ha2 x hx
    have hyo := hNstarB_out b1 hb1 y hy
    have hmb1 := hmemB b1 hb1
    have hmb2 := hmemB b2 hb2
    apply hno8 u a' a2 x y b1 b2 v
      hma'.1 ha2a'.symm hxo.1 hxy hyo.1.symm hb12 hmb2.1.symm huv.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨hma'.2.2.symm, hma2.2.2.symm, hxo.2.1.symm, hyo.2.1.symm, hmb1.2.1.symm, hmb2.2.1.symm, huv_ne⟩,
      ⟨ha2_ne_a'.symm, fun h => hxo.2.2.2.1 (h ▸ ha'), fun h => hyo.2.2.2.1 (h ▸ ha'),
        fun h => hAB_disj a' ha' (h ▸ hb1), fun h => hAB_disj a' ha' (h ▸ hb2), hma'.2.1⟩,
      ⟨fun h => hxo.2.2.2.1 (h ▸ ha2), fun h => hyo.2.2.2.1 (h ▸ ha2),
        fun h => hAB_disj a2 ha2 (h ▸ hb1), fun h => hAB_disj a2 ha2 (h ▸ hb2), hma2.2.1⟩,
      ⟨G.ne_of_adj hxy, fun h => hxo.2.2.2.2 (h ▸ hb1), fun h => hxo.2.2.2.2 (h ▸ hb2), hxo.2.2.1⟩,
      ⟨fun h => hyo.2.2.2.2 (h ▸ hb1), fun h => hyo.2.2.2.2 (h ▸ hb2), hyo.2.2.1⟩,
      ⟨hbne, hmb1.2.2⟩, hmb2.2.2⟩
  have hB_indep : ∀ b1 ∈ B, ∀ b2 ∈ B, ¬ G.Adj b1 b2 := by
    intro b1 hb1 b2 hb2 hb12
    have hx_pos : 0 < (NstarA a2).card := by
      have h1 := hNstarA_card_ge a2 ha2 ha2_ne
      have h2 := hA_max1 a2 ha2
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hx_pos
    rcases hshort x hx b1 hb1 with h | ⟨b', hb', hbb', hy'⟩ | h
    · exact hno_tri_tri x hx b1 hb1 b2 hb2 (G.ne_of_adj hb12) hb12 h
    · exact hno_tri_tri x hx b' hb' b1 hb1 (G.ne_of_adj hbb') hbb' hy'
    · exact hno_d3out x hx b1 hb1 h
  have hall_hit : ∀ x ∈ NstarA a2, ∀ b ∈ B, ∃ y ∈ NstarB b, G.Adj x y := by
    intro x hx b hb
    rcases hshort x hx b hb with h | ⟨b', hb', hbb', _⟩ | h
    · exact h
    · exact absurd hbb' (hB_indep b' hb' b hb)
    · exact absurd h (hno_d3out x hx b hb)
  have hNstarA_le1 : (NstarA a2).card ≤ 1 := by
    by_contra hlt
    have h1lt : 1 < (NstarA a2).card := by omega
    obtain ⟨x1, hx1, x2, hx2, hxne⟩ := Finset.one_lt_card.mp h1lt
    obtain ⟨b1, hb1, b2, hb2, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    exact hsame_funnel x1 hx1 x2 hx2 hxne b1 hb1 b2 hb2 hbne
      (hall_hit x1 hx1 b1 hb1) (hall_hit x2 hx2 b2 hb2)
  have hNstarA_eq1 : (NstarA a2).card = 1 := by
    have h1 := hNstarA_card_ge a2 ha2 ha2_ne
    have h2 := hA_max1 a2 ha2
    omega
  obtain ⟨x, hNx_eq⟩ := Finset.card_eq_one.mp hNstarA_eq1
  have hx : x ∈ NstarA a2 := by rw [hNx_eq]; simp
  refine ⟨hB_indep, x, hx, hNx_eq, ?_, hall_hit x hx⟩
  intro t ht
  by_cases htu : t = u
  · exact Or.inl htu
  by_cases htA : t ∈ A
  · right; left
    exact common_eq hc4 hma2.2.2.symm (hmemA t htA).1 ht.symm hma'.1 ha2a'.symm
  · right; right
    have htN : t ∈ NstarA a2 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a2 t).mpr ht, htu, htA⟩
    rw [hNx_eq, Finset.mem_singleton] at htN
    exact htN

lemma star_of_clean_edge {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno8 : ∀ a b c d e f g h : V,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
      G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      [a, b, c, d, e, f, g, h].Nodup → False)
    (u v : V) (hu_ne : u ≠ r) (_hv_ne : v ≠ r)
    (huv : G.Adj u v) (hnt : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    (∃ a1 ∈ (G.neighborFinset u).erase v, ∀ a ∈ (G.neighborFinset u).erase v, a ≠ a1 →
      ∀ b ∈ (G.neighborFinset v).erase u,
        ∀ x, G.Adj a x → x ≠ u → x ∉ (G.neighborFinset u).erase v →
          ¬ (G.Adj b x ∧ x ≠ v ∧ x ∉ (G.neighborFinset v).erase u)) ∨
    (∃ b1 ∈ (G.neighborFinset v).erase u, ∀ b ∈ (G.neighborFinset v).erase u, b ≠ b1 →
      ∀ a ∈ (G.neighborFinset u).erase v,
        ∀ x, G.Adj b x → x ≠ v → x ∉ (G.neighborFinset v).erase u →
          ¬ (G.Adj a x ∧ x ≠ u ∧ x ∉ (G.neighborFinset u).erase v)) := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hmemA : ∀ a ∈ A, G.Adj u a ∧ a ≠ v ∧ a ≠ u := by
    intro a ha
    have h1 := Finset.mem_erase.mp ha
    have h2 := (G.mem_neighborFinset u a).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hmemB : ∀ b ∈ B, G.Adj v b ∧ b ≠ u ∧ b ≠ v := by
    intro b hb
    have h1 := Finset.mem_erase.mp hb
    have h2 := (G.mem_neighborFinset v b).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hA_ge2 : 2 ≤ A.card := by
    have hu_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have h3 := hdeg u hu_ne
    rw [← G.card_neighborFinset_eq_degree] at h3
    change 2 ≤ ((G.neighborFinset u).erase v).card
    rw [Finset.card_erase_of_mem hu_mem]
    omega
  have hAB_disj : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    hnt a ⟨(hmemA a ha).1, (hmemB a hb).1⟩
  let M : {a // a ∈ A} → {b // b ∈ B} → Prop := fun a b =>
    ∃ x, G.Adj a.1 x ∧ x ≠ u ∧ x ∉ A ∧ G.Adj b.1 x ∧ x ≠ v ∧ x ∉ B
  have hno_M2 : ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 → M a1 b1 → ¬ M a2 b2 := by
    intro a1 a2 b1 b2 hane hbne ⟨x1, ha1x1, hx1u, hx1A, hb1x1, hx1v, hx1B⟩
      ⟨x2, ha2x2, hx2u, hx2A, hb2x2, hx2v, hx2B⟩
    have ha12 : a1.1 ≠ a2.1 := fun h => hane (Subtype.ext h)
    have hb12 : b1.1 ≠ b2.1 := fun h => hbne (Subtype.ext h)
    have hxne : x1 ≠ x2 := fun h =>
      hb12 (common_eq hc4 hx1v.symm (hmemB b1.1 b1.2).1 hb1x1 (hmemB b2.1 b2.2).1 (h ▸ hb2x2))
    have hma1 := hmemA a1.1 a1.2
    have hma2 := hmemA a2.1 a2.2
    have hmb1 := hmemB b1.1 b1.2
    have hmb2 := hmemB b2.1 b2.2
    apply hno8 u a1.1 x1 b1.1 v b2.1 x2 a2.1
      hma1.1 ha1x1 hb1x1.symm hmb1.1.symm hmb2.1 hb2x2 ha2x2.symm hma2.1.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨hma1.2.2.symm, hx1u.symm, hmb1.2.1.symm, huv_ne, hmb2.2.1.symm, hx2u.symm, hma2.2.2.symm⟩,
      ⟨G.ne_of_adj ha1x1, fun h => hAB_disj a1.1 a1.2 (h ▸ b1.2), hma1.2.1,
        fun h => hAB_disj a1.1 a1.2 (h ▸ b2.2), fun h => hx2A (h ▸ a1.2), ha12⟩,
      ⟨G.ne_of_adj hb1x1.symm, hx1v, fun h => hx1B (h ▸ b2.2), hxne, fun h => hx1A (h ▸ a2.2)⟩,
      ⟨hmb1.2.2, hb12, fun h => hx2B (h ▸ b1.2), fun h => hAB_disj a2.1 a2.2 (h ▸ b1.2)⟩,
      ⟨hmb2.2.2.symm, hx2v.symm, hma2.2.1.symm⟩,
      ⟨G.ne_of_adj hb2x2, fun h => hAB_disj a2.1 a2.2 (h ▸ b2.2)⟩,
      (G.ne_of_adj ha2x2).symm⟩
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  rcases bipartite_star_of_no_M2 ⟨a0, ha0⟩ M hno_M2 with ⟨a1, ha1_star⟩ | ⟨b1, hb1_star⟩
  · left
    refine ⟨a1.1, a1.2, fun a ha hane b hb x hax hxu hxA ⟨hbx, hxv, hxB⟩ => ?_⟩
    exact hane (congrArg Subtype.val (ha1_star ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hax, hxu, hxA, hbx, hxv, hxB⟩))
  · right
    refine ⟨b1.1, b1.2, fun b hb hbne a ha x hbx hxv hxB ⟨hax, hxu, hxA⟩ => ?_⟩
    exact hbne (congrArg Subtype.val (hb1_star ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hax, hxu, hxA, hbx, hxv, hxB⟩))

lemma safe_r_clean_edge_false {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hr : G.degree r = 2) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hdiam : ∀ x y : V, x = y ∨ G.Adj x y ∨ (∃ w, G.Adj x w ∧ G.Adj w y) ∨
      (∃ w z, G.Adj x w ∧ G.Adj w z ∧ G.Adj z y))
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno8 : ∀ a b c d e f g h : V,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
      G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      [a, b, c, d, e, f, g, h].Nodup → False)
    (u v : V) (hu_ne : u ≠ r) (hv_ne : v ≠ r)
    (huv : G.Adj u v) (hnt : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w))
    (hrA : r ∉ (G.neighborFinset u).erase v)
    (hrB : r ∉ (G.neighborFinset v).erase u)
    (hno_uv : ∀ a2 ∈ (G.neighborFinset u).erase v,
      (∀ b ∈ (G.neighborFinset v).erase u, ∀ x, G.Adj a2 x → x ≠ u → x ∉ (G.neighborFinset u).erase v →
        ¬ (G.Adj b x ∧ x ≠ v ∧ x ∉ (G.neighborFinset v).erase u)) →
      ¬ (G.Adj a2 r ∧
        ∃ x1 ∈ (G.neighborFinset a2).filter (fun x => x ≠ u ∧ x ∉ (G.neighborFinset u).erase v),
          G.Adj r x1 ∧ ∃ b1 b2, b1 ∈ (G.neighborFinset v).erase u ∧ b2 ∈ (G.neighborFinset v).erase u ∧
            b1 ≠ b2 ∧
            (∃ y1 ∈ (G.neighborFinset b1).filter (fun y => y ≠ v ∧ y ∉ (G.neighborFinset v).erase u), G.Adj x1 y1) ∧
            (∃ y2 ∈ (G.neighborFinset b2).filter (fun y => y ≠ v ∧ y ∉ (G.neighborFinset v).erase u), G.Adj x1 y2)))
    (hno_vu : ∀ b2 ∈ (G.neighborFinset v).erase u,
      (∀ a ∈ (G.neighborFinset u).erase v, ∀ x, G.Adj b2 x → x ≠ v → x ∉ (G.neighborFinset v).erase u →
        ¬ (G.Adj a x ∧ x ≠ u ∧ x ∉ (G.neighborFinset u).erase v)) →
      ¬ (G.Adj b2 r ∧
        ∃ x1 ∈ (G.neighborFinset b2).filter (fun x => x ≠ v ∧ x ∉ (G.neighborFinset v).erase u),
          G.Adj r x1 ∧ ∃ a1 a2, a1 ∈ (G.neighborFinset u).erase v ∧ a2 ∈ (G.neighborFinset u).erase v ∧
            a1 ≠ a2 ∧
            (∃ y1 ∈ (G.neighborFinset a1).filter (fun y => y ≠ u ∧ y ∉ (G.neighborFinset u).erase v), G.Adj x1 y1) ∧
            (∃ y2 ∈ (G.neighborFinset a2).filter (fun y => y ≠ u ∧ y ∉ (G.neighborFinset u).erase v), G.Adj x1 y2))) :
    False := by
  rcases star_of_clean_edge G r hdeg hc4 hno8 u v hu_ne hv_ne huv hnt with
    ⟨a1, ha1, hstar_uv⟩ | ⟨b1, hb1, hstar_vu⟩
  · have hA_ge2 : 2 ≤ ((G.neighborFinset u).erase v).card := by
      have hm : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have h3 := hdeg u hu_ne
      rw [← G.card_neighborFinset_eq_degree] at h3
      rw [Finset.card_erase_of_mem hm]
      omega
    obtain ⟨a2, ha2_mem⟩ := Finset.card_pos.mp
      (by have hc := Finset.card_erase_add_one ha1; omega : 0 < (((G.neighborFinset u).erase v).erase a1).card)
    have ha2e := Finset.mem_erase.mp ha2_mem
    have ha2_ne_r : a2 ≠ r := fun h => hrA (h ▸ ha2e.2)
    have hunb := hstar_uv a2 ha2e.2 ha2e.1
    exact no_diam_le_three_away G r u v a2 hr hdeg hdiam hc4 hno8 hv_ne ha2_ne_r huv hnt ha2e.2
      ⟨a1, ha1, hstar_uv⟩ hunb (fun _ => Or.inl hrB) (fun _ _ _ c2 hc2 _ h => hrB (h ▸ hc2))
      (hno_uv a2 ha2e.2 hunb)
  · have hB_ge2 : 2 ≤ ((G.neighborFinset v).erase u).card := by
      have hm : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
      have h3 := hdeg v hv_ne
      rw [← G.card_neighborFinset_eq_degree] at h3
      rw [Finset.card_erase_of_mem hm]
      omega
    obtain ⟨b2, hb2_mem⟩ := Finset.card_pos.mp
      (by have hc := Finset.card_erase_add_one hb1; omega : 0 < (((G.neighborFinset v).erase u).erase b1).card)
    have hb2e := Finset.mem_erase.mp hb2_mem
    have hb2_ne_r : b2 ≠ r := fun h => hrB (h ▸ hb2e.2)
    have hunb := hstar_vu b2 hb2e.2 hb2e.1
    exact no_diam_le_three_away G r v u b2 hr hdeg hdiam hc4 hno8 hu_ne hb2_ne_r huv.symm
      (fun w ⟨hw1, hw2⟩ => hnt w ⟨hw2, hw1⟩) hb2e.2
      ⟨b1, hb1, hstar_vu⟩ hunb (fun _ => Or.inl hrA) (fun _ _ _ c2 hc2 _ h => hrA (h ▸ hc2))
      (hno_vu b2 hb2e.2 hunb)

lemma disjoint_r_clean_edge_false {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hr : G.degree r = 2) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hdiam : ∀ x y : V, x = y ∨ G.Adj x y ∨ (∃ w, G.Adj x w ∧ G.Adj w y) ∨
      (∃ w z, G.Adj x w ∧ G.Adj w z ∧ G.Adj z y))
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno8 : ∀ a b c d e f g h : V,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
      G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      [a, b, c, d, e, f, g, h].Nodup → False)
    (u v : V) (hu_ne : u ≠ r) (hv_ne : v ≠ r)
    (huv : G.Adj u v) (hnt : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w))
    (hrA : r ∉ (G.neighborFinset u).erase v)
    (hrB : r ∉ (G.neighborFinset v).erase u)
    (hrNA : ∀ a ∈ (G.neighborFinset u).erase v, ¬ G.Adj a r)
    (hrNB : ∀ b ∈ (G.neighborFinset v).erase u, ¬ G.Adj b r) :
    False :=
  safe_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 u v hu_ne hv_ne huv hnt hrA hrB
    (fun a2 ha2 _ ⟨ha2r, _⟩ => hrNA a2 ha2 ha2r)
    (fun b2 hb2 _ ⟨hb2r, _⟩ => hrNB b2 hb2 hb2r)

lemma clean_edge_oriented {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hr : G.degree r = 2) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hdiam : ∀ x y : V, x = y ∨ G.Adj x y ∨ (∃ w, G.Adj x w ∧ G.Adj w y) ∨
      (∃ w z, G.Adj x w ∧ G.Adj w z ∧ G.Adj z y))
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno8 : ∀ a b c d e f g h : V,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
      G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      [a, b, c, d, e, f, g, h].Nodup → False)
    (u v : V) (hu_ne : u ≠ r) (hv_ne : v ≠ r)
    (huv : G.Adj u v) (hnt : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w))
    (hstar : ∃ a1 ∈ (G.neighborFinset u).erase v, ∀ a ∈ (G.neighborFinset u).erase v, a ≠ a1 →
      ∀ b ∈ (G.neighborFinset v).erase u,
        ∀ x, G.Adj a x → x ≠ u → x ∉ (G.neighborFinset u).erase v →
          ¬ (G.Adj b x ∧ x ≠ v ∧ x ∉ (G.neighborFinset v).erase u)) :
    False := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  let NstarA : V → Finset V := fun a => (G.neighborFinset a).filter (fun x => x ≠ u ∧ x ∉ A)
  let NstarB : V → Finset V := fun b => (G.neighborFinset b).filter (fun y => y ≠ v ∧ y ∉ B)
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hmemA : ∀ a ∈ A, G.Adj u a ∧ a ≠ v ∧ a ≠ u := by
    intro a ha
    have h1 := Finset.mem_erase.mp ha
    have h2 := (G.mem_neighborFinset u a).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hmemB : ∀ b ∈ B, G.Adj v b ∧ b ≠ u ∧ b ≠ v := by
    intro b hb
    have h1 := Finset.mem_erase.mp hb
    have h2 := (G.mem_neighborFinset v b).mp h1.2
    exact ⟨h2, h1.1, (G.ne_of_adj h2).symm⟩
  have hA_ge2 : 2 ≤ A.card := by
    have hm : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have h3 := hdeg u hu_ne
    rw [← G.card_neighborFinset_eq_degree] at h3
    change 2 ≤ ((G.neighborFinset u).erase v).card
    rw [Finset.card_erase_of_mem hm]
    omega
  have hB_ge2 : 2 ≤ B.card := by
    have hm : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have h3 := hdeg v hv_ne
    rw [← G.card_neighborFinset_eq_degree] at h3
    change 2 ≤ ((G.neighborFinset v).erase u).card
    rw [Finset.card_erase_of_mem hm]
    omega
  have hAB_disj : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    hnt a ⟨(hmemA a ha).1, (hmemB a hb).1⟩
  have hAB_nadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    rcases hc4 u a b v (hmemA a ha).1 hab (hmemB b hb).1.symm huv.symm with h | h
    · exact (hmemB b hb).2.1 h.symm
    · exact (hmemA a ha).2.1 h
  have hNstarA_out : ∀ a ∈ A, ∀ x ∈ NstarA a, G.Adj a x ∧ x ≠ u ∧ x ≠ v ∧ x ∉ A ∧ x ∉ B := by
    intro a ha x hx
    have h1 := Finset.mem_filter.mp hx
    have hax := (G.mem_neighborFinset a x).mp h1.1
    have hxv : x ≠ v := fun h => hnt a ⟨(hmemA a ha).1, (h ▸ hax).symm⟩
    have hxB : x ∉ B := fun hxB => hAB_nadj a ha x hxB hax
    exact ⟨hax, h1.2.1, hxv, h1.2.2, hxB⟩
  have hNstarB_out : ∀ b ∈ B, ∀ y ∈ NstarB b, G.Adj b y ∧ y ≠ v ∧ y ≠ u ∧ y ∉ A ∧ y ∉ B := by
    intro b hb y hy
    have h1 := Finset.mem_filter.mp hy
    have hby := (G.mem_neighborFinset b y).mp h1.1
    have hyu : y ≠ u := fun h => hnt b ⟨(h ▸ hby).symm, (hmemB b hb).1⟩
    have hyA : y ∉ A := fun hyA => hAB_nadj y hyA b hb hby.symm
    exact ⟨hby, h1.2.1, hyu, hyA, h1.2.2⟩
  have hNstarB_disj : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → ∀ y, y ∈ NstarB b1 → y ∉ NstarB b2 := by
    intro b1 hb1 b2 hb2 hbne y hy1 hy2
    exact hbne (common_eq hc4 (hNstarB_out b1 hb1 y hy1).2.1.symm (hmemB b1 hb1).1 (hNstarB_out b1 hb1 y hy1).1
      (hmemB b2 hb2).1 (hNstarB_out b2 hb2 y hy2).1)
  have hdeg_r_eq2 : ∀ x y, G.Adj r x → G.Adj r y → x ≠ y → ∀ z, G.Adj r z → z = x ∨ z = y := by
    intro x y hrx hry hxy z hrz
    have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset r := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [G.mem_neighborFinset]
      rcases hw with rfl | rfl <;> assumption
    have hcard : (G.neighborFinset r).card ≤ ({x, y} : Finset V).card := by
      rw [G.card_neighborFinset_eq_degree, hr, Finset.card_pair hxy]
    have hEq : G.neighborFinset r = {x, y} := (Finset.eq_of_subset_of_card_le hsub hcard).symm
    have hz : z ∈ ({x, y} : Finset V) := by rw [← hEq, G.mem_neighborFinset]; exact hrz
    simpa using hz
  have hB_nbr1 : ∀ b ∈ B, ∀ c1 ∈ B, ∀ c2 ∈ B, G.Adj b c1 → G.Adj b c2 → c1 = c2 := by
    intro b hb c1 hc1 c2 hc2 h1 h2
    exact common_eq hc4 (hmemB b hb).2.2.symm (hmemB c1 hc1).1 h1.symm (hmemB c2 hc2).1 h2.symm
  obtain ⟨a1, ha1, hstar_prop⟩ := hstar
  by_cases hcase1 : ∃ a2 ∈ A.erase a1, a2 ≠ r
  · -- Case 1: there exists a2 ∈ A \ {a1} with a2 ≠ r
    obtain ⟨a2, ha2e, ha2_ne_r⟩ := hcase1
    have ha2m := Finset.mem_erase.mp ha2e
    have ha2 : a2 ∈ A := ha2m.2
    have hunb := hstar_prop a2 ha2 ha2m.1
    have hma2 := hmemA a2 ha2
    by_cases hrB : r ∈ B
    · -- Subcase 1.2: r ∈ B
      have hABr : ¬ G.Adj a2 r := hAB_nadj a2 ha2 r hrB
      by_cases hc1B : ∃ c1 ∈ B, G.Adj c1 r
      · -- Subcase 1.2b: ∃ c1 ∈ B, G.Adj c1 r
        obtain ⟨c1, hc1, hc1r⟩ := hc1B
        have hc1_ne_r : c1 ≠ r := G.ne_of_adj hc1r
        have hNr : ∀ z, G.Adj r z → z = v ∨ z = c1 :=
          hdeg_r_eq2 v c1 (hmemB r hrB).1.symm hc1r.symm (hmemB c1 hc1).2.2.symm
        have ha2_indep : ∀ a' ∈ A, ¬ G.Adj a2 a' := by
          intro a' ha' ha2a'
          obtain ⟨hB_indep, _⟩ := a2_nbrA_info G r u v a2 a' hdeg hdiam hc4 hno8 hv_ne ha2_ne_r
            huv hnt ha2 ha' ha2a' hunb
          exact hB_indep c1 hc1 r hrB hc1r
        have hNstarA_pos : 0 < (NstarA a2).card := by
          have h3 := hdeg a2 ha2_ne_r
          rw [← G.card_neighborFinset_eq_degree] at h3
          have hsub : G.neighborFinset a2 ⊆ insert u (NstarA a2) := by
            intro t ht
            rw [G.mem_neighborFinset] at ht
            rw [Finset.mem_insert]
            by_cases htu : t = u
            · exact Or.inl htu
            · by_cases htA : t ∈ A
              · exact absurd ht (ha2_indep t htA)
              · exact Or.inr (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a2 t).mpr ht, htu, htA⟩)
          have hc := Finset.card_le_card hsub
          have hc2 := Finset.card_insert_le u (NstarA a2)
          omega
        have hall_hit_c1 : ∀ x ∈ NstarA a2, ∃ y ∈ NstarB c1, G.Adj x y := by
          intro x hx
          have hxo := hNstarA_out a2 ha2 x hx
          have hxc1_ne : x ≠ c1 := fun h => hxo.2.2.2.2 (h ▸ hc1)
          have hxc1_nadj : ¬ G.Adj x c1 := fun h =>
            hunb c1 hc1 x hxo.1 hxo.2.1 hxo.2.2.2.1 ⟨h.symm, hxo.2.2.1, hxo.2.2.2.2⟩
          rcases hdiam x c1 with rfl | h1 | ⟨w, hxw, hwc1⟩ | ⟨w, z, hxw, hwz, hzc1⟩
          · exact absurd rfl hxc1_ne
          · exact absurd h1 hxc1_nadj
          · by_cases hwv : w = v
            · exact absurd (hwv ▸ hxw) (fun h => hxo.2.1 (common_eq hc4 hma2.2.1 hxo.1 h hma2.1.symm huv))
            by_cases hwB : w ∈ B
            · exact absurd hxw (fun h => hunb w hwB x hxo.1 hxo.2.1 hxo.2.2.2.1 ⟨h.symm, hxo.2.2.1, hxo.2.2.2.2⟩)
            · exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset c1 w).mpr hwc1.symm, hwv, hwB⟩, hxw⟩
          · by_cases hzv : z = v
            · have hwu : w ≠ u := fun h => hxo.2.2.2.1
                (Finset.mem_erase.mpr ⟨hxo.2.2.1, (G.mem_neighborFinset u x).mpr (h ▸ hxw.symm)⟩)
              have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr (hzv ▸ hwz.symm)⟩
              exact absurd hxw (fun h => hunb w hwB x hxo.1 hxo.2.1 hxo.2.2.2.1 ⟨h.symm, hxo.2.2.1, hxo.2.2.2.2⟩)
            by_cases hzB : z ∈ B
            · have hzr : z ≠ r := by
                intro hzr_eq
                rcases hNr w (hzr_eq ▸ hwz).symm with hwu | hwc1
                · exact hxo.2.1 (common_eq hc4 hma2.2.1 hxo.1 (hwu ▸ hxw) hma2.1.symm huv)
                · exact hxc1_nadj (hwc1 ▸ hxw)
              by_cases hwv : w = v
              · exact absurd (hwv ▸ hxw) (fun h => hxo.2.1 (common_eq hc4 hma2.2.1 hxo.1 h hma2.1.symm huv))
              by_cases hwB : w ∈ B
              · exact absurd hxw (fun h => hunb w hwB x hxo.1 hxo.2.1 hxo.2.2.2.1 ⟨h.symm, hxo.2.2.1, hxo.2.2.2.2⟩)
              · exfalso
                have hwu : w ≠ u := fun h => hxo.2.2.2.1
                  (Finset.mem_erase.mpr ⟨hxo.2.2.1, (G.mem_neighborFinset u x).mpr (h ▸ hxw.symm)⟩)
                have hwA : w ∉ A := fun h => hAB_nadj w h z hzB hwz
                have hw_ne_c1 : w ≠ c1 := fun h => hwB (h ▸ hc1)
                have hw_ne_r : w ≠ r := fun h => hwB (h ▸ hrB)
                have hmz := hmemB z hzB
                have hmc1 := hmemB c1 hc1
                have hmr := hmemB r hrB
                apply hno8 u a2 x w z c1 r v
                  hma2.1 hxo.1 hxw hwz hzc1 hc1r hmr.1.symm huv.symm
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨hma2.2.2.symm, hxo.2.1.symm, hwu.symm, hmz.2.1.symm, hmc1.2.1.symm, hmr.2.1.symm, huv_ne⟩,
                  ⟨G.ne_of_adj hxo.1, fun h => hAB_nadj a2 ha2 z hzB (h ▸ hwz), fun h => hAB_disj a2 ha2 (h ▸ hzB),
                    fun h => hAB_disj a2 ha2 (h ▸ hc1), fun h => hAB_disj a2 ha2 (h ▸ hrB), hma2.2.1⟩,
                  ⟨G.ne_of_adj hxw, fun h => hxo.2.2.2.2 (h ▸ hzB), fun h => hxo.2.2.2.2 (h ▸ hc1),
                    fun h => hxo.2.2.2.2 (h ▸ hrB), hxo.2.2.1⟩,
                  ⟨G.ne_of_adj hwz, hw_ne_c1, hw_ne_r, hwv⟩,
                  ⟨G.ne_of_adj hzc1, hzr, hmz.2.2⟩, ⟨hc1_ne_r, hmc1.2.2⟩, hmr.2.2⟩
            · exfalso
              have hz_mem : z ∈ NstarB c1 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset c1 z).mpr hzc1.symm, hzv, hzB⟩
              have hzo := hNstarB_out c1 hc1 z hz_mem
              have hw_ne_u : w ≠ u := fun h => hxo.2.2.2.1
                (Finset.mem_erase.mpr ⟨hxo.2.2.1, (G.mem_neighborFinset u x).mpr (h ▸ hxw.symm)⟩)
              have hw_ne_v : w ≠ v := fun h => hxo.2.1 (common_eq hc4 hma2.2.1 hxo.1 (h ▸ hxw) hma2.1.symm huv)
              have hw_ne_a2 : w ≠ a2 := fun h =>
                hunb c1 hc1 z (h ▸ hwz) hzo.2.2.1 hzo.2.2.2.1 ⟨hzc1.symm, hzv, hzB⟩
              have hw_not_B : w ∉ B := fun hwB =>
                hunb w hwB x hxo.1 hxo.2.1 hxo.2.2.2.1 ⟨hxw.symm, hxo.2.2.1, hxo.2.2.2.2⟩
              have hmc1 := hmemB c1 hc1
              have hmr := hmemB r hrB
              apply hno8 u a2 x w z c1 r v
                hma2.1 hxo.1 hxw hwz hzo.1.symm hc1r hmr.1.symm huv.symm
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨hma2.2.2.symm, hxo.2.1.symm, hw_ne_u.symm, hzo.2.2.1.symm, hmc1.2.1.symm, hmr.2.1.symm, huv_ne⟩,
                ⟨G.ne_of_adj hxo.1, hw_ne_a2.symm, fun h => hzo.2.2.2.1 (h ▸ ha2),
                  fun h => hAB_disj a2 ha2 (h ▸ hc1), fun h => hAB_disj a2 ha2 (h ▸ hrB), hma2.2.1⟩,
                ⟨G.ne_of_adj hxw, fun h => hxc1_nadj (h ▸ hzo.1.symm), fun h => hxo.2.2.2.2 (h ▸ hc1),
                  fun h => hxo.2.2.2.2 (h ▸ hrB), hxo.2.2.1⟩,
                ⟨G.ne_of_adj hwz, fun h => hw_not_B (h ▸ hc1), fun h => hw_not_B (h ▸ hrB), hw_ne_v⟩,
                ⟨G.ne_of_adj hzo.1.symm, fun h => hzo.2.2.2.2 (h ▸ hrB), hzo.2.1⟩,
                ⟨hc1_ne_r, hmc1.2.2⟩, hmr.2.2⟩
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hNstarA_pos
        have hx1o := hNstarA_out a2 ha2 x1 hx1
        have hx1_ne_r : x1 ≠ r := fun h => hx1o.2.2.2.2 (h ▸ hrB)
        have hnt_a2x1 : ∀ t, ¬ (G.Adj a2 t ∧ G.Adj x1 t) := by
          intro t ⟨ha2t, hx1t⟩
          by_cases htu : t = u
          · exact hx1o.2.2.2.1 (Finset.mem_erase.mpr ⟨hx1o.2.2.1, (G.mem_neighborFinset u x1).mpr (htu ▸ hx1t.symm)⟩)
          by_cases htA : t ∈ A
          · exact ha2_indep t htA ha2t
          · have ht_mem : t ∈ NstarA a2 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a2 t).mpr ha2t, htu, htA⟩
            have hto := hNstarA_out a2 ha2 t ht_mem
            obtain ⟨y2, hy2, hty2⟩ := hall_hit_c1 t ht_mem
            have hy2o := hNstarB_out c1 hc1 y2 hy2
            have hy2_ne_x1 : y2 ≠ x1 := fun h =>
              hunb c1 hc1 x1 hx1o.1 hx1o.2.1 hx1o.2.2.2.1 ⟨h ▸ hy2o.1, hx1o.2.2.1, hx1o.2.2.2.2⟩
            have hmc1 := hmemB c1 hc1
            have hmr := hmemB r hrB
            apply hno8 u a2 x1 t y2 c1 r v
              hma2.1 hx1o.1 hx1t hty2 hy2o.1.symm hc1r hmr.1.symm huv.symm
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              not_false_eq_true, and_true]
            refine ⟨⟨hma2.2.2.symm, hx1o.2.1.symm, hto.2.1.symm, hy2o.2.2.1.symm, hmc1.2.1.symm, hmr.2.1.symm, huv_ne⟩,
              ⟨G.ne_of_adj hx1o.1, G.ne_of_adj ha2t, fun h => hy2o.2.2.2.1 (h ▸ ha2),
                fun h => hAB_disj a2 ha2 (h ▸ hc1), fun h => hAB_disj a2 ha2 (h ▸ hrB), hma2.2.1⟩,
              ⟨G.ne_of_adj hx1t, hy2_ne_x1.symm, fun h => hx1o.2.2.2.2 (h ▸ hc1),
                fun h => hx1o.2.2.2.2 (h ▸ hrB), hx1o.2.2.1⟩,
              ⟨G.ne_of_adj hty2, fun h => hto.2.2.2.2 (h ▸ hc1), fun h => hto.2.2.2.2 (h ▸ hrB), hto.2.2.1⟩,
              ⟨G.ne_of_adj hy2o.1.symm, fun h => hy2o.2.2.2.2 (h ▸ hrB), hy2o.2.1⟩,
              ⟨hc1_ne_r, hmc1.2.2⟩, hmr.2.2⟩
        apply disjoint_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 a2 x1 ha2_ne_r hx1_ne_r hx1o.1 hnt_a2x1
        · exact fun hm => hABr ((G.mem_neighborFinset a2 r).mp (Finset.mem_erase.mp hm).2)
        · intro hm
          have hxr := (G.mem_neighborFinset x1 r).mp (Finset.mem_erase.mp hm).2
          rcases hNr x1 hxr.symm with hxv | hxc1
          · exact hx1o.2.2.1 hxv
          · exact hx1o.2.2.2.2 (hxc1 ▸ hc1)
        · intro a ha har
          rcases hNr a har.symm with hav | hac1
          · exact hnt a2 ⟨hma2.1, (hav ▸ (G.mem_neighborFinset a2 a).mp (Finset.mem_erase.mp ha).2).symm⟩
          · exact hAB_nadj a2 ha2 c1 hc1 (hac1 ▸ (G.mem_neighborFinset a2 a).mp (Finset.mem_erase.mp ha).2)
        · intro b hb hbr
          have hxb := (G.mem_neighborFinset x1 b).mp (Finset.mem_erase.mp hb).2
          rcases hNr b hbr.symm with hbv | hbc1
          · exact hx1o.2.1 (common_eq hc4 hma2.2.1 hx1o.1 (hbv ▸ hxb) hma2.1.symm huv)
          · exact hunb c1 hc1 x1 hx1o.1 hx1o.2.1 hx1o.2.2.2.1 ⟨(hbc1 ▸ hxb).symm, hx1o.2.2.1, hx1o.2.2.2.2⟩
      · -- Subcase 1.2a: ¬ ∃ c1 ∈ B, G.Adj c1 r
        push Not at hc1B
        have hr_B2a : (∀ a' ∈ A, ¬ G.Adj a2 a') → ∀ c1 ∈ B, ∀ c2 ∈ B, G.Adj c1 c2 → c2 ≠ r := by
          intro _ c1 hc1 c2 _ hc12 he
          exact hc1B c1 hc1 (he ▸ hc12)
        have hno_r_tri : ¬ (G.Adj a2 r ∧
            ∃ x1 ∈ NstarA a2, G.Adj r x1 ∧ ∃ b1 b2, b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧
              (∃ y1 ∈ NstarB b1, G.Adj x1 y1) ∧ (∃ y2 ∈ NstarB b2, G.Adj x1 y2)) :=
          fun ⟨h, _⟩ => hABr h
        by_cases hr_B1 : (∃ a' ∈ A, G.Adj a2 a') → r ∉ B ∨ 3 ≤ B.card
        · exact no_diam_le_three_away G r u v a2 hr hdeg hdiam hc4 hno8 hv_ne ha2_ne_r huv hnt
            ha2 ⟨a1, ha1, hstar_prop⟩ hunb hr_B1 hr_B2a hno_r_tri
        · push Not at hr_B1
          obtain ⟨⟨a', ha', ha2a'⟩, _, _⟩ := hr_B1
          obtain ⟨_, x, hx, _, ha2_nbrs, hall_hit⟩ :=
            a2_nbrA_info G r u v a2 a' hdeg hdiam hc4 hno8 hv_ne ha2_ne_r huv hnt ha2 ha' ha2a' hunb
          have hxo := hNstarA_out a2 ha2 x hx
          have hx_ne_r : x ≠ r := fun h => hxo.2.2.2.2 (h ▸ hrB)
          obtain ⟨yr, hyr, hxyr⟩ := hall_hit r hrB
          have hyro := hNstarB_out r hrB yr hyr
          have hNr : ∀ z, G.Adj r z → z = v ∨ z = yr :=
            hdeg_r_eq2 v yr (hmemB r hrB).1.symm hyro.1 hyro.2.1.symm
          have hnt_a2x : ∀ t, ¬ (G.Adj a2 t ∧ G.Adj x t) := by
            intro t ⟨ha2t, hxt⟩
            rcases ha2_nbrs t ha2t with htu | hta' | htx
            · exact hxo.2.2.2.1 (Finset.mem_erase.mpr ⟨hxo.2.2.1, (G.mem_neighborFinset u x).mpr (htu ▸ hxt).symm⟩)
            · rcases hc4 u a' x a2 (hmemA a' ha').1 (hta' ▸ hxt).symm hxo.1.symm hma2.1.symm with hux | ha'a2
              · exact hxo.2.1 hux.symm
              · exact (G.ne_of_adj ha2a') ha'a2.symm
            · exact (G.ne_of_adj hxt) htx.symm
          apply safe_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 a2 x ha2_ne_r hx_ne_r hxo.1 hnt_a2x
          · exact fun hm => hABr ((G.mem_neighborFinset a2 r).mp (Finset.mem_erase.mp hm).2)
          · intro hm
            have hxr := (G.mem_neighborFinset x r).mp (Finset.mem_erase.mp hm).2
            rcases hNr x hxr.symm with hxv | hxyr'
            · exact hxo.2.2.1 hxv
            · exact (G.ne_of_adj hxyr) hxyr'
          · intro a ha _ ⟨har, _⟩
            have haa2 := (G.mem_neighborFinset a2 a).mp (Finset.mem_erase.mp ha).2
            have ha_ne_x : a ≠ x := (Finset.mem_erase.mp ha).1
            rcases ha2_nbrs a haa2 with hau | haa' | hax
            · exact hnt r ⟨hau ▸ har, (hmemB r hrB).1⟩
            · exact hAB_nadj a' ha' r hrB (haa' ▸ har)
            · exact ha_ne_x hax
          · intro b2 hb2 _ ⟨hb2r, x1, hx1, hrx1, c1, c2, hc1, hc2, hcne, ⟨z1, hz1, hx1z1⟩, ⟨z2, hz2, hx1z2⟩⟩
            have hxb2 := (G.mem_neighborFinset x b2).mp (Finset.mem_erase.mp hb2).2
            have hb2_eq_yr : b2 = yr := by
              rcases hNr b2 hb2r.symm with hb2v | hb2yr
              · exact absurd (common_eq hc4 hma2.2.1 hxo.1 (hb2v ▸ hxb2) hma2.1.symm huv) hxo.2.1
              · exact hb2yr
            have hx1_eq_v : x1 = v := by
              have hne : x1 ≠ b2 := (G.ne_of_adj ((G.mem_neighborFinset b2 x1).mp (Finset.mem_filter.mp hx1).1)).symm
              rcases hNr x1 hrx1 with hx1v | hx1yr
              · exact hx1v
              · exact absurd (hx1yr.trans hb2_eq_yr.symm) hne
            have hc_mem_or : ∀ c ∈ (G.neighborFinset a2).erase x, c = u ∨ c = a' := by
              intro c hc
              have hac := (G.mem_neighborFinset a2 c).mp (Finset.mem_erase.mp hc).2
              have hcx := (Finset.mem_erase.mp hc).1
              rcases ha2_nbrs c hac with hcu | hca' | hcx'
              · exact Or.inl hcu
              · exact Or.inr hca'
              · exact absurd hcx' hcx
            have ha'_hit : ∃ z ∈ (G.neighborFinset a').filter (fun z => z ≠ a2 ∧ z ∉ (G.neighborFinset a2).erase x), G.Adj v z := by
              rcases hc_mem_or c1 hc1 with hc1u | hc1a'
              · rcases hc_mem_or c2 hc2 with hc2u | hc2a'
                · exact absurd (hc1u.trans hc2u.symm) hcne
                · exact ⟨z2, hc2a' ▸ hz2, hx1_eq_v ▸ hx1z2⟩
              · exact ⟨z1, hc1a' ▸ hz1, hx1_eq_v ▸ hx1z1⟩
            obtain ⟨z, hz, hvz⟩ := ha'_hit
            have hzf := Finset.mem_filter.mp hz
            have ha'z := (G.mem_neighborFinset a' z).mp hzf.1
            have hzu : z ≠ u := fun h => (h ▸ hzf.2.2)
              (Finset.mem_erase.mpr ⟨hxo.2.1.symm, (G.mem_neighborFinset a2 u).mpr hma2.1.symm⟩)
            have hzB : z ∈ B := Finset.mem_erase.mpr ⟨hzu, (G.mem_neighborFinset v z).mpr hvz⟩
            exact hAB_nadj a' ha' z hzB ha'z
    · -- Subcase 1.1: r ∉ B
      by_cases hno_r_tri : ¬ (G.Adj a2 r ∧
          ∃ x1 ∈ NstarA a2, G.Adj r x1 ∧ ∃ b1 b2, b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧
            (∃ y1 ∈ NstarB b1, G.Adj x1 y1) ∧ (∃ y2 ∈ NstarB b2, G.Adj x1 y2))
      · exact no_diam_le_three_away G r u v a2 hr hdeg hdiam hc4 hno8 hv_ne ha2_ne_r huv hnt
          ha2 ⟨a1, ha1, hstar_prop⟩ hunb (fun _ => Or.inl hrB) (fun _ _ _ c2 hc2 _ h => hrB (h ▸ hc2)) hno_r_tri
      · push Not at hno_r_tri
        obtain ⟨ha2r, x1, hx1, hrx1, b1, b2, hb1, hb2, hbne, ⟨y1, hy1, hx1y1⟩, ⟨y2, hy2, hx1y2⟩⟩ := hno_r_tri
        have hx1o := hNstarA_out a2 ha2 x1 hx1
        have hy1o := hNstarB_out b1 hb1 y1 hy1
        have hmb1 := hmemB b1 hb1
        have hb1_ne_r : b1 ≠ r := fun h => hrB (h ▸ hb1)
        have hNr : ∀ z, G.Adj r z → z = a2 ∨ z = x1 :=
          hdeg_r_eq2 a2 x1 ha2r.symm hrx1 (G.ne_of_adj hx1o.1)
        have hnt_vb1 : ∀ w, ¬ (G.Adj v w ∧ G.Adj b1 w) := by
          intro w ⟨hvw, hb1w⟩
          by_cases hwu : w = u
          · exact hnt b1 ⟨(hwu ▸ hb1w).symm, hmb1.1⟩
          have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr hvw⟩
          have hwr : w ≠ r := fun h => hrB (h ▸ hwB)
          have hwb1 : w ≠ b1 := (G.ne_of_adj hb1w).symm
          have hru : r ≠ u := hu_ne.symm
          have hra2 : r ≠ a2 := ha2_ne_r.symm
          have hr_not_B : r ∉ B := hrB
          have hry1 : r ≠ y1 := by
            intro h
            rcases hNr b1 ((h ▸ hy1o.1).symm) with h' | h'
            · exact hAB_disj a2 ha2 (h' ▸ hb1)
            · exact hx1o.2.2.2.2 (h' ▸ hb1)
          have ha2y1 : a2 ≠ y1 := fun h => hAB_nadj a2 ha2 b1 hb1 (h ▸ hy1o.1.symm)
          apply hno8 u a2 r x1 y1 b1 w v
            hma2.1 ha2r hrx1 hx1y1 hy1o.1.symm hb1w hvw.symm huv.symm
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨hma2.2.2.symm, hru.symm, hx1o.2.1.symm, hy1o.2.2.1.symm, hmb1.2.1.symm, Ne.symm hwu, huv_ne⟩,
            ⟨ha2_ne_r, G.ne_of_adj hx1o.1, ha2y1, fun h => hAB_disj a2 ha2 (h ▸ hb1),
              fun h => hAB_disj a2 ha2 (h ▸ hwB), hma2.2.1⟩,
            ⟨G.ne_of_adj hrx1, hry1, fun h => hrB (h ▸ hb1), hwr.symm, hv_ne.symm⟩,
            ⟨G.ne_of_adj hx1y1, fun h => hx1o.2.2.2.2 (h ▸ hb1), fun h => hx1o.2.2.2.2 (h ▸ hwB), hx1o.2.2.1⟩,
            ⟨G.ne_of_adj hy1o.1.symm, fun h => hy1o.2.2.2.2 (h ▸ hwB), hy1o.2.1⟩,
            ⟨hwb1.symm, hmb1.2.2⟩, (G.ne_of_adj hvw).symm⟩
        apply disjoint_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 v b1 hv_ne hb1_ne_r hmb1.1 hnt_vb1
        · intro hm
          have hvr := (G.mem_neighborFinset v r).mp (Finset.mem_erase.mp hm).2
          rcases hNr v hvr.symm with hva2 | hvx1
          · exact hma2.2.1 hva2.symm
          · exact hx1o.2.2.1 hvx1.symm
        · intro hm
          have hb1r := (G.mem_neighborFinset b1 r).mp (Finset.mem_erase.mp hm).2
          rcases hNr b1 hb1r.symm with hb1a2 | hb1x1
          · exact hAB_disj a2 ha2 (hb1a2 ▸ hb1)
          · exact hx1o.2.2.2.2 (hb1x1 ▸ hb1)
        · intro a ha har
          have hva := (G.mem_neighborFinset v a).mp (Finset.mem_erase.mp ha).2
          rcases hNr a har.symm with haa2 | hax1
          · exact hnt a2 ⟨hma2.1, haa2 ▸ hva⟩
          · exact hx1o.2.1 (common_eq hc4 hma2.2.1 hx1o.1 (hax1 ▸ hva).symm hma2.1.symm huv)
        · intro b hb hbr
          have hb1b := (G.mem_neighborFinset b1 b).mp (Finset.mem_erase.mp hb).2
          rcases hNr b hbr.symm with hba2 | hbx1
          · exact hAB_nadj a2 ha2 b1 hb1 (hba2 ▸ hb1b).symm
          · exact hunb b1 hb1 x1 hx1o.1 hx1o.2.1 hx1o.2.2.2.1 ⟨hbx1 ▸ hb1b, hx1o.2.2.1, hx1o.2.2.2.2⟩
  · -- Case 2: ∀ a2 ∈ A.erase a1, a2 = r
    push Not at hcase1
    have hA_er_pos : 0 < (A.erase a1).card := by
      have hA2 : 2 ≤ A.card := hA_ge2
      have hc := Finset.card_erase_add_one (show a1 ∈ A from ha1)
      omega
    obtain ⟨a2_tmp, ha2_tmp⟩ := Finset.card_pos.mp hA_er_pos
    have hrA : r ∈ A := (hcase1 a2_tmp ha2_tmp) ▸ (Finset.mem_erase.mp ha2_tmp).2
    have ha1_ne_r : a1 ≠ r := ((hcase1 a2_tmp ha2_tmp) ▸ (Finset.mem_erase.mp ha2_tmp).1).symm
    have hm_r : G.Adj u r ∧ r ≠ v ∧ r ≠ u := hmemA r hrA
    have hma1 := hmemA a1 ha1
    have hA_eq2 : ∀ a ∈ A, a = a1 ∨ a = r := by
      intro a ha
      by_cases haa1 : a = a1
      · exact Or.inl haa1
      · exact Or.inr (hcase1 a (Finset.mem_erase.mpr ⟨haa1, ha⟩))
    have hrB : r ∉ B := hAB_disj r hrA
    have hBNr : ∀ b ∈ B, ¬ G.Adj b r := fun b hb hbr => hAB_nadj r hrA b hb hbr.symm
    by_cases hsub21 : ∃ b ∈ B, ∀ b' ∈ B, ¬ G.Adj b b'
    · -- Subcase 2.1: ∃ b ∈ B isolated in B
      obtain ⟨b, hb, hb_indep⟩ := hsub21
      have hmb := hmemB b hb
      have hb_ne_r : b ≠ r := fun h => hrB (h ▸ hb)
      have hnt_vb : ∀ w, ¬ (G.Adj v w ∧ G.Adj b w) := by
        intro w ⟨hvw, hbw⟩
        by_cases hwu : w = u
        · exact hnt b ⟨(hwu ▸ hbw).symm, hmb.1⟩
        exact hb_indep w (Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr hvw⟩) hbw
      apply safe_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 v b hv_ne hb_ne_r hmb.1 hnt_vb
      · exact fun hm => hrB (Finset.mem_erase.mpr ⟨hm_r.2.2, (Finset.mem_erase.mp hm).2⟩)
      · exact fun hm => hBNr b hb ((G.mem_neighborFinset b r).mp (Finset.mem_erase.mp hm).2)
      · -- hno_uv for (v, b)
        intro a2' ha2' hunb' ⟨ha2'r, x1, hx1, hrx1, b1, b2, hb1, hb2, hb12, ⟨y1, hy1, hx1y1⟩, ⟨y2, hy2, hx1y2⟩⟩
        have ha2'u : a2' = u := by
          rcases (Finset.mem_erase.mp ha2') with ⟨_, ha2'N⟩
          by_cases hu' : a2' = u
          · exact hu'
          · exact absurd ha2'r (hBNr a2' (Finset.mem_erase.mpr ⟨hu', ha2'N⟩))
        have hx1f := Finset.mem_filter.mp hx1
        have hux1 : G.Adj u x1 := ha2'u ▸ (G.mem_neighborFinset a2' x1).mp hx1f.1
        have hx1A : x1 ∈ A := Finset.mem_erase.mpr ⟨hx1f.2.1, (G.mem_neighborFinset u x1).mpr hux1⟩
        have hx1_eq_a1 : x1 = a1 := by
          rcases hA_eq2 x1 hx1A with hx1a1 | hx1r
          · exact hx1a1
          · exact absurd (hx1r ▸ hrx1) (G.loopless.irrefl r)
        have ha1y1 : G.Adj a1 y1 := hx1_eq_a1 ▸ hx1y1
        have hra1 : G.Adj r a1 := hx1_eq_a1 ▸ hrx1
        have hNr : ∀ z, G.Adj r z → z = u ∨ z = a1 :=
          hdeg_r_eq2 u a1 hm_r.1.symm hra1 hma1.2.2.symm
        have hb1m := Finset.mem_erase.mp hb1
        have hbb1 := (G.mem_neighborFinset b b1).mp hb1m.2
        have hb1_ne_u : b1 ≠ u := fun h => hnt b ⟨(h ▸ hbb1).symm, hmb.1⟩
        have hb1_not_B : b1 ∉ B := fun h => hb_indep b1 h hbb1
        have hb1_ne_r : b1 ≠ r := fun h => hBNr b hb (h ▸ hbb1)
        have hb1_ne_a1 : b1 ≠ a1 := fun h => hAB_nadj a1 ha1 b hb (h ▸ hbb1.symm)
        have ha1_not_B' : a1 ∉ (G.neighborFinset b).erase v := fun h =>
          hAB_nadj a1 ha1 b hb ((G.mem_neighborFinset b a1).mp (Finset.mem_erase.mp h).2).symm
        have ha1_not_A' : a1 ∉ (G.neighborFinset v).erase b := hx1_eq_a1 ▸ hx1f.2.2
        have hnt_bb1 : ∀ w, ¬ (G.Adj b w ∧ G.Adj b1 w) := by
          intro w ⟨hbw, hb1w⟩
          by_cases hwv : w = v
          · exact hb1_not_B (Finset.mem_erase.mpr ⟨hb1_ne_u, (G.mem_neighborFinset v b1).mpr (hwv ▸ hb1w.symm)⟩)
          by_cases hwB : w ∈ B
          · exact hb_indep w hwB hbw
          have hwu : w ≠ u := fun h => hnt b ⟨(h ▸ hbw).symm, hmb.1⟩
          have hwr : w ≠ r := fun h => hBNr b hb (h ▸ hbw)
          have hwa1 : w ≠ a1 := fun h => hAB_nadj a1 ha1 b hb (h ▸ hbw.symm)
          have hy1f := Finset.mem_filter.mp hy1
          have hb1y1 := (G.mem_neighborFinset b1 y1).mp hy1f.1
          have hy1_ne_w : y1 ≠ w := fun h => hy1f.2.2
            (Finset.mem_erase.mpr ⟨hwv, (G.mem_neighborFinset b w).mpr hbw⟩ |> fun hm => h ▸ hm)
          have hy1_ne_v : y1 ≠ v := fun h => hnt a1 ⟨hma1.1, h ▸ ha1y1.symm⟩
          have hy1_ne_u : y1 ≠ u := by
            intro h
            have hb1A : b1 ∈ A := Finset.mem_erase.mpr ⟨hb1m.1, (G.mem_neighborFinset u b1).mpr (h ▸ hb1y1).symm⟩
            rcases hA_eq2 b1 hb1A with hb1a1 | hb1r
            · exact hb1_ne_a1 hb1a1
            · exact hb1_ne_r hb1r
          have hy1_ne_r : y1 ≠ r := by
            intro h
            rcases hNr b1 (h ▸ hb1y1).symm with hb1u | hb1a1
            · exact hb1_ne_u hb1u
            · exact hb1_ne_a1 hb1a1
          apply hno8 u r a1 y1 b1 w b v
            hm_r.1 hra1 ha1y1 hb1y1.symm hb1w hbw.symm hmb.1.symm huv.symm
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨hm_r.2.2.symm, hma1.2.2.symm, hy1_ne_u.symm, hb1_ne_u.symm, hwu.symm, hmb.2.1.symm, huv_ne⟩,
            ⟨ha1_ne_r.symm, hy1_ne_r.symm, hb1_ne_r.symm, hwr.symm, hb_ne_r.symm, hv_ne.symm⟩,
            ⟨G.ne_of_adj ha1y1, hb1_ne_a1.symm, hwa1.symm, fun h => hAB_disj a1 ha1 (h ▸ hb), hma1.2.1⟩,
            ⟨G.ne_of_adj hb1y1.symm, hy1_ne_w, hy1f.2.1, hy1_ne_v⟩,
            ⟨G.ne_of_adj hb1w, G.ne_of_adj hbb1.symm, hb1m.1⟩,
            ⟨G.ne_of_adj hbw.symm, hwv⟩, hmb.2.2⟩
        apply disjoint_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 b b1 hb_ne_r hb1_ne_r hbb1 hnt_bb1
        · exact fun hm => hBNr b hb ((G.mem_neighborFinset b r).mp (Finset.mem_erase.mp hm).2)
        · intro hm
          have hb1r := (G.mem_neighborFinset b1 r).mp (Finset.mem_erase.mp hm).2
          rcases hNr b1 hb1r.symm with hb1u | hb1a1
          · exact hb1_ne_u hb1u
          · exact hb1_ne_a1 hb1a1
        · intro c hc hcr
          rcases hNr c hcr.symm with hcu | hca1
          · exact hnt b ⟨(G.mem_neighborFinset b u).mp (hcu ▸ (Finset.mem_erase.mp hc).2) |>.symm, hmb.1⟩
          · exact hAB_nadj a1 ha1 b hb ((G.mem_neighborFinset b a1).mp (hca1 ▸ (Finset.mem_erase.mp hc).2)).symm
        · intro d hd hdr
          have hb1d := (G.mem_neighborFinset b1 d).mp (Finset.mem_erase.mp hd).2
          rcases hNr d hdr.symm with hdu | hda1
          · have hb1A : b1 ∈ A := Finset.mem_erase.mpr ⟨hb1m.1, (G.mem_neighborFinset u b1).mpr (hdu ▸ hb1d).symm⟩
            exact hAB_nadj b1 hb1A b hb hbb1.symm
          · exact hunb' b1 hb1 a1 (ha2'u ▸ hma1.1) hma1.2.1 ha1_not_A' ⟨hda1 ▸ hb1d, fun h => hAB_disj a1 ha1 (h ▸ hb), ha1_not_B'⟩
      · -- hno_vu for (v, b)
        intro b2 hb2 _ ⟨hb2r, x1, hx1, hrx1, a1'', a2'', ha1'', ha2'', ha12'', ⟨z1, hz1, hx1z1⟩, ⟨z2, hz2, hx1z2⟩⟩
        have hb2_ne_u : b2 ≠ u := fun h => hnt b ⟨(h ▸ (G.mem_neighborFinset b b2).mp (Finset.mem_erase.mp hb2).2).symm, hmb.1⟩
        have hx1f := Finset.mem_filter.mp hx1
        have hx1_ne_b2 : x1 ≠ b2 := (G.ne_of_adj ((G.mem_neighborFinset b2 x1).mp hx1f.1)).symm
        by_cases hx1u : x1 = u
        · have hchoose : ∃ a'' ∈ (G.neighborFinset v).erase b, a'' ≠ u ∧
              ∃ z ∈ (G.neighborFinset a'').filter (fun z => z ≠ v ∧ z ∉ (G.neighborFinset v).erase b), G.Adj u z := by
            by_cases ha1''u : a1'' = u
            · have ha2''u : a2'' ≠ u := fun h => ha12'' (ha1''u.trans h.symm)
              exact ⟨a2'', ha2'', ha2''u, z2, hz2, hx1u ▸ hx1z2⟩
            · exact ⟨a1'', ha1'', ha1''u, z1, hz1, hx1u ▸ hx1z1⟩
          obtain ⟨a'', ha'', ha''u, z, hz, huz⟩ := hchoose
          have hzf := Finset.mem_filter.mp hz
          have ha''z := (G.mem_neighborFinset a'' z).mp hzf.1
          have ha''B : a'' ∈ B := Finset.mem_erase.mpr ⟨ha''u, (Finset.mem_erase.mp ha'').2⟩
          have hzA : z ∈ A := Finset.mem_erase.mpr ⟨hzf.2.1, (G.mem_neighborFinset u z).mpr huz⟩
          exact hAB_nadj z hzA a'' ha''B ha''z.symm
        · have hsub : ({u, b2, x1} : Finset V) ⊆ G.neighborFinset r := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [G.mem_neighborFinset]
            rcases hw with rfl | rfl | rfl
            · exact hm_r.1.symm
            · exact hb2r.symm
            · exact hrx1
          have hcard3 : ({u, b2, x1} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hx1_ne_b2.symm]
            simp [hb2_ne_u.symm, Ne.symm hx1u]
          have hc := Finset.card_le_card hsub
          rw [G.card_neighborFinset_eq_degree, hr, hcard3] at hc
          omega
    · -- Subcase 2.2: ∀ b ∈ B, ∃ b' ∈ B, G.Adj b b'
      push Not at hsub21
      by_cases hra1 : G.Adj r a1
      · -- Subcase 2.2a: G.Adj r a1
        have hNr : ∀ z, G.Adj r z → z = u ∨ z = a1 :=
          hdeg_r_eq2 u a1 hm_r.1.symm hra1 hma1.2.2.symm
        obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by have hB2 := hB_ge2; change 2 ≤ B.card at hB2; omega : 0 < B.card)
        obtain ⟨b2, hb2, hb12⟩ := hsub21 b1 hb1
        have hmb1 := hmemB b1 hb1
        have hmb2 := hmemB b2 hb2
        have hb1_ne_r : b1 ≠ r := fun h => hrB (h ▸ hb1)
        have hb1_ne_b2 : b1 ≠ b2 := G.ne_of_adj hb12
        have hb1_nbrsB : ∀ t ∈ B, G.Adj b1 t → t = b2 := fun t ht hbt => hB_nbr1 b1 hb1 t ht b2 hb2 hbt hb12
        have hy_a1 : ∀ y ∈ NstarB b1, G.Adj a1 y := by
          intro y hy
          have hyo := hNstarB_out b1 hb1 y hy
          have hy_ne_r : y ≠ r := fun h => hBNr b1 hb1 (h ▸ hyo.1)
          have hy_nadj_r : ¬ G.Adj r y := by
            intro hry
            rcases hNr y hry with hyu | hya1
            · exact hyo.2.2.1 hyu
            · exact hAB_nadj a1 ha1 b1 hb1 (hya1 ▸ hyo.1).symm
          rcases hdiam r y with hyr_eq | h1 | ⟨w, hrw, hwy⟩ | ⟨t1, t2, hrt1, ht12, ht2y⟩
          · exact absurd hyr_eq.symm hy_ne_r
          · exact absurd h1 hy_nadj_r
          · rcases hNr w hrw with hwu | hwa1
            · exact absurd (Finset.mem_erase.mpr ⟨hyo.2.1, (G.mem_neighborFinset u y).mpr (hwu ▸ hwy)⟩) (fun h => hyo.2.2.2.1 h)
            · exact hwa1 ▸ hwy
          · rcases hNr t1 hrt1 with ht1u | ht1a1
            · by_cases ht2v : t2 = v
              · exact absurd (Finset.mem_erase.mpr ⟨hyo.2.2.1, (G.mem_neighborFinset v y).mpr (ht2v ▸ ht2y)⟩) hyo.2.2.2.2
              have ht2A : t2 ∈ A := Finset.mem_erase.mpr ⟨ht2v, (G.mem_neighborFinset u t2).mpr (ht1u ▸ ht12)⟩
              rcases hA_eq2 t2 ht2A with ht2a1 | ht2r
              · exact ht2a1 ▸ ht2y
              · exact absurd (ht2r ▸ ht2y) hy_nadj_r
            · exfalso
              have ht2_ne_u : t2 ≠ u := fun h => hyo.2.2.2.1
                (Finset.mem_erase.mpr ⟨hyo.2.1, (G.mem_neighborFinset u y).mpr (h ▸ ht2y)⟩)
              have ht2_ne_r : t2 ≠ r := fun h => hy_nadj_r (h ▸ ht2y)
              have ht2_ne_b1 : t2 ≠ b1 := fun h => hAB_nadj a1 ha1 b1 hb1 (h ▸ (ht1a1 ▸ ht12))
              have ht2_ne_b2 : t2 ≠ b2 := fun h => hAB_nadj a1 ha1 b2 hb2 (h ▸ (ht1a1 ▸ ht12))
              have ht2_ne_v : t2 ≠ v := fun h => hnt a1 ⟨hma1.1, (h ▸ (ht1a1 ▸ ht12)).symm⟩
              apply hno8 u r a1 t2 y b1 b2 v
                hm_r.1 hra1 (ht1a1 ▸ ht12) ht2y hyo.1.symm hb12 hmb2.1.symm huv.symm
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨hm_r.2.2.symm, hma1.2.2.symm, ht2_ne_u.symm, hyo.2.2.1.symm, hmb1.2.1.symm, hmb2.2.1.symm, huv_ne⟩,
                ⟨ha1_ne_r.symm, ht2_ne_r.symm, hy_ne_r.symm, hb1_ne_r.symm, fun h => hrB (h ▸ hb2), hv_ne.symm⟩,
                ⟨G.ne_of_adj (ht1a1 ▸ ht12), fun h => hAB_nadj a1 ha1 b1 hb1 (h ▸ hyo.1).symm, fun h => hAB_disj a1 ha1 (h ▸ hb1),
                  fun h => hAB_disj a1 ha1 (h ▸ hb2), hma1.2.1⟩,
                ⟨G.ne_of_adj ht2y, ht2_ne_b1, ht2_ne_b2, ht2_ne_v⟩,
                ⟨G.ne_of_adj hyo.1.symm, fun h => hyo.2.2.2.2 (h ▸ hb2), hyo.2.1⟩,
                ⟨hb1_ne_b2, hmb1.2.2⟩, hmb2.2.2⟩
        have hNstarB_le1 : (NstarB b1).card ≤ 1 := by
          by_contra hlt
          have h1lt : 1 < (NstarB b1).card := by omega
          obtain ⟨y1, hy1, y2, hy2, hyne⟩ := Finset.one_lt_card.mp h1lt
          exact hyne (common_eq hc4 (show b1 ≠ a1 from fun h => hAB_disj a1 ha1 (h ▸ hb1))
            (hNstarB_out b1 hb1 y1 hy1).1 (hy_a1 y1 hy1).symm
            (hNstarB_out b1 hb1 y2 hy2).1 (hy_a1 y2 hy2).symm)
        have hB_filt_le1 : ((G.neighborFinset b1).filter (fun z => z ∈ B)).card ≤ 1 := by
          by_contra hlt
          have h1lt : 1 < ((G.neighborFinset b1).filter (fun z => z ∈ B)).card := by omega
          obtain ⟨z1, hz1, z2, hz2, hzne⟩ := Finset.one_lt_card.mp h1lt
          have hz1f := Finset.mem_filter.mp hz1
          have hz2f := Finset.mem_filter.mp hz2
          exact hzne (hb1_nbrsB z1 hz1f.2 ((G.mem_neighborFinset b1 z1).mp hz1f.1) |>.trans
            (hb1_nbrsB z2 hz2f.2 ((G.mem_neighborFinset b1 z2).mp hz2f.1)).symm)
        have hNstarB_ge1 : 1 ≤ (NstarB b1).card := by
          have hv_mem : v ∈ G.neighborFinset b1 := (G.mem_neighborFinset b1 v).mpr hmb1.1.symm
          have hpart : (G.neighborFinset b1).erase v = NstarB b1 ∪ (G.neighborFinset b1).filter (fun z => z ∈ B) := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_union, NstarB, Finset.mem_filter, mem_neighborFinset]
            constructor
            · rintro ⟨hxv, hbx⟩
              by_cases hxB : x ∈ B
              · right; exact ⟨hbx, hxB⟩
              · left; exact ⟨hbx, hxv, hxB⟩
            · rintro (⟨hbx, hxv, _⟩ | ⟨hbx, hxB⟩)
              · exact ⟨hxv, hbx⟩
              · exact ⟨(hmemB x hxB).2.2, hbx⟩
          have hdisj : Disjoint (NstarB b1) ((G.neighborFinset b1).filter (fun z => z ∈ B)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_filter.mp hx1).2.2 (Finset.mem_filter.mp hx2).2
          have h3 := hdeg b1 hb1_ne_r
          rw [← G.card_neighborFinset_eq_degree] at h3
          have hc := congrArg Finset.card hpart
          rw [Finset.card_erase_of_mem hv_mem, Finset.card_union_of_disjoint hdisj] at hc
          omega
        have hNstarB_eq1 : (NstarB b1).card = 1 := by omega
        obtain ⟨y1, hNy1⟩ := Finset.card_eq_one.mp hNstarB_eq1
        have hy1 : y1 ∈ NstarB b1 := by rw [hNy1]; simp
        have hy1o := hNstarB_out b1 hb1 y1 hy1
        have ha1y1 := hy_a1 y1 hy1
        have hb1_nbrs : ∀ t, G.Adj b1 t → t = v ∨ t = b2 ∨ t = y1 := by
          intro t ht
          by_cases htv : t = v
          · exact Or.inl htv
          by_cases htB : t ∈ B
          · exact Or.inr (Or.inl (hb1_nbrsB t htB ht))
          · right; right
            have htN : t ∈ NstarB b1 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b1 t).mpr ht, htv, htB⟩
            rw [hNy1, Finset.mem_singleton] at htN
            exact htN
        have hy1_ne_r : y1 ≠ r := fun h => hBNr b1 hb1 (h ▸ hy1o.1)
        have hnt_b1y1 : ∀ t, ¬ (G.Adj b1 t ∧ G.Adj y1 t) := by
          intro t ⟨hb1t, hy1t⟩
          rcases hb1_nbrs t hb1t with htv | htb2 | hty1
          · exact hy1o.2.2.2.2 (Finset.mem_erase.mpr ⟨hy1o.2.2.1, (G.mem_neighborFinset v y1).mpr (htv ▸ hy1t).symm⟩)
          · rcases hc4 v b1 y1 b2 hmb1.1 hy1o.1 (htb2 ▸ hy1t) hmb2.1.symm with hvy1 | hb1b2'
            · exact hy1o.2.1 hvy1.symm
            · exact hb1_ne_b2 hb1b2'
          · exact (G.ne_of_adj hy1t) hty1.symm
        apply safe_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 b1 y1 hb1_ne_r hy1_ne_r hy1o.1 hnt_b1y1
        · exact fun hm => hBNr b1 hb1 ((G.mem_neighborFinset b1 r).mp (Finset.mem_erase.mp hm).2)
        · intro hm
          have hy1r := (G.mem_neighborFinset y1 r).mp (Finset.mem_erase.mp hm).2
          rcases hNr y1 hy1r.symm with hy1u | hy1a1
          · exact hy1o.2.2.1 hy1u
          · exact hAB_nadj a1 ha1 b1 hb1 (hy1a1 ▸ hy1o.1).symm
        · intro c hc _ ⟨hcr, _⟩
          have hbc := (G.mem_neighborFinset b1 c).mp (Finset.mem_erase.mp hc).2
          have hcy := (Finset.mem_erase.mp hc).1
          rcases hb1_nbrs c hbc with hcv | hcb2 | hcy1
          · exact hrB (Finset.mem_erase.mpr ⟨hm_r.2.2, (G.mem_neighborFinset v r).mpr (hcv ▸ hcr)⟩)
          · exact hBNr b2 hb2 (hcb2 ▸ hcr)
          · exact hcy hcy1
        · intro b2'' hb2'' _ ⟨hb2''r, x1'', hx1'', hrx1'', a1'', a2'', ha1'', ha2'', ha12'', ⟨z1, hz1, hx1z1⟩, ⟨z2, hz2, hx1z2⟩⟩
          have hb2''_eq_a1 : b2'' = a1 := by
            rcases hNr b2'' hb2''r.symm with hb2u | hb2a1
            · have hy1u := (G.mem_neighborFinset y1 u).mp (hb2u ▸ (Finset.mem_erase.mp hb2'').2)
              exact absurd (Finset.mem_erase.mpr ⟨hy1o.2.1, (G.mem_neighborFinset u y1).mpr hy1u.symm⟩) hy1o.2.2.2.1
            · exact hb2a1
          have hx1''_eq_u : x1'' = u := by
            have hne : x1'' ≠ b2'' := (G.ne_of_adj ((G.mem_neighborFinset b2'' x1'').mp (Finset.mem_filter.mp hx1'').1)).symm
            rcases hNr x1'' hrx1'' with hx1u | hx1a1
            · exact hx1u
            · exact absurd (hx1a1.trans hb2''_eq_a1.symm) hne
          have hc_mem : ∀ c ∈ (G.neighborFinset b1).erase y1, c = v ∨ c = b2 := by
            intro c hc
            have hbc := (G.mem_neighborFinset b1 c).mp (Finset.mem_erase.mp hc).2
            rcases hb1_nbrs c hbc with hcv | hcb2 | hcy1
            · exact Or.inl hcv
            · exact Or.inr hcb2
            · exact absurd hcy1 (Finset.mem_erase.mp hc).1
          have hb2_hit : ∃ z ∈ (G.neighborFinset b2).filter (fun z => z ≠ b1 ∧ z ∉ (G.neighborFinset b1).erase y1), G.Adj u z := by
            rcases hc_mem a1'' ha1'' with ha1v | ha1b2
            · rcases hc_mem a2'' ha2'' with ha2v | ha2b2
              · exact absurd (ha1v.trans ha2v.symm) ha12''
              · exact ⟨z2, ha2b2 ▸ hz2, hx1''_eq_u ▸ hx1z2⟩
            · exact ⟨z1, ha1b2 ▸ hz1, hx1''_eq_u ▸ hx1z1⟩
          obtain ⟨z, hz, huz⟩ := hb2_hit
          have hzf := Finset.mem_filter.mp hz
          have hb2z := (G.mem_neighborFinset b2 z).mp hzf.1
          have hzv : z ≠ v := fun h => hzf.2.2
            (Finset.mem_erase.mpr ⟨hy1o.2.1.symm, (G.mem_neighborFinset b1 v).mpr hmb1.1.symm⟩ |> fun hm => h ▸ hm)
          have hzA : z ∈ A := Finset.mem_erase.mpr ⟨hzv, (G.mem_neighborFinset u z).mpr huz⟩
          exact hAB_nadj z hzA b2 hb2 hb2z.symm
      · -- Subcase 2.2b: ¬ G.Adj r a1
        have hxr_pos : 0 < ((G.neighborFinset r).erase u).card := by
          have hm : u ∈ G.neighborFinset r := (G.mem_neighborFinset r u).mpr hm_r.1.symm
          have h3 := hr
          rw [← G.card_neighborFinset_eq_degree] at h3
          rw [Finset.card_erase_of_mem hm]
          omega
        obtain ⟨x_r, hxr_mem⟩ := Finset.card_pos.mp hxr_pos
        have hxre := Finset.mem_erase.mp hxr_mem
        have hxr_ne_u : x_r ≠ u := hxre.1
        have hrxr : G.Adj r x_r := (G.mem_neighborFinset r x_r).mp hxre.2
        have hNr : ∀ z, G.Adj r z → z = u ∨ z = x_r :=
          hdeg_r_eq2 u x_r hm_r.1.symm hrxr hxr_ne_u.symm
        have hxr_ne_r : x_r ≠ r := (G.ne_of_adj hrxr).symm
        have hxr_ne_a1 : x_r ≠ a1 := fun h => hra1 (h ▸ hrxr)
        have hxr_ne_v : x_r ≠ v := fun h => hrB (Finset.mem_erase.mpr ⟨hm_r.2.2, (G.mem_neighborFinset v r).mpr (h ▸ hrxr.symm)⟩)
        have hxr_not_B : x_r ∉ B := fun hxB =>
          hxr_ne_u (common_eq hc4 hm_r.2.1 hrxr (hmemB x_r hxB).1.symm hm_r.1.symm huv)
        have hxr_nadj_a1 : ¬ G.Adj x_r a1 := fun h =>
          hxr_ne_u (common_eq hc4 ha1_ne_r.symm hm_r.1.symm hma1.1 hrxr h).symm
        have hxr_nadj_u : ¬ G.Adj x_r u := by
          intro h
          have hu_mem : x_r ∈ A := Finset.mem_erase.mpr ⟨hxr_ne_v, (G.mem_neighborFinset u x_r).mpr h.symm⟩
          rcases hA_eq2 x_r hu_mem with hx1 | hxr
          · exact hxr_ne_a1 hx1
          · exact hxr_ne_r hxr
        have hxr_nadj_v : ¬ G.Adj x_r v := fun h => hxr_not_B (Finset.mem_erase.mpr ⟨hxr_ne_u, (G.mem_neighborFinset v x_r).mpr h.symm⟩)
        have hu_nbrs : ∀ t, G.Adj u t → t = v ∨ t = a1 ∨ t = r := by
          intro t ht
          by_cases htv : t = v
          · exact Or.inl htv
          · exact Or.inr (hA_eq2 t (Finset.mem_erase.mpr ⟨htv, (G.mem_neighborFinset u t).mpr ht⟩))
        have hnt_ua1 : ∀ w, ¬ (G.Adj u w ∧ G.Adj a1 w) := by
          intro w ⟨huw, ha1w⟩
          rcases hu_nbrs w huw with hwv | hwa1 | hwr
          · exact hnt a1 ⟨hma1.1, (hwv ▸ ha1w).symm⟩
          · exact (G.ne_of_adj ha1w) hwa1.symm
          · exact hra1 (hwr ▸ ha1w).symm
        have hCond_cases : (∃ y0 ∈ NstarA a1, G.Adj x_r y0) ∨
            ¬ ∃ b1 b2, b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧
              (∃ y1 ∈ NstarA a1, y1 ∈ NstarB b1) ∧ (∃ y2 ∈ NstarA a1, y2 ∈ NstarB b2) := by
          by_cases h1 : ∃ y0 ∈ NstarA a1, G.Adj x_r y0
          · exact Or.inl h1
          · by_cases h2 : ¬ ∃ b1 b2, b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧
                (∃ y1 ∈ NstarA a1, y1 ∈ NstarB b1) ∧ (∃ y2 ∈ NstarA a1, y2 ∈ NstarB b2)
            · exact Or.inr h2
            · exfalso
              push Not at h1 h2
              -- Gap 2b direct kill!
              obtain ⟨b1, b2, hb1, hb2, hbne, ⟨y1, hy1A1, hy1B1⟩, ⟨y2, hy2A1, hy2B2⟩⟩ := h2
              have hmb1 := hmemB b1 hb1
              have hmb2 := hmemB b2 hb2
              have hy1a := hNstarA_out a1 ha1 y1 hy1A1
              have hy1b := hNstarB_out b1 hb1 y1 hy1B1
              have hy2a := hNstarA_out a1 ha1 y2 hy2A1
              have hy2b := hNstarB_out b2 hb2 y2 hy2B2
              have hy1_ne_y2 : y1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1B1 (h ▸ hy2B2)
              have hno_xr_A1 : ∀ y0 ∈ NstarA a1, ¬ G.Adj x_r y0 := h1
              have hxr_ne_y1 : x_r ≠ y1 := fun h => hxr_nadj_a1 (h ▸ hy1a.1.symm)
              have hxr_ne_y2 : x_r ≠ y2 := fun h => hxr_nadj_a1 (h ▸ hy2a.1.symm)
              have hb1b2 : G.Adj b1 b2 := by
                by_contra hnot
                obtain ⟨b1', hb1', hb11'⟩ := hsub21 b1 hb1
                obtain ⟨b2', hb2', hb22'⟩ := hsub21 b2 hb2
                have hb1'_ne_b2 : b1' ≠ b2 := fun h => hnot (h ▸ hb11')
                have hb2'_ne_b1 : b2' ≠ b1 := fun h => hnot (h ▸ hb22'.symm)
                have hb1'_ne_b2' : b1' ≠ b2' := fun h => hbne
                  (common_eq hc4 (hmemB b1' hb1').2.2 hb11'.symm hmb1.1.symm (h.symm ▸ hb22'.symm) hmb2.1.symm)
                have hmb1' := hmemB b1' hb1'
                have hmb2' := hmemB b2' hb2'
                apply hno8 a1 y1 b1 b1' v b2' b2 y2
                  hy1a.1 hy1b.1.symm hb11' hmb1'.1.symm hmb2'.1 hb22'.symm hy2b.1 hy2a.1.symm
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨G.ne_of_adj hy1a.1, fun h => hAB_disj a1 ha1 (h ▸ hb1), fun h => hAB_disj a1 ha1 (h ▸ hb1'),
                    hma1.2.1, fun h => hAB_disj a1 ha1 (h ▸ hb2'), fun h => hAB_disj a1 ha1 (h ▸ hb2), G.ne_of_adj hy2a.1⟩,
                  ⟨fun h => hy1b.2.2.2.2 (h ▸ hb1), fun h => hy1b.2.2.2.2 (h ▸ hb1'), hy1b.2.1,
                    fun h => hy1b.2.2.2.2 (h ▸ hb2'), fun h => hy1b.2.2.2.2 (h ▸ hb2), hy1_ne_y2⟩,
                  ⟨G.ne_of_adj hb11', hmb1.2.2, hb2'_ne_b1.symm, hbne, fun h => hy2b.2.2.2.2 (h ▸ hb1)⟩,
                  ⟨hmb1'.2.2, hb1'_ne_b2', hb1'_ne_b2, fun h => hy2b.2.2.2.2 (h ▸ hb1')⟩,
                  ⟨hmb2'.2.2.symm, hmb2.2.2.symm, hy2b.2.1.symm⟩,
                  ⟨G.ne_of_adj hb22'.symm, fun h => hy2b.2.2.2.2 (h ▸ hb2')⟩,
                  G.ne_of_adj hy2b.1⟩
              have hb_nbr1_b1 : ∀ t ∈ B, G.Adj b1 t → t = b2 := fun t ht hbt => hB_nbr1 b1 hb1 t ht b2 hb2 hbt hb1b2
              have hb_nbr1_b2 : ∀ t ∈ B, G.Adj b2 t → t = b1 := fun t ht hbt => hB_nbr1 b2 hb2 t ht b1 hb1 hbt hb1b2.symm
              have hno_xr_N1 : ∀ w1 ∈ NstarB b1, ¬ G.Adj x_r w1 := by
                intro w1 hw1 hxw1
                have hw1o := hNstarB_out b1 hb1 w1 hw1
                have hw1_ne_r : w1 ≠ r := fun h => hBNr b1 hb1 (h ▸ hw1o.1)
                have hw1_ne_a1 : w1 ≠ a1 := fun h => hAB_nadj a1 ha1 b1 hb1 (h ▸ hw1o.1.symm)
                have hw1_ne_y2 : w1 ≠ y2 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne w1 hw1 (h ▸ hy2B2)
                apply hno8 u r x_r w1 b1 b2 y2 a1
                  hm_r.1 hrxr hxw1 hw1o.1.symm hb1b2 hy2b.1 hy2a.1.symm hma1.1.symm
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, hw1o.2.2.1.symm, hmb1.2.1.symm, hmb2.2.1.symm, hy2a.2.1.symm, hma1.2.2.symm⟩,
                  ⟨hxr_ne_r.symm, hw1_ne_r.symm, fun h => hrB (h ▸ hb1), fun h => hrB (h ▸ hb2),
                    fun h => hy2a.2.2.2.1 (h ▸ hrA), ha1_ne_r.symm⟩,
                  ⟨G.ne_of_adj hxw1, fun h => hxr_not_B (h ▸ hb1), fun h => hxr_not_B (h ▸ hb2), hxr_ne_y2, hxr_ne_a1⟩,
                  ⟨G.ne_of_adj hw1o.1.symm, fun h => hw1o.2.2.2.2 (h ▸ hb2), hw1_ne_y2, hw1_ne_a1⟩,
                  ⟨hbne, fun h => hy2b.2.2.2.2 (h ▸ hb1), fun h => hAB_disj a1 ha1 (h ▸ hb1)⟩,
                  ⟨G.ne_of_adj hy2b.1, fun h => hAB_disj a1 ha1 (h ▸ hb2)⟩, G.ne_of_adj hy2a.1.symm⟩
              have hno_xr_N2 : ∀ w2 ∈ NstarB b2, ¬ G.Adj x_r w2 := by
                intro w2 hw2 hxw2
                have hw2o := hNstarB_out b2 hb2 w2 hw2
                have hw2_ne_r : w2 ≠ r := fun h => hBNr b2 hb2 (h ▸ hw2o.1)
                have hw2_ne_a1 : w2 ≠ a1 := fun h => hAB_nadj a1 ha1 b2 hb2 (h ▸ hw2o.1.symm)
                have hw2_ne_y1 : w2 ≠ y1 := fun h => hNstarB_disj b1 hb1 b2 hb2 hbne y1 hy1B1 (h ▸ hw2)
                apply hno8 u r x_r w2 b2 b1 y1 a1
                  hm_r.1 hrxr hxw2 hw2o.1.symm hb1b2.symm hy1b.1 hy1a.1.symm hma1.1.symm
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, hw2o.2.2.1.symm, hmb2.2.1.symm, hmb1.2.1.symm, hy1a.2.1.symm, hma1.2.2.symm⟩,
                  ⟨hxr_ne_r.symm, hw2_ne_r.symm, fun h => hrB (h ▸ hb2), fun h => hrB (h ▸ hb1),
                    fun h => hy1a.2.2.2.1 (h ▸ hrA), ha1_ne_r.symm⟩,
                  ⟨G.ne_of_adj hxw2, fun h => hxr_not_B (h ▸ hb2), fun h => hxr_not_B (h ▸ hb1), hxr_ne_y1, hxr_ne_a1⟩,
                  ⟨G.ne_of_adj hw2o.1.symm, fun h => hw2o.2.2.2.2 (h ▸ hb1), hw2_ne_y1, hw2_ne_a1⟩,
                  ⟨hbne.symm, fun h => hy1b.2.2.2.2 (h ▸ hb2), fun h => hAB_disj a1 ha1 (h ▸ hb2)⟩,
                  ⟨G.ne_of_adj hy1b.1, fun h => hAB_disj a1 ha1 (h ▸ hb1)⟩, G.ne_of_adj hy1a.1.symm⟩
              have hxr_adj_b : G.Adj x_r b1 ∨ G.Adj x_r b2 := by
                by_cases hxrb1 : G.Adj x_r b1
                · exact Or.inl hxrb1
                rcases hdiam x_r b1 with h | h | ⟨w, hxw, hwb⟩ | ⟨w1, w2, hxw1, hw12, hw2b⟩
                · exact absurd hb1 (h ▸ hxr_not_B)
                · exact Or.inl h
                · by_cases hwv : w = v
                  · exact absurd (hwv ▸ hxw) hxr_nadj_v
                  by_cases hwB : w ∈ B
                  · rw [hb_nbr1_b1 w hwB hwb.symm] at hxw
                    exact Or.inr hxw
                  · exact absurd hxw (hno_xr_N1 w (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b1 w).mpr hwb.symm, hwv, hwB⟩))
                · by_cases hw2v : w2 = v
                  · have hw1u : w1 ≠ u := fun h => hxr_nadj_u (h ▸ hxw1)
                    have hw1B : w1 ∈ B := Finset.mem_erase.mpr ⟨hw1u, (G.mem_neighborFinset v w1).mpr (hw2v ▸ hw12.symm)⟩
                    by_cases hw1b2 : w1 = b2
                    · exact Or.inr (hw1b2 ▸ hxw1)
                    · exfalso
                      have hw1_ne_r : w1 ≠ r := fun h => hrB (h ▸ hw1B)
                      have hmw1 := hmemB w1 hw1B
                      apply hno8 u r x_r w1 v b2 y2 a1
                        hm_r.1 hrxr hxw1 (hw2v ▸ hw12) hmb2.1 hy2b.1 hy2a.1.symm hma1.1.symm
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                        not_false_eq_true, and_true]
                      refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, hmw1.2.1.symm, huv_ne, hmb2.2.1.symm, hy2a.2.1.symm, hma1.2.2.symm⟩,
                        ⟨hxr_ne_r.symm, hw1_ne_r.symm, hv_ne.symm, fun h => hrB (h ▸ hb2), fun h => hy2a.2.2.2.1 (h ▸ hrA), ha1_ne_r.symm⟩,
                        ⟨G.ne_of_adj hxw1, hxr_ne_v, fun h => hxr_not_B (h ▸ hb2), hxr_ne_y2, hxr_ne_a1⟩,
                        ⟨hmw1.2.2, hw1b2, fun h => hy2b.2.2.2.2 (h ▸ hw1B), fun h => hAB_disj a1 ha1 (h ▸ hw1B)⟩,
                        ⟨hmb2.2.2.symm, hy2b.2.1.symm, hma1.2.1.symm⟩,
                        ⟨G.ne_of_adj hy2b.1, fun h => hAB_disj a1 ha1 (h ▸ hb2)⟩, G.ne_of_adj hy2a.1.symm⟩
                  by_cases hw2B : w2 ∈ B
                  · rw [hb_nbr1_b1 w2 hw2B hw2b.symm] at hw12
                    by_cases hw1v : w1 = v
                    · exact absurd (hw1v ▸ hxw1) hxr_nadj_v
                    by_cases hw1B : w1 ∈ B
                    · rw [hb_nbr1_b2 w1 hw1B hw12.symm] at hxw1
                      exact Or.inl hxw1
                    · exact absurd hxw1 (hno_xr_N2 w1 (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b2 w1).mpr hw12.symm, hw1v, hw1B⟩))
                  · by_cases hw1b1 : w1 = b1
                    · exact Or.inl (hw1b1 ▸ hxw1)
                    by_cases hw1b2 : w1 = b2
                    · exact Or.inr (hw1b2 ▸ hxw1)
                    · exfalso
                      have hw2_mem : w2 ∈ NstarB b1 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b1 w2).mpr hw2b.symm, hw2v, hw2B⟩
                      have hw2o := hNstarB_out b1 hb1 w2 hw2_mem
                      have hw2_ne_r : w2 ≠ r := fun h => hBNr b1 hb1 (h ▸ hw2o.1)
                      have hw2_ne_a1 : w2 ≠ a1 := fun h => hAB_nadj a1 ha1 b1 hb1 (h ▸ hw2o.1.symm)
                      have hw1_ne_u : w1 ≠ u := fun h => hxr_nadj_u (h ▸ hxw1)
                      have hw1_ne_r : w1 ≠ r := by
                        intro h
                        rcases hNr w2 (h ▸ hw12) with hw2u | hw2x
                        · exact hw2o.2.2.1 hw2u
                        · exact hxrb1 (hw2x ▸ hw2o.1).symm
                      have hw1_ne_a1 : w1 ≠ a1 := fun h => hxr_nadj_a1 (h ▸ hxw1)
                      have hw1_ne_v : w1 ≠ v := fun h => hxr_nadj_v (h ▸ hxw1)
                      have hw1_ne_y1 : w1 ≠ y1 := fun h => hno_xr_A1 y1 hy1A1 (h ▸ hxw1)
                      by_cases hw2y1 : w2 = y1
                      · apply hno8 u r x_r w1 y1 b1 b2 v
                          hm_r.1 hrxr hxw1 (hw2y1 ▸ hw12) hy1b.1.symm hb1b2 hmb2.1.symm huv.symm
                        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                          not_false_eq_true, and_true]
                        refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, hw1_ne_u.symm, hy1b.2.2.1.symm, hmb1.2.1.symm, hmb2.2.1.symm, huv_ne⟩,
                          ⟨hxr_ne_r.symm, hw1_ne_r.symm, fun h => hy1a.2.2.2.1 (h ▸ hrA), fun h => hrB (h ▸ hb1),
                            fun h => hrB (h ▸ hb2), hv_ne.symm⟩,
                          ⟨G.ne_of_adj hxw1, hxr_ne_y1, fun h => hxr_not_B (h ▸ hb1), fun h => hxr_not_B (h ▸ hb2), hxr_ne_v⟩,
                          ⟨G.ne_of_adj (hw2y1 ▸ hw12), hw1b1, hw1b2, hw1_ne_v⟩,
                          ⟨fun h => hy1b.2.2.2.2 (h ▸ hb1), fun h => hy1b.2.2.2.2 (h ▸ hb2), hy1b.2.1⟩,
                          ⟨hbne, hmb1.2.2⟩, hmb2.2.2⟩
                      · apply hno8 u r x_r w1 w2 b1 y1 a1
                          hm_r.1 hrxr hxw1 hw12 hw2o.1.symm hy1b.1 hy1a.1.symm hma1.1.symm
                        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                          not_false_eq_true, and_true]
                        refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, hw1_ne_u.symm, hw2o.2.2.1.symm, hmb1.2.1.symm, hy1a.2.1.symm, hma1.2.2.symm⟩,
                          ⟨hxr_ne_r.symm, hw1_ne_r.symm, hw2_ne_r.symm, fun h => hrB (h ▸ hb1),
                            fun h => hy1a.2.2.2.1 (h ▸ hrA), ha1_ne_r.symm⟩,
                          ⟨G.ne_of_adj hxw1, fun h => hxrb1 (h ▸ hw2o.1).symm, fun h => hxr_not_B (h ▸ hb1),
                            hxr_ne_y1, hxr_ne_a1⟩,
                          ⟨G.ne_of_adj hw12, hw1b1, hw1_ne_y1, hw1_ne_a1⟩,
                          ⟨G.ne_of_adj hw2o.1.symm, hw2y1, hw2_ne_a1⟩,
                          ⟨G.ne_of_adj hy1b.1, fun h => hAB_disj a1 ha1 (h ▸ hb1)⟩, G.ne_of_adj hy1a.1.symm⟩
              have hkill_b : ∀ (c1 c2 z1 z2 : V), c1 ∈ B → c2 ∈ B → c1 ≠ c2 → G.Adj c1 c2 →
                  z1 ∈ NstarA a1 → z1 ∈ NstarB c1 → z2 ∈ NstarA a1 → z2 ∈ NstarB c2 →
                  G.Adj x_r c1 → False := by
                intro c1 c2 z1 z2 hc1 hc2 hcne hc12 hz1A1 hz1B1 hz2A1 hz2B2 hxc1
                have hmc1 := hmemB c1 hc1
                have hmc2 := hmemB c2 hc2
                have hz1a := hNstarA_out a1 ha1 z1 hz1A1
                have hz1b := hNstarB_out c1 hc1 z1 hz1B1
                have hz2a := hNstarA_out a1 ha1 z2 hz2A1
                have hz2b := hNstarB_out c2 hc2 z2 hz2B2
                have hz1_ne_z2 : z1 ≠ z2 := fun h => hNstarB_disj c1 hc1 c2 hc2 hcne z1 hz1B1 (h ▸ hz2B2)
                have hxr_ne_z2 : x_r ≠ z2 := fun h => hxr_nadj_a1 (h ▸ hz2a.1.symm)
                have hc1_not_z2 : ¬ G.Adj c1 z2 := fun h =>
                  hcne (common_eq hc4 hz2b.2.1.symm hmc1.1 h hmc2.1 hz2b.1)
                have hxr_nadj_c2 : ¬ G.Adj x_r c2 := fun h =>
                  hcne (common_eq hc4 hxr_ne_v hxc1 hmc1.1.symm h hmc2.1.symm)
                have ht_pos : 0 < (((G.neighborFinset x_r).erase r).erase c1).card := by
                  have hmr' : r ∈ G.neighborFinset x_r := (G.mem_neighborFinset x_r r).mpr hrxr.symm
                  have hmc' : c1 ∈ (G.neighborFinset x_r).erase r :=
                    Finset.mem_erase.mpr ⟨fun h => hrB (h ▸ hc1), (G.mem_neighborFinset x_r c1).mpr hxc1⟩
                  have h3 := hdeg x_r hxr_ne_r
                  rw [← G.card_neighborFinset_eq_degree] at h3
                  rw [Finset.card_erase_of_mem hmc', Finset.card_erase_of_mem hmr']
                  omega
                obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp ht_pos
                have hte1 := Finset.mem_erase.mp ht_mem
                have hte2 := Finset.mem_erase.mp hte1.2
                have htc1 : t ≠ c1 := hte1.1
                have htr : t ≠ r := hte2.1
                have hxt : G.Adj x_r t := (G.mem_neighborFinset x_r t).mp hte2.2
                have htu : t ≠ u := fun h => hxr_nadj_u (h ▸ hxt)
                have htv : t ≠ v := fun h => hxr_nadj_v (h ▸ hxt)
                have hta1 : t ≠ a1 := fun h => hxr_nadj_a1 (h ▸ hxt)
                have htz1 : t ≠ z1 := fun h => hno_xr_A1 z1 hz1A1 (h ▸ hxt)
                have htz2 : t ≠ z2 := fun h => hno_xr_A1 z2 hz2A1 (h ▸ hxt)
                have htc2 : t ≠ c2 := fun h => hxr_nadj_c2 (h ▸ hxt)
                have htxt : t ≠ x_r := (G.ne_of_adj hxt).symm
                have hcase_tz2 : ∀ t', G.Adj x_r t' → t' ≠ r → t' ≠ c1 → t' ≠ c2 → ¬ G.Adj t' z2 := by
                  intro t' hxt' ht'r ht'c1 ht'c2 htz2_adj
                  have ht'u : t' ≠ u := fun h => hxr_nadj_u (h ▸ hxt')
                  have ht'v : t' ≠ v := fun h => hxr_nadj_v (h ▸ hxt')
                  apply hno8 u r x_r t' z2 c2 c1 v
                    hm_r.1 hrxr hxt' htz2_adj hz2b.1.symm hc12.symm hmc1.1.symm huv.symm
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                    not_false_eq_true, and_true]
                  refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, ht'u.symm, hz2a.2.1.symm, hmc2.2.1.symm, hmc1.2.1.symm, huv_ne⟩,
                    ⟨hxr_ne_r.symm, ht'r.symm, fun h => hz2a.2.2.2.1 (h ▸ hrA), fun h => hrB (h ▸ hc2),
                      fun h => hrB (h ▸ hc1), hv_ne.symm⟩,
                    ⟨G.ne_of_adj hxt', hxr_ne_z2, fun h => hxr_not_B (h ▸ hc2), fun h => hxr_not_B (h ▸ hc1), hxr_ne_v⟩,
                    ⟨G.ne_of_adj htz2_adj, ht'c2, ht'c1, ht'v⟩,
                    ⟨G.ne_of_adj hz2b.1.symm, fun h => hz2b.2.2.2.2 (h ▸ hc1), hz2b.2.1⟩,
                    ⟨hcne.symm, hmc2.2.2⟩, hmc1.2.2⟩
                have hcase_ta1 : ¬ G.Adj t a1 := by
                  intro hta1_adj
                  apply hno8 u r x_r t a1 z2 c2 v
                    hm_r.1 hrxr hxt hta1_adj hz2a.1 hz2b.1.symm hmc2.1.symm huv.symm
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                    not_false_eq_true, and_true]
                  refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, htu.symm, hma1.2.2.symm, hz2a.2.1.symm, hmc2.2.1.symm, huv_ne⟩,
                    ⟨hxr_ne_r.symm, htr.symm, ha1_ne_r.symm, fun h => hz2a.2.2.2.1 (h ▸ hrA), fun h => hrB (h ▸ hc2), hv_ne.symm⟩,
                    ⟨G.ne_of_adj hxt, hxr_ne_a1, hxr_ne_z2, fun h => hxr_not_B (h ▸ hc2), hxr_ne_v⟩,
                    ⟨hta1, htz2, htc2, htv⟩,
                    ⟨G.ne_of_adj hz2a.1, fun h => hAB_disj a1 ha1 (h ▸ hc2), hma1.2.1⟩,
                    ⟨G.ne_of_adj hz2b.1.symm, hz2b.2.1⟩, hmc2.2.2⟩
                rcases hdiam t z2 with htz2_eq | h1 | ⟨w, htw, hwz⟩ | ⟨w, z, htw, hwz, hzz2⟩
                · exact htz2 htz2_eq
                · exact hcase_tz2 t hxt htr htc1 htc2 h1
                · by_cases hwr : w = r
                  · rcases hNr z2 (hwr ▸ hwz) with hz2u | hz2x
                    · exact hz2a.2.1 hz2u
                    · exact hxr_ne_z2 hz2x.symm
                  by_cases hwx : w = x_r
                  · exact hno_xr_A1 z2 hz2A1 (hwx ▸ hwz)
                  by_cases hwu : w = u
                  · exact hz2a.2.2.2.1 (Finset.mem_erase.mpr ⟨hz2b.2.1, (G.mem_neighborFinset u z2).mpr (hwu ▸ hwz)⟩)
                  by_cases hwv : w = v
                  · exact hz2b.2.2.2.2 (Finset.mem_erase.mpr ⟨hz2a.2.1, (G.mem_neighborFinset v z2).mpr (hwv ▸ hwz)⟩)
                  by_cases hwc1 : w = c1
                  · exact hc1_not_z2 (hwc1 ▸ hwz)
                  by_cases hwc2 : w = c2
                  · apply hno8 u a1 z1 c1 x_r t c2 v
                      hma1.1 hz1a.1 hz1b.1.symm hxc1.symm hxt (hwc2 ▸ htw) hmc2.1.symm huv.symm
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨hma1.2.2.symm, hz1a.2.1.symm, hmc1.2.1.symm, hxr_ne_u.symm, htu.symm, hmc2.2.1.symm, huv_ne⟩,
                      ⟨G.ne_of_adj hz1a.1, fun h => hAB_disj a1 ha1 (h ▸ hc1), hxr_ne_a1.symm, hta1.symm,
                        fun h => hAB_disj a1 ha1 (h ▸ hc2), hma1.2.1⟩,
                      ⟨G.ne_of_adj hz1b.1.symm, fun h => hxr_nadj_a1 (h ▸ hz1a.1.symm), htz1.symm,
                        fun h => hz1b.2.2.2.2 (h ▸ hc2), hz1b.2.1⟩,
                      ⟨G.ne_of_adj hxc1.symm, htc1.symm, hcne, hmc1.2.2⟩,
                      ⟨G.ne_of_adj hxt, fun h => hxr_not_B (h ▸ hc2), hxr_ne_v⟩,
                      ⟨htc2, htv⟩, hmc2.2.2⟩
                  by_cases hwa1 : w = a1
                  · exact hcase_ta1 (hwa1 ▸ htw)
                  · apply hno8 c1 x_r t w z2 a1 u v
                      hxc1.symm hxt htw hwz hz2a.1.symm hma1.1.symm huv hmc1.1
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨fun h => hxr_not_B (h ▸ hc1), htc1.symm, Ne.symm hwc1, fun h => hz2b.2.2.2.2 (h ▸ hc1),
                        fun h => hAB_disj a1 ha1 (h ▸ hc1), hmc1.2.1, hmc1.2.2⟩,
                      ⟨htxt.symm, Ne.symm hwx, hxr_ne_z2, hxr_ne_a1, hxr_ne_u, hxr_ne_v⟩,
                      ⟨G.ne_of_adj htw, htz2, hta1, htu, htv⟩,
                      ⟨G.ne_of_adj hwz, hwa1, hwu, hwv⟩,
                      ⟨G.ne_of_adj hz2a.1.symm, hz2a.2.1, hz2b.2.1⟩, ⟨hma1.2.2, hma1.2.1⟩, huv_ne⟩
                · by_cases hzr : z = r
                  · rcases hNr z2 (hzr ▸ hzz2) with hz2u | hz2x
                    · exact hz2a.2.1 hz2u
                    · exact hxr_ne_z2 hz2x.symm
                  by_cases hzx : z = x_r
                  · exact hno_xr_A1 z2 hz2A1 (hzx ▸ hzz2)
                  by_cases hzu : z = u
                  · exact hz2a.2.2.2.1 (Finset.mem_erase.mpr ⟨hz2b.2.1, (G.mem_neighborFinset u z2).mpr (hzu ▸ hzz2)⟩)
                  by_cases hzt : z = t
                  · exact hcase_tz2 t hxt htr htc1 htc2 (hzt ▸ hzz2)
                  by_cases hza1 : z = a1
                  · by_cases hwc1 : w = c1
                    · exact hAB_nadj a1 ha1 c1 hc1 (hza1 ▸ (hwc1 ▸ hwz)).symm
                    by_cases hwx : w = x_r
                    · exact hxr_nadj_a1 (hza1 ▸ (hwx ▸ hwz))
                    by_cases hwy2 : w = z2
                    · exact hcase_tz2 t hxt htr htc1 htc2 (hwy2 ▸ htw)
                    by_cases hwc2 : w = c2
                    · exact hAB_nadj a1 ha1 c2 hc2 (hza1 ▸ (hwc2 ▸ hwz)).symm
                    by_cases hwv : w = v
                    · exact hnt a1 ⟨hma1.1, hwv ▸ (hza1 ▸ hwz)⟩
                    · apply hno8 c1 x_r t w a1 z2 c2 v
                        hxc1.symm hxt htw (hza1 ▸ hwz) hz2a.1 hz2b.1.symm hmc2.1.symm hmc1.1
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                        not_false_eq_true, and_true]
                      refine ⟨⟨fun h => hxr_not_B (h ▸ hc1), htc1.symm, Ne.symm hwc1, fun h => hAB_disj a1 ha1 (h ▸ hc1),
                          fun h => hz2b.2.2.2.2 (h ▸ hc1), hcne, hmc1.2.2⟩,
                        ⟨htxt.symm, Ne.symm hwx, hxr_ne_a1, hxr_ne_z2, fun h => hxr_not_B (h ▸ hc2), hxr_ne_v⟩,
                        ⟨G.ne_of_adj htw, hta1, htz2, htc2, htv⟩,
                        ⟨G.ne_of_adj (hza1 ▸ hwz), hwy2, hwc2, hwv⟩,
                        ⟨G.ne_of_adj hz2a.1, fun h => hAB_disj a1 ha1 (h ▸ hc2), hma1.2.1⟩,
                        ⟨G.ne_of_adj hz2b.1.symm, hz2b.2.1⟩, hmc2.2.2⟩
                  · by_cases hwr : w = r
                    · rcases hNr z (hwr ▸ hwz) with hzu' | hzx'
                      · exact hzu hzu'
                      · exact hzx hzx'
                    by_cases hwx : w = x_r
                    · have hzz2_ne_c1 : z ≠ c1 := fun h => hc1_not_z2 (h ▸ hzz2)
                      have hzz2_ne_c2 : z ≠ c2 := fun h => hxr_nadj_c2 (h ▸ (hwx ▸ hwz))
                      have hzz2_ne_v : z ≠ v := fun h => hz2b.2.2.2.2 (Finset.mem_erase.mpr ⟨hz2a.2.1, (G.mem_neighborFinset v z2).mpr (h ▸ hzz2)⟩)
                      exact hcase_tz2 z (hwx ▸ hwz) hzr hzz2_ne_c1 hzz2_ne_c2 hzz2
                    by_cases hwu : w = u
                    · rcases hu_nbrs z (hwu ▸ hwz) with hzv' | hza1' | hzr'
                      · exact hz2b.2.2.2.2 (Finset.mem_erase.mpr ⟨hz2a.2.1, (G.mem_neighborFinset v z2).mpr (hzv' ▸ hzz2)⟩)
                      · exact hza1 hza1'
                      · exact hzr hzr'
                    by_cases hwa1 : w = a1
                    · exact hcase_ta1 (hwa1 ▸ htw)
                    by_cases hwy2 : w = z2
                    · exact hcase_tz2 t hxt htr htc1 htc2 (hwy2 ▸ htw)
                    · apply hno8 u r x_r t w z z2 a1
                        hm_r.1 hrxr hxt htw hwz hzz2 hz2a.1.symm hma1.1.symm
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                        not_false_eq_true, and_true]
                      refine ⟨⟨hm_r.2.2.symm, hxr_ne_u.symm, htu.symm, Ne.symm hwu, Ne.symm hzu, hz2a.2.1.symm, hma1.2.2.symm⟩,
                        ⟨hxr_ne_r.symm, htr.symm, Ne.symm hwr, Ne.symm hzr, fun h => hz2a.2.2.2.1 (h ▸ hrA), ha1_ne_r.symm⟩,
                        ⟨G.ne_of_adj hxt, Ne.symm hwx, Ne.symm hzx, hxr_ne_z2, hxr_ne_a1⟩,
                        ⟨G.ne_of_adj htw, Ne.symm hzt, htz2, hta1⟩,
                        ⟨G.ne_of_adj hwz, hwy2, hwa1⟩,
                        ⟨G.ne_of_adj hzz2, hza1⟩, G.ne_of_adj hz2a.1.symm⟩
              rcases hxr_adj_b with h1 | h2
              · exact hkill_b b1 b2 y1 y2 hb1 hb2 hbne hb1b2 hy1A1 hy1B1 hy2A1 hy2B2 h1
              · exact hkill_b b2 b1 y2 y1 hb2 hb1 hbne.symm hb1b2.symm hy2A1 hy2B2 hy1A1 hy1B1 h2
        have hB'_ge2 : 2 ≤ ((G.neighborFinset a1).erase u).card := by
          have hm : u ∈ G.neighborFinset a1 := (G.mem_neighborFinset a1 u).mpr hma1.1.symm
          have h3 := hdeg a1 ha1_ne_r
          rw [← G.card_neighborFinset_eq_degree] at h3
          rw [Finset.card_erase_of_mem hm]
          omega
        have hstar_a1u : ∃ a1' ∈ (G.neighborFinset a1).erase u,
            ∀ a ∈ (G.neighborFinset a1).erase u, a ≠ a1' →
              ∀ b ∈ (G.neighborFinset u).erase a1,
                ∀ x, G.Adj a x → x ≠ a1 → x ∉ (G.neighborFinset a1).erase u →
                  ¬ (G.Adj b x ∧ x ≠ u ∧ x ∉ (G.neighborFinset u).erase a1) := by
          rcases star_of_clean_edge G r hdeg hc4 hno8 a1 u ha1_ne_r hu_ne hma1.1.symm
              (fun w ⟨h1, h2⟩ => hnt_ua1 w ⟨h2, h1⟩) with h | h
          · exact h
          · obtain ⟨a1', ha1', hstar_u⟩ := h
            have ha1'_mem : G.Adj u a1' ∧ a1' ≠ a1 :=
              ⟨(G.mem_neighborFinset u a1').mp (Finset.mem_erase.mp ha1').2, (Finset.mem_erase.mp ha1').1⟩
            rcases hu_nbrs a1' ha1'_mem.1 with ha1'v | ha1'a1 | ha1'r
            · -- a1' = v, so r is unbridged in (u, a1)
              have hunb_r := hstar_u r (Finset.mem_erase.mpr ⟨ha1_ne_r.symm, (G.mem_neighborFinset u r).mpr hm_r.1⟩) (ha1'v ▸ hv_ne.symm)
              have hno_xr_A1 : ∀ y0 ∈ NstarA a1, ¬ G.Adj x_r y0 := by
                intro y0 hy0 hxy0
                have hy0o := hNstarA_out a1 ha1 y0 hy0
                have hy0_B' : y0 ∈ (G.neighborFinset a1).erase u :=
                  Finset.mem_erase.mpr ⟨hy0o.2.1, (G.mem_neighborFinset a1 y0).mpr hy0o.1⟩
                have hxr_not_A' : x_r ∉ (G.neighborFinset u).erase a1 := fun hm => by
                  rcases hu_nbrs x_r ((G.mem_neighborFinset u x_r).mp (Finset.mem_erase.mp hm).2) with hxv | hxa1 | hxr
                  · exact hxr_ne_v hxv
                  · exact hxr_ne_a1 hxa1
                  · exact hxr_ne_r hxr
                have hxr_not_B' : x_r ∉ (G.neighborFinset a1).erase u := fun hm =>
                  hxr_nadj_a1 ((G.mem_neighborFinset a1 x_r).mp (Finset.mem_erase.mp hm).2).symm
                exact hunb_r y0 hy0_B' x_r hrxr hxr_ne_u hxr_not_A' ⟨hxy0.symm, hxr_ne_a1, hxr_not_B'⟩
              have hCond2 : ¬ ∃ b1 b2, b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧
                  (∃ y1 ∈ NstarA a1, y1 ∈ NstarB b1) ∧ (∃ y2 ∈ NstarA a1, y2 ∈ NstarB b2) := by
                rcases hCond_cases with ⟨y0, hy0, hxy0⟩ | h2
                · exact absurd hxy0 (hno_xr_A1 y0 hy0)
                · exact h2
              let S := ((G.neighborFinset a1).erase u).filter (fun a => ∃ b ∈ B, G.Adj a b)
              have hS_uniq : ∀ y1 ∈ S, ∀ y2 ∈ S, y1 = y2 := by
                intro y1 hy1 y2 hy2
                have hy1f := Finset.mem_filter.mp hy1
                have hy2f := Finset.mem_filter.mp hy2
                have hy1e := Finset.mem_erase.mp hy1f.1
                have hy2e := Finset.mem_erase.mp hy2f.1
                have ha1y1 := (G.mem_neighborFinset a1 y1).mp hy1e.2
                have ha1y2 := (G.mem_neighborFinset a1 y2).mp hy2e.2
                obtain ⟨b1, hb1, hy1b1⟩ := hy1f.2
                obtain ⟨b2, hb2, hy2b2⟩ := hy2f.2
                by_cases hb12 : b1 = b2
                · exact common_eq hc4 (show a1 ≠ b1 from fun h => hAB_disj a1 ha1 (h ▸ hb1)) ha1y1 hy1b1 ha1y2 (hb12 ▸ hy2b2)
                · exfalso
                  have hy1A : y1 ∉ A := fun hm => by
                    rcases hA_eq2 y1 hm with hy1a1 | hy1r
                    · exact (G.ne_of_adj ha1y1) hy1a1.symm
                    · exact hra1 (hy1r ▸ ha1y1.symm)
                  have hy2A : y2 ∉ A := fun hm => by
                    rcases hA_eq2 y2 hm with hy2a1 | hy2r
                    · exact (G.ne_of_adj ha1y2) hy2a1.symm
                    · exact hra1 (hy2r ▸ ha1y2.symm)
                  have hy1_N1 : y1 ∈ NstarA a1 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a1 y1).mpr ha1y1, hy1e.1, hy1A⟩
                  have hy2_N1 : y2 ∈ NstarA a1 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a1 y2).mpr ha1y2, hy2e.1, hy2A⟩
                  have hy1o := hNstarA_out a1 ha1 y1 hy1_N1
                  have hy2o := hNstarA_out a1 ha1 y2 hy2_N1
                  have hy1_N2 : y1 ∈ NstarB b1 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b1 y1).mpr hy1b1.symm, hy1o.2.2.1, hy1o.2.2.2.2⟩
                  have hy2_N2 : y2 ∈ NstarB b2 := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b2 y2).mpr hy2b2.symm, hy2o.2.2.1, hy2o.2.2.2.2⟩
                  exact hCond2 ⟨b1, b2, hb1, hb2, hb12, ⟨y1, hy1_N1, hy1_N2⟩, ⟨y2, hy2_N1, hy2_N2⟩⟩
              have hchoose_a1' : ∃ a1'' ∈ (G.neighborFinset a1).erase u,
                  ∀ a ∈ (G.neighborFinset a1).erase u, a ≠ a1'' → ∀ b ∈ B, ¬ G.Adj a b := by
                by_cases hSne : S.Nonempty
                · obtain ⟨a1'', ha1''S⟩ := hSne
                  exact ⟨a1'', (Finset.mem_filter.mp ha1''S).1, fun a ha hane b hb hab =>
                    hane (hS_uniq a (Finset.mem_filter.mpr ⟨ha, b, hb, hab⟩) a1'' ha1''S)⟩
                · obtain ⟨a1'', ha1''⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset a1).erase u).card)
                  exact ⟨a1'', ha1'', fun a ha _ b hb hab =>
                    hSne ⟨a, Finset.mem_filter.mpr ⟨ha, b, hb, hab⟩⟩⟩
              obtain ⟨a1'', ha1'', hno_B⟩ := hchoose_a1'
              refine ⟨a1'', ha1'', fun a ha hane b hb x hax hxa1 hxB' ⟨hbx, hxu, hxA'⟩ => ?_⟩
              have hbu := (G.mem_neighborFinset u b).mp (Finset.mem_erase.mp hb).2
              have hba1 := (Finset.mem_erase.mp hb).1
              rcases hu_nbrs b hbu with hbv | hba1' | hbr
              · exact hno_B a ha hane x (Finset.mem_erase.mpr ⟨hxu, (G.mem_neighborFinset v x).mpr (hbv ▸ hbx)⟩) hax
              · exact hba1 hba1'
              · rcases hNr x (hbr ▸ hbx) with hxu' | hxxr
                · exact hxu hxu'
                · have hae := Finset.mem_erase.mp ha
                  have ha1a := (G.mem_neighborFinset a1 a).mp hae.2
                  have haA : a ∉ A := fun hm => by
                    rcases hA_eq2 a hm with haa1 | har
                    · exact (G.ne_of_adj ha1a) haa1.symm
                    · exact hra1 (har ▸ ha1a.symm)
                  exact hno_xr_A1 a (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a1 a).mpr ha1a, hae.1, haA⟩) (hxxr ▸ hax.symm)
            · exact absurd ha1'a1 ha1'_mem.2
            · -- a1' = r, so v is unbridged in (u, a1)
              exfalso
              have hunb_v := hstar_u v (Finset.mem_erase.mpr ⟨hma1.2.1.symm, (G.mem_neighborFinset u v).mpr huv⟩) (ha1'r ▸ hv_ne)
              have hr_not_B' : r ∉ (G.neighborFinset a1).erase u := fun hm =>
                hra1 ((G.mem_neighborFinset a1 r).mp (Finset.mem_erase.mp hm).2).symm
              exact no_diam_le_three_away G r u a1 v hr hdeg hdiam hc4 hno8 ha1_ne_r hv_ne hma1.1 hnt_ua1
                (Finset.mem_erase.mpr ⟨hma1.2.1.symm, (G.mem_neighborFinset u v).mpr huv⟩)
                ⟨a1', ha1', hstar_u⟩ hunb_v (fun _ => Or.inl hr_not_B')
                (fun _ _ _ c2 hc2 _ h => hr_not_B' (h ▸ hc2))
                (fun ⟨hvr, _⟩ => hrB (Finset.mem_erase.mpr ⟨hm_r.2.2, (G.mem_neighborFinset v r).mpr hvr⟩))
        obtain ⟨a1'', ha1'', hstar_a1u_prop⟩ := hstar_a1u
        obtain ⟨a2'', ha2''_mem⟩ := Finset.card_pos.mp
          (by have hc := Finset.card_erase_add_one ha1''; omega : 0 < (((G.neighborFinset a1).erase u).erase a1'').card)
        have ha2''e := Finset.mem_erase.mp ha2''_mem
        have ha2'' := ha2''e.2
        have ha2''_ne_a1'' := ha2''e.1
        have ha2''m := Finset.mem_erase.mp ha2''
        have ha1a2'' : G.Adj a1 a2'' := (G.mem_neighborFinset a1 a2'').mp ha2''m.2
        have ha2''_ne_r : a2'' ≠ r := fun h => hra1 (h ▸ ha1a2'').symm
        have ha2''_nadj_r : ¬ G.Adj a2'' r := fun h => by
          rcases hc4 u r a2'' a1 hm_r.1 h.symm ha1a2''.symm hma1.1.symm with hu2 | hr1
          · exact ha2''m.1 hu2.symm
          · exact ha1_ne_r hr1.symm
        have hunb'' := hstar_a1u_prop a2'' ha2'' ha2''_ne_a1''
        have hr_B'' : r ∈ (G.neighborFinset u).erase a1 :=
          Finset.mem_erase.mpr ⟨ha1_ne_r.symm, (G.mem_neighborFinset u r).mpr hm_r.1⟩
        have hr_B2a'' : (∀ a' ∈ (G.neighborFinset a1).erase u, ¬ G.Adj a2'' a') →
            ∀ c1 ∈ (G.neighborFinset u).erase a1, ∀ c2 ∈ (G.neighborFinset u).erase a1, G.Adj c1 c2 → c2 ≠ r := by
          intro _ c1 hc1 c2 _ hc12 hc2r
          have hc1u := (G.mem_neighborFinset u c1).mp (Finset.mem_erase.mp hc1).2
          rcases hu_nbrs c1 hc1u with hc1v | hc1a1 | hc1r
          · exact hrB (Finset.mem_erase.mpr ⟨hm_r.2.2, (G.mem_neighborFinset v r).mpr (hc1v ▸ hc2r ▸ hc12)⟩)
          · exact hra1 (hc1a1 ▸ hc2r ▸ hc12).symm
          · rw [hc1r, hc2r] at hc12; exact (G.loopless.irrefl r) hc12
        by_cases ha2''_indep : ∀ a' ∈ (G.neighborFinset a1).erase u, ¬ G.Adj a2'' a'
        · exact no_diam_le_three_away G r a1 u a2'' hr hdeg hdiam hc4 hno8 hu_ne ha2''_ne_r hma1.1.symm
            (fun w ⟨h1, h2⟩ => hnt_ua1 w ⟨h2, h1⟩) ha2'' ⟨a1'', ha1'', hstar_a1u_prop⟩ hunb''
            (fun h => absurd h (fun ⟨a', ha', ha2a'⟩ => ha2''_indep a' ha' ha2a')) hr_B2a''
            (fun ⟨h, _⟩ => ha2''_nadj_r h)
        · push Not at ha2''_indep
          obtain ⟨a', ha', ha2''a'⟩ := ha2''_indep
          have ha'm := Finset.mem_erase.mp ha'
          have ha1a' : G.Adj a1 a' := (G.mem_neighborFinset a1 a').mp ha'm.2
          have ha'_nadj_r : ¬ G.Adj a' r := fun h => by
            rcases hc4 u r a' a1 hm_r.1 h.symm ha1a'.symm hma1.1.symm with hu' | hr1
            · exact ha'm.1 hu'.symm
            · exact ha1_ne_r hr1.symm
          have ha'_nadj_v : ¬ G.Adj a' v := fun h => by
            rcases hc4 u v a' a1 huv h.symm ha1a'.symm hma1.1.symm with hu' | hv1
            · exact ha'm.1 hu'.symm
            · exact hma1.2.1 hv1.symm
          obtain ⟨_, x, hx, _, ha2''_nbrs, hall_hit⟩ := a2_nbrA_info G r a1 u a2'' a' hdeg hdiam hc4 hno8
            hu_ne ha2''_ne_r hma1.1.symm (fun w ⟨h1, h2⟩ => hnt_ua1 w ⟨h2, h1⟩) ha2'' ha' ha2''a' hunb''
          have hxf := Finset.mem_filter.mp hx
          have ha2''x : G.Adj a2'' x := (G.mem_neighborFinset a2'' x).mp hxf.1
          have hxa1 : x ≠ a1 := hxf.2.1
          have hxA'' : x ∉ (G.neighborFinset a1).erase u := hxf.2.2
          have hx_ne_r : x ≠ r := fun h => ha2''_nadj_r (h ▸ ha2''x)
          have hxu : x ≠ u := fun h => by
            have ha2''v : a2'' ≠ v := fun h' => hnt a1 ⟨hma1.1, (h' ▸ ha1a2'').symm⟩
            have ha2''A : a2'' ∈ A := Finset.mem_erase.mpr ⟨ha2''v, (G.mem_neighborFinset u a2'').mpr (h ▸ ha2''x).symm⟩
            rcases hA_eq2 a2'' ha2''A with ha2a1 | ha2r
            · exact (G.loopless.irrefl a1) (ha2a1 ▸ ha1a2'')
            · exact ha2''_ne_r ha2r
          have hx_nadj_u : ¬ G.Adj x u := fun h => by
            rcases hu_nbrs x h.symm with hxv | hxa1' | hxr'
            · rcases hc4 u v a2'' a1 huv (hxv ▸ ha2''x).symm ha1a2''.symm hma1.1.symm with hu2 | hva1
              · exact ha2''m.1 hu2.symm
              · exact hma1.2.1 hva1.symm
            · exact hxa1 hxa1'
            · exact hx_ne_r hxr'
          obtain ⟨yr, hyr, hxyr⟩ := hall_hit r hr_B''
          have hyrf := Finset.mem_filter.mp hyr
          have hryr := (G.mem_neighborFinset r yr).mp hyrf.1
          have hyr_eq_xr : yr = x_r := by
            rcases hNr yr hryr with hyru | hyrxr
            · exact absurd hyru hyrf.2.1
            · exact hyrxr
          have hxxr : G.Adj x x_r := hyr_eq_xr ▸ hxyr
          have hnt_a2''x : ∀ t, ¬ (G.Adj a2'' t ∧ G.Adj x t) := by
            intro t ⟨ha2t, hxt⟩
            rcases ha2''_nbrs t ha2t with hta1 | hta' | htx
            · exact hxA'' (Finset.mem_erase.mpr ⟨hxu, (G.mem_neighborFinset a1 x).mpr (hta1 ▸ hxt).symm⟩)
            · rcases hc4 a1 a' x a2'' ha1a' (hta' ▸ hxt).symm ha2''x.symm ha1a2''.symm with ha1x | ha'2
              · exact hxa1 ha1x.symm
              · exact (G.ne_of_adj ha2''a') ha'2.symm
            · exact (G.ne_of_adj hxt) htx.symm
          apply safe_r_clean_edge_false G r hr hdeg hdiam hc4 hno8 a2'' x ha2''_ne_r hx_ne_r ha2''x hnt_a2''x
          · exact fun hm => ha2''_nadj_r ((G.mem_neighborFinset a2'' r).mp (Finset.mem_erase.mp hm).2)
          · intro hm
            have hxr := (G.mem_neighborFinset x r).mp (Finset.mem_erase.mp hm).2
            rcases hNr x hxr.symm with hxu' | hxxr'
            · exact hxu hxu'
            · exact (G.ne_of_adj hxxr) hxxr'
          · intro a ha _ ⟨har, _⟩
            have haa2 := (G.mem_neighborFinset a2'' a).mp (Finset.mem_erase.mp ha).2
            rcases ha2''_nbrs a haa2 with haa1 | haa' | hax
            · exact hra1 (haa1 ▸ har).symm
            · exact ha'_nadj_r (haa' ▸ har)
            · exact (Finset.mem_erase.mp ha).1 hax
          · intro b2'' hb2'' _ ⟨hb2''r, x1'', hx1'', hrx1'', c1, c2, hc1, hc2, hcne, ⟨z1, hz1, hx1z1⟩, ⟨z2, hz2, hx1z2⟩⟩
            have hxb2'' := (G.mem_neighborFinset x b2'').mp (Finset.mem_erase.mp hb2'').2
            have hb2''_eq_xr : b2'' = x_r := by
              rcases hNr b2'' hb2''r.symm with hb2u | hb2xr
              · exact absurd (hb2u ▸ hxb2'') hx_nadj_u
              · exact hb2xr
            have hx1''_eq_u : x1'' = u := by
              have hne : x1'' ≠ b2'' := (G.ne_of_adj ((G.mem_neighborFinset b2'' x1'').mp (Finset.mem_filter.mp hx1'').1)).symm
              rcases hNr x1'' hrx1'' with hx1u | hx1xr
              · exact hx1u
              · exact absurd (hx1xr.trans hb2''_eq_xr.symm) hne
            have hc_mem : ∀ c ∈ (G.neighborFinset a2'').erase x, c = a1 ∨ c = a' := by
              intro c hc
              have hac := (G.mem_neighborFinset a2'' c).mp (Finset.mem_erase.mp hc).2
              rcases ha2''_nbrs c hac with hca1 | hca' | hcx
              · exact Or.inl hca1
              · exact Or.inr hca'
              · exact absurd hcx (Finset.mem_erase.mp hc).1
            have ha'_hit : ∃ z ∈ (G.neighborFinset a').filter (fun z => z ≠ a2'' ∧ z ∉ (G.neighborFinset a2'').erase x), G.Adj u z := by
              rcases hc_mem c1 hc1 with hc1a1 | hc1a'
              · rcases hc_mem c2 hc2 with hc2a1 | hc2a'
                · exact absurd (hc1a1.trans hc2a1.symm) hcne
                · exact ⟨z2, hc2a' ▸ hz2, hx1''_eq_u ▸ hx1z2⟩
              · exact ⟨z1, hc1a' ▸ hz1, hx1''_eq_u ▸ hx1z1⟩
            obtain ⟨z, hz, huz⟩ := ha'_hit
            have hzf := Finset.mem_filter.mp hz
            have ha'z := (G.mem_neighborFinset a' z).mp hzf.1
            rcases hu_nbrs z huz with hzv | hza1 | hzr
            · exact ha'_nadj_v (hzv ▸ ha'z)
            · exact hzf.2.2 (hza1 ▸ Finset.mem_erase.mpr ⟨hxa1.symm, (G.mem_neighborFinset a2'' a1).mpr ha1a2''.symm⟩)
            · exact ha'_nadj_r (hzr ▸ ha'z)

lemma no_diam_le_three_full (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hr : G.degree r = 2) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hdiam : ∀ x y : V, x = y ∨ G.Adj x y ∨ (∃ w, G.Adj x w ∧ G.Adj w y) ∨
      (∃ w z, G.Adj x w ∧ G.Adj w z ∧ G.Adj z y)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  by_contra hno
  have hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y := by
    intro a x b y hax hxb hby hya
    by_contra h
    push Not at h
    obtain ⟨w, hw, hl⟩ := exists_cycle4 hax hxb hby hya h.1 h.2
    exact hno ⟨2, a, w, by decide, hw, by omega⟩
  have hno8 : ∀ a b c d e f g h : V,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
      G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      [a, b, c, d, e, f, g, h].Nodup → False := by
    intro a b c d e f g h hab hbc hcd hde hef hfg hgh hha hnd
    obtain ⟨w, hw, hl⟩ := exists_cycle8_nodup hab hbc hcd hde hef hfg hgh hha hnd
    exact hno ⟨3, a, w, by decide, hw, by omega⟩
  obtain ⟨u, v, hu_ne, hv_ne, huv, hnt⟩ := exists_clean_non_tri_edge G r hr hdeg hno
  rcases star_of_clean_edge G r hdeg hc4 hno8 u v hu_ne hv_ne huv hnt with hstar | hstar
  · exact clean_edge_oriented G r hr hdeg hdiam hc4 hno8 u v hu_ne hv_ne huv hnt hstar
  · exact clean_edge_oriented G r hr hdeg hdiam hc4 hno8 v u hv_ne hu_ne huv.symm
      (fun w ⟨hw1, hw2⟩ => hnt w ⟨hw2, hw1⟩) hstar

lemma solution_H1 : OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1.H1 := by
  intro V G _ _ r hr hdeg _ _ _ hdiam_walk
  have hdiam : ∀ x y : V, x = y ∨ G.Adj x y ∨ (∃ w, G.Adj x w ∧ G.Adj w y) ∨
      (∃ w z, G.Adj x w ∧ G.Adj w z ∧ G.Adj z y) := by
    intro x y
    obtain ⟨p, hp⟩ := hdiam_walk x y
    cases p with
    | nil => exact Or.inl rfl
    | cons h1 q =>
      cases q with
      | nil => exact Or.inr (Or.inl h1)
      | cons h2 s =>
        cases s with
        | nil => exact Or.inr (Or.inr (Or.inl ⟨_, h1, h2⟩))
        | cons h3 t =>
          cases t with
          | nil => exact Or.inr (Or.inr (Or.inr ⟨_, _, h1, h2, h3⟩))
          | cons _ _ => simp [Walk.length_cons] at hp; omega
  exact no_diam_le_three_full V G r hr hdeg hdiam

end D3PrimeProof

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1.H1 :=
  D3PrimeProof.solution_H1
