import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1
import Mathlib
section
namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1
def H1 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let vp := fun x => x * x + 1234577 * x + 891011
let ep := fun x => x * x + 314159 * x + 271828
let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let fv := fun x => x * x + 161803 * x
let fe := fun x => 3 * (x * x) + 891011 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 64) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
F.sum fun a => fe (e3 a)) % (2 ^ 64))
let q := fun H z => (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
let M := fun H x => x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
∀ m ∈ H, m.card = x.card → q H m ≤ q H x
let V : Finset (Finset (Fin 13)) → Prop := fun F =>
(∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
(∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
(∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
let D : Finset (Finset (Fin 13)) → Prop := fun F =>
6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = 12
∃ T : Finset (Finset (Finset (Fin 13))),
(∀ F ∈ T, V F ∧ D F) ∧
(∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
(∀ G : Finset (Finset (Fin 13)), V G → D G →
(∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
1863122820415436277688 ≤ key (G.erase x) ∧ key (G.erase x) < 2096013172967365812399) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))
def H2 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let vp := fun x => x * x + 1234577 * x + 891011
let ep := fun x => x * x + 314159 * x + 271828
let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let fv := fun x => x * x + 161803 * x
let fe := fun x => 3 * (x * x) + 891011 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 64) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
F.sum fun a => fe (e3 a)) % (2 ^ 64))
let q := fun H z => (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
let M := fun H x => x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
∀ m ∈ H, m.card = x.card → q H m ≤ q H x
let V : Finset (Finset (Fin 13)) → Prop := fun F =>
(∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
(∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
(∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
let D : Finset (Finset (Fin 13)) → Prop := fun F =>
6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = 12
∃ T : Finset (Finset (Finset (Fin 13))),
(∀ F ∈ T, V F ∧ D F) ∧
(∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
(∀ G : Finset (Finset (Fin 13)), V G → D G →
(∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
2096013172967365812399 ≤ key (G.erase x) ∧ key (G.erase x) < 2328903525519295347110) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))
def H3 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let vp := fun x => x * x + 1234577 * x + 891011
let ep := fun x => x * x + 314159 * x + 271828
let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let fv := fun x => x * x + 161803 * x
let fe := fun x => 3 * (x * x) + 891011 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 64) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
F.sum fun a => fe (e3 a)) % (2 ^ 64))
let q := fun H z => (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
let M := fun H x => x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
∀ m ∈ H, m.card = x.card → q H m ≤ q H x
let V : Finset (Finset (Fin 13)) → Prop := fun F =>
(∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
(∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
(∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
let D : Finset (Finset (Fin 13)) → Prop := fun F =>
6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = 12
∃ T : Finset (Finset (Finset (Fin 13))),
(∀ F ∈ T, V F ∧ D F) ∧
(∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
(∀ G : Finset (Finset (Fin 13)), V G → D G →
(∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
2328903525519295347110 ≤ key (G.erase x) ∧ key (G.erase x) < 2561793878071224881821) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))
def H4 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let vp := fun x => x * x + 1234577 * x + 891011
let ep := fun x => x * x + 314159 * x + 271828
let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let fv := fun x => x * x + 161803 * x
let fe := fun x => 3 * (x * x) + 891011 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 64) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
F.sum fun a => fe (e3 a)) % (2 ^ 64))
let q := fun H z => (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
let M := fun H x => x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
∀ m ∈ H, m.card = x.card → q H m ≤ q H x
let V : Finset (Finset (Fin 13)) → Prop := fun F =>
(∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
(∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
(∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
let D : Finset (Finset (Fin 13)) → Prop := fun F =>
6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = 12
∃ T : Finset (Finset (Finset (Fin 13))),
(∀ F ∈ T, V F ∧ D F) ∧
(∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
(∀ G : Finset (Finset (Fin 13)), V G → D G →
(∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
2561793878071224881821 ≤ key (G.erase x) ∧ key (G.erase x) < 2794684230623154416532) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  let key : Finset (Finset (Fin 13)) → Nat := fun F =>
    let I := fun v => F.filter fun a => v ∈ a
    let cI := fun v n => ((I v).filter fun a => a.card = n).card
    let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
    let e0 := fun a => a.card
    let vp := fun x => x * x + 1234577 * x + 891011
    let ep := fun x => x * x + 314159 * x + 271828
    let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
    let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
    let v1 := fun v => vs v0 e0 v
    let e1 := fun a => es v0 e0 a
    let v2 := fun v => vs v1 e1 v
    let e2 := fun a => es v1 e1 a
    let v3 := fun v => vs v2 e2 v
    let e3 := fun a => es v2 e2 a
    let fv := fun x => x * x + 161803 * x
    let fe := fun x => 3 * (x * x) + 891011 * x
    let s := (F.biUnion id).card
    (s * 16 + F.card) * (2 ^ 64) +
      (F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
        F.sum fun a => fe (e3 a)) % (2 ^ 64)
  obtain ⟨T1, hm1, hc1, hcov1⟩ := h1
  obtain ⟨T2, hm2, hc2, hcov2⟩ := h2
  obtain ⟨T3, hm3, hc3, hcov3⟩ := h3
  obtain ⟨T4, hm4, hc4, hcov4⟩ := h4
  refine ⟨T1 ∪ T2 ∪ T3 ∪ T4, ?_, ?_, ?_⟩
  · intro F hF
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at hF
    rcases hF with (((h | h) | h) | h)
    · exact hm1 F h
    · exact hm2 F h
    · exact hm3 F h
    · exact hm4 F h
  · intro F hF
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at hF
    rcases hF with (((h | h) | h) | h)
    · exact hc1 F h
    · exact hc2 F h
    · exact hc3 F h
    · exact hc4 F h
  · intro G hV hD hw
    obtain ⟨x, hxM, hxmin, hlo, hhi⟩ := hw
    by_cases hb1 : key (G.erase x) < 2096013172967365812399
    · obtain ⟨F, hF, e, he⟩ := hcov1 G hV hD ⟨x, hxM, hxmin, hlo, hb1⟩
      refine ⟨F, ?_, e, he⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (hF)))
    by_cases hb2 : key (G.erase x) < 2328903525519295347110
    · obtain ⟨F, hF, e, he⟩ := hcov2 G hV hD ⟨x, hxM, hxmin, Nat.le_of_not_lt hb1, hb2⟩
      refine ⟨F, ?_, e, he⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hF))
    by_cases hb3 : key (G.erase x) < 2561793878071224881821
    · obtain ⟨F, hF, e, he⟩ := hcov3 G hV hD ⟨x, hxM, hxmin, Nat.le_of_not_lt hb2, hb3⟩
      refine ⟨F, ?_, e, he⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inr hF)
    obtain ⟨F, hF, e, he⟩ := hcov4 G hV hD ⟨x, hxM, hxmin, Nat.le_of_not_lt hb3, hhi⟩
    refine ⟨F, ?_, e, he⟩
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    exact Or.inr hF
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1
end
section
theorem sub_H1 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H1
  intro key q M V D
  refine ⟨∅, by simp, by simp, ?_⟩
  rintro G hV hD ⟨x, hx, _, _, hu⟩
  have hmem : x ∈ G := hx.1
  have hsize : x.card ≤ 5 := (hV.1 x hmem).2
  have hcount : 5 ≤ (G.erase x).card := by
    rw [Finset.card_erase_of_mem hmem]
    exact Nat.sub_le_sub_right hD.1 1
  have hunion : x ∪ (G.erase x).biUnion id = G.biUnion id := by
    simpa only [Finset.biUnion_insert, id_eq] using
      congrArg (fun S : Finset (Finset (Fin 13)) => S.biUnion id) (Finset.insert_erase hmem)
  have hcover := Finset.card_union_le x ((G.erase x).biUnion id)
  rw [hunion, hD.2.2] at hcover
  have hsupport : 7 ≤ ((G.erase x).biUnion id).card := by omega
  have hbase : 117 ≤ ((G.erase x).biUnion id).card * 16 + (G.erase x).card := by omega
  have hlower : 2096013172967365812399 ≤ key (G.erase x) := by
    calc
      _ ≤ 117 * 2 ^ 64 := by decide
      _ ≤ (((G.erase x).biUnion id).card * 16 + (G.erase x).card) * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hbase
      _ ≤ key (G.erase x) := Nat.le_add_right _ _
  exact ((not_le_of_gt hu) hlower).elim
end
section
namespace SupportSeven
open Finset
abbrev Pt := Fin 13
abbrev Block := Finset Pt
abbrev Fam := Finset Block
def Linear (L : Fam) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
lemma Linear.mono {L K : Fam} (h : Linear L) (hs : K ⊆ L) : Linear K :=
  fun a ha b hb => h a (hs ha) b (hs hb)
lemma pair_budget {L : Fam} {Y : Block} {r : ℕ} (h : Linear L)
    (hm : ∀ a ∈ L, r ≤ (a ∩ Y).card) :
    L.card * r.choose 2 ≤ Y.card.choose 2 := by
  let P := fun a : Block => (a ∩ Y).powersetCard 2
  have hd : (L : Set Block).PairwiseDisjoint P := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hpa, hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp'
    have hs : p ⊆ a ∩ b := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp (hpa hx)).1, (mem_inter.mp (hpb hx)).1⟩
    have ht := card_le_card hs
    have hl := h a ha b hb hab
    omega
  have hs : L.biUnion P ⊆ Y.powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
    obtain ⟨hp', hn⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨fun _ hx => (mem_inter.mp (hp' hx)).2, hn⟩
  calc
    _ = ∑ _a ∈ L, r.choose 2 := by simp
    _ ≤ ∑ a ∈ L, (P a).card := by
      refine sum_le_sum fun a ha => ?_
      simpa only [P, card_powersetCard] using Nat.choose_le_choose 2 (hm a ha)
    _ = (L.biUnion P).card := (card_biUnion hd).symm
    _ ≤ (Y.powersetCard 2).card := card_le_card hs
    _ = _ := card_powersetCard _ _
lemma inside {L : Fam} {a : Block} (ha : a ∈ L) : a ⊆ L.biUnion id := by
  intro v hv
  exact mem_biUnion.mpr ⟨a, ha, hv⟩
lemma all_triples {L : Fam} (hl : Linear L) (hc : 5 ≤ L.card)
    (hs : (L.biUnion id).card = 7) (hm : ∀ a ∈ L, 3 ≤ a.card) :
    ∀ a ∈ L, a.card = 3 := by
  intro a ha
  let Y := L.biUnion id
  have hmin := hm a ha
  by_contra! hn
  have hb : (Y \ a).card ≤ 3 := by
    rw [card_sdiff_of_subset (inside ha)]
    omega
  have hcut : ∀ b ∈ L.erase a, 2 ≤ (b ∩ (Y \ a)).card := by
    intro b hb'
    obtain ⟨hne, hbL⟩ := mem_erase.mp hb'
    have heq : b ∩ (Y \ a) = b \ a := by
      ext x
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun z => ⟨z.1,z.2.2⟩, fun z => ⟨z.1,inside hbL z.1,z.2⟩⟩
    rw [heq]
    have hh := hl b hbL a ha hne
    have h3 := hm b hbL
    have hd := card_sdiff_add_card_inter b a
    omega
  have hp := (pair_budget (hl.mono (erase_subset a L)) hcut).trans (Nat.choose_le_choose 2 hb)
  rw [card_erase_of_mem ha] at hp
  norm_num [Nat.choose] at hp
  omega
lemma low_degree_unique {L : Fam} (hl : Linear L) (hc : 5 ≤ L.card)
    (hs : (L.biUnion id).card = 7) (hm : ∀ a ∈ L, 3 ≤ a.card)
    {u v : Pt} (hu : u ∈ L.biUnion id) (hv : v ∈ L.biUnion id)
    (hu' : (L.filter fun a => u ∈ a).card ≤ 1)
    (hv' : (L.filter fun a => v ∈ a).card ≤ 1) : u = v := by
  by_contra hne
  let R := (L.filter fun a => u ∈ a) ∪ (L.filter fun a => v ∈ a)
  have hR : R.card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add hu' hv')
  have hlarge : 2 < (L \ R).card := by
    have hin := card_le_card (inter_subset_right : L ∩ R ⊆ R)
    have hk := card_sdiff_add_card_inter L R
    omega
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp hlarge
  let W := L.biUnion id \ {u,v}
  have hsub : ∀ x ∈ L \ R, x ⊆ W := by
    intro x hx p hp
    obtain ⟨hxL,hxR⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨inside hxL hp, ?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hxR (mem_union.mpr (.inl (mem_filter.mpr ⟨hxL,hp⟩)))
    · exact hxR (mem_union.mpr (.inr (mem_filter.mpr ⟨hxL,hp⟩)))
  have hW : W.card = 5 := by
    have hf : ({u,v} : Block) ⊆ L.biUnion id := insert_subset hu (singleton_subset_iff.mpr hv)
    simp [W,card_sdiff_of_subset hf, hs, hne]
  have ht := card_le_card (union_subset (union_subset (hsub a ha) (hsub b hb)) (hsub c hc'))
  have ha' := (mem_sdiff.mp ha).1
  have hb' := (mem_sdiff.mp hb).1
  have hc'' := (mem_sdiff.mp hc').1
  have h1 := hl a ha' b hb' hab
  have h2 := hl a ha' c hc'' hac
  have h3 := hl b hb' c hc'' hbc
  have h4 := card_union_add_card_inter a b
  have h5 := card_union_add_card_inter (a ∪ b) c
  rw [union_inter_distrib_right] at h5
  have h6 := card_union_le (a ∩ c) (b ∩ c)
  have h7 := hm a ha'
  have h8 := hm b hb'
  have h9 := hm c hc''
  omega
end SupportSeven
namespace SupportSeven
open Finset
def inc (K : Fam) (v : Pt) : Fam := K.filter fun a => v ∈ a
def spare (L : Fam) (Y : Block) : Fam :=
  (Y.powersetCard 2).filter fun p => ∀ a ∈ L, ¬p ⊆ a
lemma spare_info {L : Fam} {Y p : Block} (hp : p ∈ spare L Y) :
    p ⊆ Y ∧ p.card = 2 ∧ ∀ a ∈ L, ¬p ⊆ a := by
  have h := mem_filter.mp hp
  exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,h.2⟩
lemma small_inter {a p : Block} (hp : p.card = 2) (hn : ¬ p ⊆ a) :
    (p ∩ a).card ≤ 1 := by
  by_contra! h
  have he : p ∩ a = p := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact hn (he ▸ (inter_subset_right : p ∩ a ⊆ a))
lemma completed_linear {L : Fam} (Y : Block) (h : Linear L) : Linear (L ∪ spare L Y) := by
  intro a ha b hb hab
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact h a ha b hb hab
  · rw [inter_comm]
    exact small_inter (spare_info hb).2.1 ((spare_info hb).2.2 a ha)
  · exact small_inter (spare_info ha).2.1 ((spare_info ha).2.2 b hb)
  · refine small_inter (spare_info ha).2.1 fun hs => hab (eq_of_subset_of_card_le hs ?_)
    rw [(spare_info hb).2.1,(spare_info ha).2.1]
lemma inc_subset {U V : Fam} (h : U ⊆ V) (v : Pt) : inc U v ⊆ inc V v :=
  filter_subset_filter _ h
lemma inc_correct {K : Fam} {v : Pt} {a : Block} (ha : a ∈ inc K v) : a ∈ K ∧ v ∈ a :=
  mem_filter.mp ha
lemma degree_budget {K L : Fam} {Y : Block} (h7 : Y.card = 7)
    (hl : Linear K) (hsub : L ⊆ K)
    (hK : ∀ a ∈ K, a ⊆ Y ∧ 2 ≤ a.card) (hL : ∀ a ∈ L, 3 ≤ a.card)
    {v : Pt} (hv : v ∈ Y) : (inc K v).card + (inc L v).card ≤ 6 := by
  let A := inc K v
  let B := inc L v
  have hdis : (A : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hne,hpa⟩ := mem_erase.mp hp
    have hpb := (mem_erase.mp hp').2
    obtain ⟨haK,hva⟩ := inc_correct ha
    obtain ⟨hbK,hvb⟩ := inc_correct hb
    have hs : ({p,v} : Block) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨hpa,hpb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hva,hvb⟩))
    have hle := (card_le_card hs).trans (hl a haK b hbK hab)
    simp [hne] at hle
  have hs : (A.biUnion fun a => a.erase v) ⊆ Y.erase v := by
    intro p hp
    obtain ⟨a,ha,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨hne,hpa⟩ := mem_erase.mp hp'
    exact mem_erase.mpr ⟨hne,(hK a (inc_correct ha).1).1 hpa⟩
  have hsum : B.card ≤ ∑ a ∈ A, (a.card-2) := by
    calc
      _ = ∑ _a ∈ B, (1 : ℕ) := by simp [B]
      _ ≤ ∑ a ∈ B, (a.card-2) :=
        sum_le_sum fun a ha => Nat.le_sub_of_add_le (hL a (inc_correct ha).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inc_subset hsub v) (by intros; omega)
  calc
    _ ≤ A.card + ∑ a ∈ A, (a.card-2) := Nat.add_le_add_left hsum _
    _ = ∑ a ∈ A, (1+(a.card-2)) := by simp [sum_add_distrib]
    _ = ∑ a ∈ A, (a.erase v).card := by
      refine sum_congr rfl fun a ha => ?_
      rw [card_erase_of_mem (inc_correct ha).2]
      have h2 := (hK a (inc_correct ha).1).2
      omega
    _ = (A.biUnion fun a => a.erase v).card := (card_biUnion hdis).symm
    _ ≤ (Y.erase v).card := card_le_card hs
    _ = 6 := by rw [card_erase_of_mem hv,h7]
def Good (K : Fam) (c : Block → Fin 7) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b
def Seven (K : Fam) : Prop := ∃ c, Good K c
lemma add_one {K : Fam} {a : Block} (h : Seven K)
    (hnb : (K.filter (fun b => (a ∩ b).Nonempty)).card ≤ 6) : Seven (insert a K) := by
  by_cases ha : a ∈ K
  · rwa [insert_eq_of_mem ha]
  obtain ⟨c,hc⟩ := h
  let N := K.filter (fun b => (a ∩ b).Nonempty)
  have ht : (N.image c).card < (univ : Finset (Fin 7)).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_image_le.trans hnb)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card ht
  have avoid : ∀ b ∈ K, (a ∩ b).Nonempty → i ≠ c b := by
    intro b hb hn hEq
    exact hi (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hn⟩,hEq.symm⟩)
  refine ⟨fun b => if b=a then i else c b, ?_⟩
  intro b hb d hd hne hbd
  rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hd with he|hd
  · exact (hne he.symm).elim
  · simpa [hne.symm] using avoid d hd hbd
  · subst d
    rw [inter_comm] at hbd
    simpa [hne] using (avoid b hb hbd).symm
  · have hb' : b ≠ a := by rintro rfl; contradiction
    have hd' : d ≠ a := by rintro rfl; contradiction
    simpa only [if_neg hb',if_neg hd'] using hc b hb d hd hne hbd
lemma add_pairs {K P : Fam} (h : Seven K)
    (hnb : ∀ a ∈ P, ((K ∪ P.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 6) :
    Seven (K ∪ P) := by
  induction P using Finset.induction_on with
  | empty => simpa using h
  | @insert a P ha ih =>
    have hk : Seven (K ∪ P) := by
      apply ih
      intro b hb
      apply le_trans _ (hnb b (mem_insert_of_mem hb))
      exact card_le_card (filter_subset_filter _ (union_subset_union_right
        (erase_subset_erase b (subset_insert a P))))
    have ha' := hnb a (mem_insert_self _ _)
    rw [erase_insert ha] at ha'
    rw [union_insert]
    exact add_one hk ha'
end SupportSeven
namespace SupportSeven
open Finset
lemma neighbor_pairs {K : Fam} {u v : Pt}
    (h : (inc K u).card + (inc K v).card ≤ 6) :
    (K.filter (fun a => (({u,v} : Block) ∩ a).Nonempty)).card ≤ 6 := by
  refine (card_le_card ?_).trans ((card_union_le (inc K u) (inc K v)).trans h)
  intro a ha
  obtain ⟨ha', p, hp⟩ := mem_filter.mp ha
  obtain ⟨hp', hpa⟩ := mem_inter.mp hp
  simp only [mem_insert,mem_singleton] at hp'
  rcases hp' with rfl|rfl
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha',hpa⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha',hpa⟩))
lemma inc_drop {K S : Fam} {a : Block} {v : Pt}
    (h : S ⊆ K) (ha : a ∈ K) (hna : a ∉ S) (hv : v ∈ a) :
    (inc S v).card + 1 ≤ (inc K v).card := by
  have hh : insert a (inc S v) ⊆ inc K v :=
    insert_subset (mem_filter.mpr ⟨ha,hv⟩) (inc_subset h v)
  have hn : a ∉ inc S v := fun q => hna (inc_correct q).1
  simpa only [card_insert_of_notMem hn] using card_le_card hh
lemma seven_of_small {L : Fam} (h : L.card ≤ 7) : Seven L := by
  induction L using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Good]⟩
  | @insert a L ha ih =>
    rw [card_insert_of_notMem ha] at h
    exact add_one (ih (by omega)) ((card_filter_le _ _).trans (by omega))
lemma choose_exception {L : Fam} {Y : Block} (hY : L.biUnion id = Y)
    (h7 : Y.card = 7) (hl : Linear L) (hc : 5 ≤ L.card)
    (hm : ∀ a ∈ L, 3 ≤ a.card) :
    ∃ y0 ∈ Y, ∀ y ∈ Y, y ≠ y0 → 2 ≤ (inc L y).card := by
  subst Y
  by_cases he : ∃ y ∈ L.biUnion id, (inc L y).card ≤ 1
  · obtain ⟨y0,h0,h0'⟩ := he
    refine ⟨y0,h0,fun y hy hne => ?_⟩
    by_contra! hn
    exact hne (low_degree_unique hl hc h7 hm hy h0 (Nat.le_of_lt_succ hn) h0')
  · obtain ⟨y0,h0⟩ := card_pos.mp (show 0 < (L.biUnion id).card by omega)
    refine ⟨y0,h0,fun y hy _ => ?_⟩
    exact Nat.lt_of_not_ge (fun hh => he ⟨y,hy,hh⟩)
lemma pair_order {p : Block} {u : Pt} (hu : u ∈ p) (hc : p.card = 2) :
    ∃ v, v ≠ u ∧ p = {u,v} := by
  obtain ⟨v,w,hne,rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ⟨w,hne.symm,rfl⟩
  · exact ⟨v,hne,pair_comm _ _⟩
lemma seven_internal {L : Fam} {Y : Block} {y0 : Pt}
    (h7 : Y.card = 7) (hY : L.biUnion id = Y) (hl : Linear L)
    (hm : ∀ a ∈ L, 3 ≤ a.card)
    (h0 : y0 ∈ Y) (he : ∀ y ∈ Y, y ≠ y0 → 2 ≤ (inc L y).card) :
    let K := L ∪ spare L Y
    Seven K ∧ (inc K y0).card ≤ 5 ∧
      ∀ y ∈ Y, y ≠ y0 → (inc K y).card ≤ 4 := by
  intro K
  have hinside : ∀ a ∈ L, a ⊆ Y := by
    rw [← hY]
    exact fun _ ha => inside ha
  have hK : ∀ a ∈ K, a ⊆ Y ∧ 2 ≤ a.card := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact ⟨hinside a h, le_trans (by decide : 2 ≤ 3) (hm a h)⟩
    · exact ⟨(spare_info h).1,(spare_info h).2.1.ge⟩
  have hdeg : ∀ y ∈ Y, (inc K y).card + (inc L y).card ≤ 6 :=
    fun y hy => degree_budget h7 (completed_linear Y hl) subset_union_left hK hm hy
  have hb : (inc K y0).card ≤ 5 := by
    have hy := h0
    rw [← hY] at hy
    obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hy
    have ht := card_pos.mpr (show (inc L y0).Nonempty from ⟨a,mem_filter.mpr ⟨ha,hya⟩⟩)
    have hu := hdeg y0 h0
    omega
  have hb' : ∀ y ∈ Y, y ≠ y0 → (inc K y).card ≤ 4 := by
    intro y hy hne
    have hu := hdeg y hy
    have ht := he y hy hne
    omega
  refine ⟨?_,hb,hb'⟩
  have hbudget := pair_budget (Y:=Y) (r:=3) hl (by
    intro a ha
    rw [inter_eq_left.mpr (hinside a ha)]
    exact hm a ha)
  rw [h7] at hbudget
  norm_num [Nat.choose] at hbudget
  have hbase := seven_of_small (L:=L) (by omega)
  let P := (spare L Y).filter fun p => y0 ∈ p
  let Q := (spare L Y).filter fun p => y0 ∉ p
  have hfirst : Seven (L ∪ P) := by
    apply add_pairs hbase
    intro p hp
    obtain ⟨hp',hy⟩ := mem_filter.mp hp
    obtain ⟨v,hv,rfl⟩ := pair_order hy (spare_info hp').2.1
    let a : Block := {y0,v}
    let S := L ∪ P.erase a
    have hv' : v ∈ a := by simp [a]
    have hsub : S ⊆ K := union_subset_union_right ((erase_subset _ _).trans (filter_subset _ _))
    have ha : a ∈ K := mem_union.mpr (.inr hp')
    have han : a ∉ S := by
      intro hh
      rcases mem_union.mp hh with h|h
      · exact (spare_info hp').2.2 a h Subset.rfl
      · exact (notMem_erase _ _) h
    have hvY := (hK a ha).1 hv'
    have hres : inc S v ⊆ inc L v := by
      intro b hbS
      obtain ⟨hbS',hvb⟩ := inc_correct hbS
      rcases mem_union.mp hbS' with h|h
      · exact mem_filter.mpr ⟨h,hvb⟩
      · obtain ⟨hne,hbP⟩ := mem_erase.mp h
        obtain ⟨hs,hy'⟩ := mem_filter.mp hbP
        have hs' : a ⊆ b := insert_subset hy' (singleton_subset_iff.mpr hvb)
        exact (hne (eq_of_subset_of_card_le hs' (by
          rw [(spare_info hs).2.1]
          exact (spare_info hp').2.1.ge)).symm).elim
    apply neighbor_pairs
    have hdrop1 := inc_drop hsub ha han (show y0 ∈ a by simp [a])
    have hdrop2 := inc_drop hsub ha han hv'
    have ht := card_le_card hres
    have hd := hdeg v hvY
    change (inc S y0).card + (inc S v).card ≤ 6
    omega
  have hcover : L ∪ P ∪ Q = K := by
    ext b
    simp only [K,P,Q,mem_union,mem_filter]
    tauto
  rw [← hcover]
  apply add_pairs hfirst
  intro p hp
  obtain ⟨hp',hy⟩ := mem_filter.mp hp
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp (spare_info hp').2.1
  let a : Block := {u,v}
  let S := (L ∪ P) ∪ Q.erase a
  have hsub : S ⊆ K := hcover ▸ (union_subset_union_right (erase_subset a Q) :
    S ⊆ L ∪ P ∪ Q)
  have ha : a ∈ K := mem_union.mpr (.inr hp')
  have han : a ∉ S := by
    intro hh
    rcases mem_union.mp hh with h|h
    · rcases mem_union.mp h with h'|h'
      · exact (spare_info hp').2.2 a h' Subset.rfl
      · exact hy (mem_filter.mp h').2
    · exact (notMem_erase _ _) h
  have h3 : ∀ y ∈ a, (inc S y).card ≤ 3 := by
    intro y hya
    have hne' : y ≠ y0 := fun e => hy (e ▸ hya)
    have hu := hb' y ((hK a ha).1 hya) hne'
    have hh := inc_drop hsub ha han hya
    omega
  exact neighbor_pairs (Nat.add_le_add (h3 u (by simp [a])) (h3 v (by simp [a])))
end SupportSeven
namespace SupportSeven
open Finset
def star (X : Block) (z : Pt) : Fam := X.image fun x => {x,z}
def bridge (X : Block) (β : Pt → Pt) : Fam := X.image fun x => {x,β x}
def red (K : Fam) (X : Block) (z : Pt) (β : Pt → Pt) : Fam :=
  (insert X (insert {z,β z} K) ∪ star X z) ∪ bridge X β
lemma choose_partner {X Y : Block} {y0 z : Pt} (hx : X.card = 5) (hy : Y.card = 7)
    (hz : z ∉ X) (h0 : y0 ∈ Y) :
    ∃ β : Pt → Pt, β z = y0 ∧ (∀ x ∈ insert z X, β x ∈ Y) ∧
      Set.InjOn β (↑(insert z X) : Set Pt) := by
  have hc : Fintype.card X ≤ Fintype.card (Y.erase y0) := by
    simp only [Fintype.card_coe,card_erase_of_mem h0,hx,hy]
    decide
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let β : Pt → Pt := fun p => if h : p ∈ X then f ⟨p,h⟩ else y0
  have hbz : β z = y0 := by simp [β,hz]
  have hb : ∀ p ∈ X, β p ≠ y0 ∧ β p ∈ Y := by
    intro p hp
    simpa only [β,dif_pos hp] using mem_erase.mp (f ⟨p,hp⟩).2
  refine ⟨β,hbz,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · rwa [hbz]
    · exact (hb p h).2
  · intro p hp q hq heq
    rcases mem_insert.mp hp with hp|hp <;> rcases mem_insert.mp hq with hq|hq
    · exact hp.trans hq.symm
    · rw [hp,hbz] at heq
      exact ((hb q hq).1 heq.symm).elim
    · rw [hq,hbz] at heq
      exact ((hb p hp).1 heq).elim
    · simp only [β,dif_pos hp,dif_pos hq] at heq
      exact congrArg Subtype.val (f.injective (Subtype.ext heq))
lemma red_coloring {K : Fam} {X Y : Block} {z : Pt} {β : Pt → Pt}
    (hX : X.card = 5) (hxy : Disjoint X Y) (hzX : z ∉ X) (hzY : z ∉ Y)
    (hK : ∀ a ∈ K, a ⊆ Y) (hb : ∀ x ∈ insert z X, β x ∈ Y)
    (hi : Set.InjOn β (↑(insert z X) : Set Pt))
    (hc : Seven K) (h0 : (inc K (β z)).card ≤ 5)
    (h4 : ∀ y ∈ Y, y ≠ β z → (inc K y).card ≤ 4) :
    Seven (red K X z β) := by
  have hnot : ∀ x ∈ X, x ∉ Y := fun x hx hy => Finset.disjoint_left.mp hxy hx hy
  have hyz := hb z (mem_insert_self _ _)
  have hinc : inc K z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hzY (hK a (inc_correct ha).1 (inc_correct ha).2)
  have h1 : Seven (insert {z,β z} K) :=
    add_one hc (neighbor_pairs (by rw [hinc,card_empty,zero_add]; omega))
  have hd : ∀ a ∈ insert {z,β z} K, ∀ v ∈ a, v ∉ X := by
    intro a ha v hv hx
    rcases mem_insert.mp ha with rfl|ha
    · simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|hv
      · exact hzX hx
      · exact hnot v hx (hv.symm ▸ hyz)
    · exact hnot v hx (hK a ha hv)
  let B := insert X (insert {z,β z} K)
  have h2 : Seven B := by
    apply add_one h1
    have he : ((insert {z,β z} K).filter fun a => (X ∩ a).Nonempty) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha',p,hp⟩ := mem_filter.mp ha
      exact hd a ha' p (mem_inter.mp hp).2 (mem_inter.mp hp).1
    rw [he]
    simp
  have h3 : Seven (B ∪ star X z) := by
    apply add_pairs h2
    intro a ha
    have hs : (star X z).card ≤ 5 := card_image_le.trans hX.le
    have he := card_erase_of_mem ha
    have hsub : ((B ∪ (star X z).erase a).filter fun b => (a ∩ b).Nonempty) ⊆
        insert X (insert {z,β z} ((star X z).erase a)) := by
      intro b hb'
      obtain ⟨hb'',p,hp⟩ := mem_filter.mp hb'
      rcases mem_union.mp hb'' with h|h
      · rcases mem_insert.mp h with h|h
        · exact mem_insert.mpr (.inl h)
        rcases mem_insert.mp h with h|h
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl h)))
        have hpY := hK b h (mem_inter.mp hp).2
        have hpa := (mem_inter.mp hp).1
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        simp only [mem_insert,mem_singleton] at hpa
        rcases hpa with rfl|rfl
        · exact (hnot _ hx hpY).elim
        · exact (hzY hpY).elim
      · exact mem_insert_of_mem (mem_insert_of_mem h)
    have hh := card_insert_le X (insert ({z,β z} : Block) ((star X z).erase a))
    have hh' := card_insert_le ({z,β z} : Block) ((star X z).erase a)
    exact (card_le_card hsub).trans (by omega)
  unfold red
  apply add_pairs h3
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  let S := (B ∪ star X z) ∪ (bridge X β).erase {x,β x}
  have hx' : x ∈ insert z X := mem_insert_of_mem hx
  have hy := hb x hx'
  have hyX : β x ∉ X := fun h => hnot _ h hy
  have hyz' : β x ≠ z := by rintro he; exact hzY (he ▸ hy)
  have hneq : β x ≠ β z := fun e => hzX ((hi hx' (mem_insert_self _ _) e) ▸ hx)
  have hs1 : inc S x ⊆ ({X,{x,z}} : Fam) := by
    intro b h
    obtain ⟨hbS,hxb⟩ := inc_correct h
    rcases mem_union.mp hbS with hbS|hbS
    · rcases mem_union.mp hbS with hbS|hbS
      · rcases mem_insert.mp hbS with rfl|hbS
        · exact mem_insert_self _ _
        · exact (hd _ hbS _ hxb hx).elim
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hbS
        simp only [mem_insert,mem_singleton] at hxb
        rcases hxb with rfl|rfl
        · simp
        · exact (hzX hx).elim
    · obtain ⟨hne,hb'⟩ := mem_erase.mp hbS
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb'
      simp only [mem_insert,mem_singleton] at hxb
      rcases hxb with rfl|hxb
      · exact (hne rfl).elim
      · exact (hnot x hx (hxb.symm ▸ hb u (mem_insert_of_mem hu))).elim
  have hs2 : inc S (β x) ⊆ inc K (β x) := by
    intro b h
    obtain ⟨hbS,hyb⟩ := inc_correct h
    rcases mem_union.mp hbS with hbS|hbS
    · rcases mem_union.mp hbS with hbS|hbS
      · rcases mem_insert.mp hbS with rfl|hbS
        · exact (hyX hyb).elim
        rcases mem_insert.mp hbS with rfl|hbS
        · simp only [mem_insert,mem_singleton] at hyb
          exact (hyb.elim hyz' hneq).elim
        · exact mem_filter.mpr ⟨hbS,hyb⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hbS
        simp only [mem_insert,mem_singleton] at hyb
        exact (hyb.elim (fun e => hyX (e.symm ▸ hu)) hyz').elim
    · obtain ⟨hne,hb'⟩ := mem_erase.mp hbS
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb'
      simp only [mem_insert,mem_singleton] at hyb
      rcases hyb with he|he
      · exact (hyX (he.symm ▸ hu)).elim
      · have he' := hi hx' (mem_insert_of_mem hu) he
        subst u
        exact (hne rfl).elim
  exact neighbor_pairs (Nat.add_le_add ((card_le_card hs1).trans card_le_two)
    ((card_le_card hs2).trans (h4 (β x) hy hneq)))
end SupportSeven
namespace SupportSeven
open Finset
def edge (e : Pt × Pt) : Block := {e.1, e.2}
def remPairs (W Y : Block) (β : Pt → Pt) : Finset (Pt × Pt) :=
  (W ×ˢ Y).filter fun e => β e.1 ≠ e.2
def blue (W Y : Block) (β : Pt → Pt) : Fam := (remPairs W Y β).image edge
lemma blue_coloring {W Y : Block} {β : Pt → Pt}
    (hW : W.card = 6) (hY : Y.card = 7) (hdis : Disjoint W Y)
    (hβ : ∀ x ∈ W, β x ∈ Y) :
    ∃ c : Block → Fin 6, ∀ a ∈ blue W Y β, ∀ b ∈ blue W Y β,
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  let E := remPairs W Y β
  have info : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ Y ∧ β e.1 ≠ e.2 := by
    intro e he
    obtain ⟨he',hne⟩ := mem_filter.mp he
    exact ⟨(mem_product.mp he').1,(mem_product.mp he').2,hne⟩
  have hl : ∀ x : Pt, (E.filter fun e => e.1 = x).card ≤ 6 := by
    intro x
    by_cases hx : x ∈ W
    · have hs : (E.filter fun e => e.1 = x) ⊆ (Y.erase (β x)).image (fun y => (x,y)) := by
        rintro ⟨u,v⟩ h
        obtain ⟨he,hux⟩ := mem_filter.mp h
        change u = x at hux
        subst u
        obtain ⟨_,hv,hn⟩ := info (x,v) he
        exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hn.symm,hv⟩,rfl⟩
      exact (card_le_card hs).trans (card_image_le.trans (by
        rw [card_erase_of_mem (hβ x hx),hY]))
    · have hn : (E.filter fun e => e.1 = x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he',rfl⟩ := mem_filter.mp he
        exact hx (info e he').1
      simp [hn]
  have hr : ∀ y : Pt, (E.filter fun e => e.2 = y).card ≤ 6 := by
    intro y
    have hs : (E.filter fun e => e.2 = y) ⊆ W.image (fun x => (x,y)) := by
      rintro ⟨u,v⟩ h
      obtain ⟨he,hvy⟩ := mem_filter.mp h
      change v = y at hvy
      subst v
      exact mem_image.mpr ⟨u,(info (u,y) he).1,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans hW.le)
  obtain ⟨c,hleft,hright⟩ := E19NearBlock.bipartite_edge_coloring E 6 hl hr
  have pick : ∀ a ∈ blue W Y β, ∃ e : E, edge e.1 = a := by
    intro a ha
    obtain ⟨e,he,he'⟩ := mem_image.mp ha
    exact ⟨⟨e,he⟩,he'⟩
  let f : Block → Fin 6 := fun a =>
    if ha : a ∈ blue W Y β then c (pick a ha).choose else 0
  refine ⟨f, ?_⟩
  intro a ha b hb hab hin
  let e := (pick a ha).choose
  let d := (pick b hb).choose
  have he : edge e.1 = a := (pick a ha).choose_spec
  have hd : edge d.1 = b := (pick b hb).choose_spec
  have hne : e ≠ d := by
    intro hh
    exact hab (he.symm.trans (hh ▸ hd))
  have he' := info _ e.2
  have hd' := info _ d.2
  simp only [f,dif_pos ha,dif_pos hb]
  rw [← he, ← hd] at hin
  obtain ⟨p,hp⟩ := hin
  simp only [edge,mem_inter,mem_insert,mem_singleton] at hp
  rcases hp with ⟨hp|hp,hq|hq⟩
  · exact hleft e d hne (hp.symm.trans hq)
  · exact (Finset.disjoint_left.mp hdis he'.1 (hp.symm.trans hq ▸ hd'.2.1)).elim
  · exact (Finset.disjoint_left.mp hdis hd'.1 (hq.symm.trans hp ▸ he'.2.1)).elim
  · exact hright e d hne (hp.symm.trans hq)
lemma combine {G R B : Fam} (h : G ⊆ R ∪ B) (hr : Seven R)
    (hb : ∃ c : Block → Fin 6, ∀ a ∈ B, ∀ b ∈ B,
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ c : Block → Fin 13, ∀ a b : Block, a ∈ G → b ∈ G →
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  obtain ⟨r,hR⟩ := hr
  obtain ⟨s,hB⟩ := hb
  let g (a : Block) : Fin 13 := if a ∈ R then ⟨(r a).val,by omega⟩ else ⟨7+(s a).val,by omega⟩
  refine ⟨g,?_⟩
  intro a b ha hb' hne hint
  by_cases har : a ∈ R <;> by_cases hbr : b ∈ R
  · have hh := hR a har b hbr hne hint
    simp only [g,if_pos har,if_pos hbr]
    intro hEq
    have he := congrArg Fin.val hEq
    exact hh (Fin.ext he)
  · simp only [g,if_pos har,if_neg hbr]
    intro hEq
    have he : (r a).val = 7 + (s b).val := congrArg Fin.val hEq
    omega
  · simp only [g,if_neg har,if_pos hbr]
    intro hEq
    have he : 7 + (s a).val = (r b).val := congrArg Fin.val hEq
    omega
  · have hh := hB a ((mem_union.mp (h ha)).resolve_left har)
        b ((mem_union.mp (h hb')).resolve_left hbr) hne hint
    simp only [g,if_neg har,if_neg hbr]
    intro hEq
    have he : 7 + (s a).val = 7 + (s b).val := congrArg Fin.val hEq
    exact hh (Fin.ext (Nat.add_left_cancel he))
end SupportSeven
namespace SupportSeven
open Finset
lemma covers {L : Fam} {X Y : Block} {z : Pt} (β : Pt → Pt) (hX : X.card = 5)
    (hY : Y.card = 7) (hzX : z ∉ X) (hd : Disjoint (insert z X) Y) :
    insert X L ∪ spare (insert X L) univ ⊆
      red (L ∪ spare L Y) X z β ∪ blue (insert z X) Y β := by
  let K := L ∪ spare L Y
  let R := red K X z β
  let W := insert z X
  let B := blue W Y β
  have hAll : W ∪ Y = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd,card_insert_of_notMem hzX,hX,hY]
    rfl
  have part : ∀ i, i ∈ W ∨ i ∈ Y := by
    intro i
    exact mem_union.mp (by rw [hAll]; exact mem_univ i)
  have hin : insert X (insert {z,β z} K) ⊆ R := subset_union_left.trans subset_union_left
  have hK : K ⊆ R ∪ B := (subset_insert _ _).trans
    ((subset_insert _ _).trans (hin.trans subset_union_left))
  have hstar : star X z ⊆ R ∪ B :=
    (show star X z ⊆ R from subset_union_right.trans subset_union_left).trans subset_union_left
  have cross : ∀ u ∈ W, ∀ v ∈ Y, ({u,v} : Block) ∈ R ∪ B := by
    intro u hu v hv
    by_cases he : β u = v
    · subst v
      rcases mem_insert.mp hu with rfl|hu
      · exact mem_union.mpr (.inl (hin (mem_insert_of_mem (mem_insert_self _ _))))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨u,hu,rfl⟩))))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨(u,v),
        mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,he⟩,rfl⟩))
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · rcases mem_insert.mp ha with rfl|ha
    · exact mem_union.mpr (.inl (hin (mem_insert_self _ _)))
    · exact hK (mem_union.mpr (.inl ha))
  obtain ⟨_,h2,hfree⟩ := spare_info ha
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp h2
  rcases part u with hu|hu <;> rcases part v with hv|hv
  · rcases mem_insert.mp hu with hu|hu <;> rcases mem_insert.mp hv with hv|hv
    · exact (hne (hu.trans hv.symm)).elim
    · rw [hu,pair_comm]
      exact hstar (mem_image.mpr ⟨v,hv,rfl⟩)
    · rw [hv]
      exact hstar (mem_image.mpr ⟨u,hu,rfl⟩)
    · exact (hfree X (mem_insert_self _ _)
        (insert_subset hu (singleton_subset_iff.mpr hv))).elim
  · exact cross u hu v hv
  · rw [pair_comm]
    exact cross v hv u hu
  · exact hK (mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset hu (singleton_subset_iff.mpr hv),h2⟩,
        fun a ha' => hfree a (mem_insert_of_mem ha')⟩)))
lemma color_all {L : Fam} {X Y : Block} (hY : L.biUnion id = Y)
    (hx : X.card = 5) (hy : Y.card = 7) (hxy : Disjoint X Y) (hlin : Linear L)
    (hc : 5 ≤ L.card) (h3 : ∀ a ∈ L, 3 ≤ a.card) :
    ∃ c : Block → Fin 13, ∀ a b : Block, a ∈ insert X L ∪ spare (insert X L) univ →
      b ∈ insert X L ∪ spare (insert X L) univ →
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  have hlt : (X ∪ Y).card < (univ : Block).card := by
    rw [card_union_of_disjoint hxy,hx,hy,card_univ,Fintype.card_fin]
    decide
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hzX : z ∉ X := fun h => hz (mem_union.mpr (.inl h))
  have hzY : z ∉ Y := fun h => hz (mem_union.mpr (.inr h))
  have hd : Disjoint (insert z X) Y := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rcases mem_insert.mp hu with hu|hu
    · exact hzY (hu ▸ hv)
    · exact Finset.disjoint_left.mp hxy hu hv
  obtain ⟨y0,h0,he⟩ := choose_exception hY hy hlin hc h3
  obtain ⟨β,hbz,hb,hi⟩ := choose_partner hx hy hzX h0
  obtain ⟨hk,hk0,hk4⟩ := seven_internal hy hY hlin h3 h0 he
  have hin : ∀ a ∈ L ∪ spare L Y, a ⊆ Y := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact hY ▸ inside ha
    · exact (spare_info ha).1
  have hw : (insert z X).card = 6 := by rw [card_insert_of_notMem hzX,hx]
  apply combine (covers (L:=L) β hx hy hzX hd)
  · apply red_coloring hx hxy hzX hzY hin hb hi hk
    · rwa [hbz]
    · rwa [hbz]
  · exact blue_coloring hw hy hd hb
end SupportSeven
open SupportSeven in
theorem sub_H2 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H2
  intro key q M V D
  let eligible : Fam → Prop := fun G => V G ∧ D G ∧
    ∃ x ∈ G, key (G.erase x) < 2328903525519295347110
  let T : Finset Fam := Finset.univ.filter eligible
  refine ⟨T, ?_, ?_, ?_⟩
  · intro G hG
    have he : eligible G := (Finset.mem_filter.mp hG).2
    exact ⟨he.1,he.2.1⟩
  · intro G hG
    have he : eligible G := (Finset.mem_filter.mp hG).2
    obtain ⟨hV,hD,x,hx,hu⟩ := he
    let L := G.erase x
    let Y := L.biUnion id
    have hn : 5 ≤ L.card := by
      dsimp [L]
      rw [Finset.card_erase_of_mem hx]
      exact Nat.sub_le_sub_right hD.1 1
    have hmax : x.card ≤ 5 := (hV.1 x hx).2
    have hin : x ∪ Y = G.biUnion id := by
      simpa only [Y,L,Finset.biUnion_insert,id_eq] using
        congrArg (fun S : Fam => S.biUnion id) (Finset.insert_erase hx)
    have hc : (x ∪ Y).card = 12 := by rw [hin]; exact hD.2.2
    have hcount := Finset.card_union_add_card_inter x Y
    have hlo : (Y.card * 16 + L.card) * 2 ^ 64 ≤ key (G.erase x) :=
      Nat.le_add_right _ _
    have hlt : Y.card * 16 + L.card < 127 := by
      by_contra! h
      exact ((not_le_of_gt hu) (le_trans (by decide : 2328903525519295347110 ≤ 127 * 2 ^ 64)
        ((Nat.mul_le_mul_right _ h).trans hlo)))
    have hY : Y.card = 7 := by omega
    have hX : x.card = 5 := by omega
    have hdis : Disjoint x Y :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hlin : Linear G := hV.2.1
    have hle : L ⊆ G := Finset.erase_subset x G
    have ht : ∀ a ∈ L, 3 ≤ a.card := fun a ha => (hV.1 a (hle ha)).1
    have ht' := all_triples (hlin.mono hle) hn hY ht
    have hc' := color_all (L:=L) rfl hX hY hdis (hlin.mono hle) hn (fun a ha => (ht' a ha).ge)
    have heq : insert x L = G := Finset.insert_erase hx
    rw [heq] at hc'
    exact hc'
  · rintro G hV hD ⟨x,hx,_,_,hu⟩
    have he : eligible G := ⟨hV,hD,x,hx.1,hu⟩
    refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G,he⟩, Equiv.refl _, ?_⟩
    have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
      funext A
      exact Finset.map_refl (s := A)
    rw [hid,Finset.image_id]
end
section
namespace E19Eight
open Finset
private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : Fin 13) : ℕ := 2 ^ i.val
private def choices (L : List ℕ) : List ℕ :=
  (List.range 256).filter fun a =>
    let r := (sel a).length
    3 ≤ r && r ≤ 5 && L.all (fun b => (sel (a &&& b)).length ≤ 1)
private def point (p : ℕ) (i : Fin 13) : Fin 13 :=
  if i.val < 8 then ⟨(p >>> (3 * i.val)) % 8, Nat.lt_trans
    (Nat.mod_lt _ (by decide : 0 < 8)) (by decide : 8 < 13)⟩ else i
private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0
private def related (L : List ℕ) (R : List (List ℕ)) (z : ℕ) : Bool :=
  let a := z % 256
  let j := (z >>> 8) % 256
  let p := z >>> 16
  let q := z >>> 40
  let T := (a :: L).map (move p)
  let K := R[j]?.getD []
  (verts.all fun i => point q (point p i) == i) &&
    j < R.length && (T.all fun x => K.contains x) && (K.all fun x => T.contains x)
private def grows (L : List ℕ) (R : List (List ℕ)) (Z : List ℕ) : Bool :=
  (Z.map (fun z => z % 256) == choices L) && Z.all (related L R)
private def pairs : List ℕ :=
  verts.flatMap fun i => (verts.filter (fun j => i ≠ j)).map (fun j => one i ||| one j)
private def lines (t : ℕ) (i : Fin 13) : List ℕ :=
  (List.range 6).map (fun j => (t >>> (13 * (6 * i.val + j))) % 8192)
private def seen (L : List ℕ) : ℕ :=
  L.foldr (fun a b => (1 <<< a) ||| b) 0
private def palette := verts.filter (fun i => i ≠ 12)
private def paints (L : List ℕ) (t : ℕ) : Bool :=
  let s := seen (palette.flatMap (lines t))
  (L.all fun a => s.testBit a) &&
    (pairs.all fun a => s.testBit a || (3840 :: L).any fun b => a &&& b == a) &&
    (verts.all fun i => (lines t i).all fun a =>
      (lines t i).all fun b => a == b || a &&& b == 0)
private def finishes (L T : List ℕ) : Bool := T.any (paints L)
private def audit (S : List (List ℕ)) (Z : List (List ℕ))
    (f : List ℕ → List ℕ → Bool) : Bool :=
  S.length == Z.length && (S.zip Z).all fun r => f r.1 r.2
private def smallSet : Finset (Fin 13) := univ.filter fun i => i.val < 8
private def paintable (F : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    B ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B
private theorem vmem (i : Fin 13) : i ∈ verts := by simp [verts]
private theorem emem {i : Fin 13} {a : ℕ} : i ∈ edge a ↔ a.testBit i.val = true := by
  simp [edge, sel, vmem]
private theorem ecard (a : ℕ) : (edge a).card = (sel a).length := by
  apply List.toFinset_card_of_nodup
  exact (List.nodup_finRange 13).filter _
private theorem einter (a b : ℕ) : edge (a &&& b) = edge a ∩ edge b := by
  ext i
  simp [emem]
private theorem eadd (a : ℕ) (j : Fin 13) : edge (one j ||| a) = insert j (edge a) := by
  ext i
  simp only [emem, one, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
  rw [eq_comm]
private theorem eempty : edge 0 = ∅ := by
  ext i
  simp [emem]
private theorem scode (A : Finset (Fin 13)) (ha : A ⊆ smallSet) :
    ∃ a < 256, edge a = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by decide, eempty⟩
  | @insert i A _ ih =>
    obtain ⟨a, ha', hA⟩ := ih (Finset.insert_subset_iff.mp ha).2
    have hi := (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ha).1).2
    refine ⟨one i ||| a, ?_, by rw [eadd, hA]⟩
    exact Nat.or_lt_two_pow (n := 8) (Nat.pow_lt_pow_right (by decide : 1 < 2) hi) ha'
private theorem pair_mem {A : Finset (Fin 13)} (h : A.card = 2) :
    ∃ a ∈ pairs, edge a = A := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
  refine ⟨one i ||| one j, List.mem_flatMap.mpr ⟨i, vmem i,
    List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨vmem j, by simpa using hij⟩, rfl⟩⟩, ?_⟩
  rw [eadd]
  have h1 : edge (one j) = {j} := by simpa [eempty] using eadd 0 j
  rw [h1]
private theorem smem {A : Finset (Fin 13)} {L : List ℕ} :
    A ∈ sys L ↔ ∃ a ∈ L, edge a = A := by simp [sys]
private theorem seen_iff (L : List ℕ) (a : ℕ) : (seen L).testBit a ↔ a ∈ L := by
  induction L with
  | nil => simp [seen]
  | cons x xs ih =>
    change ((1 <<< x) ||| seen xs).testBit a ↔ _
    rw [Nat.shiftLeft_eq, one_mul]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons]
    rw [eq_comm]
private theorem cover_of_paints (L : List ℕ) (t : ℕ) (ht : paints L t)
    (X : Finset (Fin 13)) (hx : edge 3840 ⊆ X) :
    paintable (insert X (sys L)) := by
  simp only [paints, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at ht
  let F := insert X (sys L)
  let D := F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
  have cov (A : Finset (Fin 13)) (ha : A ∈ D) :
      ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
    by_cases heq : A = X
    · exact ⟨12, Or.inl ⟨rfl, heq⟩⟩
    have aux (a : ℕ) (h : (seen (palette.flatMap (lines t))).testBit a) (he : edge a = A) :
        ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
      obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp ((seen_iff _ _).mp h)
      have hn : i ≠ 12 := of_decide_eq_true (List.mem_filter.mp hi).2
      exact ⟨i, Or.inr ⟨hn, smem.mpr ⟨a, hm, he⟩⟩⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨a, hL, he⟩ := smem.mp ((Finset.mem_insert.mp ha).resolve_left heq)
      exact aux a (ht.1.1 a hL) he
    obtain ⟨ha, hnot⟩ := Finset.mem_filter.mp ha
    obtain ⟨a, hp, he⟩ := pair_mem (Finset.mem_powersetCard.mp ha).2
    rcases ht.1.2 a hp with h | h
    · exact aux a h he
    obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    have hand : a &&& b = a := eq_of_beq h
    have hc := einter a b
    rw [hand, he] at hc
    have hsub : A ⊆ edge b :=
      fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge b from hc ▸ hh)).2
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hnot X (Finset.mem_insert_self _ _) (hsub.trans hx)).elim
    · exact (hnot (edge b) (Finset.mem_insert_of_mem
        (smem.mpr ⟨b, hb, rfl⟩)) hsub).elim
  classical
  choose c hc using cov
  refine ⟨fun A => if h : A ∈ D then c A h else 0, ?_⟩
  intro A B ha hb hne meet heq
  change A ∈ D at ha
  change B ∈ D at hb
  simp only [dif_pos ha, dif_pos hb] at heq
  have hb' := hc B hb
  rw [← heq] at hb'
  rcases hc A ha with ⟨h, hA⟩ | ⟨h, hA⟩
  · rcases hb' with ⟨_, hB⟩ | ⟨hn, _⟩
    · exact hne (hA.trans hB.symm)
    · exact hn h
  rcases hb' with ⟨he, _⟩ | ⟨_, hB⟩
  · exact h he
  obtain ⟨a, ha', rfl⟩ := smem.mp hA
  obtain ⟨b, hb'', rfl⟩ := smem.mp hB
  rcases ht.2 (c _ ha) (vmem _) a ha' b hb'' with h | h
  · exact hne (congrArg edge (eq_of_beq h))
  have h0 : a &&& b = 0 := eq_of_beq h
  rw [← einter, h0, eempty] at meet
  exact Finset.not_nonempty_empty meet
private theorem testmove (p a : ℕ) (i : Fin 13) :
    (move p a).testBit i.val ↔ ∃ j ∈ sel a, point p j = i := by
  unfold move
  generalize sel a = S
  induction S with
  | nil => simp
  | cons j S ih =>
    have hbit : (one (point p j)).testBit i.val = true ↔ point p j = i := by
      simp [one, Nat.testBit_two_pow, Fin.ext_iff]
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, hbit, List.mem_cons]
    constructor
    · rintro (h | ⟨k, hk, he⟩)
      · exact ⟨j, Or.inl rfl, h⟩
      · exact ⟨k, Or.inr hk, he⟩
    · rintro ⟨k, rfl | hk, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k, hk, he⟩
private theorem moved (p : ℕ) (e : Equiv.Perm (Fin 13)) (he : ∀ i, e i = point p i)
    (a : ℕ) : edge (move p a) = (edge a).map e.toEmbedding := by
  ext i
  rw [emem, testmove, Finset.mem_map]
  simp only [edge, List.mem_toFinset, Equiv.toEmbedding_apply, he]
private def represented (G : Finset (Finset (Fin 13))) (S : List (List ℕ)) : Prop :=
  ∃ L ∈ S, ∃ e : Equiv.Perm (Fin 13), (∀ i, 8 ≤ i.val → e i = i) ∧
    G.image (Finset.map e.toEmbedding) = sys L
private theorem cons_sys (a : ℕ) (L : List ℕ) : sys (a :: L) = insert (edge a) (sys L) := by
  simp [sys]
private theorem audit_sound {S Z : List (List ℕ)} {f : List ℕ → List ℕ → Bool}
    (h : audit S Z f) (L : List ℕ) (hl : L ∈ S) : ∃ z, f L z := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at h
  have he : S.length = Z.length := eq_of_beq h.1
  have hm : L ∈ (S.zip Z).map Prod.fst := by rw [List.map_fst_zip he.le]; exact hl
  obtain ⟨⟨_, z⟩, hz, rfl⟩ := List.mem_map.mp hm
  exact ⟨z, h.2 _ hz⟩
private theorem expands {S R Z : List (List ℕ)}
    (h : audit S Z (fun L => grows L R)) (L : List ℕ) (hl : L ∈ S)
    (a : ℕ) (ha : a ∈ choices L) : represented (sys (a :: L)) R := by
  obtain ⟨zs, hzs⟩ := audit_sound h L hl
  simp only [grows, Bool.and_eq_true, List.all_eq_true] at hzs
  rw [← eq_of_beq hzs.1] at ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  have hr := hzs.2 z hz
  let p := z >>> 16
  let q := z >>> 40
  let j := (z >>> 8) % 256
  let K := R[j]?.getD []
  let M := (z % 256 :: L).map (move p)
  simp only [related, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hr
  obtain ⟨⟨⟨hinv, hj⟩, hmk⟩, hkm⟩ := hr
  have hi : Function.LeftInverse (point q) (point p) := fun i => eq_of_beq (hinv i (vmem i))
  let e := Equiv.ofBijective (point p) (Finite.injective_iff_bijective.mp hi.injective)
  have hK : K ∈ R := by
    dsimp only [K, j]
    rw [List.getElem?_eq_getElem hj]
    exact List.getElem_mem _
  refine ⟨K, hK, e, ?_, ?_⟩
  · intro i hi
    change point p i = i
    exact if_neg (not_lt.mpr hi)
  have he : sys M = sys K := by
    ext A
    rw [smem, smem]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hmk b hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hkm b hb, h⟩⟩
  rw [← he]
  ext A
  rw [Finset.mem_image, smem]
  constructor
  · rintro ⟨B, hb, rfl⟩
    obtain ⟨b, hbm, rfl⟩ := smem.mp hb
    exact ⟨move p b, List.mem_map.mpr ⟨b, hbm, rfl⟩, moved p e (fun _ => rfl) b⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb
    exact ⟨edge c, smem.mpr ⟨c, hcm, rfl⟩, (moved p e (fun _ => rfl) c).symm⟩
private theorem ready {S Z : List (List ℕ)}
    (h : audit S Z finishes) (L : List ℕ) (hl : L ∈ S)
    (X : Finset (Fin 13)) (hx : edge 3840 ⊆ X) : paintable (insert X (sys L)) := by
  obtain ⟨ts, hts⟩ := audit_sound h L hl
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hts
  exact cover_of_paints L t ht X hx
private def regular (H : Finset (Finset (Fin 13))) : Prop :=
  (∀ A ∈ H, (3 ≤ A.card ∧ A.card ≤ 5) ∧ A ⊆ smallSet) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1
private def exhaustive (r : ℕ) (S : List (List ℕ)) : Prop :=
  ∀ H : Finset (Finset (Fin 13)), regular H → H.card = r → represented H S
private theorem maps_twice {F : Finset (Finset (Fin 13))} (e d : Equiv.Perm (Fin 13)) :
    F.image (Finset.map (e.trans d).toEmbedding) =
    (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun A _ => (Finset.map_map e.toEmbedding d.toEmbedding A).symm)
private theorem fixed_small (e : Equiv.Perm (Fin 13))
    (he : ∀ i, 8 ≤ i.val → e i = i) {A : Finset (Fin 13)} (hA : A ⊆ smallSet) :
    A.map e.toEmbedding ⊆ smallSet := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  have hj' := (Finset.mem_filter.mp (hA hj)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (e j).val < 8
  by_contra! h
  have h' : e j = j := e.injective (he _ h)
  rw [h'] at h
  exact (not_lt_of_ge h) hj'
private theorem initial : exhaustive 0 [[]] := by
  intro H _ hh
  refine ⟨[], by simp, Equiv.refl _, fun _ _ => rfl, ?_⟩
  simp [Finset.card_eq_zero.mp hh, sys]
private theorem advance {S R Z : List (List ℕ)} {r : ℕ} (prev : exhaustive r S)
    (test : audit S Z (fun L => grows L R)) : exhaustive (r+1) R := by
  intro H reg hc
  obtain ⟨X,hX⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hsub : H.erase X ⊆ H := Finset.erase_subset _ _
  have reg' : regular (H.erase X) :=
    ⟨fun A hA => reg.1 A (hsub hA),
      fun A hA B hB => reg.2 A (hsub hA) B (hsub hB)⟩
  obtain ⟨L, hL, e, he, hform⟩ := prev (H.erase X) reg' (by
    rw [Finset.card_erase_of_mem hX, hc, Nat.add_sub_cancel])
  obtain ⟨a, ha, hA⟩ := scode (X.map e.toEmbedding) (fixed_small e he (reg.1 X hX).2)
  have hsize : (sel a).length = X.card := by rw [← ecard, hA, Finset.card_map]
  have hel : a ∈ choices L := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ha, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by rw [hsize]; exact (reg.1 X hX).1, ?_⟩
    intro b hb
    have hB : edge b ∈ sys L := smem.mpr ⟨b, hb, rfl⟩
    rw [← hform] at hB
    obtain ⟨Y, hY, hY'⟩ := Finset.mem_image.mp hB
    rw [← ecard, einter, hA, ← hY', ← Finset.map_inter, Finset.card_map]
    exact reg.2 X hX Y (hsub hY) (Finset.mem_erase.mp hY).1.symm
  obtain ⟨K, hK, d, hd, hKd⟩ := expands test L hL a hel
  refine ⟨K, hK, e.trans d, ?_, ?_⟩
  · intro i hi
    simp only [Equiv.trans_apply, he i hi, hd i hi]
  rw [maps_twice]
  have ht : H.image (Finset.map e.toEmbedding) = sys (a :: L) := by
    rw [cons_sys, hA, ← hform, ← Finset.image_insert, Finset.insert_erase hX]
  rw [ht, hKd]
private theorem pullback {F : Finset (Finset (Fin 13))} (e : Equiv.Perm (Fin 13))
    (hp : paintable (F.image (Finset.map e.toEmbedding))) : paintable F := by
  let L := F.image (Finset.map e.toEmbedding)
  obtain ⟨c, hc⟩ := hp
  have hmem (A : Finset (Fin 13))
      (ha : A ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)) :
      A.map e.toEmbedding ∈ L ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ L, ¬ z ⊆ a) := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp ha).2⟩, ?_⟩)
    intro B hB hsub
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    exact hn b hb (Finset.map_subset_map.mp hsub)
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B ha hb hne hmeet
  refine hc _ _ (hmem A ha) (hmem B hb) (fun h => hne (Finset.map_injective _ h)) ?_
  rw [← Finset.map_inter]
  exact hmeet.map
private theorem place (U X : Finset (Fin 13))
    (hu : U.card = 8) (hun : (U ∪ X).card = 12) :
    ∃ e : Equiv.Perm (Fin 13), U.map e.toEmbedding = smallSet ∧
      (U ∪ X).map e.toEmbedding = univ.erase 12 := by
  have hs : smallSet.card = 8 := by decide
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq U smallSet (hu.trans hs.symm)
  have hh : (U ∪ X).card < (Finset.univ : Finset (Fin 13)).card := by simp [hun]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  let p := e.trans (Equiv.swap (e y) 12)
  have hpy : p y = 12 := Equiv.swap_apply_left _ _
  refine ⟨p, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hu, hs])
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    have hv' : e v ∈ smallSet := he ▸ Finset.mem_map_of_mem e.toEmbedding hv
    have hne : e v ≠ e y := fun h => hy (Finset.mem_union_left _ ((e.injective h) ▸ hv))
    have h12 : e v ≠ 12 := fun h => (show (12 : Fin 13) ∉ smallSet by decide) (h ▸ hv')
    change Equiv.swap (e y) 12 (e v) ∈ smallSet
    rw [Equiv.swap_apply_of_ne_of_ne hne h12]
    exact hv'
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hun]; decide)
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    exact hy ((p.injective (h.trans hpy.symm)) ▸ hv)
private theorem solve_family {r : ℕ} {S Z : List (List ℕ)} (hrep : exhaustive r S)
    (hcol : audit S Z finishes) (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13))
    (hv : ∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5)
    (hl : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hc : H.card = r) (hu : (H.biUnion id).card = 8)
    (hun : (H.biUnion id ∪ X).card = 12) : paintable (insert X H) := by
  obtain ⟨e, he, he'⟩ := place (H.biUnion id) X hu hun
  let G := H.image (Finset.map e.toEmbedding)
  have hG : regular G := by
    constructor
    · intro A ha
      obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.card_map]
      refine ⟨hv a h, ?_⟩
      rw [← he]
      exact Finset.map_subset_map.mpr (fun i hi => Finset.mem_biUnion.mpr ⟨a, h, hi⟩)
    · intro A ha B hb hne
      obtain ⟨a, hma, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hmb, rfl⟩ := Finset.mem_image.mp hb
      rw [← Finset.map_inter, Finset.card_map]
      exact hl a hma b hmb (fun h => hne (congrArg (Finset.map e.toEmbedding) h))
  have hcg : G.card = r := (Finset.card_image_of_injective _
    (Finset.map_injective e.toEmbedding)).trans hc
  obtain ⟨L, hL, d, hd, hLd⟩ := hrep G hG hcg
  let p := e.trans d
  have hd' : smallSet.map d.toEmbedding = smallSet :=
    Finset.eq_of_subset_of_card_le (fixed_small d hd (Finset.Subset.refl _))
      (by rw [Finset.card_map])
  have hud : (univ.erase 12).map d.toEmbedding = univ.erase 12 := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1
      (d.injective (h.trans (hd 12 (by decide)).symm)), Finset.mem_univ _⟩
  have hout : smallSet ∪ X.map p.toEmbedding = univ.erase 12 := by
    have hh := congrArg (Finset.map d.toEmbedding) he'
    rw [Finset.map_union, he, Finset.map_union, hd', hud, Finset.map_map] at hh
    exact hh
  have hpriv : edge 3840 ⊆ X.map p.toEmbedding := by
    rw [show edge 3840 = (univ.erase 12) \ smallSet by decide, ← hout]
    intro i hi
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp h).resolve_left hn
  apply pullback p
  rw [Finset.image_insert, maps_twice]
  change paintable (insert (X.map p.toEmbedding) (G.image (Finset.map d.toEmbedding)))
  rw [hLd]
  exact ready hcol L hL _ hpriv
private def eight_case : Prop :=
  ∀ (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13)),
    (∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
    5 ≤ H.card → H.card ≤ 10 → (H.biUnion id).card = 8 →
    (H.biUnion id ∪ X).card = 12 → paintable (insert X H)
private def reps0 : List (List ℕ) := [
  []]
private def reps1 : List (List ℕ) := [
  [224],
  [240],
  [248]]
private def reps2 : List (List ℕ) := [
  [196,56],
  [26,228],
  [13,242],
  [168,112],
  [44,216],
  [22,236],
  [225,30],
  [202,60],
  [27,230]]
private def reps3 : List (List ℕ) := [
  [49,138,76],
  [82,164,56],
  [37,82,156],
  [37,14,216],
  [28,168,112],
  [14,84,184],
  [7,42,220],
  [146,84,56],
  [133,70,60],
  [35,86,184]]
private def reps4 : List (List ℕ) := [
  [69,26,52,168],
  [13,22,168,112],
  [134,44,88,176],
  [11,38,148,120],
  [97,26,44,176],
  [67,14,84,184],
  [38,28,168,112],
  [11,22,76,184],
  [28,164,104,208],
  [134,74,60,208],
  [131,69,62,200],
  [7,138,82,60],
  [7,137,178,108]]
private def reps5 : List (List ℕ) := [
  [133,74,84,56,224],
  [67,134,44,88,176],
  [97,14,146,52,168],
  [67,26,44,196,112],
  [7,137,82,60,224],
  [37,98,84,56,200],
  [134,42,100,88,176],
  [11,145,70,140,120],
  [13,38,146,196,120],
  [7,193,138,82,60],
  [98,44,84,200,176],
  [13,22,138,164,120],
  [11,37,162,140,120],
  [7,137,81,178,108]]
private def reps6 : List (List ℕ) := [
  [131,37,98,84,56,200],
  [19,98,44,196,88,176],
  [49,22,194,100,88,168],
  [35,69,82,44,200,176],
  [133,14,146,84,56,200],
  [11,21,70,162,140,120],
  [14,146,52,196,88,168],
  [7,137,74,146,60,196]]
private def reps7 : List (List ℕ) := [
  [69,137,26,162,44,148,112],
  [69,26,162,44,148,200,112],
  [13,97,22,74,164,56,208],
  [11,37,145,70,162,140,120],
  [14,146,98,52,196,88,168],
  [11,37,193,70,162,140,120]]
private def reps8 : List (List ℕ) := [
  [11,21,161,38,82,196,152,104]]
private def reps9 : List (List ℕ) := [
  ]
private def paths0 : List (List ℕ) := [
  [4935210224210739207,7241052134118326283,7529281410780430349,7565309108290060302,7534430266701119759,9546886348648284179,
    9835115625310388245,9871143322820018198,9840272178047353111,10123337205515878425,10159364903025508378,10128501454863597851,
    10195384903966130204,10164529152389284125,10169031652506861854,10165175508462141983,11852658998513041443,12140888275175145509,
    12176915972684775462,12146106402442314023,12429109855380635689,12465137552890265642,12434335679258558763,12501157553830887468,
    12470363376784245037,12474865876901822766,12471017431317545519,12717269863727693873,12753297561237323826,12722557260491653427,
    12789317562177945652,12758584958017339701,12763087458134917430,12759246709366915639,12825275990540812344,12794604959060721977,
    12799107459178299706,12795274407021052475,12803602262723658044,12799776907151475261,12800338757594645054,14157939117902856259,
    14446168394564960325,14482196092074590278,14451879118073758023,14734389974770450505,14770417672280080458,14740108394890002763,
    14806437673220702284,14776136092415689037,14780638592533266766,14776851734632530511,15022549983117508689,15058577680627138642,
    15028329976123097427,15094597681567760468,15064357673648783701,15068860173766361430,15065081012681900631,15130556109930627160,
    15100377674692165977,15104880174809743706,15101108710336037467,15109374978355102044,15105611210466460253,15106173060909630046,
    15310217414952943713,15346245112462573666,15316489991046824291,15382265113403195492,15352517688572510565,15357020188690088294,
    15353302602135831143,15418223541766062184,15388537689615892841,15393040189733470570,15389330299789967979,15397534993278828908,
    15393832799920390765,15394394650363560558,15453689389301366896,15424496118595322225,15428998618712899954,15425350301655433843,
    15433493422258258292,15429852801785856629,15430414652229026422,15437926653200171384,15434347605408285305,15434909455851455098,
    15435463609719194236,16459278888266432643,16747508164928536709,16783535862438166662,16757159658370367879,17035729745134026889,
    17071757442643656842,17045388935186612619,17107777443584278668,17081416632712298893,17085919132829876622,17082624976397468303,
    17323889753481085073,17359917450990715026,17333610516419707283,17395937451931336852,17369638213945393557,17374140714062971286,
    17370854254446838423,17431895880294203544,17405658214988775833,17410160715106353562,17406881952100975259,17414655518651711900,
    17411384452231398045,17411946302674567838,17611557185316520097,17647584882826150050,17621770531343434147,17683604883766771876,
    17657798228869120421,17662300728986698150,17659075843900768935,17719563312129638568,17693818229912502697,17698320730030080426,
    17695103541554905771,17702815533575438764,17699606041685328557,17700167892128498350,17755029159664943280,17729776658891932081,
    17734279159009509810,17731123543420371635,17738773962554868148,17735626043550794421,17736187893993964214,17743207193496781240,
    17740120847173223097,17740682697616392890,17741236851484132028,17895283991905632449,17931311689415262402,17909438002638881219,
    17967331690355884228,17945465700164567493,17949968200282145222,17947235911437845191,18003290118718750920,17981485701207949769,
    17985988201325527498,17983263609091982027,17990483004870885836,17987766109222404813,17988327959665574606,18038755966254055632,
    18017444130187379153,18021946630304956882,18019283610957447891,18026441433850315220,18023786111087870677,18024347961531040470,
    18030874664792228312,18028280914710299353,18028842765153469146,18029396919021208284,18070281165524697312,18052909981011018209,
    18057412481128595938,18055242044869378787,18061907284673954276,18059744544999801573,18060306395442971366,18066340515615867368,
    18064239348622230249,18064801199065400042,18065355352933139180,18070281165524697584,18068672579975185137,18069234430418354930,
    18069788584286094068,18070281165524697848]]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check0 : audit reps0 paths0 (fun L => grows L reps1) := by
  decide +kernel
private def paths1 : List (List ℕ) := [
  [5181993566807916551,7487835476715503627,7776064753377607693,7776134022611075086,7564970456292917519,9793669691245461523,
    10081898967907565589,10081968237141032982,9870812367639150871,10370120548113055769,10370189817346523162,10159041644455395611,
    10370251390001348636,10195069341981081885,10195138611214549278,10168993167452471839,4530932192078660387,6836774101806416677,
    6837335952249586470,5155394147149153319,9142608315103249193,9143170165546418986,7461236057056740395,9143724319414158124,
    7749465333718844461,7753967833836422190,7561953364174112047,11448380956747170609,11448942807190340402,9767070271586698291,
    11449496961058079540,10055299548248802357,10059802048366380086,9867795275520345399,11449989542296683320,10343521128454292537,
    10348023628571870266,10156024552336590139,10352518432117228604,10192052249862276413,10192614100305446206,4562457404502639427,
    6868299314230395717,6868861164673565510,5155886743390782535,9174133527527228233,9174695377970398026,7461728653298369611,
    9175249531838137164,7749957929960473677,7754460430078051406,7562014951857653071,11479906169171149649,11480468019614319442,
    9767562867828327507,11481022173482058580,10055792144490431573,10060294644608009302,9867856863203886423,11481514754720662360,
    10344013724695921753,10348516224813499482,10156086140020131163,10353011028358857820,10192113837545817437,10192675687988987230,
    4310255705110807427,6616097614838563717,6616659465281733510,5120420655807071367,8921931828135396233,8922493678578566026,
    7426262565714658443,8923047832446305164,7714491842376762509,7718994342494340238,7557581480456291727,11227704469779317649,
    11228266320222487442,9732096780244616339,11228820474090226580,10020326056906720405,10024828557024298134,9863423391802525079,
    11229313055328830360,10308547637112210585,10313050137229788314,10151652668618769819,10317544940775146652,10187680366144456093,
    10188242216587625886],
  [18060283305665298695,18064785805898481931,18065347656351285517,18065355352933138702,7565309108290061839,17931111578261390355,
    17967139275787076629,17967208545020544022,5181747274592618263,18003159276830458905,18003228546063926298,7487589184500205339,
    18003290118718751772,7775818461162309405,7775826157744162590,7564962757832476703,17927170926708392995,17963198624234079269,
    17963267893467546662,5182239857680910119,17999218625277461545,17999287894510928938,7488081767588497195,17999349467165754412,
    7776311044250601261,7776318740832454446,7564970456292919343,17639503455412945987,17675531152938632261,17675600422172099654,
    5178299192974575431,17711551153982014537,17711620423215481930,7484141102882162507,17711681995870307404,7772370379544266573,
    7772378076126119758,7564416272367749199,15334222915116336259,15370250612642022533,15370319881875489926,5142833105390864263,
    15406270613685404809,15406339882918872202,7448675015298451339,15406401455573697676,7736904291960555405,7736911988542408590,
    7559921108056148111],
  [18069665438950752775,18057397087961679115,18061899588092101901,18061907284673955086,18060306395442972687,18056904506517554451,
    18061407006647977237,18061414703229830422,18060244822556936215,18020946072605623587,18025448572736046373,18025456269317899558,
    18024224814114801703,17732786005068547395,17737288505198970181,17737296201780823366,17736003158894184519,15427012763303609731,
    15431515263434032517,15431522960015885702,15430168224219007111]]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check1 : audit reps1 paths1 (fun L => grows L reps2) := by
  decide +kernel
private def paths2 : List (List ℕ) := [
  [4523166307607707655,4028191360169869323,13664257478056149261,13664819328499319054,4012890487411900943,4028683941613994003,
    13700215907035578645,13700777757478748438,4017385291650892311,3741016509778559011,11430401691082752293,11430963541525922086,
    3733658511368454695,4525136649620357187,13682236743720567113,13682798594163736906,4013167598693450315,13718195172699996497,
    13718757023143166290,4017662402932441683,11448380956747170145,11448942807190339938,3733935622650004067,4237468862644813955,
    13398509726678057353,13399071577121227146,3977208809641411211,13434468155657486737,13435030006100656530,3981703613880402579,
    11164653939704660385,11165215790147830178,3697976833597964963],
  [18038117149902439175,18038255688433599245,18002297259454169877,18026295198737302307,18026433737268462377,17990475308289033009,
    17738627727441855299,17738766265973015369,17702807836993586001,15433347187145245571,15433485725676405641,15397527296696976273],
  [],
  [17949968200282144775,14321168083072385291,14609397359734489357,14609405056316342542,5118196068738401039,16630881854721949971,
    16919111131384054037,16919118827965907222,5154778401847116567,18070150323636405273,18070219592869872666,4055344375880549659,
    18070281165524698140,6361186285608305949,6397213983117935902,5118603848737621535,4564612447594940195,6870454357322696485,
    6870462053904549670,17947235911437846567,16638763170981282115,16926992447643386181,16927000144225239366,5155886743390782279,
    17502696736764855369,17502766005998322762,3487890789008999755,17502827578653148236,5793732698736756045,5829760396246385998,
    5047672120783668815,14336930819173581187,14625160095835685253,14625167792417538438,5120412958990795655,14913689539498345617,
    14913758808731813010,4057561266132944275,14913820381386638484,6363403175860700565,6399430873370330518,5118881200478619287,
    10303129353332065473,10303198622565532866,3490107679261394371,10303260195220358340,5795949588989150661,5831977286498780614,
    5047949472524666567],
  [17926201153233093383,4028699334780913675,17635270335213863443,17814131224868881685,17814138921450734870,16558634034539923735,
    17926385873329849123,16949651194073122097,16949658890654975282,16558657126427396403,17634285155883942467,17743199496914928965,
    17743207193496782150,16566515350799255879,16878719466119169377,16878727162701022562,16566538442686728547,15328511914119004803,
    15437918956618319237,15437926653200172422,14265175580435679623,14573438925822559649,14573446622404412834,14265198672323152291],
  [18038263385015453195,17930203381165983257,18029396919021209123,17921336915171739185,17741236851484132931,17633176847634662993,
    15435463609719195267,15327403605869725329],
  [],
  [13635079755409131783,13706011450068699411,11436197234115873059,13634771874974009669,13705703569633577297,11435889353680750945,
    13346549693619898757,13417481388279466385,11147667172326640033],
  []]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check2 : audit reps2 paths2 (fun L => grows L reps3) := by
  decide +kernel
private def paths3 : List (List ℕ) := [
  [15354526220970754055,15354803298437693462,15066643283513966630,6275269337840484419,6275546415307423826,5987386400383696994,
    15381495454492131461,15381772531959070868,15093612517035344036,6302238571361861825,6302515648828801232,6014355633905074400],
  [17205000613043110151,16011214618665484299,18065347656351285261,11372838956783632910,16258952196746248975,8814733293531563029,
    9133918823703512099,17205308493478232389,4484814253646741577,11373146837218755148,16261761500493251405,9136689627364197473,
    5678599767002710403,6538946810310885513,9934501413487903370,4752254736510354315,8817504337703077009,5678907647437832641,
    14554236094058595016,4755064040257356745],
  [15979974190267695883,15980012675322086186,4451110902023390025,4451149387077780328,14971167736331305859,14971206221385696162,
    3442304448087000001,3442342933141390304],
  [16949374112849003795,17818017998704739634,16878442384895051075,17754967587010119010,14573161844598441347,15453627816646542754],
  [14283931743926878215,16562182132528579595,14291813045388706835,14323646245349884963,18070273468942845477,18070281165524698662,
    4047362885095851815,16629419487114821699,16021135516351136325,16021143212932989510,3775458029671875911,16846701672251065929,
    16846709368832919114,4352556215037658955,14319705595441053827,18003282422136898181,18003290118718751366,3779899437937919367,
    14572453628112602769,14572461324694455954,4069383352325310355,14611860128845071041,14611867825426924226,3490107679261394371,
    15548265118646667460,10695654886173116869,10731682583682746822,10704444227471542983],
  [18066340515615868691,15981736713844687651,14391622857865038629,18070281165524698435,16629173179334526793,4484090742791734113,
    14683785087850908002,16035289531104889955,15406401455573697411,14319705595441056645,3908755484520743873,14611867825426926018,
    15530886237547924675],
  [12098534142165125681,12089544484362127969,12053524002399849121],
  [15430391562451354631,13417281414590170123,13706003753486844941,15435094036373833230,15290960018087938831,8814602589075735587,
    9103324927972410405,14867640479097292326,14723506460811397927,6225033872579036227,13707974095499494473,12278633598127441482,
    12134499579841547083,9105295269985059937,7668073471151179362,7523939452865284963,15433347187145245829,13420237039284061321,
    15435463609719195276,15291375908360096653,8817558213769626785,14868010052442654372,14723922351083555749,6227989497272927425,
    12279003171472803528,12134915470113704905,7668443044496541408,7524355343137442785],
  [13417427374770816779,13385902177144342291,11084562761920874275,11976627269015766857,11945102071389292369,9643762656165824353,
    13417481388279465866,13385956190652991378,11084616775429523362,11976681282524415944,11945156084897941456,9643816669674473440],
  [6802485826124516365,16007843515996834889,5651815709115157637,14857173398987476161]]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check3 : audit reps3 paths3 (fun L => grows L reps4) := by
  decide +kernel
private def paths4 : List (List ℕ) := [
  [6203213858268643363,6203629508023550050,16850295943282622851,13364529319973487238,5977981510778224785,16850342139950793154,15264538338364227792],
  [15313680326533579555,6110292944859300163,17228890863692677962,6070401923563192707,15242241337765135249,8348567250109858241,
    10330783065056477634,10912814084828824771,3133124996742251460],
  [14893131832899404555,15200995227050967827,15084738088104166677,10926514051300786211,18070281165524697411,3078756006838666053,
    17743199496914927713,17207278835490883170,17877912805246830435,14976863214879442313,4523497243524203457],
  [3979078804587481157,3691465386260694945,16887593628695266497,18070219592869873858],
  [17699998533246583559,3649672867659515157,17700044729914753862,3650088517414421844,6229259501990118275,10925998397525786757,
    11150499789152977542,11317931523516336263,3384479870732600713,6229305698658288578,10929323355047788740,11321302677706508486,
    3384895520487507400],
  [14391622857865038117,14319705595441056133],
  [15395687539135218955,17736988321345701139,15431153386670522435,17674245806733395269,3874705550503052617,10296486808460986954,
    9446114493125233483,17701522473810395267,15364531915059627397,3906292441039766929,8283369339475724946,7176862731728194451,
    15435463609719193793,17489035270472337090,10123083216179235267,15382265113403198148,9472575889654287301],
  [4491925847585393445,6798052565176552529,15264538338364229473,16052606839548808034,3924472023953771397,15201487808289572801,15548203545991842754],
  [16522283052612715015,14252406546300404235,14285040322230616595,14336823066773946915,15453681692719516209,15453689389301369394,
    14306205791570627635,16670303776572179011,17967323993774033477,17967331690355886662,16646821501847473223,14400427751178764931,
    15985669668815833737,15985677365397686922,14377568899664448651],
  [15395687539135220499,14792768132884727843,17741236851484134213,17414162922410084449,15431522960015887241,15076864483224193185],
  [],
  [15431099373161876297,15084322197832009825,17701476277142227857,17102497522444732577,18070281165524699585,15435094036373834692,
    15119842058464921824,17502819882071297505],
  [18070281165524700497]]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check4 : audit reps4 paths4 (fun L => grows L reps5) := by
  decide +kernel
private def paths5 : List (List ℕ) := [
  [18030813092137402387,6537107052749127715,10890539766006677798,12930626830923727250],
  [15084738088104165397,14976863214879441033],
  [17425630796471927065,17425676993140097368,11337326912991199621,11337373109659369924],
  [8172361043520651797,12629721009453794185,6489242279748042897,8607541720751669409,6277763305559818914],
  [],
  [6284851445075345931,12963198883680748558,6224571802851082515,18070281165524697219,8838446462423532166,17534345094495273617,
    8814617982242652562,7460620311754704275],
  [10785127352968937997,15427028156470526483,8515682713649807893,10887091697567662659,15418161969111237257,8608780870889243329],
  [17755021463083091237,6289215681838187938],
  [17743207193496782147,4195868561437623713],
  [],
  [10891894501803557127,17813153758768005387,18069788584286093587,11307079414634251289,15949718937034819098,15859684321421231899,
    11166262525254173059,17359855878310200453,15122674675291260550,14996612362023536519],
  [6865536237819135779,17502766005998323011,16670303776572180369,3920331057000875457],
  [6866521402351552278,6803470990656931654,16954577008514369425,16891526596819748801],
  []]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check5 : audit reps5 paths5 (fun L => grows L reps6) := by
  decide +kernel
private def paths6 : List (List ℕ) := [
  [13683168029810098190],
  [16669811195128053897,15264476765709402506],
  [6225795696798204427,11436189537534017549,8279243748509483653],
  [18028280914710299161,8751444711683129990],
  [17709403773422534691,17393682347141431619,17741236851484131425,11376841224202223970,17799099801029837667],
  [6289215681838187457],
  [10805385133152010531,17997625428643152195,18029396919021207905,18070281165524698210,18051301395194971491],
  [15120211631810282833,15120211631810282337]]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check6 : audit reps6 paths6 (fun L => grows L reps7) := by
  decide +kernel
private def paths7 : List (List ℕ) := [
  [],
  [],
  [12911477598986961027],
  [],
  [],
  []]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check7 : audit reps7 paths7 (fun L => grows L reps8) := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check8 : audit reps8 reps0 (fun L => grows L reps9) := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check9 : audit reps9 reps9 (fun L => grows L reps9) := by
  decide +kernel
private def colors5 : List (List ℕ) := [
  [2230525362716674594197102603452062923904102968027130958691712331591168644646048012931799827484920244918114421494957333543875548785855110700379603930281276944268181647566657289998529401525190262961988896339801480660028253857167006971011790585486563318450101164864738749052231854262911109],
  [2230525362716674594262594649691600995167991649320389074611865218155356460644964936886303219881531032132541901904198379258295486409028918964209273214396989124647142694135349817144507122105112304929781523138173011504391420880030698777839536671605120731721532689764630514453483255027490836],
  [2230525362716674594197101627114514369720515962394979151550494432100112374639301510023214185939597675373197907696062364644547691186431953395102286762479414897759824616826094372791253964358120268263986921283740886640954824158538862269229115208223802512608301524568493590362169068784468065],
  [2230525362716674594197103587477484650316310824523841193456107102193748290197345072908946095076406588583313723692133592509797138710425056073856884903966608247865095895382679165684197001995716189363862105074049560590804525283909652043371025323738102315091909739390554405910304102759817236],
  [2230525362716674594197101865433128567186656007146966931943597878013004539219596022777026155606904238840337173984230286441326219724392973316521053307314188016699602761794167492103301954563196209471057803865625957698378439463686199229571538025464202379699930190758831502312778790863896583],
  [2230525362716674594277709039148421718128315368896165474284783021879766402965101919253720482563241219109608937957758767526292474113866883676273958898277100019359168332552189697358274257512887874748602773813926989222308637648149982548683244704137010563854621988491283182454619408926285842],
  [2230525362716674594265613518064438235309039547854513638418948188320332149014791570750832060805199231206996459525832752980833604273185284343526003325343132891121646779680070775321781225268201517586521746395807477406781494658829462256981743378064658952079439992695019846749543903349751841],
  [2230525362716674594277709277466859972475006329330529280911134981076506822758609700744863266138801736070535191455502716877856247224177825976787875777719916711138126324695366085731642584102537606043487551578313903675644574456190990416497675313381303544302653235952275125201209907376029707],
  [2230525362716674594197105555527800261274879353328647715288374506909810839264331522076108950799386788875160335617452422688927557056238200947598445523833733953718145466587826557089072304278182860246048641390002301748883900731115735078487483600758386464435741862968932313456094290079399949],
  [2230525362716674594197101627114514353612873710192188550750813979277516262250223972259368676989267614133119842831200804211729479051747074606811820476493886206365560900788766362555108878297973198703194052136933811928873950081061669533229371260617521512640471761946654435263078633109192711],
  [2230525362723166409735355516955764894794314150851927862401011848158294392425308920915531920011894691408893706462225405903765557694369755874203813491292431923116614310188321500570130594114232042280536307075118571551625246534076591484336222706449693780594791736418709481139853031545520152],
  [2230525362716674594197105555527800261274715473954770756762450433296588928876452700990443676262547588683469712431696131531761165560395793488415393772445280835003402380572162289107857534528723872056094040140845683311861832917629455666014771995404108387667391212329323455351948398106525709],
  [2230525362716674594269648142653388517912065352116985478163758125533514471572408338161785844240403258911182046580356503911721330788797150105037899110823748877701339341777699419187768041462474389738299514015240279597179506217985080687196324278044290114215076581135214875564462848478445579],
  [2230525362716674594197103587477308691093575950331036001179578655146925053939509219420418826321580098884434132118194811309904774566830150066040982691803354299557922675642184126296396863894595570112302544248284099427489961187396645045240717130086568752730725382236567525910857955386916871]]
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color5 : audit reps5 colors5 finishes := by
  decide +kernel
private def colors6 : List (List ℕ) := [
  [2230525362716674594293828595018065544234966158674837300290636674653046509996026487274843105930029974542271990239155305410153105105898162872566874435044102353904775300382070025854286229815026174550579273999610992542750936023174155903752581076744375257083372166164711054543163851082326028],
  [2230525362716675155543287258776025355144772852443065509812280365518230409327089941984606980523054258146903214268797092620846611978041272869308917585354689141436867908535918957733428812950790897340708238423086642893851377825585103941408570186352137700129129773848765149746094283328389139],
  [2230525362721273150469699200356831558778533996353781809657001638377339657318411531059860327380991988303810730585415778009468124633833882835050467541147088289798862250968600246852843246705415720748753243639045423086740101838426920984931568055269432224134331872090595590471876255309766666],
  [2230525362716674594261599185152333653832871455493574963789156600931347460959913088275316148657190148808150257304706795286063755145808806955604118866305582616925372603298256114842837976921123275557571873063343502389727539818739704403909496200908909414478913807347971939951440378750599203],
  [2230525362716674594262592681641109441097164017859905114302281541817124093447082078704350114026581019678103211642748297288438537778959620886177257197224110115859595598805910018516341131732360598327912504992584373881438124174211309191113960751544861724222430441262671967322726241393483842],
  [2230525362716674594293827872374525652912365131329767035388024329513506575575866706247434517696592746533882722390592724184163711392406357657765144126410241074074947971353497182467442465401656601218450503697370726294801114642742160123638458718597486841283846056440918677219681191829209099],
  [2230525362716674594277705589294112586564718923560667365365540590533214310905322066677078822962138646484310802253143761232690753439916237018517959108767298017069128336548942421759311991044510249220495370357394582245190802698348595422800546685891058538255706483675725974370238645638799374],
  [2230525362716674594197101865433128567188410645122865011176465343659906157099128021619700439790909154154095181426652500755105510231500953142960779926114239427263293143862441865451664506160101255376164579155748620433469646145006513677973096617923014635554829561084218146553428976098607111]]
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color6 : audit reps6 colors6 finishes := by
  decide +kernel
private def colors7 : List (List ℕ) := [
  [2230525362716674594197103587477308691093575945332034656971421841031330100721358418460441345861397715318785606705147188492024095300495782027848243354768773307351215728509368472154092808296827074511240917501000121747665787292012629439014740496485400436554443978841057609972448779638669381],
  [2230525362716674594197105555527800275816597858038725900097454994995907760235881786231969591579291699003246830961606197965351626839963554066830767577602146451606961643942137691436270355207128279252371860245175130239918297253198025879163879381512697083650603350223091669945248060083814469],
  [2230525362716674594293828364387148545456816954583640449125563707803155302775354390446218061458563979908327130954404504384645222092009022443682718197603044243544617259495728337827884290703782213900390031512748200655354685975050495422529437315405825539049964027708714681109637175179493389],
  [2230525362716674594197102603452062906003907187531778795368771072737481773263094125262851716678267179384089166447482312203804939895174978932998816222691398548059667488036638788307293231440986557665160303320296923349049246158360603577887517922522272563243878838216811784359887770788986891],
  [2230525362716674594197101621348741444303534087044340565927023062858607965357055419458304609994783356101535844769376474405693737597152374741439238754989981184855830269813413488006057819676417029642597079318110916780072567660341694046938282687274374258468049599768916926494698361158377486],
  [2230525362716674594197105555527800261272913055894420286592789478505050506347804968220551707373534654523227237597032430525393168418983472148925615225765444270509258838281100683783418568287993194879788820441327128183772617748267684301783789558247755163925757492526549231004342824400453643]]
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color7 : audit reps7 colors7 finishes := by
  decide +kernel
private def colors8 : List (List ℕ) := [
  [2230525362716674594197103587477308691093575730314209144277552600500483019784844044980327966566209042130701386838367435270117766720692972779695805668783351630537397490486450086525281481977015272264643817788772844891962252834385753246605310521215657622858572525615932261159176763443904523]]
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color8 : audit reps8 colors8 finishes := by
  decide +kernel
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color9 : audit reps9 reps9 finishes := by
  decide +kernel
private theorem eight : eight_case := by
  intro H X hv hl h5 h10 hu hun
  have g1 := advance initial check0
  have g2 := advance g1 check1
  have g3 := advance g2 check2
  have g4 := advance g3 check3
  have g5 := advance g4 check4
  have g6 := advance g5 check5
  have g7 := advance g6 check6
  have g8 := advance g7 check7
  have g9 := advance g8 check8
  have g10 := advance g9 check9
  have hc : H.card = 5 ∨ H.card = 6 ∨ H.card = 7 ∨ H.card = 8 ∨ H.card = 9 ∨ H.card = 10 := by
    omega
  rcases hc with h | h | h | h | h | h
  · exact solve_family g5 color5 H X hv hl h hu hun
  · exact solve_family g6 color6 H X hv hl h hu hun
  · exact solve_family g7 color7 H X hv hl h hu hun
  · exact solve_family g8 color8 H X hv hl h hu hun
  · exact solve_family g9 color9 H X hv hl h hu hun
  · exact solve_family g10 color9 H X hv hl h hu hun
end E19Eight
theorem sub_H3 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H3 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H3
  intro key q M V D
  let T := Finset.univ.filter fun F => V F ∧ D F ∧ E19Eight.paintable F
  refine ⟨T, ?_, ?_, ?_⟩
  · intro F hf
    exact ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.1⟩
  · intro F hf
    exact (Finset.mem_filter.mp hf).2.2.2
  rintro G hV hD ⟨x, hx, -, hlo, hhi⟩
  have hc := Finset.card_erase_of_mem (show x ∈ G from hx.1)
  have hmin : 6 ≤ G.card := hD.1
  have hmax : G.card ≤ 11 := hD.2.1
  let coarse := ((G.erase x).biUnion id).card * 16 + (G.erase x).card
  have hlow : coarse * 2 ^ 64 ≤ key (G.erase x) := Nat.le_add_right _ _
  have hupp : key (G.erase x) < (coarse + 1) * 2 ^ 64 := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) _
  have h8 : ((G.erase x).biUnion id).card = 8 := by
    dsimp only [coarse] at hlow hupp
    omega
  have h12 : ((G.erase x).biUnion id ∪ x).card = 12 := by
    have he : (G.erase x).biUnion id ∪ x = G.biUnion id := by
      have h := congrArg (fun S : Finset (Finset (Fin 13)) => S.biUnion id)
        (Finset.insert_erase (show x ∈ G from hx.1))
      simpa only [Finset.biUnion_insert, id_eq, Finset.union_comm] using h
    rw [he]
    exact hD.2.2
  have hsub : G.erase x ⊆ G := Finset.erase_subset _ _
  have hcolor := E19Eight.eight (G.erase x) x
    (fun a ha => hV.1 a (hsub ha))
    (fun a ha b hb => hV.2.1 a (hsub ha) b (hsub hb))
    (by omega) (by omega) h8 h12
  rw [Finset.insert_erase hx.1] at hcolor
  refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV, hD, hcolor⟩,
    Equiv.refl _, ?_⟩
  have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
    funext A
    ext i
    rw [Finset.mem_map_equiv]
    rfl
  rw [hid, Finset.image_id]
end
section
namespace E19Nine
open Finset
private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : Fin 13) : ℕ := 2 ^ i.val
private def candidates : List ℕ :=
  (List.range 512).filter fun a =>
    let r := (sel a).length
    3 ≤ r && r ≤ 5
private def thin (v : ℕ) : Bool := v &&& (v - 1) == 0
private def choices (L : List ℕ) : List ℕ :=
  candidates.filter fun a => L.all fun b => thin (a &&& b)
private def point (p : ℕ) (i : Fin 13) : Fin 13 :=
  if i.val < 9 then ⟨((p >>> (4 * i.val)) % 16) % 13, Nat.mod_lt _ (by decide)⟩ else i
private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0
private def related (L : List ℕ) (R : List (List ℕ)) (z : ℕ) : Bool :=
  let a := z % 512
  let j := (z >>> 9) % 256
  let p := z >>> 17
  let q := z >>> 53
  let T := (a :: L).map (move p)
  let K := R[j]?.getD []
  (verts.all fun i => point q (point p i) == i) &&
    j < R.length && (T.all fun x => K.contains x) && (K.all fun x => T.contains x)
private def grows (L : List ℕ) (R : List (List ℕ)) (Z : List ℕ) : Bool :=
  (Z.map (fun z => z % 512) == choices L) && Z.all (related L R)
private def pairs : List ℕ :=
  verts.flatMap fun i => (verts.filter (fun j => i ≠ j)).map (fun j => one i ||| one j)
private def lines (t : ℕ) (i : Fin 13) : List ℕ :=
  if i.val = 12 then [] else (List.range 6).map (fun j => (t >>> (13 * (6 * i.val + j))) % 8192)
private def seen (L : List ℕ) : ℕ :=
  L.foldr (fun a b => (1 <<< a) ||| b) 0
private def paints (L : List ℕ) (t : ℕ) : Bool :=
  let s := seen (verts.flatMap (lines t))
  (L.all fun a => s.testBit a) &&
    (pairs.all fun a => s.testBit a || a &&& 3584 == a || L.any fun b => a &&& b == a) &&
    (verts.all fun i => (lines t i).all fun a =>
      (lines t i).all fun b => a == b || a &&& b == 0)
private def finishes (L : List ℕ) (T : List ℕ) : Bool :=
  paints L (T.headD 0)
private def audit (S : List (List ℕ)) (Z : List (List ℕ))
    (f : List ℕ → List ℕ → Bool) : Bool :=
  S.length == Z.length && (S.zip Z).all fun r => f r.1 r.2
private def smallSet : Finset (Fin 13) := univ.filter fun i => i.val < 9
private def paintable (F : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    B ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B
private theorem vmem (i : Fin 13) : i ∈ verts := by simp [verts]
private theorem emem {i : Fin 13} {a : ℕ} : i ∈ edge a ↔ a.testBit i.val = true := by
  simp [edge, sel, vmem]
private theorem ecard (a : ℕ) : (edge a).card = (sel a).length := by
  apply List.toFinset_card_of_nodup
  exact (List.nodup_finRange 13).filter _
private theorem einter (a b : ℕ) : edge (a &&& b) = edge a ∩ edge b := by
  ext i
  simp [emem]
private theorem eadd (a : ℕ) (j : Fin 13) : edge (one j ||| a) = insert j (edge a) := by
  ext i
  simp only [emem, one, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
  rw [eq_comm]
private theorem eempty : edge 0 = ∅ := by
  ext i
  simp [emem]
private theorem scode (A : Finset (Fin 13)) (ha : A ⊆ smallSet) :
    ∃ a < 512, edge a = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by decide, eempty⟩
  | @insert i A _ ih =>
    obtain ⟨a, ha', hA⟩ := ih (Finset.insert_subset_iff.mp ha).2
    have hi := (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ha).1).2
    refine ⟨one i ||| a, ?_, by rw [eadd, hA]⟩
    exact Nat.or_lt_two_pow (n := 9) (Nat.pow_lt_pow_right (by decide : 1 < 2) hi) ha'
private theorem pair_mem {A : Finset (Fin 13)} (h : A.card = 2) :
    ∃ a ∈ pairs, edge a = A := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
  refine ⟨one i ||| one j, List.mem_flatMap.mpr ⟨i, vmem i,
    List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨vmem j, by simpa using hij⟩, rfl⟩⟩, ?_⟩
  rw [eadd]
  have h1 : edge (one j) = {j} := by simpa [eempty] using eadd 0 j
  rw [h1]
private theorem smem {A : Finset (Fin 13)} {L : List ℕ} :
    A ∈ sys L ↔ ∃ a ∈ L, edge a = A := by simp [sys]
private theorem seen_iff (L : List ℕ) (a : ℕ) : (seen L).testBit a ↔ a ∈ L := by
  induction L with
  | nil => simp [seen]
  | cons x xs ih =>
    change ((1 <<< x) ||| seen xs).testBit a ↔ _
    rw [Nat.shiftLeft_eq, one_mul]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons]
    rw [eq_comm]
private theorem cover_of_paints (L : List ℕ) (t : ℕ) (ht : paints L t)
    (X : Finset (Fin 13)) (hx : edge 3584 ⊆ X) :
    paintable (insert X (sys L)) := by
  simp only [paints, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at ht
  let F := insert X (sys L)
  let D := F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
  have cov (A : Finset (Fin 13)) (ha : A ∈ D) :
      ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
    by_cases heq : A = X
    · exact ⟨12, Or.inl ⟨rfl, heq⟩⟩
    have aux (a : ℕ) (h : (seen (verts.flatMap (lines t))).testBit a) (he : edge a = A) :
        ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp ((seen_iff _ _).mp h)
      have hn : i ≠ 12 := by
        rintro rfl
        simp [lines] at hm
      exact ⟨i, Or.inr ⟨hn, smem.mpr ⟨a, hm, he⟩⟩⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨a, hL, he⟩ := smem.mp ((Finset.mem_insert.mp ha).resolve_left heq)
      exact aux a (ht.1.1 a hL) he
    obtain ⟨ha, hnot⟩ := Finset.mem_filter.mp ha
    obtain ⟨a, hp, he⟩ := pair_mem (Finset.mem_powersetCard.mp ha).2
    rcases ht.1.2 a hp with (h | h) | h
    · exact aux a h he
    · have hc := einter a 3584
      rw [eq_of_beq h, he] at hc
      have hsub : A ⊆ edge 3584 :=
        fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge 3584 from hc ▸ hh)).2
      exact (hnot X (Finset.mem_insert_self _ _) (hsub.trans hx)).elim
    obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    have hand : a &&& b = a := eq_of_beq h
    have hc := einter a b
    rw [hand, he] at hc
    have hsub : A ⊆ edge b :=
      fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge b from hc ▸ hh)).2
    exact (hnot (edge b) (Finset.mem_insert_of_mem
        (smem.mpr ⟨b, hb, rfl⟩)) hsub).elim
  classical
  choose c hc using cov
  refine ⟨fun A => if h : A ∈ D then c A h else 0, ?_⟩
  intro A B ha hb hne meet heq
  change A ∈ D at ha
  change B ∈ D at hb
  simp only [dif_pos ha, dif_pos hb] at heq
  have hb' := hc B hb
  rw [← heq] at hb'
  rcases hc A ha with ⟨h, hA⟩ | ⟨h, hA⟩
  · rcases hb' with ⟨_, hB⟩ | ⟨hn, _⟩
    · exact hne (hA.trans hB.symm)
    · exact hn h
  rcases hb' with ⟨he, _⟩ | ⟨_, hB⟩
  · exact h he
  obtain ⟨a, ha', rfl⟩ := smem.mp hA
  obtain ⟨b, hb'', rfl⟩ := smem.mp hB
  rcases ht.2 (c _ ha) (vmem _) a ha' b hb'' with h | h
  · exact hne (congrArg edge (eq_of_beq h))
  have h0 : a &&& b = 0 := eq_of_beq h
  rw [← einter, h0, eempty] at meet
  exact Finset.not_nonempty_empty meet
private theorem testmove (p a : ℕ) (i : Fin 13) :
    (move p a).testBit i.val ↔ ∃ j ∈ sel a, point p j = i := by
  unfold move
  generalize sel a = S
  induction S with
  | nil => simp
  | cons j S ih =>
    have hbit : (one (point p j)).testBit i.val = true ↔ point p j = i := by
      simp [one, Nat.testBit_two_pow, Fin.ext_iff]
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, hbit, List.mem_cons]
    constructor
    · rintro (h | ⟨k, hk, he⟩)
      · exact ⟨j, Or.inl rfl, h⟩
      · exact ⟨k, Or.inr hk, he⟩
    · rintro ⟨k, rfl | hk, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k, hk, he⟩
private theorem moved (p : ℕ) (e : Equiv.Perm (Fin 13)) (he : ∀ i, e i = point p i)
    (a : ℕ) : edge (move p a) = (edge a).map e.toEmbedding := by
  ext i
  rw [emem, testmove, Finset.mem_map]
  simp only [edge, List.mem_toFinset, Equiv.toEmbedding_apply, he]
private def represented (G : Finset (Finset (Fin 13))) (S : List (List ℕ)) : Prop :=
  ∃ L ∈ S, ∃ e : Equiv.Perm (Fin 13), (∀ i, 9 ≤ i.val → e i = i) ∧
    G.image (Finset.map e.toEmbedding) = sys L
private theorem cons_sys (a : ℕ) (L : List ℕ) : sys (a :: L) = insert (edge a) (sys L) := by
  simp [sys]
private theorem audit_sound {S Z : List (List ℕ)} {f : List ℕ → List ℕ → Bool}
    (h : audit S Z f) (L : List ℕ) (hl : L ∈ S) : ∃ z, f L z := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at h
  have he : S.length = Z.length := eq_of_beq h.1
  have hm : L ∈ (S.zip Z).map Prod.fst := by rw [List.map_fst_zip he.le]; exact hl
  obtain ⟨⟨_, z⟩, hz, rfl⟩ := List.mem_map.mp hm
  exact ⟨z, h.2 _ hz⟩
private theorem expands {S R Z : List (List ℕ)}
    (h : audit S Z (fun L => grows L R)) (L : List ℕ) (hl : L ∈ S)
    (a : ℕ) (ha : a ∈ choices L) : represented (sys (a :: L)) R := by
  obtain ⟨zs, hzs⟩ := audit_sound h L hl
  simp only [grows, Bool.and_eq_true, List.all_eq_true] at hzs
  rw [← eq_of_beq hzs.1] at ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  have hr := hzs.2 z hz
  let p := z >>> 17
  let q := z >>> 53
  let j := (z >>> 9) % 256
  let K := R[j]?.getD []
  let M := (z % 512 :: L).map (move p)
  simp only [related, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hr
  obtain ⟨⟨⟨hinv, hj⟩, hmk⟩, hkm⟩ := hr
  have hi : Function.LeftInverse (point q) (point p) := fun i => eq_of_beq (hinv i (vmem i))
  let e := Equiv.ofBijective (point p) (Finite.injective_iff_bijective.mp hi.injective)
  have hK : K ∈ R := by
    dsimp only [K, j]
    rw [List.getElem?_eq_getElem hj]
    exact List.getElem_mem _
  refine ⟨K, hK, e, ?_, ?_⟩
  · intro i hi
    change point p i = i
    exact if_neg (not_lt.mpr hi)
  have he : sys M = sys K := by
    ext A
    rw [smem, smem]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hmk b hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hkm b hb, h⟩⟩
  rw [← he]
  ext A
  rw [Finset.mem_image, smem]
  constructor
  · rintro ⟨B, hb, rfl⟩
    obtain ⟨b, hbm, rfl⟩ := smem.mp hb
    exact ⟨move p b, List.mem_map.mpr ⟨b, hbm, rfl⟩, moved p e (fun _ => rfl) b⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb
    exact ⟨edge c, smem.mpr ⟨c, hcm, rfl⟩, (moved p e (fun _ => rfl) c).symm⟩
private theorem ready {S Z : List (List ℕ)}
    (h : audit S Z finishes) (L : List ℕ) (hl : L ∈ S)
    (X : Finset (Fin 13)) (hx : edge 3584 ⊆ X) : paintable (insert X (sys L)) := by
  obtain ⟨ts, hts⟩ := audit_sound h L hl
  exact cover_of_paints L (ts.headD 0) hts X hx
private def regular (H : Finset (Finset (Fin 13))) : Prop :=
  (∀ A ∈ H, (3 ≤ A.card ∧ A.card ≤ 5) ∧ A ⊆ smallSet) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1
private def exhaustive (r : ℕ) (S : List (List ℕ)) : Prop :=
  ∀ H : Finset (Finset (Fin 13)), regular H → H.card = r → represented H S
private theorem maps_twice {F : Finset (Finset (Fin 13))} (e d : Equiv.Perm (Fin 13)) :
    F.image (Finset.map (e.trans d).toEmbedding) =
    (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun A _ => (Finset.map_map e.toEmbedding d.toEmbedding A).symm)
private theorem fixed_small (e : Equiv.Perm (Fin 13))
    (he : ∀ i, 9 ≤ i.val → e i = i) {A : Finset (Fin 13)} (hA : A ⊆ smallSet) :
    A.map e.toEmbedding ⊆ smallSet := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  have hj' := (Finset.mem_filter.mp (hA hj)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (e j).val < 9
  by_contra! h
  have h' : e j = j := e.injective (he _ h)
  rw [h'] at h
  exact (not_lt_of_ge h) hj'
private theorem initial : exhaustive 0 [[]] := by
  intro H _ hh
  refine ⟨[], by simp, Equiv.refl _, fun _ _ => rfl, ?_⟩
  simp [Finset.card_eq_zero.mp hh, sys]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem thin_ok : ∀ v : Fin 512, (sel v.val).length ≤ 1 → thin v.val = true := by
  decide +kernel
private theorem advance {S R Z : List (List ℕ)} {r : ℕ} (prev : exhaustive r S)
    (test : audit S Z (fun L => grows L R)) : exhaustive (r+1) R := by
  intro H reg hc
  obtain ⟨X,hX⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hsub : H.erase X ⊆ H := Finset.erase_subset _ _
  have reg' : regular (H.erase X) :=
    ⟨fun A hA => reg.1 A (hsub hA),
      fun A hA B hB => reg.2 A (hsub hA) B (hsub hB)⟩
  obtain ⟨L, hL, e, he, hform⟩ := prev (H.erase X) reg' (by
    rw [Finset.card_erase_of_mem hX, hc, Nat.add_sub_cancel])
  obtain ⟨a, ha, hA⟩ := scode (X.map e.toEmbedding) (fixed_small e he (reg.1 X hX).2)
  have hsize : (sel a).length = X.card := by rw [← ecard, hA, Finset.card_map]
  have hel : a ∈ choices L := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr ha, ?_⟩,
      List.all_eq_true.mpr ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, hsize]
      exact (reg.1 X hX).1
    intro b hb
    apply thin_ok ⟨a &&& b, Nat.lt_of_le_of_lt Nat.and_le_left ha⟩
    change (sel (a &&& b)).length ≤ 1
    have hB : edge b ∈ sys L := smem.mpr ⟨b, hb, rfl⟩
    rw [← hform] at hB
    obtain ⟨Y, hY, hY'⟩ := Finset.mem_image.mp hB
    rw [← ecard, einter, hA, ← hY', ← Finset.map_inter, Finset.card_map]
    exact reg.2 X hX Y (hsub hY) (Finset.mem_erase.mp hY).1.symm
  obtain ⟨K, hK, d, hd, hKd⟩ := expands test L hL a hel
  refine ⟨K, hK, e.trans d, ?_, ?_⟩
  · intro i hi
    simp only [Equiv.trans_apply, he i hi, hd i hi]
  rw [maps_twice]
  have ht : H.image (Finset.map e.toEmbedding) = sys (a :: L) := by
    rw [cons_sys, hA, ← hform, ← Finset.image_insert, Finset.insert_erase hX]
  rw [ht, hKd]
private theorem pullback {F : Finset (Finset (Fin 13))} (e : Equiv.Perm (Fin 13))
    (hp : paintable (F.image (Finset.map e.toEmbedding))) : paintable F := by
  let L := F.image (Finset.map e.toEmbedding)
  obtain ⟨c, hc⟩ := hp
  have hmem (A : Finset (Fin 13))
      (ha : A ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)) :
      A.map e.toEmbedding ∈ L ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ L, ¬ z ⊆ a) := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp ha).2⟩, ?_⟩)
    intro B hB hsub
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    exact hn b hb (Finset.map_subset_map.mp hsub)
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B ha hb hne hmeet
  refine hc _ _ (hmem A ha) (hmem B hb) (fun h => hne (Finset.map_injective _ h)) ?_
  rw [← Finset.map_inter]
  exact hmeet.map
private theorem place (U X : Finset (Fin 13))
    (hu : U.card = 9) (hun : (U ∪ X).card = 12) :
    ∃ e : Equiv.Perm (Fin 13), U.map e.toEmbedding = smallSet ∧
      (U ∪ X).map e.toEmbedding = univ.erase 12 := by
  have hs : smallSet.card = 9 := by decide
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq U smallSet (hu.trans hs.symm)
  have hh : (U ∪ X).card < (Finset.univ : Finset (Fin 13)).card := by simp [hun]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  let p := e.trans (Equiv.swap (e y) 12)
  have hpy : p y = 12 := Equiv.swap_apply_left _ _
  refine ⟨p, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hu, hs])
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    have hv' : e v ∈ smallSet := he ▸ Finset.mem_map_of_mem e.toEmbedding hv
    have hne : e v ≠ e y := fun h => hy (Finset.mem_union_left _ ((e.injective h) ▸ hv))
    have h12 : e v ≠ 12 := fun h => (show (12 : Fin 13) ∉ smallSet by decide) (h ▸ hv')
    change Equiv.swap (e y) 12 (e v) ∈ smallSet
    rw [Equiv.swap_apply_of_ne_of_ne hne h12]
    exact hv'
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hun]; decide)
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    exact hy ((p.injective (h.trans hpy.symm)) ▸ hv)
private theorem solve_family {r : ℕ} {S Z : List (List ℕ)} (hrep : exhaustive r S)
    (hcol : audit S Z finishes) (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13))
    (hv : ∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5)
    (hl : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hc : H.card = r) (hu : (H.biUnion id).card = 9)
    (hun : (H.biUnion id ∪ X).card = 12) : paintable (insert X H) := by
  obtain ⟨e, he, he'⟩ := place (H.biUnion id) X hu hun
  let G := H.image (Finset.map e.toEmbedding)
  have hG : regular G := by
    constructor
    · intro A ha
      obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.card_map]
      refine ⟨hv a h, ?_⟩
      rw [← he]
      exact Finset.map_subset_map.mpr (fun i hi => Finset.mem_biUnion.mpr ⟨a, h, hi⟩)
    · intro A ha B hb hne
      obtain ⟨a, hma, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hmb, rfl⟩ := Finset.mem_image.mp hb
      rw [← Finset.map_inter, Finset.card_map]
      exact hl a hma b hmb (fun h => hne (congrArg (Finset.map e.toEmbedding) h))
  have hcg : G.card = r := (Finset.card_image_of_injective _
    (Finset.map_injective e.toEmbedding)).trans hc
  obtain ⟨L, hL, d, hd, hLd⟩ := hrep G hG hcg
  let p := e.trans d
  have hd' : smallSet.map d.toEmbedding = smallSet :=
    Finset.eq_of_subset_of_card_le (fixed_small d hd (Finset.Subset.refl _))
      (by rw [Finset.card_map])
  have hud : (univ.erase 12).map d.toEmbedding = univ.erase 12 := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1
      (d.injective (h.trans (hd 12 (by decide)).symm)), Finset.mem_univ _⟩
  have hout : smallSet ∪ X.map p.toEmbedding = univ.erase 12 := by
    have hh := congrArg (Finset.map d.toEmbedding) he'
    rw [Finset.map_union, he, Finset.map_union, hd', hud, Finset.map_map] at hh
    exact hh
  have hpriv : edge 3584 ⊆ X.map p.toEmbedding := by
    rw [show edge 3584 = (univ.erase 12) \ smallSet by decide, ← hout]
    intro i hi
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp h).resolve_left hn
  apply pullback p
  rw [Finset.image_insert, maps_twice]
  change paintable (insert (X.map p.toEmbedding) (G.image (Finset.map d.toEmbedding)))
  rw [hLd]
  exact ready hcol L hL _ hpriv
private abbrev Vertex := Fin 13
private abbrev Block := Finset Vertex
private abbrev Family := Finset Block
private def charge (a : Block) := a.card.choose 2 - 1
private lemma min_charge {a : Block} {n : ℕ} (h : n ≤ a.card) : n.choose 2 - 1 ≤ charge a :=
  Nat.sub_le_sub_right (Nat.choose_le_choose 2 h) 1
private lemma family_charge {F : Family} (h : ∀ a ∈ F, 3 ≤ a.card) :
    2 * F.card ≤ ∑ a ∈ F, charge a := by
  calc
    _ = ∑ _a ∈ F, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun a ha => min_charge (h a ha)
private lemma charge_after_erasure {G : Family} {x : Block} (hx : x ∈ G)
    (h : ∑ a ∈ G, charge a ≤ 23) :
    charge x + ∑ a ∈ G.erase x, charge a ≤ 23 := by
  rwa [add_sum_erase _ charge hx]
private lemma support_after_erasure {G : Family} {x : Block} (hx : x ∈ G) :
    x ∪ (G.erase x).biUnion id = G.biUnion id := by
  simpa only [biUnion_insert,id_eq] using
    congrArg (fun S : Family => S.biUnion id) (insert_erase hx)
private theorem dims {G : Family} {x : Block} (hx : x ∈ G)
    (hs : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (hc : ∑ a ∈ G, charge a ≤ 23)
    (hd : 6 ≤ G.card ∧ G.card ≤ 11 ∧ (G.biUnion id).card = 12)
    (k : ℕ) (hlo : 2561793878071224881821 ≤ k)
    (hhi : k < 2794684230623154416532)
    (hk : let p := ((G.erase x).biUnion id).card * 16 + (G.erase x).card
          p * 2 ^ 64 ≤ k ∧ k < p * 2 ^ 64 + 2 ^ 64) :
    ((G.erase x).biUnion id).card = 9 ∧ 5 ≤ (G.erase x).card ∧ (G.erase x).card ≤ 7 := by
  dsimp only at hk
  have hn := card_erase_of_mem hx
  have hu := card_union_le x ((G.erase x).biUnion id)
  rw [support_after_erasure hx] at hu
  have hp := family_charge (F := G.erase x) (fun a ha => (hs a (mem_of_mem_erase ha)).1)
  have hcost := charge_after_erasure hx hc
  by_cases h4 : 4 ≤ x.card
  · have hh : 5 ≤ charge x := min_charge h4
    omega
  · omega
private def reps0 : List (List ℕ) := [
  []]
private def reps1 : List (List ℕ) := [
  [448],
  [480],
  [496]]
private def reps2 : List (List ℕ) := [
  [56,448],
  [28,480],
  [14,496],
  [304,448],
  [280,480],
  [268,496],
  [30,480],
  [15,496],
  [284,480],
  [270,496],
  [271,496]]
private def reps3 : List (List ℕ) := [
  [7,56,448],
  [14,304,448],
  [7,280,480],
  [140,304,448],
  [134,280,480],
  [131,268,496],
  [19,28,480],
  [22,280,480],
  [131,284,480],
  [11,268,496],
  [168,304,448],
  [148,280,480],
  [138,268,496],
  [268,304,448],
  [262,280,480],
  [259,268,496],
  [30,273,480],
  [146,284,480],
  [137,270,496],
  [259,284,480],
  [147,284,480]]
private def reps4 : List (List ℕ) := [
  [67,140,304,448],
  [35,140,304,448],
  [7,168,304,448],
  [70,168,304,448],
  [67,148,280,480],
  [131,268,304,448],
  [11,148,280,480],
  [42,140,304,448],
  [21,134,280,480],
  [84,168,304,448],
  [74,148,280,480],
  [69,138,268,496],
  [168,262,304,448],
  [148,259,280,480],
  [73,146,284,480],
  [13,22,280,480],
  [14,148,280,480],
  [67,146,284,480],
  [19,148,280,480],
  [21,262,280,480],
  [7,138,268,496],
  [88,168,304,448],
  [76,148,280,480],
  [70,138,268,496],
  [100,168,304,448],
  [138,148,280,480],
  [133,138,268,496],
  [30,137,273,480],
  [74,146,284,480],
  [69,137,270,496],
  [82,148,280,480],
  [81,146,284,480],
  [146,259,284,480],
  [73,138,268,496],
  [259,268,304,448],
  [74,147,284,480]]
private def reps5 : List (List ℕ) := [
  [
    56,73,146,292,
    448],
  [
    84,168,259,304,
    448],
  [
    21,70,168,304,
    448],
  [
    11,84,168,304,
    448],
  [
    37,74,148,280,
    480],
  [
    84,131,168,304,
    448],
  [
    73,162,268,304,
    448],
  [
    7,88,168,304,
    448],
  [
    35,76,148,280,
    480],
  [
    67,148,168,304,
    448],
  [
    14,84,168,304,
    448],
  [
    14,67,148,280,
    480],
  [
    38,69,168,304,
    448],
  [
    88,168,262,304,
    448],
  [
    76,148,259,280,
    480],
  [
    100,168,259,304,
    448],
  [
    82,168,268,304,
    448],
  [
    73,148,262,280,
    480],
  [
    37,74,146,284,
    480],
  [
    41,82,148,280,
    480],
  [
    7,74,148,280,
    480],
  [
    19,76,148,280,
    480],
  [
    13,82,148,280,
    480],
  [
    11,148,262,280,
    480],
  [
    38,74,148,280,
    480],
  [
    35,69,138,268,
    496],
  [
    74,84,168,304,
    448],
  [
    69,74,148,280,
    480],
  [
    133,168,262,304,
    448],
  [
    11,21,134,280,
    480],
  [
    35,73,146,284,
    480],
  [
    13,74,148,280,
    480],
  [
    14,148,259,280,
    480],
  [
    100,146,168,304,
    448],
  [
    138,148,261,280,
    480],
  [
    84,168,268,304,
    448],
  [
    74,148,262,280,
    480],
  [
    69,138,259,268,
    496],
  [
    50,76,148,280,
    480],
  [
    49,74,146,284,
    480],
  [
    82,137,148,280,
    480],
  [
    73,146,259,284,
    480],
  [
    41,70,138,268,
    496],
  [
    35,100,168,304,
    448],
  [
    37,74,147,284,
    480],
  [
    14,19,148,280,
    480],
  [
    11,21,262,280,
    480],
  [
    14,82,148,280,
    480],
  [
    67,137,146,284,
    480],
  [
    13,138,148,280,
    480],
  [
    35,74,146,284,
    480],
  [
    35,81,146,284,
    480],
  [
    7,73,138,268,
    496],
  [
    88,100,168,304,
    448],
  [
    138,148,262,280,
    480],
  [
    133,138,259,268,
    496],
  [
    76,82,148,280,
    480],
  [
    81,146,259,284,
    480],
  [
    70,73,138,268,
    496],
  [
    74,81,146,284,
    480],
  [
    30,69,137,273,
    480],
  [
    38,74,146,284,
    480],
  [
    38,74,147,284,
    480],
  [
    74,146,259,284,
    480],
  [
    35,69,137,270,
    496],
  [
    49,82,148,280,
    480]]
private def reps6 : List (List ℕ) := [
  [
    7,56,73,146,
    292,448],
  [
    14,84,168,259,
    304,448],
  [
    104,140,146,261,
    304,448],
  [
    100,146,168,265,
    304,448],
  [
    84,168,259,268,
    304,448],
  [
    11,21,70,168,
    304,448],
  [
    22,76,168,259,
    304,448],
  [
    88,133,168,262,
    304,448],
  [
    84,133,168,266,
    304,448],
  [
    21,74,162,268,
    304,448],
  [
    7,82,168,268,
    304,448],
  [
    35,73,148,262,
    280,480],
  [
    69,82,168,268,
    304,448],
  [
    69,148,168,266,
    304,448],
  [
    76,148,168,259,
    304,448],
  [
    19,37,74,148,
    280,480],
  [
    44,82,148,259,
    280,480],
  [
    49,74,148,262,
    280,480],
  [
    37,74,84,168,
    304,448],
  [
    21,104,140,146,
    304,448],
  [
    82,100,168,265,
    304,448],
  [
    84,168,261,266,
    304,448],
  [
    67,148,168,268,
    304,448],
  [
    41,82,148,262,
    280,480],
  [
    13,84,98,168,
    304,448],
  [
    88,100,168,259,
    304,448],
  [
    70,148,168,266,
    304,448],
  [
    67,138,148,261,
    280,480],
  [
    13,84,168,266,
    304,448],
  [
    7,41,82,148,
    280,480],
  [
    14,41,82,148,
    280,480],
  [
    19,73,148,262,
    280,480],
  [
    37,70,88,168,
    304,448],
  [
    50,67,76,148,
    280,480],
  [
    38,74,81,148,
    280,480],
  [
    73,82,148,168,
    304,448],
  [
    100,148,168,266,
    304,448],
  [
    81,138,148,262,
    280,480],
  [
    88,168,259,268,
    304,448],
  [
    82,138,148,261,
    280,480],
  [
    49,76,138,148,
    280,480],
  [
    38,81,137,146,
    284,480],
  [
    37,74,146,259,
    284,480],
  [
    11,50,76,148,
    280,480],
  [
    11,82,148,261,
    280,480],
  [
    19,76,138,148,
    280,480],
  [
    14,49,82,148,
    280,480],
  [
    13,38,74,148,
    280,480],
  [
    21,41,70,138,
    268,496],
  [
    25,74,84,168,
    304,448],
  [
    38,74,84,168,
    304,448],
  [
    19,69,74,148,
    280,480],
  [
    73,82,100,168,
    304,448],
  [
    84,98,168,268,
    304,448],
  [
    74,81,148,262,
    280,480],
  [
    41,50,76,148,
    280,480],
  [
    49,69,74,146,
    284,480],
  [
    81,100,146,168,
    304,448],
  [
    13,19,74,148,
    280,480],
  [
    35,74,133,146,
    284,480],
  [
    14,82,137,148,
    280,480],
  [
    13,74,148,262,
    280,480],
  [
    19,138,148,261,
    280,480],
  [
    88,100,146,168,
    304,448],
  [
    76,82,137,148,
    280,480],
  [
    50,76,138,148,
    280,480],
  [
    41,70,133,138,
    268,496],
  [
    49,74,137,146,
    284,480],
  [
    49,76,82,148,
    280,480],
  [
    49,74,146,259,
    284,480],
  [
    38,74,81,146,
    284,480],
  [
    13,19,138,148,
    280,480],
  [
    35,74,81,146,
    284,480],
  [
    13,138,148,262,
    280,480],
  [
    88,100,148,168,
    304,448],
  [
    76,82,138,148,
    280,480],
  [
    70,73,133,138,
    268,496],
  [
    74,81,137,146,
    284,480],
  [
    74,81,146,259,
    284,480],
  [
    38,41,74,147,
    284,480],
  [
    30,35,69,137,
    273,480],
  [
    38,74,146,259,
    284,480]]
private def reps7 : List (List ℕ) := [
  [
    74,84,133,168,
    259,304,448],
  [
    37,74,84,168,
    259,304,448],
  [
    7,100,146,168,
    265,304,448],
  [
    70,97,148,168,
    266,304,448],
  [
    42,88,140,161,
    262,304,448],
  [
    84,98,145,168,
    268,304,448],
  [
    100,146,168,262,
    265,304,448],
  [
    88,100,146,168,
    265,304,448],
  [
    67,88,133,168,
    262,304,448],
  [
    69,74,148,168,
    259,304,448],
  [
    35,74,84,168,
    261,304,448],
  [
    35,69,88,168,
    262,304,448],
  [
    25,100,131,168,
    262,304,448],
  [
    11,100,146,168,
    261,304,448],
  [
    74,97,148,168,
    262,304,448],
  [
    35,88,133,168,
    262,304,448],
  [
    88,100,131,168,
    262,304,448],
  [
    41,81,138,148,
    262,280,480],
  [
    81,100,146,168,
    268,304,448],
  [
    100,146,168,259,
    268,304,448],
  [
    38,74,84,145,
    168,304,448],
  [
    37,84,134,168,
    266,304,448],
  [
    74,100,146,168,
    261,304,448],
  [
    49,76,138,148,
    259,280,480],
  [
    69,146,168,259,
    268,304,448],
  [
    14,81,100,146,
    168,304,448],
  [
    28,67,100,146,
    168,304,448],
  [
    88,100,146,168,
    261,304,448],
  [
    13,49,74,148,
    262,280,480],
  [
    49,82,138,148,
    261,280,480],
  [
    44,73,82,131,
    148,280,480],
  [
    50,76,138,148,
    261,280,480],
  [
    41,70,138,148,
    261,280,480],
  [
    14,82,100,168,
    265,304,448],
  [
    76,82,148,168,
    265,304,448],
  [
    84,134,145,168,
    266,304,448],
  [
    7,88,100,146,
    168,304,448],
  [
    88,100,148,168,
    259,304,448],
  [
    35,76,82,137,
    148,280,480],
  [
    49,76,138,148,
    262,280,480],
  [
    19,88,100,134,
    168,304,448],
  [
    88,100,168,259,
    268,304,448],
  [
    88,100,146,168,
    262,304,448],
  [
    76,82,137,148,
    259,280,480],
  [
    41,76,82,131,
    148,280,480],
  [
    11,49,76,148,
    262,280,480],
  [
    14,37,73,82,
    148,280,480],
  [
    13,81,138,148,
    262,280,480],
  [
    37,73,138,148,
    262,280,480],
  [
    73,82,148,168,
    268,304,448],
  [
    41,50,76,148,
    262,280,480],
  [
    88,100,168,261,
    266,304,448],
  [
    88,100,148,168,
    266,304,448],
  [
    76,82,138,148,
    261,280,480],
  [
    38,74,81,137,
    146,284,480],
  [
    49,76,82,138,
    148,280,480],
  [
    38,81,137,146,
    259,284,480],
  [
    7,41,50,76,
    148,280,480],
  [
    13,49,82,138,
    148,280,480],
  [
    11,50,76,148,
    262,280,480],
  [
    19,76,138,148,
    261,280,480],
  [
    19,76,138,148,
    262,280,480],
  [
    13,19,38,74,
    148,280,480],
  [
    21,41,70,138,
    259,268,496],
  [
    76,81,98,148,
    168,304,448],
  [
    38,74,84,97,
    168,304,448],
  [
    76,82,148,168,
    266,304,448],
  [
    70,73,138,148,
    261,280,480],
  [
    14,73,82,148,
    261,280,480],
  [
    50,76,81,138,
    148,280,480],
  [
    38,49,74,137,
    146,284,480],
  [
    49,69,74,146,
    259,284,480],
  [
    13,19,74,148,
    262,280,480],
  [
    35,74,81,133,
    146,284,480],
  [
    50,76,138,148,
    262,280,480],
  [
    41,70,133,138,
    259,268,496],
  [
    49,74,137,146,
    259,284,480],
  [
    38,74,81,146,
    259,284,480],
  [
    13,19,138,148,
    262,280,480],
  [
    35,74,81,137,
    146,284,480],
  [
    88,100,148,168,
    268,304,448],
  [
    76,82,138,148,
    262,280,480],
  [
    70,73,133,138,
    259,268,496],
  [
    74,81,137,146,
    259,284,480],
  [
    38,41,69,74,
    147,284,480]]
private def paths0 : List (List ℕ) := [
  [
    79869027525552599521296391,118554653744213537883684875,120972505374435597198557197,121123621092880226602450958,
    121048692903839333335302671,157240279827766539769872403,159658131457988599084744725,159809247176433228488638486,
    159734319122500332095668759,162075982953102672378200089,162227098671547301782093850,162152170752722394713555483,
    162378214254883942510362652,162303286471167024294396445,162312731195125564339913246,162308048216524564889863199,
    195925903749592437240889379,198343755379814496555761701,198494871098259125959655462,198419945206054179553542695,
    200761606874928569849217065,200912722593373199253110826,200837796836276242171429419,201063838176709839981379628,
    200988912554720871752270381,200998357278679411797787182,200993674435186530017870895,203179456208314859250253873,
    203330571926759488654147634,203255648331390360763367987,203481687510096129382416436,203406764049834990344208949,
    203416208773793530389725750,203411526065408645483988023,203632800931704950828826680,203557879633171633431773753,
    203567324357130173477290554,203562641783853277895984187,203576768945980724817691196,203572086507811818088956989,
    203572676794614977547732030,234611493083782731333894211,237029344714004790648766533,237180460432449420052660294,
    237105569127891673436258887,239447196209118863942221897,239598311927563493346115658,239523420758113736054145611,
    239749427510900134074384460,239674536476558365634986573,239683981200516905680503374,239679300518753906622727247,
    241865045542505153343258705,242016161260949782747152466,241941272253227854646084179,242167276844286423475421268,
    242092387971672484226925141,242101832695631024272441942,242097152148976022088844375,242318390265895244921831512,
    242243503555009127314489945,242252948278967667360006746,242248267867420654500840539,242262392867818218700407388,
    242257712591379194693813341,242258302878182354152588382,244282860288246779669643361,244433976006691409073537122,
    244359121586614748026896995,244585091590028049801805924,244510237305059377607737957,244519682029017917653254758,
    244515003644090865456514151,244736205011636871248216168,244661352888396020695302761,244670797612354560740819562,
    244666119362535497868510315,244680242201205112081220204,244675564086494038061483117,244676154373297197520258158,
    244887283845600576635142256,244812466310004872340701809,244821911033963412386218610,244817234945872178704811123,
    244831355622813963726619252,244826679669830718897783925,244827269956633878356558966,244840798049936695313302136,
    244836124258681272125621369,244836714545484431584396410,244837304697179602308564092,273296529015772447614173315,
    275714380645994506929045637,275865496364439136332939398,275791158462236586351919751,278132232141108580222501001,
    278283347859553209626394762,278209010092458648969806475,278434463442889850354663564,278360125810903278550647437,
    278369570534861818596164238,278364924440776943092630671,280550081474494869623537809,280701197192939499027431570,
    280626861587572767561745043,280852312776276139755700372,280777977306017397142586005,280787422029975937188102806,
    280782776070999058558747799,281003426197884961202110616,280929092889354040230150809,280938537613312580275667610,
    280933891789443690970743963,280947982202163131616068252,280943336513402231163716765,280943926800205390622491806,
    282967896220236495949922465,283119011938681125353816226,283044710920959660942557859,283270127522017766082085028,
    283195826639404290523398821,283205271363362830568915622,283200627566113901926417575,283421240943626587528495272,
    283346942222740933610963625,283356386946699473656480426,283351743284558534338413739,283365831535550024996881068,
    283361188008517074531386541,283361778295320233990161582,283572319777590292915421360,283498055644349785256362673,
    283507500368308325301879474,283502858867895215174714547,283516944957158876642280116,283512303591853755367687349,
    283512893878656914826462390,283526387384281608228963000,283521748180704308595524793,283522338467507468054299834,
    283522928619202638778467516,285385157563661580346589377,285536273282106209750483138,285462525666709018210075331,
    285687388865442850478751940,285613641385153647790916293,285623086109112187836433094,285618476899510458983646407,
    285838502287051671925162184,285764756968490290878481097,285774201692448830923997898,285769592617955091395642571,
    285783646281299382264398540,285779037341913631588615373,285779627628716791047390414,285989581121015377312088272,
    285915870390099142523880145,285925315114057682569396946,285920708201291772231943379,285934759702908233909797588,
    285930152925250312424916181,285930743212053471883691222,285944202130030965496480472,285939597514100865652753625,
    285940187800904025111528666,285940777952599195835696348,286140106552657104951312608,286066949224063210298671841,
    286076393948021750344188642,286071821622901107061163235,286085838536872301684589284,286081266346859647254136037,
    286081856633662806712911078,286095280963995033271272168,286090710935710200481973481,286091301222513359940748522,
    286091891374208530664916204,286104688803472641248723696,286100153362832954717897969,286100743649636114176673010,
    286101333801331284900840692,286101921791298635399431416,311972710512058138658341123,314390562142280197973213445,
    314541677860724827377107206,314476194396205423562195719,316808413637394271266668809,316959529355838900670562570,
    316894046026427486180082443,317110644939175541398831372,317045161744872115760923405,317054606468830655806440206,
    317050513777595757170787599,319226262970780560667705617,319377378689225190071599378,319311897521541604772021011,
    319528494272561830799868180,319463013239986234352861973,319472457963944774398378774,319468365407817872636904727,
    319679607694170652246278424,319614128823322877440426777,319623573547281417485943578,319619481126262505048900891,
    319633018136131968826344220,319628925850221045241873693,319629516137024204700648734,321644077716522186994090273,
    321795193434966816397984034,321729746854928498152833827,321946309018303457126252836,321880862573373127733674789,
    321890307297331667779191590,321886216902932716004574503,322097422439912278572663080,322031978156709770821239593,
    322041422880668310866756394,322037332621377348416570667,322050867469518862207157036,322046777345335888609543469,
    322047367632139048068318510,322248501273875983959589168,322183091578318622466638641,322192536302277162512155442,
    322188448204714029252871475,322201980891127713852556084,322197892928672569445844277,322198483215475728904619318,
    322211423318250445439238968,322207337517523122673681721,322207927804326282132456762,322208517956021452856624444,
    324061339059947271390757185,324212454778391900794650946,324147561600677855420351299,324363570361728541522919748,
    324298677319122485001192261,324308122043081025046709062,324304066236329273061803335,324514683783337362969329992,
    324449792902459128088757065,324459237626417668134273866,324455181954773905473799499,324468682215268219474674508,
    324464626678732445666772301,324465216965535605125547342,324665762617301068356256080,324600906324067979734156113,
    324610351048026519779672914,324606297538110586310100307,324619795636877071120073556,324615742262069126503073109,
    324616332548872285961848150,324629238063999802706756440,324625186850919679730910553,324625777137722839189685594,
    324626367289418009913853276,324816288048942795995480416,324751985158032047508947809,324761429881990587554464610,
    324757410959719921139320163,324770874470841138894865252,324766855683678461332292965,324767445970481620791068006,
    324780316897963870481548136,324776300272529014560130409,324776890559332174018905450,324777480711027344743073132,
    324789724737441478458999664,324785742699651768796054897,324786332986454928254829938,324786923138150098978997620,
    324787511128117449477588344,326469745966276761147408769,326620861684721390551302530,326564822944195711110611843,
    326771977268058031279571332,326715938662640340691452805,326725383386598880736969606,326721880982202325387445639,
    326923090689666852725981576,326867054245976983779017609,326876498969935523824534410,326872996700646957799441803,
    326885943558786075164935052,326882441424605497992414605,326883031711408657451189646,327074169523630558112907664,
    327018167667585835424416657,327027612391544375469933458,327024112283983638635742611,327037056980394926810334100,
    327033557007942178828715413,327034147294745338287490454,327046499407517658397016984,327043001596792732056552857,
    327043591883595891515327898,327044182035291062239495580,327224694955272285752132000,327169246501549903199208353,
    327178691225508443244725154,327175225705592973464962467,327188135814358994585125796,327184670429551513657935269,
    327185260716354673116710310,327197578241481726171808680,327194115018402066885772713,327194705305205226344547754,
    327195295456900397068715436,327206986080959334149260208,327203557445524821121697201,327204147732327980580472242,
    327204737884023151304639924,327205325873990501803230648,327366365949760436692844992,327319771933195496308999105,
    327329216657154036354515906,327326304539562839445603779,327338661246004587694916548,327335749263521379638576581,
    327336339550324539097351622,327348103673127319281599432,327345193852371932866414025,327345784139175092325189066,
    327346374290870263049356748,327357511512604927259050960,327354636279494687102338513,327355226566297846561113554,
    327355816717993017285281236,327356404707960367783871960,327366365949760436692845536,327364044118972536671700449,
    327364634405775696130475490,327365224557470866854643172,327365812547438217353233896,327366365949760436692846064]]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check0 : audit reps0 paths0 (fun L => grows L reps1) := by
  decide +kernel
private def paths1 : List (List ℕ) := [
  [
    327336157559863450490241031,327345602283821993042509835,327346192570625152619249677,327346229455106100789510158,
    121048692903839333335302671,327355046872672576469336083,327355637159475736046075925,327355674043956684216336406,
    159734319122500332095668759,327356227311170908185821209,327356264195651856356081690,162152170752722394713555483,
    327356300945024815762243612,162303286471167024294396445,162312731195125564339913246,162308048216524564889863199,
    327364489299795693093126179,327365079586598852669866021,327365116471079800840126502,198419945206054179553542695,
    327365669738294024809611305,327365706622774972979871786,200837796836276242171429419,327365743372147932386033708,
    200988912554720871752270381,200998357278679411797787182,200993674435186530017870895,327366257728261390407696433,
    327366294612742338577956914,203255648331390360763367987,327366331362115297984118836,203406764049834990344208949,
    203416208773793530389725750,203411526065408645483988023,327366365949760436692844600,203557879633171633431773753,
    203567324357130173477290554,203562641783853277895984187,203576768945980724817691196,203572086507811818088956989,
    203572676794614977547732030,252524019450313922981660227,252533464174272463174633029,252534054461075622633408070,
    237105569127891673436260423,252542908763123016402470473,252543499049926175861245514,239523420758113736054147147,
    252544089201621346585413196,239674536476558365634988109,239683981200516905680504910,239679300518753906622728783,
    252552351190245770638394961,252552941477048930097170002,241941272253227854646085715,252553531628744100821337684,
    242092387971672484226926677,242101832695631024272443478,242097152148976022088845911,252554119618711451319928408,
    242243503555009127314491481,242252948278967667360008282,242248267867420654500842075,242262392867818218700408924,
    242257712591379194693814877,242258302878182354152589918,252561759029723620207756897,252562349316526779666531938,
    244359121586614748026898531,252562939468221950390699620,244510237305059377607739493,244519682029017917653256294,
    244515003644090865456515687,252563527458189300889290344,244661352888396020695304297,244670797612354560740821098,
    244666119362535497868511851,244680242201205112081221740,244675564086494038061484653,244676154373297197520259694,
    252564080860511520228902512,244812466310004872340703345,244821911033963412386220146,244817234945872178704812659,
    244831355622813963726620788,244826679669830718897785461,244827269956633878356560502,244840798049936695313303672,
    244836124258681272125622905,244836714545484431584397946,244837304697179602308565628,291058529950596198623086211,
    291067974674554738816059013,291068564961357898274834054,275791158462236586351921287,291077419263405292043896457,
    291078009550208451502671498,278209010092458648969808011,291078599701903622226839180,278360125810903278550648973,
    278369570534861818596165774,278364924440776943092632207,291086861690528046279820945,291087451977331205738595986,
    280626861587572767561746579,291088042129026376462763668,280777977306017397142587541,280787422029975937188104342,
    280782776070999058558749335,291088630118993726961354392,280929092889354040230152345,280938537613312580275669146,
    280933891789443690970745499,280947982202163131616069788,280943336513402231163718301,280943926800205390622493342,
    291096269530005895849182881,291096859816809055307957922,283044710920959660942559395,291097449968504226032125604,
    283195826639404290523400357,283205271363362830568917158,283200627566113901926419111,291098037958471576530716328,
    283346942222740933610965161,283356386946699473656481962,283351743284558534338415275,283365831535550024996882604,
    283361188008517074531388077,283361778295320233990163118,291098591360793795870328496,283498055644349785256364209,
    283507500368308325301881010,283502858867895215174716083,283516944957158876642281652,283512303591853755367688885,
    283512893878656914826463926,283526387384281608228964536,283521748180704308595526329,283522338467507468054301370,
    283522928619202638778469052,327326304539562839445604099,327335749263521379638576901,327336339550324539097351942,
    314476194396205423562197255,327345193852371932866414345,327345784139175092325189386,316894046026427486180083979,
    327346374290870263049357068,317045161744872115760924941,317054606468830655806441742,317050513777595757170789135,
    327354636279494687102338833,327355226566297846561113874,319311897521541604772022547,327355816717993017285281556,
    319463013239986234352863509,319472457963944774398380310,319468365407817872636906263,327356404707960367783872280,
    319614128823322877440428313,319623573547281417485945114,319619481126262505048902427,319633018136131968826345756,
    319628925850221045241875229,319629516137024204700650270,327364044118972536671700769,327364634405775696130475810,
    321729746854928498152835363,327365224557470866854643492,321880862573373127733676325,321890307297331667779193126,
    321886216902932716004576039,327365812547438217353234216,322031978156709770821241129,322041422880668310866757930,
    322037332621377348416572203,322050867469518862207158572,322046777345335888609545005,322047367632139048068320046,
    327366365949760436692846384,322183091578318622466640177,322192536302277162512156978,322188448204714029252873011,
    322201980891127713852557620,322197892928672569445845813,322198483215475728904620854,322211423318250445439240504,
    322207337517523122673683257,322207927804326282132458298,322208517956021452856625980],
  [
    327365107418844540698886663,327365697705647702163063307,327365734590128650421797389,327365736886964460384682510,
    327365736346532496510422031,327366287857342896952050195,327366324741823845210784277,327366327038659655173669398,
    327366326633335688173587479,327366361491196805560664601,327366363788032615523549722,327366363517816637847899163,
    327366365949760436692845084,327366365814652447869766685,327366365949760436692847646,162308048216524564889865759,
    213886022715838197576108067,213886613002641357152847909,213886649887122305323108390,213886640834887045181870119,
    213887203154336529292593193,213887240038817477462853674,213887231121690206646046763,213887276788190436869015596,
    213887268006171154904780845,213887270303006964867665966,200993674435186530017874479,213887791144303894890678321,
    213887828028784843060938802,213887821273385401435033651,213887864778157802467100724,213887858157866349693767733,
    213887860454702159656652854,203411526065408645483991607,213887899365802941175826488,213887894907239310043648057,
    213887897204075120006533178,203562641783853277895987771,213887899365802941175828540,203572086507811818088960573,
    203572676794614977547735614,252562204210546776629184579,252562794497349936205924421,252562831381830884376184902,
    252562822329595624234946631,252563384649045108345669705,252563421533526056515930186,252563412616398785699123275,
    252563458282899015922092108,252563449500879733957857357,252563451797715543920742478,239679300518753906622730831,
    252563972639012473943754833,252564009523493422114015314,252564002768093980488110163,252564046272866381520177236,
    252564039652574928746844245,252564041949410738709729366,242097152148976022088847959,252564080860511520228903000,
    252564076401947889096724569,252564078698783699059609690,242248267867420654500844123,252564080860511520228905052,
    242257712591379194693816925,242258302878182354152591966,291096714710829052270610563,291097304997632211847350405,
    291097341882113160017610886,291097332829877899876372615,291097895149327383987095689,291097932033808332157356170,
    291097923116681061340549259,291097968783181291563518092,291097960001162009599283341,291097962297997819562168462,
    278364924440776943092634255,291098483139294749585180817,291098520023775697755441298,291098513268376256129536147,
    291098556773148657161603220,291098550152857204388270229,291098552449693014351155350,280782776070999058558751383,
    291098591360793795870328984,291098586902230164738150553,291098589199065974701035674,280933891789443690970747547,
    291098591360793795870331036,280943336513402231163720349,280943926800205390622495390,327364489299795693093128451,
    327365079586598852669868293,327365116471079800840128774,327365107418844540698890503,327365669738294024809613577,
    327365706622774972979874058,327365697705647702163067147,327365743372147932386035980,327365734590128650421801229,
    327365736886964460384686350,317050513777595757170791183,327366257728261390407698705,327366294612742338577959186,
    327366287857342896952054035,327366331362115297984121108,327366324741823845210788117,327366327038659655173673238,
    319468365407817872636908311,327366365949760436692846872,327366361491196805560668441,327366363788032615523553562,
    319619481126262505048904475,327366365949760436692848924,319628925850221045241877277,319629516137024204700652318],
  [
    327366326633335688173585415,327366363517816637847897099,327366365814652447869764621,327366365949760436692845582,
    327366365949760436692848143,175202785341527111154010643,175202822226008059412744725,175202824522843869375629846,
    175202824117519902375547415,175202858975381019762625049,175202861272216829725510170,175202861002000852049859099,
    175202863433944650894805532,175202863298836662071726621,175202863433944650894807582,175202863433944650894808095,
    213887821273385401435032099,213887858157866349693766181,213887860454702159656651302,213887860049378192656568871,
    213887894907239310043646505,213887897204075120006531626,213887896933859142330880555,213887899365802941175826988,
    213887899230694952352748077,213887899365802941175829038,213887899365802941175829551,252564002768093980488108611,
    252564039652574928746842693,252564041949410738709727814,252564041544086771709645383,252564076401947889096723017,
    252564078698783699059608138,252564078428567721383957067,252564080860511520228903500,252564080725403531405824589,
    252564080860511520228905550,252564080860511520228906063,291098513268376256129534595,291098550152857204388268677,
    291098552449693014351153798,291098552044369047351071367,291098586902230164738149001,291098589199065974701034122,
    291098588928849997025383051,291098591360793795870329484,291098591225685807047250573,291098591360793795870331534,
    291098591360793795870332047,327366287857342896952052483,327366324741823845210786565,327366327038659655173671686,
    327366326633335688173589255,327366361491196805560666889,327366363788032615523552010,327366363517816637847900939,
    327366365949760436692847372,327366365814652447869768461,327366365949760436692849422,327366365949760436692849935]]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check1 : audit reps1 paths1 (fun L => grows L reps2) := by
  decide +kernel
private def paths2 : List (List ℕ) := [
  [
    327366365949760436692844551,128760356695197952755892747,128769801419156492948865549,128770391705959652407640590,
    121046816252674379438752783,167294867195414273805779475,167304311919372813998752277,167304902206175973457527318,
    159732405586854405875565591,203562641783853277895983651,203572086507811818088956453,203572676794614977547731494,
    198417441518712696156587047,252524019450313922981659203,252533464174272463174632005,252534054461075622633407046,
    237105569127891673436259399,239447196209118863942223433,239598311927563493346117194,239523420758113736054147147,
    239749427510900134074385996,239674536476558365634988109,239683981200516905680504910,239679300518753906622728783,
    241865045542505153343260241,242016161260949782747154002,241941272253227854646085715,242167276844286423475422804,
    242092387971672484226926677,242101832695631024272443478,242097152148976022088845911,244282860288246779669644897,
    244433976006691409073538658,244359121586614748026898531,244585091590028049801807460,244510237305059377607739493,
    244519682029017917653256294,244515003644090865456515687,291058529950596198623085187,291067974674554738816057989,
    291068564961357898274833030,275791158462236586351920263,278132232141108580222502537,278283347859553209626396298,
    278209010092458648969808011,278434463442889850354665100,278360125810903278550648973,278369570534861818596165774,
    278364924440776943092632207,280550081474494869623539345,280701197192939499027433106,280626861587572767561746579,
    280852312776276139755701908,280777977306017397142587541,280787422029975937188104342,280782776070999058558749335,
    282967896220236495949924001,283119011938681125353817762,283044710920959660942559395,283270127522017766082086564,
    283195826639404290523400357,283205271363362830568917158,283200627566113901926419111,327326304539562839445603075,
    327335749263521379638575877,327336339550324539097350918,314476194396205423562196231,316808413637394271266670345,
    316959529355838900670564106,316894046026427486180083979,317110644939175541398832908,317045161744872115760924941,
    317054606468830655806441742,317050513777595757170789135,319226262970780560667707153,319377378689225190071600914,
    319311897521541604772022547,319528494272561830799869716,319463013239986234352863509,319472457963944774398380310,
    319468365407817872636906263,321644077716522186994091809,321795193434966816397985570,321729746854928498152835363,
    321946309018303457126254372,321880862573373127733676325,321890307297331667779193126,321886216902932716004576039],
  [
    327365224557470866854644743,327365812547438217353235467,327366365949760436692847635,213886022715838197576107043,
    213886613002641357152849445,213886649887122305323109926,198419945206054179553546279,213887203154336529292594729,
    213887240038817477462855210,200837796836276242171433003,213887791144303894890679857,213887828028784843060940338,
    203255648331390360763371571,252562204210546776629183555,252562794497349936205925957,252562831381830884376186438,
    237105569127891673436262471,252563384649045108345671241,252563421533526056515931722,239523420758113736054149195,
    252563972639012473943756369,252564009523493422114016850,241941272253227854646087763,291096714710829052270609539,
    291097304997632211847351941,291097341882113160017612422,275791158462236586351923335,291097895149327383987097225,
    291097932033808332157357706,278209010092458648969810059,291098483139294749585182353,291098520023775697755442834,
    280626861587572767561748627,327364489299795693093127427,327365079586598852669869829,327365116471079800840130310,
    314476194396205423562199303,327365669738294024809615113,327365706622774972979875594,316894046026427486180086027,
    327366257728261390407700241,327366294612742338577960722,319311897521541604772024595],
  [
    175202785341527111154012691,175202822226008059412746773,175202858975381019762627097,213887821273385401435034147,
    213887858157866349693768229,213887894907239310043648553,252564002768093980488110659,252564039652574928746844741,
    252564076401947889096725065,291098513268376256129536643,291098550152857204388270725,291098586902230164738151049,
    327366287857342896952054531,327366324741823845210788613,327366361491196805560668937],
  [
    327366326633335688173584903,327366363517816637847896587,327366365814652447869764109,327366365949760436692845070,
    121048692903839333335305231,319981687269680885667202579,319981724154161833925936661,319981726450997643888821782,
    159734247785445126029577751,319981760903534794275816985,319981763200370604238702106,162152099415667188647464475,
    319981765362098425407997468,162303215134111818228305437,162312659858070358273822238,162308043757923825275638303,
    322248423181458444218795555,322248460065939392477529637,322248462362775202440414758,198419837119625756446166567,
    322248496815312352827409961,322248499112148162790295082,200837688749847819064053291,322248501273875983959590444,
    200988804468292448644894253,200998249192250988690411054,200993667679749722746655279,325099551945532481900643907,
    325099588830013430159377989,325099591126849240122263110,237105569127891673436261959,325099625579386390509258313,
    325099627876222200472143434,239523420758113736054148683,325099630037950021641438796,239674536476558365634989645,
    239683981200516905680506446,239679300518753906622730831,325090667379295465922499665,325090704263776414092760146,
    241941272253227854646089299,325090741013149373498922068,242092387971672484226930261,242101832695631024272447062,
    242097152148976022088849495,325090775600794512207647832,242243503555009127314495065,242252948278967667360011866,
    242248267867420654500845659,242262392867818218700412508,242257712591379194693818461,242258302878182354152593502,
    325099521816450975356294241,325099558700931923526554722,244359121586614748026902115,325099595450304882932716644,
    244510237305059377607743077,244519682029017917653259878,244515003644090865456519271,325099630037950021641442408,
    244661352888396020695307881,244670797612354560740824682,244666119362535497868515435,244680242201205112081225324,
    244675564086494038061488237,244676154373297197520263278,327366287857342896952051331,327366324741823845210785413,
    327366327038659655173670534,275791158462236586351922823,327366361491196805560665737,327366363788032615523550858,
    278209010092458648969809547,327366365949760436692846220,278360125810903278550650509,278369570534861818596167310,
    278364924440776943092634255,327357403291105880973907089,327357440175586829144167570,280626861587572767561750163,
    327357476924959788550329492,280777977306017397142591125,280787422029975937188107926,280782776070999058558752919,
    327357511512604927259055256,280929092889354040230155929,280938537613312580275672730,280933891789443690970749083,
    280947982202163131616073372,280943336513402231163721885,280943926800205390622496926,327366257728261390407701665,
    327366294612742338577962146,283044710920959660942562979,327366331362115297984124068,283195826639404290523403941,
    283205271363362830568920742,283200627566113901926422695,327366365949760436692849832,283346942222740933610968745,
    283356386946699473656485546,283351743284558534338418859,283365831535550024996886188,283361188008517074531391661,
    283361778295320233990166702,327366287857342896952056579,327366324741823845210790661,327366327038659655173675782,
    314476194396205423562202375,327366361491196805560670985,327366363788032615523556106,316894046026427486180089099,
    327366365949760436692851468,317045161744872115760930061,317054606468830655806446862,317050513777595757170794255],
  [
    327366365949760436692845575,327365810115494418508287499,327365812412330228530155021,327365812547438217353235982,
    327365736346532496510427151,327366363517816637847899667,327366365814652447869767189,327366365949760436692848150,
    327366326633335688173592599,322691220699738580568901667,322691222996574390590769189,322691223131682379413850150,
    213886640834887045181870119,322690665270796528942061097,322690667567632338904946218,213887231121690206646051371,
    322690669729360160074241580,213887268006171154904785453,213887270303006964867670574,200993674435186530017879087,
    322691218673118748281673265,322691220969954558244558386,213887821273385401435038259,322691223131682379413853748,
    213887858157866349693772341,213887860454702159656657462,203411526065408645483996215,325099627606006222796490819,
    325099629902842032818358341,325099630037950021641439302,252562822329595624234946631,325099072177064171169650249,
    325099074473899981132535370,252563412616398785699127883,325099076635627802301830732,252563449500879733957861965,
    252563451797715543920747086,239679300518753906622735439,325099625579386390509262417,325099627876222200472147538,
    252564002768093980488114771,325099630037950021641442900,252564039652574928746848853,252564041949410738709733974,
    242097152148976022088852567,327366363517816637847898243,327366365814652447869765765,327366365949760436692846726,
    291097332829877899876372615,327365808088874586221057673,327365810385710396183942794,291097923116681061340553867,
    327365812547438217353238156,291097960001162009599287949,291097962297997819562173070,278364924440776943092638863,
    327366361491196805560669841,327366363788032615523554962,291098513268376256129540755,327366365949760436692850324,
    291098550152857204388274837,291098552449693014351159958,280782776070999058558755991,327366363517816637847903491,
    327366365814652447869771013,327366365949760436692851974,327365107418844540698896135],
  [
    327366331362115297984123399,327366365949760436692849163,320273961788263093223033363,320273927065509965691230229,
    320273927200617954514311190,175202824117519902375552023,320273961653155104399955993,320273961788263093223036954,
    175202861002000852049863707,322691223131682379413850659,322691188408929251882047525,322691188544037240705128486,
    213887860049378192656573479,322691222996574390590773289,322691223131682379413854250,213887896933859142330885163,
    325099630037950021641439811,325099595315196894109636677,325099595450304882932717638,252564041544086771709649991,
    325099629902842032818362441,325099630037950021641443402,252564078428567721383961675,327366365949760436692847235,
    327366331227007309161044101,327366331362115297984125062,291098552044369047351075975,327366365814652447869769865,
    327366365949760436692850826,291098588928849997025387659,327366365949760436692852483],
  [
    213886167821818200613462051,213886757973513371337629733,213887345963480721836220457,213887899365802941175832625,
    252562349316526779666538563,252562939468221950390706245,252563527458189300889296969,252564080860511520228909137,
    291096859816809055307964547,291097449968504226032132229,291098037958471576530722953,291098591360793795870335121,
    327364634405775696130482435,327365224557470866854650117,327365812547438217353240841,327366365949760436692853009],
  [],
  [
    314957875318091011005091847,317366282224354531070709771,319633018136131968826347539,322691223131682379413852195,
    322690081604284820752572965,322690081739392809575653926,322690081739392809575655463,322690669594252171251163689,
    322690669729360160074244650,322690669729360160074246187,322691222996574390590775857,322691223131682379413856818,
    322691223131682379413858355,325099630037950021641441347,325098488510552462980162117,325098488645660451803243078,
    325098488645660451803244615,325099076500519813478752841,325099076635627802301833802,325099076635627802301835339,
    325099629902842032818365009,325099630037950021641445970,325099630037950021641447507,327366365949760436692848771,
    327365224422362878031569541,327365224557470866854650502,327365224557470866854652039,327365812412330228530160265,
    327365812547438217353241226,327365812547438217353242763,327366365814652447869772433,327366365949760436692853394,
    327366365949760436692854931,327366365949760436692854531],
  [
    320273890451244995108152339,320273927200617954514314261,320273961788263093223040025,322691151794664281298969635,
    322691188544037240705131557,322691223131682379413857321,325099558700931923526558787,325099595450304882932720709,
    325099630037950021641446473,327366294612742338577966211,327366331362115297984128133,327366365949760436692853897],
  []]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check2 : audit reps2 paths2 (fun L => grows L reps3) := by
  decide +kernel
private def paths3 : List (List ℕ) := [
  [
    239447196209118863942221897,239598311927563493346115658,239749427510900134074384460,241865045542505153343258705,
    242016161260949782747152466,242167276844286423475421268,244282860288246779669643361,244433976006691409073537122,
    244585091590028049801805924,278132232141108580222501001,278283347859553209626394762,278434463442889850354663564,
    280550081474494869623537809,280701197192939499027431570,280852312776276139755700372,282967896220236495949922465,
    283119011938681125353816226,283270127522017766082085028,316808413637394271266668809,316959529355838900670562570,
    317110644939175541398831372,319226262970780560667705617,319377378689225190071599378,319528494272561830799868180,
    321644077716522186994090273,321795193434966816397984034,321946309018303457126252836],
  [
    174850613938618028373049875,174860058662576568566022677,174869503251427121793860121,213385124438834591014847011,
    213394569162793131207819813,213404013751643684435657257,252524019450313922981659203,252533464174272463174632005,
    252542908763123016402469449,325090667379295465922495569,242016161260949782747154002,241941272253227854646085715,
    242167276844286423475422804,242092387971672484226926677,242318390265895244921833048,242243503555009127314491481,
    325099521816450975356290145,244433976006691409073538658,244359121586614748026898531,244585091590028049801807460,
    244510237305059377607739493,244736205011636871248217704,244661352888396020695304297,291058529950596198623085187,
    291067974674554738816057989,291077419263405292043895433,327357403291105880973902993,280701197192939499027433106,
    280626861587572767561746579,280852312776276139755701908,280777977306017397142587541,281003426197884961202112152,
    280929092889354040230152345,327366257728261390407697569,283119011938681125353817762,283044710920959660942559395,
    283270127522017766082086564,283195826639404290523400357,283421240943626587528496808,283346942222740933610965161,
    311972710512058138658343683,314390562142280197973216005,316808413637394271266671369],
  [
    213887203154336529292594217,213887240038817477462854698,213887276788190436869016620,213887791144303894890679345,
    213887828028784843060939826,213887864778157802467101748,252563384649045108345670729,252563421533526056515931210,
    252563458282899015922093132,252563972639012473943755857,252564009523493422114016338,252564046272866381520178260,
    291097895149327383987096713,291097932033808332157357194,291097968783181291563519116,291098483139294749585181841,
    291098520023775697755442322,291098556773148657161604244],
  [
    291069745264748241138745863,291078599701903622226838027,327357511512604927259050515,327357476789851799727246869,
    327357476924959788550327830,159734247380118961079848983,327357511377496938435972633,327357511512604927259053594,
    162152098875233034373304347,327366365949760436692845091,327366331227007309161041445,327366331362115297984122406,
    198419836714299591496437799,327366365814652447869767209,327366365949760436692848170,200837688209413664789893163,
    327366365949760436692844611,286536091720387520373327429,286536128604868468543587910,237105011266477920516443207,
    286544946157542901461419593,286544983042023849631680074,239522860599864172168744011,325090667379295465922496081,
    325090704263776414092756562,241941272253227854646086739,252553531628744100821340756,242092387971672484226929749,
    242101832695631024272446550,242097152148976022088848983,252554119618711451319931480,242243503555009127314494553,
    242252948278967667360011354,242248267867420654500845147,325099521816450975356290657,325099558700931923526551138,
    244359121586614748026899555,252562939468221950390702692,244510237305059377607742565,244519682029017917653259366,
    244515003644090865456518759,252563527458189300889293416,244661352888396020695307369,244670797612354560740824170,
    244666119362535497868514923,291078443517068252964719235,291086861690528046279825553,291087451977331205738600594,
    280626861587572767561751187,291096269530005895849187489,291096859816809055307962530,283044710920959660942564003,
    327366287857342896952052483,327335677926503137134778629,327336268213306296593553670,314476189937641647510264583,
    327345085765980730012735753,327345676052783889471510794,316894039271027899162565387],
  [
    327365810385710396183941131,327365812547438217353236493,327366363788032615523553299,327366365949760436692848661,
    284154900697172435995461667,284155454099494647313467429,322690665270796528942057513,213887240038817477462856746,
    213887231121690206646049835,213887276788190436869018668,213887268006171154904783917,322691218673118748281669681,
    213887828028784843060941874,213887821273385401435036723,213887864778157802467103796,213887858157866349693770805,
    286563307603440078223050819,286563861005762289541056581,325099072177064171169646665,252563421533526056515933258,
    252563412616398785699126347,252563458282899015922095180,252563449500879733957860429,325099625579386390509258833,
    252564009523493422114018386,252564002768093980488113235,252564046272866381520180308,252564039652574928746847317,
    291097895149327383987100297,291098483139294749585185425,327364484841232052936645379,327365072831199402491517701],
  [
    175202822226008059412747797,175202824522843869375632918,175202858975381019762628121,175202861272216829725513242,
    213887858157866349693769253,213887860454702159656654374,213887894907239310043649577,213887897204075120006534698,
    252564039652574928746845765,252564041949410738709730886,252564076401947889096726089,252564078698783699059611210],
  [
    213886613002641357152853541,213886649887122305323114022,213887203154336529292598825,213887240038817477462859306,
    252562794497349936205930053,252562831381830884376190534,252563384649045108345675337,252563421533526056515935818,
    291097304997632211847356037,291097341882113160017616518,291097895149327383987101321,291097932033808332157361802,
    327365079586598852669873925,327365116471079800840134406,327365669738294024809619209,327365706622774972979879690],
  [
    327366363788032615523556875,327366365949760436692852237,322691220699738580568903715,322691222996574390590771237,
    322690665270796528942058537,322690667567632338904948778,200837796836276242171437611,322690669729360160074244140,
    200988912554720871752278573,322691218673118748281676849,325099627606006222796492867,325099629902842032818360389,
    325099072177064171169647689,325099074473899981132537930,239523420758113736054153803,325099076635627802301833292,
    239674536476558365634994765,325099625579386390509266001,327366363517816637847900291,327366365814652447869767813,
    327365808088874586221055113,327365810385710396183945354,278209010092458648969814667,327365812547438217353240716,
    278360125810903278550655629,327366361491196805560673425,327366363517816637847906051,327366365814652447869773573],
  [
    322690081604284820752572965,322690081739392809575653926,322690669594252171251163689,322690669729360160074244650,
    322691222996574390590775857,322691223131682379413856818,325098488510552462980162117,325098488645660451803243078,
    325099076500519813478752841,325099076635627802301833802,325099629902842032818365009,325099630037950021641445970],
  [
    320273927065509965691234325,320273927200617954514315286,322691188408929251882051621,322691188544037240705132582,
    325099595315196894109640773,325099595450304882932721734,327366331227007309161048197,327366331362115297984129158],
  [
    327366365949760436692845575,283421238511682788683548171,283421240808518598705415693,283421240943626587528496654,
    121048033575761246614593039,322248498841932185114641939,322248501138767995136509461,322248501273875983959590422,
    159734247785445126029581847,213443512842464082243359257,213443515139299892206244378,162150439208137742273355803,
    213443517301027713375539740,162301554926582371854196765,162310999650540911899713566,162307939994425598144948255,
    213443514869083914530592803,213443517165919724552460325,213443517301027713375541286,198419836714299591496443431,
    327366363517816637847897667,327366365814652447869765189,327366365949760436692846150,237105569127891673436266055,
    291098033499907945398538825,291098035796743755361423946,239522867355263759186272331,291098037958471576530719308,
    239673983073708388767113293,239683427797666928812630094,239679265930581002835994703,327366361491196805560668753,
    327366363788032615523553874,241941272253227854646091859,327366365949760436692849236,242092387971672484226932821,
    242101832695631024272449622,242097152148976022088853591,327366365949760436692855384,242243503555009127314500697,
    242252948278967667360017498,242248267867420654500851291,242262392867818218700418140,242257712591379194693824093,
    242258302878182354152599134,327366361491196805560676449,327366363788032615523561570,244359121586614748026909283,
    327366365949760436692856932,244510237305059377607750245,244519682029017917653267046,244515003644090865456526439,
    291098035526527777685772419,291098037823363587707639941,291098037958471576530720902,275791158327128589477750407,
    322248496815312352827420817,322248499112148162790305938,171823503234573766266335891,322248501273875983959601300,
    171974618953018395847176853,171984063676976935892693654,171979450143917374330909847,327366363517816637847902467,
    327366365814652447869769989,327366365949760436692850950,314476194396205423562204935,283421236485062956396327177,
    283421238781898766359212298,135555138496022960767906571,283421240943626587528507660,135706254214467590348747533,
    135715698938426130394264334,135711638673108548826182927],
  [
    291098556773148657161604103,327366365949760436692847627,327366365814652447869771789,327366365949760436692852750,
    327365736346532496510432783,327366365949760436692853779,327224694955272285752133667,290956885643552517397812261,
    290956885778660506220893222,211619904922581849897968167,327224694820164296929055785,327224694955272285752136746,
    213887231121690206646051371,327224694955272285752142892,213887268006171154904791085,213887270303006964867676206,
    200993674435186530017884719,327224694820164296929066033,327224694955272285752146994,213887821273385401435045427,
    327366365949760436692846659,291098556638040668338525253,291098556773148657161606214,250296086417290428951044679,
    327366365814652447869768777,327366365949760436692849738,252563412616398785699127883,327366365949760436692855884,
    252563449500879733957867597,252563451797715543920752718,239679300518753906622741071,327366365814652447869779025,
    327366365949760436692859986,252564002768093980488121939,291098556773148657161607811,327366365814652447869776521,
    327366365949760436692857482,291097923116681061340561547,327366365949760436692851459,291098556638040668338533125,
    291098556773148657161614086,327365107418844540698902791],
  [
    327366365949760436692854791,290806392772936096121099795,327074169523630558112912917,327074169523630558112919062,
    175202824117519902375557655,327074169523630558112924185,290956918204577823760324131,327224694955272285752137253,
    327224694955272285752143398,213887860049378192656579111,327224694955272285752148521,291098589199065974701037123,
    327366365949760436692850245,327366365949760436692856390,252564041544086771709655623,327366365949760436692861513,
    327366365949760436692857989,291098589199065974701044995],
  [
    314843909027398111192943111,317110644939175541398833675,319981765362098425407998483,319932672388060246733887509,
    319932709272541194904147990,159734238733172492693283863,319941526825215627821979673,319941563709696575992240154,
    162152088066558744345584667,322248501273875983959591459,322199408299837805285480485,322199445184318753455740966,
    198419828067353123109872679,322208262736993186373572649,322208299621474134543833130,200837677400739374762173483,
    325099630037950021641439811,325070602221659356479756357,325070639106140304650016838,237105564669327897384330311,
    325079456658814737567848521,325079493543295685738109002,239523414002714149036631115,325090667379295465922500689,
    325090704263776414092761170,241941272253227854646092883,242167276844286423475433556,242092387971672484226939989,
    242101832695631024272456790,242097152148976022088860247,242318390265895244921843800,242243503555009127314504793,
    242252948278967667360021594,242248267867420654500856411,325099521816450975356295265,325099558700931923526555746,
    244359121586614748026905699,244585091590028049801818212,244510237305059377607752805,244519682029017917653269606,
    244515003644090865456530023,244736205011636871248228456,244661352888396020695317609,244670797612354560740834410,
    244666119362535497868526187,327366365949760436692847235,327337338133469771531163781,327337375017950719701424262,
    275791154003672810299991175,327346192570625152619255945,327346229455106100789516426,278209003337059061952291979,
    327357403291105880973908113,327357440175586829144168594,280626861587572767561753747,280852312776276139755712660,
    280777977306017397142600853,280787422029975937188117654,280782776070999058558763671,281003426197884961202122904,
    280929092889354040230165657,280938537613312580275682458,280933891789443690970759835,327366257728261390407702689,
    327366294612742338577963170,283044710920959660942566563,283270127522017766082097316,283195826639404290523413669,
    283205271363362830568930470,283200627566113901926433447,283421240943626587528507560,283346942222740933610978473,
    283356386946699473656495274,283351743284558534338429611,327366365949760436692862211],
  [
    327365810385710396183946763,327365812547438217353242125,327366363788032615523558931,327366365949760436692854293,
    322689411198444272101890595,322689964600766483419896357,322690665270796528942062121,213887240038817477462864426,
    200837796836276242171444779,213887276788190436869026348,200988912554720871752285741,322691218673118748281674289,
    213887828028784843060949554,203255648331390360763383347,213887864778157802467111476,203406764049834990344224309,
    325097818104711914329479747,325098371507034125647485509,325099072177064171169651273,252563421533526056515940938,
    239523420758113736054160971,252563458282899015922102860,239674536476558365635001933,325099625579386390509263441,
    252564009523493422114026066,241941272253227854646099539,252564046272866381520187988,242092387971672484226940501,
    327364554016522329380887171,327365107418844540698892933,327365808088874586221058697,291097932033808332157366922,
    278209010092458648969821835,291097968783181291563528844,278360125810903278550662797,327366361491196805560670865,
    291098520023775697755452050,280626861587572767561760403,291098556773148657161613972,280777977306017397142601365],
  [
    175202822226008059412755477,175202824522843869375640598,175202858975381019762635801,175202861272216829725520922,
    213887858157866349693776933,213887860454702159656662054,213887894907239310043657257,213887897204075120006542378,
    252564039652574928746853445,252564041949410738709738566,252564076401947889096733769,252564078698783699059618890,
    291098550152857204388279429,291098552449693014351164550,291098586902230164738159753,291098589199065974701044874],
  [
    322691151794664281298974243,322691188544037240705136165,322691223131682379413861929,325099558700931923526563395,
    325099595450304882932725317,325099630037950021641451081,327366294612742338577970819,327366331362115297984132741,
    327366365949760436692858505],
  [
    319491347141645878966624775,319633018136131968826352139,327224694955272285752140323,327224660367627147043413029,
    327224660367627147043420198,322690081739392809575663143,327224694955272285752138793,327224694955272285752145962,
    322690669729360160074253867,327224694955272285752147505,327366365949760436692853315,327366331362115297984126021,
    327366331362115297984133190,325098488645660451803252295,327366365949760436692851785,327366365949760436692858954,
    325099076635627802301843019,327366365949760436692860497,319491347141645878966632069,319633018136131968826359433,
    327366365949760436692861187],
  [
    327074167361902736943626771,327074169523630558112922133,327224692793544464582851107,327224694955272285752146469,
    327366363788032615523564099,327366365949760436692859461],
  [
    322690081604284820752580645,322690081739392809575661606,322690669594252171251171369,322690669729360160074252330,
    322691222996574390590783537,322691223131682379413864498,325098488510552462980169797,325098488645660451803250758,
    325099076500519813478760521,325099076635627802301841482,325099629902842032818372689,325099630037950021641453650,
    327365224422362878031577221,327365224557470866854658182,327365812412330228530167945,327365812547438217353248906,
    327366365814652447869780113,327366365949760436692861074],
  [
    327224660232519158220342821,327224660367627147043423782,327224694820164296929068585,327224694955272285752149546,
    327366331227007309161055813,327366331362115297984136774,327366365814652447869781577,327366365949760436692862538]]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check3 : audit reps3 paths3 (fun L => grows L reps4) := by
  decide +kernel
private def paths4 : List (List ℕ) := [
  [
    327355637159475736046075925,327355674043956684216336406,327356227311170908185821209,327356264195651856356081690,
    327365079586598852669866021,327365116471079800840126502,327365669738294024809611305,327365706622774972979871786,
    252553531628744100821336660,252554119618711451319927384,252562939468221950390698596,252563527458189300889289320,
    291086857231964414616797841,291087445221931764112687762,291096265071442264186159777,291096853061409613682049698,
    327335668874267740095382277,327336256864235089591272198,327345076713745332973339401,327345664703712682469229322],
  [
    168041923447607409251058709,168051331287085001126315030,168042513734410570715235353,168051921573888162590491674,
    250266656924949025386923077,250267247211752184845698118,250276064764426618264880201,250276655051229777723655242,
    174897826074238275820193361,174898414064205625316083282,252553531628744100821337684,242092387971672484226926677,
    242101832695631024272443478,252554119618711451319928408,242243503555009127314491481,242252948278967667360008282,
    244585091590028049801808484,244736205011636871248218728,171746199848255163583957649,171897313269863983024966290,
    314390562142280197973216517,314541677860724827377110278,316808413637394271266671881,316959529355838900670565642],
  [
    204340943920261687639672345,204340980804742635809932826,204341017554115595216094748,286546714450900875580147273,
    286546751335381823750407754,286546788084754783156569676,325090667379295465922496081,325090704263776414092756562,
    325090741013149373498918484,327366365949760436692848216,242243503555009127314493529,242252948278967667360010330,
    242262392867818218700410972,244282860288246779669647969,244433976006691409073541730,244585091590028049801810532,
    171746204306818795246981777,171897320025263424650875538,172048435608600065379144340,135468987292312672773346057,
    135620103010757302177239818,135771218594093942905508620],
  [
    291098035796743755361420299,291098037958471576530715661,327366363788032615523550227,327366365949760436692845589,
    213443512842464082243356185,213443515139299892206244890,162150439208137742273353243,213443517301027713375540252,
    162301554926582371854194205,327366363517816637847902243,327366365814652447869769765,286546714450900875580148297,
    325090667379295465922497105,252554119618711451319933528,242243503555009127314496601,252561759029723620207763041,
    291097923116681061340548227,291097960001162009599282309,327366361491196805560668817,291087451977331205738602642,
    280626861587572767561753235,291088042129026376462770324,280777977306017397142594197,327366287857342896952052995,
    327366324741823845210787077,291098033499907945398539017,327345784139175092325196042,316894046026427486180090635,
    327346374290870263049363724,317045161744872115760931597],
  [
    327366365814652447869769229,327366365949760436692850190,284155564617829520695887909,284155566914665330658773030,
    322690665270796528942057513,322690667567632338904942634,327224694955272285752135724,213887268006171154904785965,
    213887270303006964867671086,213887791144303894890686001,213887828028784843060946482,252563458282899015922097228,
    291097895149327383987102345,291097932033808332157362826,327365079586598852669874949,327365116471079800840135430],
  [
    159656845229860531232053269,159807960948305160635947030,162074659975601644175628313,162225775694046273579522074,
    198341881161718821513074725,198492996880163450916968486,200759695907459934456649769,200910811625904563860543530,
    252533383785018823631440453,252533971774986173127330374,252542791624496416509397577,252543379614463766005287498,
    252552346731682138975373905,252552934721649488471263826,252553531628744100821340756,242092387971672484226934357,
    242101832695631024272451158,252554119618711451319931480,242243503555009127314499161,242252948278967667360015962,
    252561754571159988544735841,252562342561127338040625762,252562939468221950390702692,244510237305059377607747173,
    244519682029017917653263974,252563527458189300889293416,244661352888396020695311977,244670797612354560740828778,
    280852312776276139755708052,281003426197884961202118296,283270127522017766082092708,283421240943626587528502952],
  [
    290956885643552517397817381,290956885778660506220898342,322690669729360160074246700,322691218673118748281678897,
    322691220969954558244564018,291098556638040668338530373,291098556773148657161611334,325099076635627802301835852,
    325099625579386390509268049,325099627876222200472153170,327366365814652447869775621,327366365949760436692856582],
  [
    121962807614447009459995655,204319696162327166680695827,322246702716324399802220565,51267503284913384177275926,
    48662345909760341830150167,204337404496203774110865433,121998225092850501160409125,327365706622774972979871811,
    286536091720387520373326917,94807127061428756287591494,92033739973931580118411335,286544945752218926410242121,
    325090667379295465922495569,174898420819605066941994066,169405653901022590386448467,252553531628744100821341268,
    242092387971672484226934869,242101832695631024272453718,242097152148976022088856151,242318390265895244921844824,
    242243503555009127314503257,325099521681342986503723105,237775994829367330864116836,237709474005149145035847269,
    119297622030642543851870339,319981657140599379122854033,158270237479597094694040722,158221421071158895406888595,
    282967896220236495949936801,196377266033387807491627267,276167545810867309718673669,81030695066232687326934278,
    81000071489448963467785991,316808305551003068412999945],
  [
    327366365949760436692859403,284154900697172435995465251,322690665270796528942061097,213887240038817477462861866,
    200837796836276242171444267,213887276788190436869029420,211619429747785183688408626,286563307603440078223054403,
    325099072177064171169650249,252563421533526056515938378,239523420758113736054160459,252563458282899015922105932,
    250295611242493762741485138,291097895149327383987110025,327364484841232052936655107],
  [
    325090741013149373498918407,327366365949760436692846091,327366365814652447869768717,327366365949760436692849678,
    121048028710749956760812047,319972876337264920765663763,322248501138767995136521241,322248501273875983959602202,
    162150439208137742273363995,322248501273875983959591459,319972876202156931942593573,319972876337264920765674534,
    198417621348013163449827367,325090741013149373498919491,327366365814652447869776969,327366365949760436692857930,
    239522867355263759186280523,325099521816450975356306017,325099558700931923526566498,244359121586614748026913891,
    327366365949760436692847235,325090740878041384675849349,325090741013149373498930310,275790049495303462861815943,
    319981657140599379122864785,319981694025080327293125266,171823503234573766266340499,327366365949760436692845315,
    325090734392857920725590277,325090736689693730688475398,314475638832122276939968263,327366361491196805560672521,
    327366363788032615523557642,316894046026427486180093707,327366365949760436692862732,317045161744872115760941325,
    317054606468830655806458126,317050513777595757170805519],
  [
    327366365949760436692854791,327366365949760436692860429,325099074473899981132545555,325099074473899981132531747,
    327366365949760436692846629,327366365949760436692856870,211336562933048920254987303,324815732214676777810929193,
    322690669729360160074255404,213887268006171154904796717,327224694820164296929060401,322549549975435483539328050,
    213746150278866326729805363,327366365949760436692858437,325099625579386390509277265,325099074473899981132543619,
    327365807953766597368500361,325099074203684003456885507,327366365814652447869772549,327366365949760436692863238,
    327365107418844540698907399],
  [
    327357511512604927259062803,320273927200617954514326550,320132290658636029694727193,327366365949760436692857379,
    322691188544037240705143846,322549552002055315885544489,327366365949760436692863747],
  [
    283421238781898766359205899,283421240943626587528501261,322248427775130064203549715,322248462362775202440416277,
    213443512842464082243357209,204340980804742635809944602,162150438667703587999202843,204341017554115595216106524,
    162301554251040228727471645,322248499112148162790307875,322248501273875983959603237,327366292451014516936805443,
    327366327038659655173672005,291098033499907945398536777,286546751335381823750419530,239522867085047772987670091,
    286546788084754783156581452,239673982668384413715938893,327366361491196805560664657,325090702102048592451608658,
    241941272118119865321663571,325090736689693730688475220,242092387701456506049932373,327366365949760436692851288,
    242243503555009127314500185,242252948278967667360025690,242248267867420654500861019,242262392867818218700426332,
    242257712591379194693833821,327366361491196805560671841,244433973844963587432399458,244359121451506758702485603,
    244585087266572406991372900,244510237034843399430754405,327366363788032615523563651,327366365949760436692859013,
    322248496815312352827416209,171897317863535603009733266,171823503099465776941912211,172048431285144422568706708,
    171974618682802417670181013,283421236485062956396336905],
  [
    327366365814652447869779981,327366365949760436692860942,284155564617829520695899685,284155566914665330658784806,
    322690665135688540089492009,322690667297416361229296170,327224694955272285752138796,200988912554720871752289837,
    200998357278679411797806638,213887791144303894890696753,213887828028784843060957234,286563971524097162923488837,
    286563973820932972886373958,325099072041956182317081161,325099074203684003456885322,327366365949760436692851788,
    239674536476558365635006029,239683981200516905680522830,252563972639012473943773265,252564009523493422114033746,
    291097895014219395134538889,291097931763592354481718410],
  [
    319633018136131968826358791,327366365949760436692859939,324815665336222302865597477,327224660367627147043415078,
    322690081739392809575667751,322690669729360160074255914,322549552002055315885542961,314957321915735814369726022,
    314816204188496924772552325,327366365949760436692865795],
  [
    322691220699738580568914467,322690667567632338904963626,322691218673118748281690673,325099627606006222796503619,
    325099074473899981132552778,325099625579386390509279825,327366363517816637847911043,327365810385710396183960202,
    327366361491196805560687249,327366363517816637847919875],
  [
    327366365949760436692867603,327224694955272285752137251,290956885643552517397823013,327224694820164296929066537,
    327224694820164296929061937,327224694955272285752155698,203255648331390360763392051,327366365949760436692850243,
    291098556638040668338536005,327366365814652447869779529,327366365814652447869774929,327366365949760436692868690,
    241941272253227854646108243,291098556773148657161617539,327366365814652447869788809,327366365949760436692861187,
    291098556638040668338545413],
  [
    327224660367627147043421221,327224660367627147043431462,327224694955272285752146985,327224694955272285752157226,
    327224694955272285752157745,327366331362115297984143493,327366365949760436692869257],
  [
    327366365814652447869786637,327366365949760436692867598,284155564617829520695901733,284155566914665330658786854,
    322690665270796528942071337,322690667567632338904956458,327224694955272285752142380,200988912554720871752295469,
    200998357278679411797812270,286563971524097162923490885,286563973820932972886376006,325099072177064171169660489,
    325099074473899981132545610,327366365949760436692855372,239674536476558365635011661,239683981200516905680528462,
    327365808088874586221077129,327365810385710396183962250,291097443348212773258814213,291097445645048583221699334],
  [
    327366365949760436692868107,322689411198444272101900323,322690665270796528942071849,322690667567632338904952362,
    200837796836276242171455019,213887276788190436869038636,213886165660090378972324402,325097818104711914329489475,
    325099072177064171169661001,325099074473899981132541514,239523420758113736054171211,252563458282899015922115148,
    252562347154798958025400914,327364554016522329380896899,327365808088874586221068425,327365810385710396183948938,
    278209010092458648969832075,291097968783181291563541132,291096857655081233666826898],
  [327074169523630558112933913,327224694955272285752158249,327366365949760436692871241],
  [
    327366365949760436692848135,133796745849613808966965771,133796748146449618988833293,133796748281557607811914254,
    121048028710749956760820751,174899596529323789319805459,174899598826159599341672981,174899598961267588164753942,
    159734245083217180423248919,213443514869083914530593315,213443517165919724552460837,213443517301027713375541798,
    198419836714299591496457255,252554117186767652474985027,252554119483603462496852549,252554119618711451319933510,
    237105566695947608905112647,327366361491196805560691297,327366363788032615523576418,244359121586614748026924131,
    327366365949760436692871780,244510237305059377607765093,244519682029017917653281894,244515003644090865456541287,
    291098035526527777685772931,291098037823363587707640453,291098037958471576530721414,275791158327128589477764231,
    322248496815312352827435665,322248499112148162790320786,171823503234573766266350739,322248501273875983959616148,
    171974618953018395847191701,171984063676976935892708502,171979450143917374330924695,327366363517816637847902979,
    327366365814652447869770501,327366365949760436692851462,314476194396205423562218759,283421236485062956396342025,
    283421238781898766359227146,135555138496022960767921419,283421240943626587528522508,135706254214467590348762381,
    135715698938426130394279182,135711638673108548826197775],
  [
    286563978144388615696820743,325099076635627802301835787,327366365949760436692855315,327366365949760436692848675,
    286563978009280626873748517,286563978144388615696829478,211336562933048920254998055,325099076500519813478763561,
    325099076635627802301844522,213745560127171131940824619,327366365814652447869783089,327366365949760436692864050,
    213887821273385401435055667,252563458282899015922097219,327366365814652447869792337,327366365949760436692873298,
    252564002768093980488135251,291098556773148657161608323,325099076500519813478772873,325099076635627802301853834,
    291097923116681061340574347,327366365949760436692851971,286563978009280626873757957,286563978144388615696838918,
    327365107418844540698915591],
  [
    286556193762504577986352147,325090741013149373498938389,327357511512604927259071513,286565048199660087420146723,
    325099595450304882932732965,327366365949760436692866089,327366365949760436692874313,325099595450304882932741253,
    286565048199660087420155139],
  [
    244585091590028049801810439,283421240943626587528499723,210864593166947786583842829,210864593302055775406923790,
    121046922447065383902534159,322248501273875983959593491,213433521336408811484880917,213433521471516800307961878,
    159732585416154873168812567,213443517165919724552462361,213443517301027713375543322,162150439208137742273370651,
    213443517301027713375553052,162301554926582371854212637,162310999650540911899729438,162307939994425598144964639,
    327366365949760436692866595,252562939468221950390705731,286564496823957692405137993,286564496959065681228218954,
    130719439556230721647043147,325099595315196894109647441,325099595450304882932728402,169405653765914601062031955,
    327366365949760436692871768,162906017259939929086652505,162915461983898469132169306,162912402868217309651563611,
    291098037958471576530722435,250296168833163620025254533,250296168968271608848335494,94451074816195628299346567,
    322248496815312352827425425,322248499112148162790310546,171823503234573766266348179,319981730774453286699297428,
    160639279186566616621674645,160648723910525156667191446,160645666821496814348825751,327366365949760436692852483,
    244585084969736597028487941,244585087266572406991373062,96868924287328702215906055,283421236485062956396331785,
    283421238781898766359216906,135555138496022960767918859,278887699944781306254093068,122104731938560592707219725,
    122114176662519132752736526,122111154026555697346934031],
  [
    291098556773148657161612807,327366365949760436692869645,327365810385710396183962131,290956261039320181216649763,
    290956885778660506220896805,290956885778660506220906534,211619904922581849897984039,327224139121006267567591465,
    322690669729360160074264620,213887268006171154904806957,327224694820164296929071153,322691220969954558244581426,
    213887821273385401435059763,291097932033808332157362755,291098556773148657161609797,291098556773148657161619526,
    250296086417290428951060551,327365810115494418508304457,325099076635627802301853772,252563449500879733957883469,
    327366365814652447869784145,325099627876222200472170578,252564002768093980488136275,291097931763592354481718531,
    291098556638040668338537733,291098556773148657161628934,314476194396205423562224391],
  [
    290806392772936096121113107,320273927200617954514334742,320273961653155104399979545,290956918204577823760337443,
    322691188544037240705152038,322691222996574390590796841,291098589199065974701050435,325099595450304882932741190,
    325099629902842032818385993,291098589199065974701059843],
  [327224692793544464582866979,327224694955272285752162341,327366363788032615523579971,327366365949760436692875333],
  [
    319633018136131968826369031,327366365949760436692870179,327366365949760436692853797,327366365949760436692875814,
    322690081739392809575676967,325099076635627802301845033,327366365949760436692864561,317365728821999334435343941,
    327366365949760436692874833,319633018136131968826363525,319633018136131968826373769,327366365949760436692877059],
  [327357511512604927259082771,327366365949760436692877347],
  [
    286565080625577404015848455,325099627876222200472153099,327366365949760436692855821,327366365949760436692868622,
    327365736346532496510449679,252564009523493422114022947,291098556773148657161610789,286140067641556323432156198,
    211336562933048920254997543,327366365949760436692854313,324816285887214974826204202,213745560127171131940824107,
    327224694955272285752151084,213887268006171154904802349,213887270303006964867693102,200993674435186530017902639,
    327366365949760436692877873,286565080625577404015857733,325099627876222200472162377,327366365949760436692873292,
    252563449500879733957885517,250297271449460405188972675,327366365949760436692865161,325099627876222200472170634,
    291097923116681061340577419,252564009523493422114033923,291098556773148657161621765,286565080625577404015866118,
    327365107418844540698918663],
  [
    319491347141645878966640647,319633018136131968826368011,327366365949760436692870691,324816253326189668463693349,
    327224660367627147043425830,213886640834887045181897767,324816287913834807172419113,327224694955272285752151594,
    213887231121690206646074411,327366331362115297984149062,327366365949760436692874826,314957875182983022182037125,
    317366282089246542247655049,327366365949760436692873987],
  [
    327224660367627147043426853,327224660367627147043438118,327224694955272285752152617,327224694955272285752163882,
    327224694955272285752160817,327366331362115297984139845,327366331362115297984151110,327366365949760436692865609,
    327366365949760436692876874,327366365949760436692873809,319491347141645878966645381,319633018136131968826372745],
  [
    327366365949760436692871175,285989578689071578467161107,324665762482193079533196309,327074169523630558112928790,
    175202824117519902375575575,286140104120713306106385443,324816287913834807172420645,327224694955272285752153126,
    213887860049378192656597031,327366365949760436692874310,325099629902842032818386053,286565117104734386690094339],
  [
    159656831583916276908316181,159807945005525096349324822,162074646329657389851891225,162225759751266209292899866,
    198341867515774567189337637,198492980937383386630346278,200759682261515680132912681,200910795683124499573921322,
    237029264324751151105594949,237180377746359970546603590,239447079070492264049169993,239598192492101083490178634,
    241865041083941521680258641,242016154505550341121267282,242167276844286423475443284,242092387971672484226957909,
    242101832695631024272474710,242318390265895244921853528,242243503555009127314522713,242252948278967667360039514,
    244282855829683148006643297,244433969251291967447651938,244585091590028049801827940,244510237305059377607770725,
    244519682029017917653287526,244736205011636871248238184,244661352888396020695335529,244670797612354560740852330,
    275714300256740867385874053,275865413678349686826882694,278132115002481980329449097,278283228424090799770457738,
    280550077015931237960537745,280701190437540057401546386,280852312776276139755722388,280777977306017397142618773,
    280787422029975937188135574,281003426197884961202132632,280929092889354040230183577,280938537613312580275700378,
    282967891761672864286922401,283119005183281683727931042,283270127522017766082107044,283195826639404290523431589,
    283205271363362830568948390,283421240943626587528517288,283346942222740933610996393,283356386946699473656513194],
  [327366365949760436692867109,327366365949760436692876326,291098513268376256129563689,174561724550765007067184197]]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check4 : audit reps4 paths4 (fun L => grows L reps5) := by
  decide +kernel
private def paths5 : List (List ℕ) := [
  [
    327366365949760436692844551,128770391705959652407640590,167304309757612007512080917,203562602871663980903399971,
    252534054461075622633407046,242167276844286423475422292,244425121569008262907429986,291067972512826909625156229,
    133333965589601685061239948,282950152757719837591733409,327326265628461793213416195,135591810316961708154815754,
    174116841505541373656040721],
  [
    327366365814652447869764109,327366365949760436692845070,174869503116319132941288473,174870093268014303576982554,
    213394534304899029476574245,213395124456594200112268326,252542908628015027549897801,252543498779710198185591882,
    244282855829683148006622817,244433969251291967447631458,291067939816693493584626821,291068529968388664220320902,
    171746199848255163583956625,171897313269863983024965266,327366365949760436692846860],
  [
    327366365949760436692847115,168069885802335179630447642,193621836824293112630086691,250276172850817821118565449,
    242318390265895244921835096,208013423331076211561205857,273278709757673793349487747,280701195031211677386281106,
    311963821352116516345877251,322207337517523122673685769,327345784139175092325192970,316894046026427486180087563,
    317110644939175541398837516],
  [
    213443365844967846890967589,213443368141803656853852710,244282860288246779669650017,244433976006691409073543778,
    291097960001162009599283845,291097962297997819562168966,171746204306818795246983825,171897320025263424650877586,
    325090734392857920725587205,325090736689693730688472326,135771218594093942905511180],
  [
    327366365949760436692852243,213887828028784843060944946,250297234564979457018699857,284155564347613542518888067,
    290956224154839233046389385,325099074203684003456882435,327365116471079800840135430],
  [
    291098037823363587707636749,291098037958471576530717710,201782011446193162518144025,201782048195566121865323546,
    322239605628751026543928869,322239607925586836506813990,286546714315792886727577673,286546751065165846074757194,
    252561758894615631355193441,252562349046310801990887522,325090734392857920725588229,325090736689693730688473350,
    291080186139908497062894345,291080222889281456410073866,291098037958471576530722060,317045161744872115760931597,
    317054606468830655806448398],
  [
    317101599729506667995728903,322248423181458444218797075,317101755779233919587717653,322248466686230845250867734,
    159734238733172492693282327,174852384663919519548319258,97170602321893691337877029,252533982583625416255344710,
    325090704263776414092758610,252535753444034928959429204,242101832695631024272449622,237784849267050477030221924,
    327337338133469771531161221,291086861555420057427251345,291088042129026376462768788,276244501159006750003306645,
    281003426062776972379039896,327326302377835010254711555],
  [
    244282860288246779669654625,244433976006691409073548386,244585091590028049801817188,171746204306818795246988433,
    171897320025263424650882194,172048435608600065379150996,135468987292312672773352713,135620103010757302177246474,
    135771218594093942905515276],
  [
    252563972639012473943764561,252564009523493422114025042,291097895149327383987105417,291097932033808332157365898,
    327365079586598852669878021,327365116471079800840138502],
  [
    283381257489608552545915917,283381257624716541368996878,213443512842464082243366937,213443515139299892206252058,
    174908412190552347461824549,174908414487388157424709670,250277353289316151301512268,252554119618711451319939672,
    252562939468221950390710884,291088035508734923689433861,291088037805570733652318982,291098033499907945398541065,
    291098035796743755361426186,291098037958471576530726156,317045161744872115760934669,317054606468830655806451470],
  [
    174899010971300237666159635,204376573518247064378680857,213443517301027713375538211,168098803100297147220895269,
    252553531628744100821339203,286564565999247977372329545,327366365814652447869775969,244433976006691409073550434,
    244359121586614748026910307,291098037958471576530717827,250286795581330916714358405,322248501138767995136520337,
    171897320025263424650884242,171823503234573766266336915,327366365949760436692845315,325090740878041384675850501,
    327366365814652447869778185],
  [
    284155564617829520695893541,322690665270796528942063145,213887791144303894890691121,213887828028784843060952114,
    291097895149327383987109513,327365079586598852669882117],
  [
    196180695526760857215568907,196190730403997904890366995,213443512842464082243355161,204340972157829152268882970,
    48813424743724024567839259,204341017554115595216107548,133794977826472070159017034,174898418657877245300843602,
    327366365814652447869780056,162915461983898469132157530,55632668924682871675561603,291086859528800224638679185,
    174907826497420807869837458,158221418774323084441306259,172048435608600065379157652,58050518395815945592121091,
    327345189528916282034370825,133813793506548755762000138,119686871391209063652672779,135771218594093942905521932],
  [
    286546855098317246954487819,286546857260045068123783181,319972908763182238305095187,319972910924910059474390549,
    322248499112148162790297123,322248501273875983959592485,325090773439066691038350915,325090775600794512207646277,
    327366361491196805560676961,325099558700931923526568034,244359121586614748026915427,325099595450304882932729956,
    244510237305059377607756389,327366363788032615523552899,327366365949760436692848261,322248496815312352827421329,
    319981694025080327293126802,171823503234573766266342035,319981730774453286699288724,171974618953018395847182997,
    327366361491196805560683785],
  [
    286563978009280626873745957,286563978144388615696826918,324815734511512587832795177,324815734646620576655876138,
    327224694820164296929058865,327224694955272285752139826,325099625579386390509276753,325099627876222200472161874,
    327365808088874586221072009,327365810385710396183957130],
  [
    210864584520036493442693133,210864586816872303405578254,213433514851225347534622741,213433517148061157497507862,
    213443512842464082243358745,213443515139299892206243866,322248501273875983959596060,162301554926582371854203933,
    162310999650540911899720734,286546710127445224748107337,286546747011926172918367818,319972800541683191548094545,
    319972837426164139718355026,327366365949760436692857432,169707885202803863054864473,169717329926762403100381274,
    250269493111850632571405957,250269529996331580741666438,319981657140599379122858129,319981694025080327293118610,
    319981730774453286699283092,171974618953018395847184533,171984063676976935892701334,327346374290870263049374988],
  [
    327366365949760436692849671,327366363788032615523563531,322248501273875983959595029,213443517165919724552472089,
    322248499112148162790297635,213407961066680266566801957,213407961201788255389889574,198419828067353123109879335,
    327366365949760436692850757,291098037823363587707651657,327366361356088816708102241,244585091590028049801824356,
    244510237305059377607757413,327366363788032615523553411,291080259773762404668807813,291080259908870393491895430,
    275791154003672810299997831,322248496680204363974846609,172048435608600065379158164,171974618953018395847184021,
    327366363788032615523560195],
  [
    327366365949760436692860435,327366365949760436692850211,284155564617829520695903269,322690667567632338904949290,
    213887276788190436869034028,322691218673118748281675825,327224694955272285752143410,203255648331390360763388467,
    252564009523493422114033234,291097445645048583221687939,291097932033808332157373066],
  [325099629902842032818377297,317366282089246542247645833,327366365949760436692866307],
  [
    327366365949760436692859399,327366365949760436692859918,286140067641556323432153638,291098556638040668338537541,
    325099076635627802301845580,252564009253277444438377603,327365810385710396183957642,324816285616998997150540547,
    327224694820164296929059589,327366365949760436692856582,327365107418844540698907911],
  [
    324815732214676777810934313,213887276788190436869035564,327224694820164296929065521,213746157034265768355714610,
    252563972639012473943775313,291097895014219395134544009],
  [
    286563978009280626873751077,286563978144388615696832038,325099076500519813478766121,325099076635627802301847082,
    327366365814652447869786761,327366365949760436692867722,291098556638040668338543365,291098556773148657161624326],
  [
    252564009523493422114028067,286140067641556323432158758,324816285887214974826206762,327224694820164296929074225,
    286565080625577404015859843,327365810385710396183960202,325099627876222200472164611,291097445645048583221697286],
  [
    327223445071267682899351589,213887276788190436869036588,327224694820164296929073201,213886165660090378972322354,
    327365116065755833840064581,252563458282899015922113100,327366365814652447869786193,252562347154798958025398866],
  [
    327366365949760436692868621,325099074473899981132553747,252280079544518830869988393,290956885778660506220905521,
    211336571985284180396229701,327366365949760436692862033,209069280509423724835914883,325099074473899981132547209,
    245478760680523655307871491,284155566914665330658788613],
  [175202824522843869375651862,175061187980861945057402905],
  [
    252553453806542265520230919,286564566134355966195410445,325099627876222200472151571,327366365949760436692869657,
    291098035796743755361428515,327366365949760436692853797,327366365949760436692870182,80548380214712935513744935,
    327366361491196805560690785,286546751065165846074757251,250286795581330916714349701,250258946176919016019342470,
    273523311151582089392576647,327366361491196805560682129,291087451977331205738621586,273825542723579517185191059,
    252543498779710198185592067,325090740878041384675840261,252535680080396998026474758,314475638561906162395666695,
    291098033364799956545980169,327346374290870263049382668,314777870269011538932821261],
  [
    327366365949760436692870675,245478755816636049124496931,211336571985284180396229670,213745532159817454587364393,
    213887276788190436869041708,283873329432941022182392369,322549549975435483539325490,213746150278866326729814067,
    250294945025000868137154179,291097895149327383987121289,252562305811754362591262467,327365116471079800840154374],
  [
    94310504142289664572401163,96869473366258922642089491,210848946581532570475177497,213407915805501812442670618,
    162150438667703587999211035,204341017554115595216118300,81002360894357064536187427,327336157559863450490244675,
    286546710127445224748095561,291080218836041783253664842,232297639881073613918328395,250277344101972894286104140,
    291050230942382732381652049,325090702102048592451606610,234574373919659600791754323,252553526899964491010819668,
    327366365949760436692848216,239976214240381712690992729,242252948278967667360028250,242248267867420654500864091,
    242262392867818218700435036,250250677432895448761910881,252526860230887013282236002,234583818508510667402407523,
    244585087266572406991385188,158296764042253088612968594,117334957323491882556090633],
  [213887276788190436869043244,211619429747785183688422450,252563458282899015922119756,250295611242493762741498962],
  [325098488645660451803264582,327365189834717731773118085],
  [
    325099074473899981132559379,325099074473899981132537379,327366365949760436692868646,327224694820164296929066033,
    322549549975435483539330610,203255613743712237209155123,325099625579386390509287505,325099074473899981132555907,
    325099074203684003456892675,327366365949760436692876038],
  [
    284155564617829520695911973,322690665135688540089499177,322691218673118748281690161,213887828028784843060967474,
    286563971524097162923501125,325099072041956182317088329,325099625579386390509279313,252564009523493422114043986,
    291097895014219395134553225],
  [
    319981691863352505651965959,210884582800339355937282571,283421240943626587528501773,210884582800339355937289230,
    121046921906070487254594575,322239612249042479317272085,213443514869083914530596889,213443517301027713375562268,
    126033745749970584773228573,319981694025080327293134883,327357440175586829144180291,291098037823363587707643977,
    291098035796743755361446474,130719439826446707845658699,322248499112148162790322769,322248499112148162790325848,
    131172786576456672497795161,325099595450304882932738181,319981694025080327293118723,325099595450304882932721925,
    319981691863352505651981062,312207655603350561289304839,210884580368395557121820425,210884582800339355937294602,
    135554027367885658552687371,283421240943626587528513804,135706254214467590348757773,135572916815802738791187214,
    135569898233078968018830607],
  [
    291098556638040668338551827,290956885643552517397820963,284155566914665330658798630,322690665270796528942083113,
    211619987338455040972193836,290956885643552517397827121,327224694955272285752151602,203113423798946305212712499,
    291098556638040668338533955,286563973820932972886387782,325099072177064171169672265,250296168833163620025270348,
    291098556638040668338540113,327366365949760436692864594,241799047720783799095428691],
  [
    97226712264366467196132359,135771218594093942905510923,174899010971300237666163731,322208517820913464033569305,
    322208517956021452856650266,162152088066558744345607195,213443517301027713375542307,317090653145103195116300837,
    317090653280211183939381798,89616469714391213722467367,252553531628744100821343299,327346374155762274226301513,
    327346374290870263049382474,239523414002714149036653643,327366365814652447869790817,327366365949760436692871778,
    244359121586614748026928227,291098037958471576530721923,317110644804067552575777413,317110644939175541398858374,
    94452177298505636652940423,322248501138767995136535185,322248501273875983959616146,171823503234573766266354835,
    327366365949760436692846851],
  [
    327366365949760436692875789,327365116471079800840157715,325097824995219345279820323,327365116471079800840135205,
    325099074473899981132538409,213887276788190436869046828,213887268006171154904811053,327366365949760436692853297,
    213886165660090378972332594,213886160931310769663149619,327365116471079800840154181,327366365949760436692872273,
    325097824995219345279839363,325099074473899981132557449],
  [175202824522843869375661078,175202755077337615757116441,213887860454702159656682534,213887791009195906038137897],
  [
    291098556773148657161623047,327366365949760436692866571,291098556773148657161629221,327366365949760436692872745,
    327366365949760436692861507,327366365814652447869798481,290956885778660506220896387,327366365814652447869784201,
    327366365949760436692877962,290956252122192910399867531,327224694955272285752140035,291098556638040668338540805,
    291098556773148657161634566,327223436424356389758208775],
  [
    319633018136131968826373639,327224660367627147043441702,317365728821999334435352645,319491312553998679176925829,
    327366365949760436692878985,327366365949760436692880131],
  [
    291098556773148657161623559,327366365949760436692875278,325099627606006222796506147,290956885643552517397815845,
    286565080625577404015845414,211336562933048920255002151,324816285887214974826212906,327224694820164296929071148,
    213887270303006964867697710,322691218673118748281702449,291098556638040668338547781,325099076500519813478776908,
    325099627606006222796516611,291098556638040668338539269,291098556773148657161621254,314476194396205423562230535],
  [
    324815665336222302865609765,327224660367627147043427366,322690669729360160074271274,322549552002055315885558321,
    314957321915735814369741382,314816204188496924772567685],
  [291098589199065974701056019,327366365949760436692869141,327366365949760436692878469,291098589199065974701065475],
  [
    210864584520036493442689549,210864586816872303405574670,213433514851225347534629397,213433517148061157497514518,
    213443512842464082243365401,213443515139299892206250522,213443517301027713375537180,162301554926582371854212125,
    162310999650540911899728926,278869913112600235745896521,278869949997081183916157002,319972800541683191548110929,
    319972837426164139718371410,213443517301027713375554648,162906017259939929086658649,162915461983898469132175450,
    237775882284412633746925701,237775919168893581917186182,319981657140599379122874513,319981694025080327293134994,
    213433521471516800307973268,160639279186566616621680789,160648723910525156667197590,237784738883823609103935749,
    237784775768304557274196230,278887626310927398677670153,278887663195408346847930634,210864593302055775406935308,
    122104731938560592707225869,122114176662519132752742670],
  [],
  [
    284155564617829520695915557,322690665270796528942085161,286563971524097162923504709,325099072177064171169674313,
    327365808088874586221088393,291097443348212773258825477],
  [
    213887276788190436869049900,213886165660090378972335666,252563458282899015922126412,252562347154798958025412178,
    291097968783181291563552396,291096857655081233666838162],
  [
    252564009523493422114028579,291098556773148657161616421,327366365949760436692859945,327366365949760436692868145,
    286565080625577404015867973,325099627876222200472172617,250297271449460405188982915,327366365949760436692875401,
    252564009523493422114044163,291098556773148657161632005],
  [327224072242551792622269989,327224660367627147043436070,322690669729360160074272810,322691222996574390590804017],
  [
    327365810385710396183973395,290956261039320181216656931,290956885778660506220919334,327224694820164296929081393,
    327224139391222245243247154,196454887193208086199963699,291097932033808332157369923,291098556773148657161632326,
    327366365814652447869794385,327365810385710396183960146,235140511115045580082679891,291097931763592354481732867,
    291098556773148657161638662],
  [325099076635627802301855301,327366365949760436692881489,327366365949760436692874885,325099076635627802301862025],
  [327366331362115297984155718,327366365949760436692881482,325099595315196894109667461,325099629902842032818393225],
  [],
  [
    244585091590028049801817095,133796748281557607811920395,129263068796425933498238989,129263068931533922321319950,
    84779112729953487955856911,174899598961267588164760083,168099218152003622353913877,168099218287111611176994838,
    87196966522958947669413399,213443517301027713375554595,252554119618711451319946307,291098037958471576530727555,
    286564496823957692405139589,286564496959065681228220550,94451074816195628299357831,322248496815312352827440785,
    322248499112148162790325906,171823503234573766266360467,319981730774453286699308180,88103660833837830241949333,
    88113105557796370287466134,88110113320602662104242327,327366365949760436692857603,325099595315196894109649157,
    325099595450304882932730118,96868924287328702215917319,283421236485062956396347145,283421238781898766359232266,
    135555138496022960767931147,278887699944781306254103820,85836922762443593408485133,85846367486402133454001934,
    85843377276356015115770127],
  [
    291098556773148657161638413,291097445645048583221711379,290955149911220107276732963,290955774650560432280980005,
    290956261039320181216660009,211619987473563029795280428,200988912554720871752309293,290956885778660506220907057,
    211621089954751826135914034,196455440460950073743415859,291096820905708258217445955,291097445645048583221692997,
    291097932033808332157373001,250296168968271608848356940,239674536476558365635025485,291098556773148657161620049,
    250297271449460405188990546,235141064382787567626132051],
  [
    172936054022893535854893078,172936122927967835626182681,211621089954751826135914534,211621158859826125907204137,
    250297271449460405188991046,250297340354534704960280649],
  [
    286563978144388615696833031,325099076635627802301848075,252564009523493422114024995,286563978144388615696830501,
    286563978144388615696843302,211336562933048920255008807,325099076635627802301845545,325099076635627802301858346,
    213745560127171131940835371,327366365949760436692879409,286565080625577404015857283,325099076500519813478776969,
    325099627876222200472180362,291097923116681061340585099,325099627876222200472162051,286563978009280626873762053,
    286565080625577404015875846,327365107418844540698926343],
  [
    324816253326189668463708709,327224660367627147043441190,324816287913834807172434473,327224694955272285752166954,
    327366331362115297984158790,327366365949760436692884554,314957875182983022182046853,317366282089246542247664777],
  [
    286556193762504577986364435,325090741013149373498950677,286565048199660087420159011,325099595450304882932745253,
    325099629902842032818395269,286565117104734386690103555],
  [
    317365728821999334435360775,327366365949760436692881443,325099629902842032818377253,327366365949760436692880422,
    213886640834887045181906471,325099076635627802301859369,319490793604182693508187781,317366282089246542247664265,
    327366365949760436692884739],
  [327366365949760436692885539],
  [
    324815665471330291688705065,327224660367627147043441713,317082317657701823822203973,327366365949760436692880465,
    319491312553998679176940677,319633018136131968826379401,327366365949760436692886275],
  [291098513268376256129572393,174561724550765007067192901],
  [
    327366365949760436692866085,327366365949760436692886054,325099076635627802301860393,327366365949760436692879921,
    317365728821999334435359301,327366365949760436692884561,319633018136131968826378885,319633018136131968826383497],
  [],
  [
    286140067236232356432075783,324816285616998997150555147,327224694820164296929074189,327366365949760436692868110,
    327365736346532496510459919,286140067236232356432087078,324816285616998997150566442,327224694820164296929085484,
    213887270303006964867703342,283873329162725044005406789,322549547543491684723886153,327366365949760436692879436,
    252563449500879733957894733,245338781913069808957819011,322691218673118748281702537,325099627876222200472176778,
    291097923116681061340586635,245480453043191653219993859,284156671422473951825398021,286565080625577404015872262,
    327365107418844540698927879]]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check5 : audit reps5 paths5 (fun L => grows L reps6) := by
  decide +kernel
private def paths6 : List (List ℕ) := [
  [
    92561599862294386053218388,54017091369850044923510882,85734725052092262975013004,17739284067551234730492065,
    47190216561758468774560010,10912409259327749398462737],
  [
    168069284571782726608749081,204327577686824258105770533,250276166230526360264639049,244282855829683148006622305,
    244433976006691409073538658,286534459345666461261103749,171746199848255163583956113,171897320025263424650872466],
  [
    286545119095768729927287307,133322160258861921338918937,325099627876222200472142371,213395159449596290666596390,
    250279013361174933743468611,250267245050024234858841670,252552349028517948997240401,242167276709178434652342868,
    282967894058508674308770977,316959419107719747830025482],
  [
    210884580368395557121819655,210884582800339355937277454,213443512842464082243356181,210884584826959188283492892,
    210884580368395557121821731,291098033364799956545963587,283421238511682788683549258,322248496680204363974838865,
    210884580368395557121822296,283421236485062956396317829,322248499112148162790296838],
  [
    319941526825215627821976601,319941563709696575992237082,314823662149405487250410533,314823699033886435420671014,
    325079456658814737567845449,325079493543295685738105930,325099521816450975356292193,325099558700931923526552674,
    314843727307153000762838149,314843764191633948933098630,319981657140599379122850961,319981694025080327293111442],
  [242318390265895244921835608,244282860288246779669647969,171897320025263424650875538,135771218594093942905508620],
  [
    168069284571782726608753689,204327406505031009594512933,169328384967274121933887569,252561758894615631355189857,
    244433976006691409073544290,271180759122787613331559557,171746199848255163583961745],
  [
    286546857124937079300691467,325090775600794512207648275,327366365949760436692852259,327366365949760436692848707,
    291098033499907945398542433,327366363788032615523557474,244359121586614748026905187,252562939468221950390707300,
    291087451977331205738604178,327345193852371932866422537],
  [
    325090740878041384675841043,201782011581301151370717209,210884582530123378261628963,322248501273875983959599654,
    291098035796743755361423939,250276168527362170286513225,325099521816450975356300385,250295578816576438124159074,
    244358566022036941968125539,280701197192939499027441298],
  [
    322208262736993186373574185,252561754571159988544739425,92711537303968748094368868,291077302124778692150827145,
    172199549030208886825561240,311972710512058138658353411],
  [
    319941526825215627821979673,325079456658814737567848521,325099521681342986503723617,237784849267050477030219876,
    319981657005491390270282385,160714652286740119425130644],
  [213887276788190436869025324,252562347154798958025387602,291097932033808332157362826],
  [
    314834872464640659778049035,135739901507898082041801241,319972839317675983683851299,213395012452034085623179814,
    291098037958471576530719363,327337375017950719701425286,327357403291105880973909137,280852312776276139755709588,
    325059533904999168015347971],
  [
    319981730774453286699276307,204376435167664312567345689,210884582800339355937282595,172021757724992193297396774,
    252552939315321108456025170,252554119618711451319940696,286564460209692721822048354,291098037958471576530727043],
  [
    204376435167664312567346201,204376435302772301390427162,168108107176903096687277093,168108107312011085510358054,
    327357470304668335777000529,327357472601504145739885650,327366361491196805560675425,327366363788032615523560546],
  [290956224154839233046395017,327365116471079800840141062],
  [
    213746120014676831332874801,291098556773148657161616453,325099627606006222796497481,327224694820164296929062537,
    327365810385710396183953034],
  [
    327366365949760436692858893,213887276788190436869029420,286563971253881184746486853,291097445645048583221690499,
    327224137094386435280350857],
  [
    174899004351008784892826643,204340943920261687639681561,291098035796743755361424515,250268944168091802742565510,
    327357401129378059332760721,319981694025080327293121682,171823503234573766266339475,327366365949760436692845315,
    88025702580086697218818822,133813207543201247135286025,97208934214728192249316620],
  [
    273851232291112270071993867,174907821903749187885077539,49463550065225620493707302,291087445221931764112687683,
    80763849220055533873021510,210431238076949263886861985,171897313134755993700538627,56292022392984347716104966,
    135467216837226748667767561,56292612544679519855850762,47152392134529447430339851],
  [
    325099595450304882932718087,327366365949760436692861454,322239612113934490494180373,168061586794088856889213980,
    322248498841932185114658339,291098033364799956545969283,250296168833163620025248901,325099595450304882932722822,
    275648380527437326616115335,322248496815312352827417745,319981730774453286699284116,171974618953018395847179925,
    322239607925586836506814214],
  [
    319931122159000909163016211,174842758354786620596176409,322207927534110304456814627,213386158014878705006954022,
    325068978493849719355748419,252516237365265671257736777,322239536453460750099687009,325099558700931923526559330,
    244359121586614748026911331,327345783868959114649546883,291059637025456325167957638,327357401129378059332757137,
    319981694025080327293118098,171823503234573766266337939],
  [
    201817502829231533826656281,201817502964339522649737242,129280846847709215312726053,129280846982817204135807014,
    242318390265895244921850456,237784849267050477030230628],
  [286565080625577404015856709,252563458282899015922110028,250297271449460405188971651,291097932033808332157374090],
  [
    204365812166836305403189779,48861456985436886908548122,250295578546360460448504451,55972743839592312307987590,
    319981657140599379122860689,319981694025080327293126802,49418034615176895654415507,244433969251291967447631107,
    51758481393970548534432006,54025911220415802359435530],
  [
    278870060110092090298486797,278870060245200079121567758,174899598826159599341674517,174899598961267588164755478,
    291098037823363587707641989,291098037958471576530722950,322248496815312352827422353,322248499112148162790307474,
    319981730774453286699289236,171974618953018395847184021,171984063676976935892700822,327346374290870263049376524],
  [
    327345779815719441493142029,291088037805570733652322835,210884582800339355937288729,201817466214966563243573795,
    204376435302772301390430757,291080223159497434085727305,327357476924959788550331473,242318388104167423752557656,
    242243503419901138461939289,291098035796743755361420897,327345779815719441493149315,291088037805570733652330245],
  [
    213886640834887045181881382,211620460621739873154776105,211619987338455040972180524,211621053070270877965637681,
    213887828028784843060959282,250296168833163620025259596],
  [
    312396955541593764227585043,135602311720533923704609315,119735095755910300852830758,312417020969526589315748931,
    327366361491196805560681057,54025911220415802359435362,53953164484964750704924771,135620094093630031360432771,
    119752808953713941664514694,322248496815312352827425425,49492370221664855176269970,49419688338081294156716179],
  [252563458282899015922113100,291097932033808332157377162],
  [291098556773148657161624645,252564009523493422114036867,324816285616998997150546179,327224694820164296929065221],
  [284155564347613542518905893,322690667567632338904954922,322690669729360160074258988,291097932033808332157378186],
  [
    126686632813739733629933067,162954960805028593792062995,291098035526527777685771907,322248496815312352827429009,
    325090773439066691038367890,280626861587572767561769107,280852312776276139755725460,327366363517816637847901955,
    283421236485062956396335369,169781732122608013330632970,135553402628479121321779467,135743444714944498199716620],
  [
    286138965025259546290043941,324815734511512587832802345,325099076500519813478766729,290956261039320181216666762,
    286563978009280626873751813,327223445476591649899439366],
  [
    327366365814652447869787149,322548994141169465384261673,286562689484391230646796419,325099625579386390509276297,
    252561754571159988544758019,286565078328741594052974853],
  [
    286554427630874433058510855,172027259321742284946418190,327366363517816637847906339,174908418675735811412083237,
    327357472601504145739887654,80547317185158053567814695,252562939468221950390724196,250259462559652314379339395,
    252552934721649488471268611,291088035508734923689428741,286554427630874433058513158,312208902920344847205948167,
    252526308990292366442120458,291070264079425193423954700,314504526406353096366122254],
  [
    174908418810843800235167751,210849028862299961592668685,319981730774453286699278355,213443517301027713375544345,
    213443517301027713375544867,325099595450304882932719683,291098037958471576530723913,319981730639345297876203089,
    319981730774453286699291730,241941272118119865321676371,322248501273875983959615576,131172786711564661350361689,
    291098037958471576530724483,319981730639345297876215557],
  [
    291098556773148657161625101,291097445645048583221698595,291098556773148657161609765,327366365949760436692853289,
    290956885778660506220908076,200988912554720871752297517,211621089954751826135903794,250296168968271608848345676],
  [
    319941747321457781927716373,319941747456565770750797334,322208517820913464033551909,322208517956021452856632870,
    325079603656306592120448581,325079603791414580943529542,327366361491196805560690273,327366363788032615523575394,
    327346374290870263049376356,92638790703625685292445285,92648235427584225337962086,327346374155762274226284165,
    327346374290870263049365126,322248496815312352827434641,322248499112148162790319762,322208517956021452856644244,
    88105314556742228744236693,88114759280700768789753494],
  [
    252564009523493422114035747,286140067641556323432162342,327365810385710396183948841,327224694955272285752147500,
    290956885643552517397822001,325099627876222200472163913,325099076635627802301852236],
  [
    291098556773148657161624071,286563978144388615696835622,325099076635627802301847619,325099627876222200472170066,
    327366365949760436692856579,291098556638040668338536197,291098556773148657161621254,314476194396205423562223879],
  [319633018136131968826371146,319633018136131968826372355],
  [325099629902842032818384977,317366282089246542247653513],
  [291098556773148657161630245,325099625579386390509286481,327366365814652447869786885,327366365949760436692875014],
  [286140067641556323432165926,327224694820164296929073708,213887791144303894890705969,252563458147791027099039820],
  [
    286563978144388615696833061,286563978144388615696840230,327365810385710396183966761,291098556638040668338551045,
    291098556773148657161632518],
  [
    286140067236232356432081989,324816285616998997150561353,249872258060115357605196931,327224694820164296929080457,
    252280667264270218792432899,290956885643552517397837061],
  [
    325099074473899981132561427,290956885643552517397830705,327366365814652447869787217,209069279968991760961657987,
    245478760140091691433614595],
  [327366365949760436692877059],
  [
    242116339374302194815081991,201782011446193162518145571,204340943920261687639681573,204341155904698347027433510,
    5036529586042944963506727,13035813967968536110334049,278869954050320857072544387,286546857124937079300688005,
    286546751335381823750417030,43591105514290644498805383,56273796864602834252890258,130753195206866115878193411,
    319972876202156931942591237,325090741013149373498927878,79868359281336279569822471,97226712264366467196158220],
  [
    46894548397909273271609357,87997470413581828189333523,204341155904698347027433497,327366365949760436692877921,
    133794977826472070159018115,250269086842128135811500165,327366365949760436692854929,56247129789636266881483922,
    56217055561407332650485395,252525790175615414156921091,174899006647844594855717125,291098035796743755361429769,
    97208934214728192249333004,97170007846707444952237837],
  [
    211336571579960213396151334,213745532024709465734798377,213887276788190436869042732,291097895014219395134556297,
    327365116065755833840077062],
  [
    244585087266572406991368199,208305654478901342701110798,208315650174293850561201685,90407066270182416196861980,
    327366363517816637847929379,286546714315792886727591555,244576193782680475412997765,250296168968271608848321670,
    94309403821709538940974215,327366361491196805560696977,252562939468221950390724244,94904421971529568002673301,
    325090703993560436417120003,244585084969736597028474117,244585087266572406991365894,96868924287328702215910663,
    291098035796743755361452298,237784849131942488207157004,97180600448176504254270222],
  [
    169630620862727013053510663,283421240943626587528508427,174899006647844594855717907,174863454872060779680515097,
    174863454872060779680531482,157616965222822075846789147,174899010971300237666189349,291098037958471576530747465,
    291098035796743755361430659,252553531493636111998272645,250260122156853988807443590,273523315745253983114659975,
    322248501138767995136510609,319981694025080327293129874,171823503234573766266353811,325099558700931923526552835],
  [
    327366365814652447869798413,252563421533526056515944483,286565078328741594052967461,324816283455271176010739241,
    322690669729360160074261548,200705535978070569451818029,213746157034265768355727922,250295018523746803936429699,
    325099625579386390509278857],
  [
    327366365949760436692873735,324815734511512587832802371,324816283590379164863334993,327224694955272285752147075,
    327224139391222245243259530,322691220699738580568908547,325099076500519813478769925,327366365949760436692870406,
    327223436424356389758209799],
  [322690081739392809575681062,317082940100274354978458761,317365728821999334435360515],
  [
    325090662785623844935053831,319981693754864349617467915,325099595315196894109643277,322248499112148162790306318,
    121046921906070487254596623,322248501273875983959621660,319981687269680885667233827,327366363788032615523582026,
    325099588830013430159409285,327357433420187387518264579,322239605628751026543928581,319981691863352505651956486,
    309658825019595238755170055,322248496680204363974839049,322248499112148162790302986,312358771321795193701299979,
    327366365949760436692854028,314777872430739488919680781,316911685995589474015278862,316908764690617654445637391],
  [325099074473899981132561446,327365116471079800840163590],
  [325099595315196894109667921],
  [
    325099627876222200472165411,290956885643552517397821477,327224694820164296929080369,291098556773148657161635909,
    325099627876222200472176899,291098556638040668338544389],
  [
    327365116471079800840163347,325097824995219345279825955,327366365949760436692858929,322689420250679532243154482,
    196455440460950073743413811,327366365814652447869798481,325097824454787381405583491],
  [
    284155566509341363658721318,322690665135688540089518121,290956885643552517397837868,286563973415609005886310470,
    325099072041956182317107273,291098556638040668338550860],
  [
    322248499112148162790311943,131237813781858569246750219,133796748281557607811921421,131237813781858569246757902,
    118779561254919376789475343,174899598961267588164773397,213443515139299892206265891,252554117456983630150657603,
    291098037958471576530740869,322248499112148162790307587,327366365949760436692858629,322248499112148162790315270,
    312207655603350561289310471,210884580368395557121822473,210884582800339355937302794,135554027367885658552695563,
    283421240943626587528521996,135706254214467590348765965,135572916815802738791191822,135569898233078968018835215],
  [
    250296168833163620025268231,325099076500519813478763555,250296168833163620025253413,286563978144388615696825894,
    209069792298485370122048039,325099076635627802301860394,327366365814652447869798961,325099076500519813478766339,
    250296168833163620025264901,286563978144388615696837382,314333969864256140694296839],
  [
    291098556773148657161631239,291098556773148657161626661,327224139391222245243259433,290956261039320181216666691,
    327366365949760436692879953,327224139391222245243240195,327366365949760436692860677,291098556773148657161639174,
    327364553881414332506740999],
  [291098589199065974701063699,291098589199065974701070083],
  [319633018136131968826380807,319491312553998679176940582,317082940100274354978458693,327366365949760436692883715],
  [
    286565080625577404015866887,325099627876222200472171531,286140067641556323432172070,324816285887214974826220074,
    249872258060115357605182083,327366365814652447869799049,325099627876222200472170122,291097923116681061340584587,
    252280667264270218792418051,291098556638040668338555653,286565080625577404015865606,327365107418844540698925831],
  [327224660367627147043445286,317365728821999334435360325,319491312553998679176933509,327366365949760436692883593],
  [317082317657701823822203945,319633018136131968826379397,319633018136131968826371209,327366365949760436692884227],
  [290956261039320181216677926,291097932033808332157390918,291097445645048583221714182],
  [325099595315196894109667973,325099629902842032818396809],
  [
    291097445645048583221713939,290955149911220107276738083,290956885778660506220912177,290955774650560432280992306,
    196455440460950073743416883,291096820905708258217451075,291098556773148657161625169,291097445645048583221705298,
    235141064382787567626133075],
  [
    92702717453402990658472455,131237815943586390416050699,90435808467726870104926221,90435808602834858928007182,
    121046921906070487254604815,174899598961267588164768275,213433521471516800307974691,252554119618711451319947843,
    291088042129026376462783107,319981730774453286699289347,319981730639345297876216069,319981730774453286699297030,
    96867813159257113000320263,322248501138767995136534793,322248501273875983959615754,135554027367885658552704267,
    129280846982817204135829772,122105834419782229504467725,122115279143740769549984526,122111222931662852615349519],
  [
    250295613404221584382654983,250295613404221584382643747,250296168968271608848338469,250295613404221584382661670,
    209069273618916293885599271,325099076635627802301853225,325099627876222200472170033,325099627876222200472169219,
    325099076635627802301852421,250297271449460405188993798,314476194396205423562237703],
  [250288382289551769226090003,250297236726707278659884579,250297340354534704960283907],
  [
    317366282089246542247665159,325099629902842032818396707,317366282089246542247652389,319633018136131968826371110,
    89616504302036359980951591,317366282089246542247667459],
  [
    325099629902842032818384933,327366365949760436692884006,325099076635627802301863977,319490793604182693508192389,
    317366282089246542247667337],
  [171823420683589986365909061],
  [],
  [
    324815665471330291688708649,327224660367627147043445297,317082317657701823822207557,327366365949760436692884049,
    319491312553998679176944261,319633018136131968826382985]]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check6 : audit reps6 paths6 (fun L => grows L reps7) := by
  decide +kernel
private def colors5 : List (List ℕ) := [
  [80615291923512689258530624226793834757771063579778927876043360872069933506510399686448148584614699583149026977158267164301533631974904678308187403029076896816710167594064068549761030757647917293648253337234229864847002245887416239156196212406620167622927162408968248],
  [8856227330294369548954568621669859803405165076772309823772553609283178832580058619076643072406455688811987389223429359496784319516270163551246954876704222543186987935397932117862327783063514442080967796673627243513291850965627347997189486174707874354458457178146],
  [80612336003808963194984374333198530285829614285687408751352688136681720625819214979942751254825003415237653050698327222990993330235171748563640478622889156097134390895462012446328006510791573486996840521813160391779684629734473619140850547310466293648365415396556821],
  [435658487249405975811477109578663162665581389979897229197992229704880869789594213115409721784203697322397969375706393554470335666230905744723997652701664635436014474603326592531208900586283015767776810751010506376529832429771038523118596761121332068315426386421932036999476422934539],
  [9840252457865220508223819600344476700831426260549223090890441553661794774478449797777058891531100155564403711593919659094474096580884979521378187566415928540864419046677591785676814563377412833344879753136412478110535570420223693502025768395034558113915739963429],
  [291576911748686484938034729728695791693043960781955234646140844081120103532111941180911535394489729474355580239997775478467919645749343573361061935664231408318215253898749443757910484628846274214971434041982446812710169608778575780403254195583082297310703363346467687089089112440916],
  [96734847793332227374343772367135211498001152672993727733458752173034704215497843719059329486347374845972746408437346659995560275928504417227616055198919756230238115861232077088895782854187714785644739269248814025105879941351553140188360704086770201418676959242649673],
  [291018108098557479065943527329747533878396272796342499915239200307655541057415869398140295077101592042542274178294988354631513142111273976169916842176080089997636245714077773494202736262391366786679559456336597540099311034034656968337636521925904116784648079540468795302965927804935],
  [96735093799526132413117206504103818392930554017599531385577131944339198741955400513695749448072283091571381062473123582638492800704973072365056289122134752504783895285271952547953010004634112788778276837197875891246510511775244545989043068379499732913472743449591843],
  [792458171990616252269583716419495010141371126444083351701171911086136603428899610199604816095754938091294595171537768846867276567320446148710582152447912262585124024757983313513401378722153003123099600384723241564099429144818669142059991379820919903338094307912106663972],
  [792450109996702644358879891319831428084784520846197623197640205932513867869693291580491330823150790977658026870704959092051096188450853379721321034910942597716320856930988183842945569389547789804791357325519815000474807752804757023630816265991773931646975742427724521486],
  [8364214589188029991916886565308392587753121814225299303119810299256237407043175698234665307493404657813345365167756360778024084071047411686608313125330840610255194285235823960357420397904396986060928945338191774922936663608737991462768599528996669678127071502350],
  [11808303066962353802722058329020089469828460440024729581579590955705620602247236587657740697198977792198842112546799762040398294179632681861006838799572524876439226802243643197862435390041069139445483139639597844418075056204288035565675003114789796106287578398729],
  [792458423041978890175895986392572158606036396728334585627062826430830663956492721286544469652067799996795585538187004998376998909131322534556854416857177189222338125354546650251439226708873303482735328015889998311240697490886035869253999562364817907825877890177622351960],
  [96735601187543506457613869879010170225746909402473504830576799339599952344135542810320624881775290906990858445674548898214559530173935022730121580452842413927734500458357055951447975183793896717637759704384771396773240651277505509740315365597995962063888689543086098],
  [68519668977731037173365041035791874122364494491952015855890243077792021587350392511671238609250339061751238553063521439561968237265973551990243119069889219057794011534340043066636465386693642500095849651145809799052054157177394760254988381415858050041011124224278537],
  [528441647953039501921139291022276068430266028528918590537053524959874538945444704379417110475109406454261572201581659320600451329162350094214803685524047525892910523828745146789404329733144688739764499157330083934973648465584413577844414588716832985056723980331988434980],
  [80612824172583237629411290234387717888142226330260392294245575107922086780745642699073450435740906498629932042790125757587502854172993691604885392633275942140989302296241515310119897160405237745278040544026270961161825043126195073013395478745275884267348273543061540],
  [11808302949435843503617566587745818752855286014876862282421737022760432075016300273111064089566319408289057124795032276002039018217735701539951862416231804992302164305499092629816273812046502249375039089517717721328273013406364023200259204559014555334197762867237],
  [9840252457865224003777231734472149464582023253265841003387461722978697332479024825038029802909003093868310206769269020543719814080708058842709277649936143440290605087297505448098593762662629982308601095919392114718829718292297636889030765554304194684339815260166],
  [11808302949421077770947173859336399529934361874102691706267886172304258904097025141535447049677406239953051604670181215910313143639928162462245567366431880694814530943809556421478316138795963482935619672974395825355279883557237408668183895980456147795009262321671],
  [8856227212065809201873374548676515150465238425185585168509706581297972800675100097082425384204772919867145640606254497135620622625055733942104581042132930070137378744230094892280588672550639556015179312364711020236436901191438105263562282378091125800513325531155],
  [96734609474600486889442561021342099721877712261451243721450334867613097555363641630779515855297258020974764957000974811219835443196530610871429856880591235193911474430958226125330837094441021861760195216698616007952120655589064487523390740166064767310190296128569357],
  [9840252457865220616619060647364661876583664680651043944481185975384249492028519402909329788504910352769081626923499993633970812180266662878596092700074593699463115364909430630189504655843825977516670890174684468266201973587349033426049738392713759654350401175563],
  [96734603708827548040101420672899756092866466475773016102762210186938802099702775203199535799287894903803058149036773109710104783598912100385339687794777544246064562704916346592467758374753189905642038549142262311913317990304910015303612252623251709293327102479704102],
  [8856227212065809201967510994842665158675017267089388291290184129217978006787179613442482011887508810090605365925783439499565477743886395893742775872497662517361782750255867259210752486116472182728490650471233479173501551893765048846857984796959654727514910384148],
  [290734352281227903475703590880049408711065901591139460146558673208578898756281568613300023812517703924087239571414060400787074414501724787051865084682364504394992333148992008306753328536818097098653637968319969068070549704854010598046180099912851667716664106136060852992389593301066],
  [66506345637025550161919778226348997213595146335346923479888038129391321684389627980648916972840130015316651622691246168029251026412869025703265757932776364960422823263455709656395928482222135982801392710586225721117572987037586169795736737440667450212053832096587824],
  [65501148473178942438606446395201356963406626707927390553864817988496463941208590237148895133745094404355642602399041548391604644568903854168182249911423153106990865910934390925028049020756155943627786456187084160261535481816398199317929220522784788487872289245298722],
  [7887577360764009618003715658253368890302274134285874610290036727927147103681876417708659869766637824305051174859986902546180275263187469087921079894516143399728473909623606777002088200392696792452829642019778751857925505598294359485752087130740768289679626076171],
  [72554395428537677715598341641592136666154097487237673348475197450804724218857780599029699056213055504952078775250417076547345505397039795721838453214883034178887640921728815112692566502513344349507192461084549400986543847700799104199353510910944700219753172591738915],
  [72552189059431908501740467027191325737635059273976057331606807794102804856614571304765178420664488311996738158474891383606218626388637069124722257191326450950490479316950439302303417445032925069894092817483326443099164175377507099087738570324631449750081858246426637],
  [7995205122025333172730780322951156631963549486000789790831206355459541807006517622607794381462235240779600198425922881493099751976750867598488175916440519844241989720048074949346836111852678839607367287314451733259381429200989764841617743472146888193238471409678],
  [6491751303108408943244209028172260916773598266555785357238233822914514857520859303286330282354351828902930353748607380880476991514138856913703587141147833319976787431949612849142500819570726435834342768648998972537591943098939792130239065244300838904300405000390697394651236],
  [35464133069762681441257429392122186405505652514947859563798523385855673398616319511373384952644768368863258823120845916416740940216599913051219228927473390488027617182366753642211647134517934344060862525167258436897045518526279053332530589671800460986567043590568713355740315786],
  [292721941220655346045770911980786720921543223815387020478613650138212865606260154720814414747620425867160926466255152949283653832000886199603107303891624502073882990821691545299232767117182151600355374080531040358338087805541346484023268687865144000439743268375833314450282154836052],
  [65498690331871461039896033305869647765748983967136369299186767929395449372636903052115384449362691569160101613049561034814683262784634364565697182685106784012574536443673091304980354868307500876742450708904009317699214307002068687823843182515851814361806638938071114],
  [11808302949421076022513387536254083078416119142505659143811172139279535412135112572697272072784339283416815285397940840758847196776547710884686479662918621089153829777130150990339520913503700980799670242586879842408004233666331438586748922595961939474335478095906],
  [66508300234046948693224092673546110176725870779745805876109133327471960808578251195497955537230394699372290306964274931041848753379606729545525974053794102286273516582899418892330372797810078055392975995660043314402235187717202158645993465455130501586858574410219570],
  [35490049084483825604749448119942348538445901303317337678844182259517358293449655170906897905444912955255992907195934010932017149560493848855556647017523411158809437610027148661186785036426721983578474832410005479092668172654823377945359653758732538442504626948658822139162460209],
  [8118208277741313642015024440247034186346643866657407996427229217894918835305377561412785214334085938694260761033229512604012434429150907728263591180826587052286077976709110903823393873501479425520618345860276411779881739749631800260674091475472413323688960917509],
  [308603887443914132826382773122553673257745887859881946090940437526490273058846276164059306729474383182500385283605006767304366577548308816526628199451684388557672116856494371177379097205845579062444152493799055889344926209368283921406838400287911270700828290022097737851788117409865],
  [68523828021948588835018232245182682064835453857674825728742909808411218271743364464193465890835780232993571714235280058880947451608786186967068525174832654932533946695382768909415114254833418145448517859248844634605365807455046284308519112412442952320116792370733076],
  [96735589656144279707715875711409443186549947234632447561590735244732217011916200769488928319600986175809897283665737279101359065667071916696646363637965735948016454487959473084849706374302642763645646061004413160136125508317531719355860402250570765580167939097657379],
  [792458927845008053600823940845198454023410104835164951952530227500695331681018363696122690880360769281408957906895791389125603868369213153875225251573648792265204265963554964251348683277946892683809599399691445280017172898090312118528765650115479952861893841746654199845],
  [792459935732866048978916945707165350837556560448284709623207749800307360850842927597762103387529724202349549425824946098073441951285776084961446394853708171819737267188925131280887227723201436075651417116549989546640283775250263600803905267447304741575847318170851352590],
  [11808302949421076022727161318735736545160388218803738938901203869336883822512907886472160743342472322144223223571577681427121339379757001994165179602688691149901015539367441789058452610967543292948967936517928460533352145441272331820683598710425473291001927958539],
  [72550461249478860296564980356057996266506893894267987476404488426287969695228768110505920495008385419756820257832853357301985332701449538134620138096205150672858721761054143310997314219805991290469504272416224317630980249176946317918251655651371330799595924850999310],
  [11808302949421077797865530022655657742611838657352822414443568829207478297153696935145161089067493218705164761248572842928041752256865899735580693993662139074130717729299585527863188557192001526746277337045997449516112632264448896577329845705067657004946261278787],
  [290734360928348661692939841111052600489269177459866818431028209786909698086968299750882120266260941430598086333698213372433406323154306816574723256184366985078915807575975122692683479131274942187973646102675335029162962914986195889931957334064384273821693280993061079512331105861645],
  [11808302949421076022753404317499255889432523329059678519043460119080818008961719461319061480156591230148927458970509192376352105684771206175831735799563108186344815727138972847901231630120772101895504365067833945890636423096196405138249494763803265031371565891619],
  [8856227212065807017098815970397775234951224366385878467280144947200290568099562190190013030607752923099159646856820271053365554660839721453647311037497944276979110522508974715835112125781796932599402256527118966266710759864910902740129301307601055073051769634851],
  [9840252457850898488139045810893008494827690200947667269240464074916953412885993851325608667387790001097811976388856417378418670771027179644633550109549004088124167076314003937338872270054092647776680058800943777686940762865525226787132886622336676172626313412615],
  [291020185405458594029418064657399348830476074794285582860720851601683206286145973017797839207259953638613760899741685505995368640509610020794172274920328957006840653291111985677116998647938566877231397725556864030166826026518970849492101357749793122648320239418132572242539969519704],
  [37670159950768961766236411468213557869779966336571968793228371354571811888781064287194332509422652835020216084872108190781929906754564056161207538601779478047540122384853933800552523833934333650641270782934136408599091059035217949131111416000318079892656222621656499036399075466],
  [8118208277726991540883458545230707487698097154516375281368842380946250281676328365495693700636328239393812886826000922514862828192018090089428014816037245458555090972319140686734237530239785730992144377880689690942051868075242812463721510469535023286708916494370],
  [290736559504223700610574756536441270984795618179244209976355585590058598872990067541131607130816216504858613746722237925977640780659713047288863003905219380699411040399220961669427798977934389365554690077131359559059061424384487009684407902175420186543295170346694897459552729006083],
  [72554272425381954579826828595539888156351579405652144349659323450423847362096075252181473788026258837884618382114780206345007568743362623246555253336370366054097570622424448658344822377498600330227295936345181090629842711875760524656286252427434671069343234478710790],
  [8856227212065807017111735242001977645952926986324959598242841287272311570884353774107794294245956339000354406220869187137965621115749981211793894070389988270119306648741552323103504466090789797516168820187067932798330183294777016186277828790787793938951640236072],
  [9840252457850898652012166484791295595722083243989205726118611255471708099924856261239346108293805882669660773961842898595036385708897551154284459265996162497149533133895414311246036769062731287063345947423105258174143315327835769515545458342672432852802042675248],
  [7995205122003855741992575452574938663530556859780464609524000204501849548714524180317627662999389512163268324489249569820182771391233289449329441673415403781766990121077282544094361431071308121572102325939261392304832709458782552776987164654514281815020285468702],
  [35732396804518923327288704534592917653898780292042720611186078788643476679084472539795728050302750920137466579321046303365059739092961410825504682355945722891053491639839126497336131011411692497847880253257237403767979630491600973542267636895943591725881993032076436105695600678],
  [7933703544142285452892884412241194271907648852196375304878427064288088600916783612437357757147016037977375027899786006641812641195353210430835809816752310749339088303738541211192263287427313526689746685800800829618392768981376705938224341026361399481120382263334],
  [11808302949438976320729477517756572822961883167634135763692676151337544640260650589178355625840481261372498589667970789773391606802678894430744152009161949898705984104002282671209979931403110264028238066347383391925257709681474770787060690589984733419457565245473],
  [9840252457850896685427825117455693894814327982845065181268934101570750689483846641137271306281403662032884730239650779117772977176839144949695588688898559430709350904550269815233074692923890406496099598288036078224901857603203657175175180982816359945673838198819],
  [660400913271474228763858913304933742225142751220737604330773402177052139070445698979693398085167175744882499666543223274180677201599631442179798287717874136083410253510283164926912678049711034299297126760249839056459342241317674611692755671827158524091860983031295655985]]
set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private theorem color5 : audit reps5 colors5 finishes := by
  decide +kernel
private def colors6 : List (List ℕ) := [
  [11808302949421078207518331251191681176956422944146753799662494523981321012275616055811975167753007608533201835928642654532475019520067735322263765872713579076106603018336393217745318011937984739206618171234027863872378447158270162757980790816952209411756001394695],
  [64997081540908189060753753613360020442153968934272508558087175405854661691779571224678654651605594787829430415745061602256916012874871369757358730864846091044609596250360736442855838556148892128418503589072152173675315615388030150758937720263832724801290083587194894],
  [65497712072398600450783520825521925043423832625286603777778231941417304467189324961792267225131037939582734907732448072247264417894699601840663132696782076166768237079254720332406633980692960983523365178189106269886040885517285096930020774751121276038889106048032872],
  [530394458730312873712997138301205049620722502426699166585357684231788227855892751105706394653084518673674372008222054140053412441795449166495226099255240914114866714076648974412239214483693076300729107738336907631342854426715327607778091884201678712244884851481499172867],
  [8856227212080183279103642022045383345500629442711543956662355417200595134980279363056383738342957627703278402867373304248874006190299912050251463552034787839373532787096421537654090697184013113060427267887463735581167174387006610868593124358492126133674387865634],
  [64619461852838160901323557592230592008679292950473849358686484967240798382758948627825906329699852622385217506123134135822791273759152137126065501710068253425940177392069264701659634614827924270813366553012128973786410136279395306224065377491633352756911980735922187],
  [8856227212065808819596113003405896760014180913429501613892997421412004813122077608490672137186746573498353016704860335234786771187530829379289600588347050066537751898086046643874158455972985437660340430575847767373485415042731990352486793157369759563566805680150],
  [7933703544158395713537762393839126244924095349456459646518646400616385908013130714862836452336655555889577570483463482121251398486343929183213693102773629293697501729659475871972370133975861200209724055126676727259082908078557778129971630572421114802671485722712],
  [660400913265708455832401574893082547616417612423451620326197263232244162296079530925773832150154067880851220178960681292781264998017452919408553060272613924520007587150219110662946010444624781580080193929121056325458203883998805231301244182374403433546999241383916609620],
  [11808302949435843834803729335653460194963301291444820454140078342757317955222265575770009408814158677461744801986593941619211364543349465916024765566837121988765986113971511797782006503839348972787112956751808436511350468966834138973579576568372228966351921758229],
  [8856227212080182895849562176583235565417799653075594654249387596037038664938037432378413818839524530112788528547299553389202166897971226452587041316606335408758247554327098415984854432103115163409232325802032501661406759197192837444071318654170963834826452959239],
  [72554641434849123985830712209035045731537067354867284034786415291194420282360067358424189306299914462744105055846194655779879489639296011617131415836946184892287174216937491376781147691463272919839004917148815559745608023468105182036353094001104515156636043433803811],
  [96736077824771931876971371566398774408027979125060985220162868207167397034811348315043641580850359246798576354767778650438151220088920351751649462710358936476947417762873879380223807799053035148658220935812558620118355701287823017323261557408141577652829417508479010],
  [8856227212080133925098060979723998382821791817957485346959922635562090992225689060951765709815485500314818118732146663347495981229750228606324631223682406036189160761652803149274489066210908836472471150617453443713712706349918547845333989205980053769588564336658],
  [9840252457865272947649758055813005018402516316840630423186749693859751453396807466650411591102581650560383849805509259382270609409532957286395063317094577693903208693454374180782033692303927473931896814355832588260896759115678989068579893250123735106093205954636],
  [8856227212065808874227103154935608662181342580523022977733149595295507965402397705387989038475156171949367380682526791963478315355961118842983103067809889359483066643944094813939985462231652684069282993818747526522514648186608012102707208337073985599200219398163],
  [80615345737275547575769542576624265270345922921870399289215269632872526668795316195733030075565306105853675027026415793318833503804252631318024317333937708334304914585464740239807251563412704568109682198671252391502528027084967272268153309061543388602942418825789484],
  [11808302949421077797925545109539659902029843000980455124367603169386089238101522054636029794076771439255291129067023697449794688771928430287080757633833836688506781529360449359359182775215405891375984676008044727862493179374034142879158089780743813620518251200561],
  [72554395428537692928705536675166808665427485482929231155671731369008452351043856527116009535471655204049819060946675441862652784614076594134672375183679481866389026487205186379162519417578958873889939929695783323514993004532431256473008483275052205820413262922006565],
  [96735593499846271999637039095712307931091520908853964255281379552938107096132511936798314434055922314959402028682887841248694350512781530885301781041907018644132587744874442145072348995621220438697802930701656230299978600446662386271574961650750095333532143243755541],
  [72552185215583292041864057732239113125366862614306326127309661499400494586744016662191143814437217730472094611174711705514905787438431724806680728117089011308130176490841958828807550753340629126420780114014507303464338439974826710337173437617685315567716354129690706],
  [11808303067649635057806073281559683953934209105019310408991471885993734882993513257367251269971544393991867127901919776881767149837039920397961532894702497259829522171497348873811818053026277639814636365111637539892907595936356655701155680568380984272889230032929],
  [8364214589173264367695391492589847768261756158529994801641562524431546601227691902341830279688915685039489511762747150227042467395419174252143843863899063270810768680118462060124081173273567413390415243819011323341859860280637947581681795306714467458518071402532],
  [11808302949421076022733402716100431716566513112012300479017367356876069890043756834555279926130970838193461685614167209786445155784732711760245869231398728604111133511334201132579719195858350806618982721683693318331744007444203460878158367384021046303900110979113],
  [11808302949435399462078689479110967766416893839761341955519542906802733286220705430717921189902529810038555580731959287455715281863701949258022344982979938009473060681386313404567463697637381044411308783978704446708100166689533544318665716623000008034815516360717],
  [594365609326318844631159342080289311112387803189203460895604076928584863316828422935181928862922534964149072248260105768465563254969444327073621951315867191579358936946908796638447332954783110679232038700227128039281226377517572259575434088656428497891317026924555157509],
  [594363844102265288978909048634215360044587787148561008956388057420879358943440552932668821064549044287596458592927531400595865145720112524819418759860831747989488710745275299503779780704954817696225166352367166830210991805314504404047282553918697242123890471716202225734],
  [792459935732866048978914760942245097394325323257304075928414649106312587599020264551889361627763809522627648352434568363616429493529890682975183828125413771416759061070552468783888265469511023075541865248454056804283929255848311081059239738028608841201084886802932195364],
  [65497708228549969777630986218048056381512790164512954964354755196875492214351096611629666460473524267169233058874353884553957160371810493433634325162149745208493447678260921759528319751605042571130648397611918203342817151483148196580181511659654287176040956920610829],
  [8856227212080239240918622639850822193532239463728155159626397087163680855130594181736955693666886806978962303856929625209580787178812214653305006238817956472848194728304718510798584937978293175398833434336508236101783907489992711692720389446297086342469729517575],
  [8364214589187586059203856665403628231791341928591258033272315907692674708845050751910340409806932537583632853168851530775138466680051035878801848231648015315822585037440201389229100602590015368227696662471155501965718563496609839294854693023175691921178302480398],
  [9840252457850898460833317976688587807538145681944646680100957397247559318093728564599252863815061795917685311058498918815671636164422136946322211299863698725987127974150579475323372396408091299266689280208021555087885815735929856416119515512201336659721253617683],
  [9840252457850898435221526595705528073579090934162763260639949438048962972656955067220548763801931619769127870489026655153471212894096772447477056416369237604666065756662130327222609778987739198924023918255951075214920777387604378922222722495916711503800495521829],
  [96736077824771917502785762619138646816194011856392732628300311271845423797694827027593843563463175392560260697946040734329111771221042089136348398261098699482697620844913067624203480301147317558169939391575295067128688108491451924974354379291195827715217383306100786],
  [11808302949421078207601682223311839767792975532614146441380456752794057940492379173254414101804970175757820852782521213466816849829460457348289629574061485140797207718752127238847586332469711508963798116350497806818247995275811628481238365469426524279349324029990],
  [8856227212080574827468377176286281851803310186232938782053667088052170898160936452063144735677806526690033267102941502899875934597126305473285488123783215153896698536691046258443408805448905624918615024539552657705314029574777534734210141157910410978918065053730],
  [7874123890605001622754781455271020947366843027232718645789284832652491581775730564409213218755623180830476741085393390624295576483269573052939963881502097960587545680345646999951009099074476091900310288385248035873399505750208133012827892923405093482106789568612],
  [792459935732866048978916617985928205043771219995737554365118154197691900560698684779181575411733779075245808682625212314879584115237140413754322703941977772741122930001706735641375695732025579780622005924274204041124144041926745466358878801702413470164246952145234567202],
  [594364601922785894057920867350657304740713228794458872545294941441276616612561314083815894952332146781486705232939193141189132182860582682022519180033950784577477233933774995041738569581726029395994798513517893274806755467324683639878584048135474666121977130607572615204],
  [11808302949435619707568831845894593888813921711401693488765971948045572095751441511188158647989934958853511460862135284285972070518461184486982689946009246517673317501667426893712008680429858146747249583822904700785032590294594188565681295743966553152747802869772],
  [96735589655997641305630242725297781752195567602813165105405777388675385847976327025046799845003645705134128118544186335566377369812825875118651732471090962431959619613589408752187426773895397349515299444877387310574981489480597319737132773016502057219259384874434609],
  [96734847793214686138515349175129950397949001825682696239573022131380693379845934600144185946377066436804351968605647793763758338680055620506508246074429088075013030379490053018916328185136549041800608310996242344904733691439106996923253418201993134643806546532769830],
  [11808302949421076022740074081786057194707726985533239558593198822988933338660986994733266079267899973406374864287928074006759646238853115936685909621622925590101986600065990644057695204237857934641946566306167732019762724537905662736732624053147911609681820270629],
  [11808302949421076022726787603137411922741195425440432748651320010191040483439513837754122371746505812975735235227801036220958477191044274785646696891867100236803974016304543008985642803779252366308953679208155473476915864478132400842558819965275810408087918608395],
  [68521621652696166675321162464318514296573042893546737507046785692718560259958875381761958403025152236970744486218492553819151288581007506115894942741662286976466278347630128953206843383282900498907064906496351623354239685294134928286138504290535540751275426125742091],
  [9840252457872376082304446516399640763480978806621789729906363523107426157430039661282458661269813101233996237992323687904962166671926005911404178320562454065850351287321195435013210460297568730303525734017695741978210676776113979820560937835930931805749759770643],
  [66508421315278363655429404877382948058910257155966365248246410666100074216372674909163546534456920723812678813083947592886545400505052061058492169299078738723090095412654400993567360904562687293326803887889740417540468381461728519803647040953844749605924515451371534],
  [35490167455211694520507315187432867427765404007634332159894970012545642510048525104564774052220069647262850326320053880175529185602795628735613727295491360751017635241784102046573579690950525364761927823180527610512521736860206123170340397797074601726280417007618932766951866381],
  [8364214589173262182613653303357193241476896698546671349625280027042855898403263139061589879325495311651020057814586612509347361508332596633951974809554729595773543815515619704264396251785737888255042604163892869103354581434311978692584796018361128906865525719061],
  [8856227212065808778527805431037285862427951141462055558066973541249786339915658208120494911493229503793840323535744051745159408337464834874375436239940977479254319101028230413951077863406603086257959124702345198886449008369445622574939883229000277257418145792025],
  [326754858696314380965114863014528391223028438493458791330628095622202731806236956478322511351377982253808677582074254397062289962342088451027018838475401255639946074116560932979934056623251650508778617569935748904285387934030041396208993216561618134533144395768163447969708221923366],
  [8856227212065807017151737637192520708468494473051775972416452560724398576542777260110130502210419657140081049440156016557764997575405597119360578125101750223886760233118047801053661080597962171644020882589291243118850858679418666383400809009479415099419122794515],
  [7887577360760433198082858677236041009344127407442055996759950519030149346376386295812107548462732074089278384137872493654899910485985453775068404947809926545245550717879954988072369059957036186047467774697834186321636237318410172444974165854377844194993136222281],
  [792459935242775350412444119488933390547176878886264430144190449395671200523407443420948871190706546415733016374748660317084322592874283678738059584219031192283190537173407771123923096697298415422932273315037897116713414377141169591336710317202077019790327717232644882465],
  [294988871869446977374738023907962672546214843837359903670062449540566274126494669181253801489548683206019753863137509231117823294841453520486493917728474260316665120415642646694187112105816861405432291326512975542360093863640161600978499764461491723689572478823846911502358820290634],
  [35472754850963926395964631511717178873079084368897143752690742143369012283551919712120403146440190297129023379217730700481424629751906181680726627088687601038901966869380210488272539296317723004616623962266789401473994214721674928041673900336506704185796297131868473113652510761],
  [66505838249008177793298349475988548059769658767523987539151131709368683256017029735354716726496077125648874370235354649002201249844564755500036042748649683245569866451243864060362253726240757817811012109291735026946358764258515712621627706080509028437046780484419633],
  [96734125149792150330211526863677337885970596370959035044281352188779387884876152172988269939090184456432962641941585129200446851134175163937398817952243693566072065870377303020172355159606045385406581497427020950507588537669107861501292235961714334818064962824052742],
  [9840252457850898460826859914767033753896775889894654518764682130422215972612812869438034470005450836947336503683678073870330895943344577045912522330983090867267144332691978876059729268323426259022329831769263460362626695122555670440357921901039383384247918788621],
  [11808302949421076022730067080950392359494112806465325211568940864316746480595556664777097518561923527324517133502381398293857334651967589443791363048865268582024820845668300859809008220735750166064177747856058830270970547166171501174519246793411159870499669999651],
  [9840252457850898440355845608801150759679832584378398237690307831604377255918843450690161942492607984300268049679915735639421417707049058960366494883594428794004093270377507654329880233950537934249085864834325807109176510323482294657560501097232547266164653826062],
  [9840252457866112031778853791431053750687769774971649134619571068052362981409146460953613309329438945820216317242570853872945667030282195181219875632915470593149622045894505671127121463736509185446633341076102657442109716870549386367895610604331137086625866203149],
  [80615530242009132279870726509289150125022115952169105608315698962722182621356377300734816121164820295150807009670148360870196325080719133920085895127880556293738871629114072250083708769628440892294615374269065940443667387345888103053705090252835848804234005747892243],
  [68523583937414833812263645292659730553204782579306557657488200743374828415818449959068615215167503733895293757835747684580065685743847103214336896685338833978249534607332321263992347085114513822635034449715312825413251956687355449599752963132708878395135799321100322],
  [4395444033637232977175044203297799874055524638209190254446865067923582464416069826579775395658063730865769745237737180861099938640022500065497323196327142634990157618806684522269920969333148940061287435745888192916796383062876535010620571742627762217672884690993764012916812],
  [36008289015040245134931498314423133060158080688231377358002065077973940500713953602409400963533013567236628580339103543577855725603481835725781651680547528346954939039244714187365078115999220144046041268837974916407129685272090899488261151346973609431144187115533497587898662917],
  [8364214589173262182613665512856276835671690883064585154811672010351083884272571214759944103758135363695783604034959015124851465413057415792540589811057708477849325090600139051547143423484858524806394342309746340587360679134751054015989578851186439864238572118036],
  [35462987660151167499870937240512118094902276757890816990458609915339696093596725068817968976162947170728195754114233128167727689959694164573588824553834615475433163383460645232752527388868581999727935700661992136923218551315798551856651080232279003494111306882557753592606359601],
  [292721941220655604065051027244397979254612259196840742382466900858076613461179920681580996281246367114058151518543559136980439448572861083785964460634640894921926837229407378539536120190666163917325601346490077943170659545233681818555591925765778596332988368847483768782541027803185],
  [11808302949421076022780079014263127904461945416704820930200083682831038370789270176820276644801208483879419780814882392792743237917592632023245835091009025559549749254176259042636107010631408285890081593965581200334819081907787156483176253352137846615556500103174],
  [326755395357973526887963221540639734544768278822001709989364360424556199010729323025795544751594270630971011535191269290463508444084331020227155545260330450859207658684320222966446557569271727208327912302591693464541109423087194259536556871025100361954601732489340491911855427862537],
  [72554272425381954579062127783741474089432157149638683913640076946244827571790228675001436714143096094574313451350258898913690840090956624101788136378627250411388936887855528831345735948399259350305476441481420870133731446951968624845117347424625035519574414065008653],
  [11808302949421076022780077189196991213251294100544917110225018321288260060955738256052055363477348883819485387536890236073453772333598631322780380455615584496461443989029586001144045977996691773509479266523898478925993896846514202932411833166347290521104056057891],
  [96735093799526146734808808377636029604591651658834125686675980138584147664037670470825780204663604676006147390215405176340708047010893564679015578668934987155912703670990207517015275756621944597654619799430062391234858246715983465492144845458883785126750521523322893],
  [39885987779776294672663228946463651115503858273903198899649364074270349147331593444618115739586895651829777847660260960215269732547765500989638999746739522557096842021623053340349163957202547923982499231914415098332905761231923562560637855127119975156737397146625896825166512216],
  [291019077491519844634414855779233280247142234198947998201388355667598395799474059288921676500424377565571622817070484304601317063226301851715047807255057859187965029066752569497725915610708811778810499202522806392118114731052727513040194220672346930147683168476588562402517782102092],
  [9840252457850896685427823489522482789891212079141128019845472718528227642878656600854051486751107467506983583632958489306603564520124245430065174299755317713327249776683469873958576658853610571549698327757057808429902494458602045267066092470402061012862822301713],
  [96734847793214686138515349176350899918064896158521066026177722355973648369884528321909162397666488197951410826973527495436769196493487806733938833920253659721665004776925727958080885003473623052456703700755606904786799291698890777163324216524768804536662839590993953],
  [96734847793214686138515349175133130537848890712857799406609362930125142753511181690927014611864259810661549162843206007239271255165860166862775266149593829226374496442502366715268811196740878148069365440915602658110557668028753607246240443706028927974708800033210373],
  [96735093799526132413117306474754193391873919655907150578115257455969716413599369831554044844273436723955024068417825745328457965860924851429776589991082353168540024488103518488663986845017720005156120989904469107931952707060787032498555700399201827705748568285446182],
  [7995205122003853556910123169806605842425938258394951787835679649436154460876259353658156653726896049156070501191615741822927341188725790529524887549126429757974976751422253915287597284537715381447059501514438947067411232611393048143143430457032415245344710860830],
  [11808302949421077879795478607433392441538747267848497165773562641840892253638236616625081639074964129138658075280642128967066282107917482490113274071340063528449717838054449002855268283986060525490575675273931067941395039203961814692263838036811899126823483670566]]
set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private theorem color6 : audit reps6 colors6 finishes := by
  decide +kernel
private def colors7 : List (List ℕ) := [
  [8364214589173262182613665512856665073273259263921627628487366552161751138158136292930830141385558078471936727844152793121641387373208836921395344621345211044694684824259947783245334519496361593406318626922672411661135103630740522585583414674739839936213423833105],
  [11808302949421078207515831582002261963547686079068319205924920987115929886958267764986400343695514746163438175026298417453473929918689383787055171711767170842786458994523641867416676984721643979949000699883801553472315045894053138972002014515833378435194753663013],
  [8364214589173264149145276947046545558266067014141747599291900928109260295129629604759109044774669291106866028268506395561188706126194695973211131467461385768319926163531524036211421647141538842283986807966463504830523570791629783548178412288340370290492941008903],
  [11808302949435508222648590893392537505098075291007024096157611574660356588242269867039602664786732586486812807833350777623003537745334628774091922682338870853409268474568352590845685806525353255294350836735979012324058156088314348989033107567030720485096904245265],
  [11808302949421076022730068708883991801321237888159318396582986006227107229805581427734590134887857049280443314645462859260561863787451180842545504694585278402469388564958804999897072323977339588252794650282815431010097653636635504874656083681610561038292354203690],
  [80615776248320592873924721392625671338104567638047015805709443534948962601290119426650407817756450284037190206990254728523674839615027553578867257448419037007100892610265475380567867112247781183344409408731798418090408347508853931888162293366434468624114790922092577],
  [96734847793214700682596178032277053430846777223520477684096192779844420622404662631675210471271289762541870465162778902726191123516142295992304671184820705998066605271848750470720384330526771543130446132422737623455956399501600724329496067046541782937640982863970321],
  [9840252457865220510777772501896392571074478240796134209110097534252411879026132898449077017484862272097278048688181200886887790051205555720671771192371835440356850304794575930407782047863039718626262068707724285563023886008893044595925398974889003038849937449048],
  [8856227212065809201973345510651963888957412078677335326174287631476370231050297638840985249667337568283533186450790813806084010833297124867281883453808638719222495758695398627434972591376244564856143942814101664767133999849311685629997178371719479699352526020628],
  [11808302949421076022730072775538826945644734391897186013617831133051371634653147400117827982363403092454157367641813000005365740030998516060574522416850892686040759237050175732480315655174182155335061920940256782817578285214714292757817398811044629757104893476888],
  [80612824172583223283384573088359714813151720229257791483273431184143473367768957559246896040387154492230778998324238829612818564982221788031191903410820692725984458253702174165471134869587983614385637373229406760093011114067763058611254292483409488955416507276615692],
  [294989010223494678570893885534596609641148487806484644448976897099281526905319287227292609804622455601681736673962668429923754932795262727211733163650815148787291822997628889750694156460028191487069641583216167218541475765574096615712114712101691917247708971013030170382233797394467],
  [11808302949421077773967369652826508025852709617786794885950438042128584017734359182542505851664770682066092506311280389412871138133986323251099873612473370567907284102777470733234518953017167878846412247680090585016353776144409262292143916246241375536535676420121],
  [290734361055137285625109189926206886064556187294925776539946536003402299932755231856116597270356016505569466702162485229970617049003330003898157323509415009689454924479550985913081628709017000617130524089222202449774123552717135971259734011817836185078565868123212780889375818940427],
  [8856227212083707209264798804022034224804828748418152675162219037507450524818871211708552432103680899312796903493601157826233278332651526347712819431510119892876968901924559351685295283767835382305584144815663278689147498856151500171255760902144849971114549002257],
  [9840252457850898434369635750250107863505156773108233817189850727234637403954166512644941884747385510121746374124546816949175589897684724253169994598175422445789367915439725484622910206666768561556875616604476997131380207919135980957292554943429708990910950342691],
  [66505838249008177795046496146987241871411419413168145477938348923293307651080889515073534463113020636113908228549168558090918665731937481232388521818057233810296861745032217034093101412126814013729963556123480076223310087786905134111676369238472968624940846427078690],
  [9840252457850896685644510353559516345330132623212495894474729055468161160316722351792074324642860202059079404070057170669439981925200314225705449416987702054064044960578101927198972108120748854257839829122705589068902819554478590737045798775698024720761453092882],
  [290734482106463924559090758177474924126512643435213552681112492455162967240679570777340649468268403073730005047247920666080051820600445724756501886399433066892052112141489362618381649906134348475328013870055221499353627202973535092853048583752824751385832774248248837562676843446353],
  [11808302949435424329852462528355262776046736617647965539692790346264747123317461520351086494635495816510462045116092633462214966436820429770752240608038158612297226599423194201106501433831935193202053763629082753361323367385063064925008747147487741773444109312100],
  [9840252457850896685747863769662050902940609309001022219704400641082483200994094395718111599935135158880728917775591333786817954647680878770129951049701034546208643219488793391492287334960803602392811113173151492845601292901929831413478128150929813627250479210534],
  [544836989874823469513655720623134205162914272014982455881233331652063389635286508603512207937288158018921885529804520755614246624032617407666975288299310391707811227855664299889888555335118287809148126371675654867401693812109138638829862290801268874924317013224322514981],
  [80612824172583223283330041860301866358319147509901733175065751157693874405978346933205453407517416853124017865469092455624253854058211646090544324509334190466008430403847771865748146012256434333573676287988785742564803258646941199478392209094654172435690333462888522],
  [308602788303889407424866416672394642915358195832083838132090495271593189364019738562799139596524257333817140160707373398046243139508322160466177688840943642284120028926172099597859573717287862621506161966092032168127046837512176154123538847415408831247497740208099140149472815218737],
  [8856227212065808874220637309458776985838095174891681507371613924820871942788800976587465377037858418629199132198683769708053854037865331089421930512588769371133739208495473267706461479815957514174194716899542409326928862054640581753604921467507419218454203899914],
  [9840252457850896685747863769662050914785517885431968765905652792354368226049962259444419403377009355857709223836086840031728828390853221534580275853341286700347438884251595614833167822600730229063134566291114038565669697607330204605637946050767220103282884091918],
  [11808302949435399953725044191080761385982549202166420504814860984385165330735240920153459628641134774385115330398030887722163197638102894753013371485241127928201494659179851202957419192281946856650308747928301692703129052726422677581479591657529374196761189425180],
  [299517954240150528039300441289319636427555046230601459743424612469905479204945240578654790341094927663498281521396073883786661777672485433071124929588849679083437002406728116421508459092848591840440414103909223295768006178369257745524524507958440046967669411636470939718291167412312],
  [36563328027453926077173248382394741313724116064776199228549386053002390285864286303435745532695621067600650453245075716954838896550836823102249035919683829577015885087159967449718909787331058750833786309560426755709161640176866143083030175698213445548460608227099343972956373005],
  [96736077824771931848949069148716375143791552450976372201544903483825218417013132757836955529165069036492123670964017232312469067426502602785396235749903452096667334533169207094409800391007641257033196856097570351043995872414285420103950520733882236295090796394586118],
  [11808302949421077989110858992544343071061277928277587571473541745066993699303644015662279833330585079426408637701492999306376947446367829448847934393775208783255792778118706249506693242684467212497022136089972388563688389060358041219099949884441865863721489104913],
  [65500658382363016873069842242552906143360739289859169779682769901611813579896356870745738792063803147882785041636646429351190129874794333500189422154051830285214972745525015231687134542181111983912337822210686784689986652647573355569225728674806634668456335152521266],
  [72552185215583277609665882999412314114413676910249681606164137164889179802788340514537273955157927422435421235735255620634187823800778670435414214590373976737355758578697992963226899882337086579628610235462664536482316714739470328519310569275513377961899923272761385],
  [9840252457850896685641228440206269914077082054910564388499419117421996413329780937774196784424276993857067807275263277692249918847965839530712074824636637137962579542818917600994948529630468258163636168947676222408422983305995254111642178724979928527965004505102],
  [660400913755799154416552214252851146367227687950743391077476786616225042612650530671378201554982751401672380880135313582425471492495629221943907704633300152060800601391126819664448190428131672814578361543087875227913892254726942214729367392126775167544576345567625052177],
  [66508421315278363655439646948365817732353111208683756344913903461367676142683651042692818231216857574410567952853267596686557781905371241824575410235245089720303251378671762054393072788849249808710302493873389207110813304031306807681154600081636269443444864155140105],
  [66506822274253977206358347752004842064681271857628725589637261518584909468716678357911357273594255268940785079172046095238143377703684330801434615183111502965639751547770981706561959818551825223714104191479888484175462494541854441930132047762468977696680831797690375],
  [80615407238970950811234966951423471998391159131837127748028200631854624599048022027390004806931320299106628216726316031813523759943677140032014092449099644987952357024471299809300918480946543504257156209387964242803255623306653636599079946692378443167836732312789080],
  [4330034570779729391675332298478658865198851392484231136304067383590060787285938359353598012109361208013427178894867194438550693019759186003487731195340114822847768085436870639389789519704801471771501906834507468679863169960459334382214233268546735699090404360310658878144547],
  [291018523802927184324724915640081112260523047699380879915314885391476663984238365682710167329298498443826077556031792200162865581426949674041659021516628765113535338132623359422954931805924137483143323259375090130117905201434113860648217470864432457332883179250083907212217762185265],
  [80612362910749275844676400994202268872042853981557365902779621844746595892265069475524262006396044483154222665357043190868990794328108667301058897856604470477321819269230769923354445822176808016539556302393287410353410285639675299616128141316879453547599108419772428],
  [11808302949435399516703791561168284180071835025658555449232597541965023887743687526606435795237328729234210728152410764603170402813025221803759225355012966562480233673597675832926280485500469746539667974811273158577374210284755550049411373269915026018228349706246],
  [299526757266931251522791052651124736624667480349907039326727073899156211087972087644920699382411589363157357009267967159215201442537491389290621565976825519698539387488164930928569808528662639560014830149961104557245752365568854663738695722448254657529601180450716047294515146424408],
  [35464073902850306684040485596211475727986045995538037431827220508980921511524804366266122613050352121587821616044412003253091645184951998391797401866444394535719651846862554561363835331455911328504900409292516683442221244244363911216924436239694993416816036685180689748920123409],
  [299526757250018607496875000325392087631172615929914462885598011590990337242005946445093539162996261228977285172436120892799447122549940095049880898375191899404388233384729599197730098009313330024841933187316553788113094113312219752387547462603133280661893874009579089606299498127366],
  [8856227212065807017151751461906198427063172145784861552468963797777390527908619282945990171020373424163288472029599193377440806460773114374462625099862578537570874236932485935325356934017405274064730387332841644676183189555284234226265090819069000375819942789131],
  [291018108132335826547253234252779816488478217118930175486833003429409157519853589334954284501990698337770029074605624552442298042170642795602388714507777248634079713006310879410054224272826257922010260070981622143711562805453830767046605362056549553106589225242957952502087062519822],
  [11808302949421076022728406582716291096723644273612947846382659870878604083124785359632606058931152260072268952614565836235605669195329647279109860053047972213931000564028019467038810602039453388996754069866370432523760331448315700872224553480316477006312087109645],
  [80615530242009132280082397629705962861367015523962245669199964323909046756725805486936452914393292499258505267700588539479548707422292130983256150270387185460401833184629532516732269066146744290188350292186878434344763509704524356836082137020065911210044553942810661],
  [660402424788065752609787996366383755555522218164906435356308676749456308501342028742959353330751187247094344233846591036187902970647857636099622489190401685468872979684205816481894407670615648978359898437700382743907382697372144326243221860623267571921236882680479498313],
  [8364214589187586113828232705544194737466904817544313292620141056666906366690416357194809962524832354407340819824807104391465913787682610167455603257817141459866807072773189370627358077189123892239630578057476067508735395821561761409075504726299271594624373784617],
  [35593907562821869623798812659539089429825699486441050526074031591981336164145909474134639293575171427341173311528161251188301879614757059079442928208195349777706378207723554005670679433901724751061178692497333165820519539015037057940416334346957227961279991662377806655235227651],
  [66508300234046948693439176145668641196420524492882042782996847805814893490081320464821624699400449091541862648460687110073705491898748547326846861462312886047084656034005016156995936780189388699880441376689517073665250945777446186089713289210169226476815948073418840],
  [72552183293658969435662617458775152458379659853298095917436668896347350010642882145103147513628907651476019178131347546388185579994599306432543566533592859443971106152788154071221270983201774396055062858148003310554433216341191427758055955265598903219586550493888588],
  [11808302949421076022780080438704299459191702709474857246758594524706495769635750359181052779439186847531320730413163200094891078075319225580845018760577813764870899049099879091080570692072198822754685658710766819311980349207090793507466908075876945268373721194534],
  [544820866621171280833758829928387240295947601321695999493657584301280520567141952962045016836091415895519990052272428604677211223753356580694710082918964848508731194800724003035907630565170030135573760513369228005525253470956521261728507239035190962422047003171388530694],
  [11808302949421076022513387536254086017030292635081228823235698326351671034787627909664504623239999287788187064206155653192627537815083550131811171912413119749820480423524709641709617322313197486109652894198103170205756080644758348063456076550565851929983781445670],
  [792461950586058371811581391412302308497044064269495631257593933950485915622248238292493958119733611694553275148497159729717465822235674784739166551510623621492566704830859828181538243588507628793390443217212316290834146024477932397792727618801499570366651869618118918151],
  [11808302949421076022727155516043520545117049407362470221313049135339546814918056728529390056584615142339055151115144736231509573759794075709807983571436402298115715491257159694677404459816724824802296445841773181195846524866459350211895575315298756766726380339213],
  [11808302949421076022513381030879964326911228068975717875587089106072309434550495520716395157451420157859494418058351058817606896245539074948998899581529406700253233090685588086931048444120343432901396532159509753562061487486479697859185716481803026234257021632523],
  [80612824172583223283493851635242454285521162704240594000792472285529582966657163049705935537486190025009714054242836804923607269659601406257335669692703919929246971340360818141090642920532482723684040050422940192729556754843554551941278219178724414359597502221549587],
  [8364214589173263931080370295655292568654865218211594962853798053886027336867569624880170304465885835128364847752583937201826624778495613256033497716846701000985131603637877911331946234565453432152956167077523258231203699148013726135609667566064113428859244249107],
  [96735093799526132410932484870025316457076884439972416630810026625937971877663438814858146912177899010455806520500998690925038771185301165775064952817911106835836087033061614336274340621863649577139398232553852548847136751782476719338947794991155524632914081840758797],
  [35732392586153226893449408636214727237168010433583738941019873648772037503333505311180003069066286120437630293930923059352766183391190369821685023057805976003273550360116975009649615893289970156334222227650156754150649378355332944024399636271875346698387370788562290596655464469],
  [72554395428537692036825626173900832006234425694034536602579519402901630763624915161827451773517495889587120751850605824974608145400392629808748140415449044972099250244760925118749631376776865903439467405702805207380384478839017321506570876603721164720975742517649484],
  [8364214589173263937475048586760607924840461987872408176827040931916798821508907297757524071487309271849102897485602054153185413480321837817009745612807771455250168801269948266531369291185558216031768062571519228593582858943890832411682367418435049273550877761574],
  [68521615886923242153311392296146858421049368524422837187165030498655731096819729357558163504225505546883699869404170098751377644875579684226319067632251959724053752188410003146144160614604439702240999028335305499477107767023106006614794620768540381945759172747952161],
  [294989840486920433308572332559701616072882975602894833487298287991718758156875758867884257727986584556105665576942275242149725471277314014870441592343069644564030222422105988008208033393542272911712976086986490356373117397373802111301464674039744201663090493209806397394657465073734],
  [11808302949421077797912626639183422503135176250968586844244427708137863939922474384867145997914449535358271752737645711462661041643341617762702640723899688246895791717535584769587199128034672172431776331160328611834362040427409208955017152034077602934292203315214],
  [8856227212065808765398645325963457565952141412716019493135824582823758359156272672397220530313927091308067006299857611029912579009199141645577810099029905569309444004476842278697477829717152238128425843598464299418650616007513619543118278098709079150520880341042],
  [11808302949421076022780079624737693883037458367788854304687078297324622083707435440046170033949515666068876838685386088293722779528398540545202483581661543800987694287921821877119831358434838936367461309099605435964045534585080380961837929125587261261913317187622],
  [11808302949421076022513387536253694877640856188706102382980011783810896682415847431261087652932236800363437460272757053318341608849747990648574840287820624916833029611028078482887800631592096334848396695035105702825174959470726407146322699286136368672001652826118],
  [80612824172583223283384606222600073827353403604369212093619631248981860219338753868022330304147515429905298399009810544507908910982460488612764224912723046698882885178401389771676394252949274665537446391899239072891381292866450254823007051234044350715761910180478989],
  [9840252457850896685667858171674256919529384802606926247226565117468128599506503751685744036156995027160402775945766022749188777597409789329222718512143235427073259600413624906410044119446698104551670224783416291610000617038098439665803449533937853837774135230499],
  [4869030689761141972769120919604843662301633811895185121269428891095894985717643460822622209423184480466541823789708337011753081838424515913673972238834756210918077341647887935902676356211045827786098985019751227671898109826663923100366207870685648402998491750416766449229874],
  [11808302949421076022513387536253694877826201889389650309539389330903931728720915236088943909947674963031787665419682869526363068393794493866398457855224504809749608912994380886006706858332837159827954242369474042597590043141810155191411548866482815470437910519826],
  [9840252457850896685427834885054960808660493092362244543794056048007995462919838589656482324972131128134851013097029167026546486238118316973087559816750768748335381756345314054288969580010996380550735861398334671610926287714653406346400311803680596306982676602886],
  [11808302949421076022753411636839202346711728062353665223674240390934045985474342248834763874095884960564049858476985940297392098802344944003494247711959596713468166714475327684846393280444474204693961252002798858080479830082973105920651842365987481779674479378441],
  [7887577360746109374679941619359985397670429004970718430517631695578637638981532219170767659562373470551410808723063341907097044015196506527719817303122096055013545517470304218681978606656914921180965721167877917566885124029472316436272668633022065174929478008845],
  [11808302949421076022780080438704299411803777192533803043358678739672256505642670241575914245191415658683218036427440975544366706896135438661707618763835626827529052273145787815500509103667187032819489282412607137247439233125148702766416627535698786800194225209379],
  [35593907513156241936849318683231649366688665008607905962339890137704413931548544857054182936294544510383228944330613074921199335697748064735047327272809069281686773073291592728158622948222697088829468152312185922822997508866988036303296165881121344650823192673919600414123819011],
  [68523583937414812332648471241007589358116300846276410497128381852771142195162807027761646906317975924389604968466446894609770807152704246368344859439721629324177577685435942234962842080605252707395991607334105987258106484438519824812457831220850705531172397280493602],
  [36563391422918972970083960308684276533095014443813529271941056904026848339610377430725373624466472766615688176997369476624706353242609710025871109659823842668810793970132400303695828462958542465330431438552954888023118988997078815907965150603180450816360774681590887576298979398],
  [11808302949421076022780079014262739701650607950727846742417291192185016023284290783619839843470444073033293734873120420379047346039324788788230398001869423141063044099900634356354847432736156856735699168426284520652562197655113091349092299458856940657951602458629],
  [96735831818460471230040962316585661376032512236789279997907611787669923275911404415063610514065866985894757582021839502321239250699839142080166049085556354870068847346096974441037817533087597606685737590685244919111545991610203852151533966178427372434345566950522918]]
set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private theorem color7 : audit reps7 colors7 finishes := by
  decide +kernel
private theorem ex0 : exhaustive 0 reps0 := initial
private theorem ex1 : exhaustive 1 reps1 := advance ex0 check0
private theorem ex2 : exhaustive 2 reps2 := advance ex1 check1
private theorem ex3 : exhaustive 3 reps3 := advance ex2 check2
private theorem ex4 : exhaustive 4 reps4 := advance ex3 check3
private theorem ex5 : exhaustive 5 reps5 := advance ex4 check4
private theorem ex6 : exhaustive 6 reps6 := advance ex5 check5
private theorem ex7 : exhaustive 7 reps7 := advance ex6 check6
end E19Nine
open E19Nine in
theorem sub_H4 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H4 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H4
  intro key q M V D
  let T := Finset.univ.filter fun F => V F ∧ D F ∧ paintable F
  refine ⟨T, ?_, ?_, ?_⟩
  · intro G hG
    exact ⟨(Finset.mem_filter.mp hG).2.1, (Finset.mem_filter.mp hG).2.2.1⟩
  · intro G hG
    exact (Finset.mem_filter.mp hG).2.2.2
  rintro G hV hD ⟨x, hx, -, hlo, hhi⟩
  have hmem : x ∈ G := hx.1
  obtain ⟨hY, hmin, hmax⟩ := dims hmem hV.1 hV.2.2 hD (key (G.erase x)) hlo hhi
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) _⟩
  have hun : ((G.erase x).biUnion id ∪ x).card = 12 := by
    rw [Finset.union_comm, support_after_erasure hmem]
    exact hD.2.2
  have sub : G.erase x ⊆ G := Finset.erase_subset _ _
  have hv : ∀ a ∈ G.erase x, 3 ≤ a.card ∧ a.card ≤ 5 := fun a ha => hV.1 a (sub ha)
  have hl : ∀ a ∈ G.erase x, ∀ b ∈ G.erase x, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hV.2.1 a (sub ha) b (sub hb)
  have hc : paintable (insert x (G.erase x)) := by
    have hcases : (G.erase x).card = 5 ∨ (G.erase x).card = 6 ∨ (G.erase x).card = 7 := by
      omega
    rcases hcases with hc | hc | hc
    · exact solve_family ex5 color5 _ _ hv hl hc hY hun
    · exact solve_family ex6 color6 _ _ hv hl hc hY hun
    · exact solve_family ex7 color7 _ _ hv hl hc hY hun
  rw [Finset.insert_erase hmem] at hc
  refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV, hD, hc⟩, Equiv.refl _, ?_⟩
  have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
    funext A
    exact Finset.map_refl (s := A)
  rw [hid, Finset.image_id]
end
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1.H3 :=
  OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.main sub_H1 sub_H2 sub_H3 sub_H4
