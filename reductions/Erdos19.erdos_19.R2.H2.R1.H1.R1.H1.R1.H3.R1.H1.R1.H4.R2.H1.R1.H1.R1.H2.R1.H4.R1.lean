import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let mx := fun x c =>
(let y := (x + c) % (2 ^ 16)
let z := y ^^^ (y >>> 7)
let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
w ^^^ (w >>> 5))
let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let v4 := fun v => vs v3 e3 v
let e4 := fun a => es v3 e3 a
let fv := fun x => mx x 30731
let fe := fun x => mx x 39043 + 3 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 16) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
F.sum fun a => fe (e4 a)) % (2 ^ 16))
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
13173336 ≤ key (G.erase x) ∧ key (G.erase x) < 13174653) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

def H2 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let mx := fun x c =>
(let y := (x + c) % (2 ^ 16)
let z := y ^^^ (y >>> 7)
let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
w ^^^ (w >>> 5))
let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let v4 := fun v => vs v3 e3 v
let e4 := fun a => es v3 e3 a
let fv := fun x => mx x 30731
let fe := fun x => mx x 39043 + 3 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 16) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
F.sum fun a => fe (e4 a)) % (2 ^ 16))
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
13174653 ≤ key (G.erase x) ∧ key (G.erase x) < 13176129) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

def H3 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let mx := fun x c =>
(let y := (x + c) % (2 ^ 16)
let z := y ^^^ (y >>> 7)
let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
w ^^^ (w >>> 5))
let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let v4 := fun v => vs v3 e3 v
let e4 := fun a => es v3 e3 a
let fv := fun x => mx x 30731
let fe := fun x => mx x 39043 + 3 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 16) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
F.sum fun a => fe (e4 a)) % (2 ^ 16))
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
13176129 ≤ key (G.erase x) ∧ key (G.erase x) < 13177695) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

def H4 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let mx := fun x c =>
(let y := (x + c) % (2 ^ 16)
let z := y ^^^ (y >>> 7)
let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
w ^^^ (w >>> 5))
let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let v4 := fun v => vs v3 e3 v
let e4 := fun a => es v3 e3 a
let fv := fun x => mx x 30731
let fe := fun x => mx x 39043 + 3 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 16) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
F.sum fun a => fe (e4 a)) % (2 ^ 16))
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
13177695 ≤ key (G.erase x) ∧ key (G.erase x) < 13179274) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  let key : Finset (Finset (Fin 13)) → Nat := fun F =>
    let I := fun v => F.filter fun a => v ∈ a
    let cI := fun v n => ((I v).filter fun a => a.card = n).card
    let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
    let e0 := fun a => a.card
    let mx := fun x c =>
      (let y := (x + c) % (2 ^ 16)
      let z := y ^^^ (y >>> 7)
      let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
      w ^^^ (w >>> 5))
    let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
    let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
    let v1 := fun v => vs v0 e0 v
    let e1 := fun a => es v0 e0 a
    let v2 := fun v => vs v1 e1 v
    let e2 := fun a => es v1 e1 a
    let v3 := fun v => vs v2 e2 v
    let e3 := fun a => es v2 e2 a
    let v4 := fun v => vs v3 e3 v
    let e4 := fun a => es v3 e3 a
    let fv := fun x => mx x 30731
    let fe := fun x => mx x 39043 + 3 * x
    let s := (F.biUnion id).card
    (s * 16 + F.card) * (2 ^ 16) +
      (F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
        F.sum fun a => fe (e4 a)) % (2 ^ 16)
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
    by_cases hb1 : key (G.erase x) < 13174653
    · obtain ⟨F, hF, e, he⟩ := hcov1 G hV hD ⟨x, hxM, hxmin, hlo, hb1⟩
      refine ⟨F, ?_, e, he⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (hF)))
    by_cases hb2 : key (G.erase x) < 13176129
    · obtain ⟨F, hF, e, he⟩ := hcov2 G hV hD ⟨x, hxM, hxmin, Nat.le_of_not_lt hb1, hb2⟩
      refine ⟨F, ?_, e, he⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hF))
    by_cases hb3 : key (G.erase x) < 13177695
    · obtain ⟨F, hF, e, he⟩ := hcov3 G hV hD ⟨x, hxM, hxmin, Nat.le_of_not_lt hb2, hb3⟩
      refine ⟨F, ?_, e, he⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inr hF)
    obtain ⟨F, hF, e, he⟩ := hcov4 G hV hD ⟨x, hxM, hxmin, Nat.le_of_not_lt hb3, hhi⟩
    refine ⟨F, ?_, e, he⟩
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    exact Or.inr hF

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H2_R1_H4_R1