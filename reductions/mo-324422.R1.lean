import OMAStatements.S_mo_324422
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
Credit: @bigdegenenergy.

Separate odd complete graphs, where the cyclic sum construction uses only `n` colours,
from the remaining regular graphs. In the complete case `n = Δ + 1`, so the `n`-colour
palette embeds into the required one.
-/

namespace OMA.R_mo_324422_R1

open OMA.S_mo_324422 (TotalColoring)

private theorem enlargePalette {V α β : Type} {G : SimpleGraph V}
    (c : TotalColoring G α) (f : α ↪ β) : Nonempty (TotalColoring G β) :=
  ⟨{ vertexColor := fun v => f (c.vertexColor v)
     edgeColor := fun e => f (c.edgeColor e)
     vertex_ne := fun u v h heq => c.vertex_ne u v h (f.injective heq)
     edge_ne := fun e e' he he' hne h heq => c.edge_ne e e' he he' hne h (f.injective heq)
     incident_ne := fun e he v hv heq => c.incident_ne e he v hv (f.injective heq) }⟩

private theorem oddOrderPos {n : ℕ} (ho : Odd n) : 0 < n := by
  obtain ⟨k, hk⟩ := ho
  omega

/-- Odd complete graphs admit a total colouring with as many colours as vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], Odd (Fintype.card V) →
    Nonempty (TotalColoring (⊤ : SimpleGraph V) (Fin (Fintype.card V)))

/-- The complementary regular cases: noncomplete graphs and complete graphs of even order. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    G.IsRegularOfDegree Δ → (G ≠ ⊤ ∨ ¬ Odd (Fintype.card V)) →
      Nonempty (TotalColoring G (Fin (Δ + 2)))

/-- Label vertices cyclically, colour a vertex by twice its label and an edge by the sum. -/
theorem oddComplete : H1 := by
  classical
  intro V _ ho
  let n := Fintype.card V
  let : NeZero n := ⟨(oddOrderPos ho).ne'⟩
  let cyclic := ZMod.finEquiv n
  let label : V ≃ ZMod n := (Fintype.equivFin V).trans cyclic.toEquiv
  have htwo : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).2 ho.coprime_two_left
  let ec : Sym2 V → ZMod n :=
    Sym2.lift ⟨fun a b => label a + label b, fun a b => add_comm (label a) (label b)⟩
  have ec_pair (a b : V) : ec s(a, b) = label a + label b := rfl
  have c : TotalColoring (⊤ : SimpleGraph V) (ZMod n) := by
    refine { vertexColor := fun a => 2 * label a
             edgeColor := ec
             vertex_ne := ?_
             edge_ne := ?_
             incident_ne := ?_ }
    · intro u v huv heq
      exact huv.ne (label.injective (htwo.mul_left_cancel heq))
    · intro e f _ _ hne hcommon heq
      obtain ⟨a, ha, hb⟩ := hcommon
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
      obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hb
      rw [ec_pair, ec_pair] at heq
      have hbc := label.injective (add_left_cancel heq)
      exact hne (congrArg (fun x => s(a, x)) hbc)
    · intro e he a ha heq
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
      rw [ec_pair, two_mul] at heq
      have hba := label.injective (add_left_cancel heq)
      have hab : (⊤ : SimpleGraph V).Adj a b := by
        simpa only [SimpleGraph.mem_edgeSet] using he
      exact hab.ne hba.symm
  exact enlargePalette c cyclic.symm.toEquiv.toEmbedding

theorem main : H1 → H2 → type_of% @OMA.S_mo_324422.main := by
  classical
  intro h1 h2 V _ G _ Δ hreg
  by_cases hc : G = ⊤
  · by_cases ho : Odd (Fintype.card V)
    · have hn := oddOrderPos ho
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
      have hd : Δ = Fintype.card V - 1 :=
        (hreg v).symm.trans ((SimpleGraph.degree_eq_card_sub_one G v).2
          (SimpleGraph.eq_top_iff_forall_isUniversal.mp hc v))
      subst G
      obtain ⟨c⟩ := h1 V ho
      exact enlargePalette c (Fin.castLEEmb (by omega : Fintype.card V ≤ Δ + 2))
    · exact h2 V G Δ hreg (Or.inr ho)
  · exact h2 V G Δ hreg (Or.inl hc)

end OMA.R_mo_324422_R1
