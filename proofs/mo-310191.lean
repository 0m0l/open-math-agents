import OMAStatements.S_mo_310191
import Mathlib.Data.Finset.Powerset

open Finset SimpleGraph OMA.S_mo_310191

theorem OMA.solution : type_of% @OMA.S_mo_310191.main := fun n q G v => by
  classical
  let Comp (F : Finset (Fin n × Fin n)) (c : Fin n → Fin q) : Prop := ∀ e ∈ F, c e.1 = c e.2
  have nip (a b : Fin n) : (¬ independent G {a, b}) ↔ G.Adj a b :=
    ⟨fun h => by_contra fun hab => h fun u hu v hv => by
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> [exact G.loopless.irrefl _; exact hab; exact fun e => hab e.symm; exact G.loopless.irrefl _],
     fun hab h => h a (by simp) b (by simp) hab⟩
  have mm (c : Fin n → Fin q) (e : Fin n × Fin n) : e ∈ monochromaticNonIndependentPairs G c ↔ e ∈ edges G ∧ c e.1 = c e.2 := by
    simp [monochromaticNonIndependentPairs, edges, nip, and_assoc]
  have pm (c : Fin n → Fin q) : (monochromaticNonIndependentPairs G c).powerset = (edges G).powerset.filter (fun F => Comp F c) := by
    ext F; exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he => ((mm c e).mp (Finset.mem_powerset.mp h he)).1,
        fun e he => ((mm c e).mp (Finset.mem_powerset.mp h he)).2⟩,
      fun h => let ⟨hd, hc⟩ := Finset.mem_filter.mp h; Finset.mem_powerset.mpr fun e he => (mm c e).mpr ⟨Finset.mem_powerset.mp hd he, hc e he⟩⟩
  have wc {F : Finset (Fin n × Fin n)} {c : Fin n → Fin q} (hc : Comp F c) {a b : Fin n} (w : (edgeGraph F).Walk a b) : c a = c b := by
    induction w with
    | nil => rfl
    | @cons u x w e _ ih => rcases e.2 with h | h <;> [exact (hc (u, x) h).trans ih; exact (hc (x, u) h).symm.trans ih]
  have cc (F : Finset (Fin n × Fin n)) (hF : F ⊆ edges G) : (Finset.univ.filter (fun c : Fin n → Fin q => Comp F c)).card =
      q ^ Nat.card (edgeGraph F).ConnectedComponent := by
    have hne e (he : e ∈ F) : e.1 ≠ e.2 := (show e.1 < e.2 from (Finset.mem_filter.mp (hF he)).2.1).ne
    let eqv : ((edgeGraph F).ConnectedComponent → Fin q) ≃ {c : Fin n → Fin q // Comp F c} :=
      ⟨fun f => ⟨fun i => f ((edgeGraph F).connectedComponentMk i), fun e he => congrArg f <| SimpleGraph.ConnectedComponent.sound
          (show (edgeGraph F).Adj e.1 e.2 from ⟨hne e he, Or.inl he⟩).reachable⟩,
       fun c => SimpleGraph.ConnectedComponent.lift c.1 (fun _ _ w _ => wc c.2 w),
       fun f => funext fun x => by induction x using SimpleGraph.ConnectedComponent.ind with | h i => rfl,
       fun c => Subtype.ext (funext fun _ => rfl)⟩
    have hc := Nat.card_congr eqv; rw [Nat.card_fun, Nat.card_fin] at hc; rw [hc]; exact (Nat.subtype_card _ (by simp)).symm
  symm; unfold randomCluster; calc (∑ c : Fin n → Fin q, (1 + v) ^ (monochromaticNonIndependentPairs G c).card)
    _ = ∑ c : Fin n → Fin q, ∑ F ∈ (edges G).powerset, if Comp F c then v ^ F.card else 0 :=
      Finset.sum_congr rfl fun c _ => by
        simpa [Finset.prod_one_add, pm, Finset.sum_filter] using Finset.prod_one_add (f := fun _ : Fin n × Fin n => v) (monochromaticNonIndependentPairs G c)
    _ = ∑ F ∈ (edges G).powerset, ∑ c : Fin n → Fin q, if Comp F c then v ^ F.card else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun F hF => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cc F (mem_powerset.mp hF), Nat.cast_pow]
