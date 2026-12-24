import OMAReductions.R_mse_4987006_R1_H2_R2

namespace CageCyclic
open SimpleGraph
open scoped Classical
variable {n : ℕ} [NeZero n]

/-- Line `l` is the translate of `D` by `l`. -/
def incidence (D : Finset (Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => p-l ∈ D
    | _, _ => False
  symm := ⟨by rintro (p|l) (q|m) <;> exact id⟩
  loopless := ⟨by rintro (p|l) <;> exact id⟩

end CageCyclic


namespace CageCyclic

open SimpleGraph

variable {n : ℕ} [NeZero n]

private theorem incidence_no_rectangle {D : Finset (Fin n)}
    (h : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a - b = c - d → a = c)
    {p q l m : Fin n} (hpq : p ≠ q) (hlm : l ≠ m)
    (hpl : p - l ∈ D) (hpm : p - m ∈ D)
    (hql : q - l ∈ D) (hqm : q - m ∈ D) : False := by
  have hne : p - l ≠ p - m := by simpa using hlm
  have hdiff : (p - l) - (p - m) = (q - l) - (q - m) := by abel
  have heq := h _ hpl _ hpm _ hql _ hqm hne hdiff
  exact hpq (by simpa using heq)

private theorem incidence_no_four_cycle {D : Finset (Fin n)}
    (h : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a - b = c - d → a = c) :
    ¬ cycleGraph 4 ⊑ incidence D := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
  have h30 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
  have h02 : f.toHom 0 ≠ f.toHom 2 := fun he => (by decide : (0 : Fin 4) ≠ 2) (f.injective he)
  have h13 : f.toHom 1 ≠ f.toHom 3 := fun he => (by decide : (1 : Fin 4) ≠ 3) (f.injective he)
  rcases e0 : f.toHom 0 with p₀ | l₀ <;>
    rcases e1 : f.toHom 1 with p₁ | l₁ <;>
    rcases e2 : f.toHom 2 with p₂ | l₂ <;>
    rcases e3 : f.toHom 3 with p₃ | l₃ <;>
    simp_all only [incidence, ne_eq, Sum.inl.injEq, Sum.inr.injEq]
  · exact incidence_no_rectangle h h02 h13 h01 h30 h12 h23
  · exact incidence_no_rectangle h h13 h02 h01 h12 h30 h23

/-- Unique nonzero differences in `D` force extended girth at least six. -/
theorem six_le_egirth (D : Finset (Fin n))
    (h : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a - b = c - d → a = c) :
    6 ≤ (incidence D).egirth := by
  let color : (incidence D).Coloring Bool := Coloring.mk (Sum.elim (fun _ => false) (fun _ => true))
    (by rintro (p | l) (q | m) hadj <;> simp_all [incidence])
  apply le_egirth.mpr
  intro v w hw
  obtain ⟨k, hk⟩ := (color.even_length_iff_congr w).mpr Iff.rfl
  have hMin := hw.three_le_length
  have hFour : w.length ≠ 4 := fun hlen =>
    incidence_no_four_cycle h ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr
      ⟨v, w, hw, hlen⟩)
  have hSix : 6 ≤ w.length := by omega
  exact ENat.natCast_le_natCast.mpr hSix


end CageCyclic

namespace CageCyclic

open SimpleGraph
open scoped Classical

variable {n : ℕ} [NeZero n]

theorem incidence_regular (D : Finset (Fin n)) : (incidence D).IsRegularOfDegree D.card := by
  rintro (p | l)
  · have neighbors : (incidence D).neighborFinset (.inl p) =
        (D.map (Equiv.subLeft p).symm.toEmbedding).map Function.Embedding.inr := by
      ext v
      rw [mem_neighborFinset]
      rcases v with q | l
      · simp [incidence]
      · change p - l ∈ D ↔ Function.Embedding.inr l ∈ _
        rw [Finset.mem_map', Finset.mem_map_equiv]
        rfl
    rw [← card_neighborFinset_eq_degree, neighbors, Finset.card_map, Finset.card_map]
  · have neighbors : (incidence D).neighborFinset (.inr l) =
        (D.map (Equiv.subRight l).symm.toEmbedding).map Function.Embedding.inl := by
      ext v
      rw [mem_neighborFinset]
      rcases v with p | m
      · change p - l ∈ D ↔ Function.Embedding.inl p ∈ _
        rw [Finset.mem_map', Finset.mem_map_equiv]
        rfl
      · simp [incidence]
    rw [← card_neighborFinset_eq_degree, neighbors, Finset.card_map, Finset.card_map]

theorem incidence_egirth_le_six (D : Finset (Fin n)) (hD : 3 ≤ D.card) :
    (incidence D).egirth ≤ 6 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hD
  have e01 : (incidence D).Adj (.inl 0) (.inr (-a)) := by
    change 0 - (-a) ∈ D
    simpa using ha
  have e12 : (incidence D).Adj (.inr (-a)) (.inl (b - a)) := by
    change b - a - (-a) ∈ D
    rwa [show b - a - (-a) = b by abel]
  have e23 : (incidence D).Adj (.inl (b - a)) (.inr (b - a - c)) := by
    change b - a - (b - a - c) ∈ D
    rwa [show b - a - (b - a - c) = c by abel]
  have e34 : (incidence D).Adj (.inr (b - a - c)) (.inl (b - c)) := by
    change b - c - (b - a - c) ∈ D
    rwa [show b - c - (b - a - c) = a by abel]
  have e45 : (incidence D).Adj (.inl (b - c)) (.inr (-c)) := by
    change b - c - (-c) ∈ D
    rwa [show b - c - (-c) = b by abel]
  have e50 : (incidence D).Adj (.inr (-c)) (.inl 0) := by
    change 0 - (-c) ∈ D
    simpa using hc
  let tail : (incidence D).Walk (.inr (-a)) (.inl 0) :=
    .cons e12 (.cons e23 (.cons e34 (.cons e45 (.cons e50 .nil))))
  have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hbc0 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hp : b - a ≠ b - c := fun h => hac (sub_right_inj.mp h)
  have hl : -a ≠ b - a - c := by
    intro h
    apply hbc0
    calc
      b - c = (b - a - c) + a := by abel
      _ = 0 := by rw [← h, neg_add_cancel]
  have hm : b - a - c ≠ -c := by
    intro h
    apply hba0
    calc
      b - a = (b - a - c) + c := by abel
      _ = 0 := by rw [h, neg_add_cancel]
  have hn : -a ≠ -c := by simpa using hac
  have hpath : tail.IsPath := by
    simp [Walk.isPath_def, tail, List.nodup_cons, hba0, hbc0, hp, hl, hm, hn]
  have hcycle : (Walk.cons e01 tail).IsCycle := by
    refine (Walk.cons_isCycle_iff tail e01).mpr ⟨hpath, ?_⟩
    intro he
    have hlen := hpath.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    change 5 = 1 at hlen
    omega
  exact egirth_le_length hcycle


end CageCyclic

open SimpleGraph CageCyclic
open scoped Classical

theorem OMA.solution : OMA.R_mse_4987006_R1_H2_R2.H1 := by
  intro n _ D hr unique
  let G := incidence D
  let e := SimpleGraph.Iso.map finSumFinEquiv G
  refine ⟨G.map finSumFinEquiv, ?_, e.egirth_eq.symm.trans
    (le_antisymm (incidence_egirth_le_six D hr) (six_le_egirth D unique))⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  convert (e.degree_eq y).trans (incidence_regular D y) using 2
