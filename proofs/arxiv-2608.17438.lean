import OMAStatements.S_arxiv_2608_17438
import Mathlib
open OMA.S_arxiv_2608_17438

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_17438.main := by
  intro L _ h u p q v hup huq hpv hqv hne a b c d ha hb hc hd
  have least {x y j z : L} (hj : IsJoinLabel x y j) (hz : x ⊔ z = y) : j ≤ z := (hj.2 ((h x j z (hj.1.trans hz.symm)).trans hj.1) inf_le_left).trans inf_le_right
  have half {p q : L} (hup : u ⋖ p) (huq : u ⋖ q) (hpv : p ⋖ v) (hqv : q ⋖ v) (hne : p ≠ q) {a b} (ha : IsJoinLabel u p a) (hb : IsJoinLabel q v b) : a = b := by
    have hba := least hb (by rw [← sup_eq_left.2 huq.le, sup_assoc, ha.1, sup_comm, hpv.wcovBy.sup_eq hqv.wcovBy hne])
    rcases hup.eq_or_eq le_sup_left (sup_le hup.le (hba.trans (ha.1 ▸ le_sup_right))) with h1 | h1
    · exact (hqv.ne ((sup_eq_left.2 ((h1 ▸ le_sup_right : b ≤ u).trans huq.le)).symm.trans hb.1)).elim
    · exact le_antisymm (least ha h1) hba
  exact ⟨half hup huq hpv hqv hne ha hb, half huq hup hqv hpv hne.symm hc hd⟩
