import OMAStatements.S_mo_514585
import Mathlib

open OMA.S_mo_514585

theorem OMA.solution : type_of% @OMA.S_mo_514585.main := by
  intro K E I _ _ _ _ _ e w simpler x p c y he hw hdom hcomm hc hp
  have hrem (i : I) : Small e (x - p i - e (c i) * w (y i)) (w (y i)) := by
    let m := w (y i)
    let z := x - p i
    have hm : 0 < m := hw _
    obtain ⟨l, u, hl, hlo, hhi⟩ := hcomm i
    have hn : (Lower e z m).Nonempty := by
      refine ⟨-u, ?_⟩
      change e (-u) * m ≤ z
      rw [map_neg, neg_mul]
      linarith [neg_abs_le z]
    have hb : BddAbove (Lower e z m) := by
      refine ⟨u, ?_⟩
      intro r hr
      change e r * m ≤ z at hr
      exact he.le_iff_le.mp (le_of_mul_le_mul_right (hr.trans ((le_abs_self z).trans hhi)) hm)
    have hci : c i = sSup (Lower e z m) := hc i
    intro t ht
    change |z - e (c i) * m| < e t * m
    have hplus : c i + t ∉ Lower e z m := by
      intro h
      linarith [le_csSup hb h]
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Lower e z m, c i - t < r := exists_lt_of_lt_csSup hn (by rw [← hci]; linarith)
    change e r * m ≤ z at hr
    have hh := (mul_lt_mul_of_pos_right (he hr') hm).trans_le hr
    change ¬ e (c i + t) * m ≤ z at hplus
    rw [not_le, map_add, add_mul] at hplus
    rw [map_sub, sub_mul] at hh
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun i j _ => hrem j, hrem, ?_⟩
  intro i j hij
  have hsmall : Small e (x - p j) (w (y i)) := by
    intro t ht
    have h1 := hrem i (t / 2) (by linarith)
    have h2 := (hp j).1 i hij (t / 2) (by linarith)
    change |p j - p i - e (c i) * w (y i)| < e (t / 2) * w (y i) at h2
    let a := x - p i - e (c i) * w (y i)
    let b := p j - p i - e (c i) * w (y i)
    rw [show x - p j = a + -b by dsimp [a,b]; ring]
    apply (abs_add_le a (-b)).trans_lt
    rw [abs_neg]
    have hsum : e (t / 2) * w (y i) + e (t / 2) * w (y i) = e t * w (y i) := by
      rw [← add_mul, ← map_add]
      congr 2
      ring
    exact (add_lt_add h1 h2).trans_le hsum.le
  by_contra! h
  obtain ⟨l, u, hl, hlo, hhi⟩ := hcomm j
  have hle : w (y i) ≤ w (y j) := by
    rcases h.eq_or_lt with h' | h'
    · rw [h']
    · simpa [abs_of_pos (hw _)] using (hdom _ _ h' 1 zero_lt_one).le
  have hpos : 0 ≤ e l := (he hl).le.trans' (by simp)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hle hpos).trans hlo)) (hsmall l hl)

