import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1
import Mathlib.Data.ZMod.Basic

/-!
Colour a vertex by twice its label and an edge by the sum of its endpoint
labels. Distinct labels ensure proper colours at incident edges. When the
order is at most the degree plus one, an odd modulus supplies distinct
doubled labels. At order degree plus two the complement is a matching.
Label each paired pair by `i` and `i + n/2` in `ZMod n`, so equality of
doubled labels occurs only between nonadjacent vertices.
-/

open SimpleGraph

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2

-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/215 (via LTS Wiki), @Deldor14.
-- Generalize the sum coloring for complete graphs to labels whose doubles separate adjacent vertices.
theorem modular_coloring {V : Type} {q : ℕ} [NeZero q] (G : SimpleGraph V)
    (f : V → ZMod q) (hf : Function.Injective f)
    (hv : ∀ u v, G.Adj u v → f u + f u ≠ f v + f v) : G.totalChromaticNumber ≤ q := by
  let col (a : ZMod q) : Fin q := ⟨a.val, a.val_lt⟩
  have hcol : Function.Injective col := fun _ _ h => ZMod.val_injective q (congrArg Fin.val h)
  let es : Sym2 V → ZMod q := Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩
  have heq {v : V} {e : Sym2 V} (h : v ∈ e) : es e = f v + f (Sym2.Mem.other h) :=
    congrArg es (Sym2.other_spec h).symm
  refine Nat.sInf_le (s := {k | G.TotalColorable k})
    ⟨Sum.elim (fun v => col (f v + f v)) (fun e => col (es e.val)), ?_, ?_, ?_⟩
  · intro u v huv h
    exact hv u v huv (hcol h)
  · intro e d hne hInc h
    obtain ⟨v, he, hd⟩ := hInc
    have hc : es e.val = es d.val := hcol h
    have ho := hf (add_left_cancel ((heq he).symm.trans (hc.trans (heq hd))))
    apply hne
    apply Subtype.ext
    exact (Sym2.other_spec he).symm.trans (by rw [ho]; exact Sym2.other_spec hd)
  · intro v e hi h
    have hc : f v + f v = es e.val := hcol h
    exact Sym2.other_ne (not_isDiag_of_mem_edgeSet _ e.2) hi
      (hf (add_left_cancel (hc.trans (heq hi)))).symm

private theorem odd_palette {n q : ℕ} (G : SimpleGraph (Fin n)) (hq : Odd q) (hn : n ≤ q) :
    G.totalChromaticNumber ≤ q := by
  have hqpos : 0 < q := by obtain ⟨j, hj⟩ := hq; omega
  letI : NeZero q := ⟨hqpos.ne'⟩
  let f (i : Fin n) : ZMod q := (i.val : ℕ)
  have hval (i : Fin n) : (f i).val = i.val := ZMod.val_natCast_of_lt (i.isLt.trans_le hn)
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext ((hval i).symm.trans ((congrArg ZMod.val h).trans (hval j)))
  refine modular_coloring G f hf (fun u v huv h => huv.ne (hf ?_))
  have hu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 hq)
  exact hu.mul_right_inj.mp (by simpa only [two_mul] using h)

private theorem paired_palette {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (mate : Fin n → Fin n) (hinv : Function.Involutive mate)
    (hne : ∀ v, mate v ≠ v) (hnadj : ∀ v, ¬ G.Adj v (mate v)) :
    G.totalChromaticNumber ≤ n := by
  classical
  let R := Finset.univ.filter fun v : Fin n => v < mate v
  have hR (v : Fin n) : v ∈ R ↔ v < mate v := by simp [R]
  have hSeparate (u v : ↥R) : u.val ≠ mate v.val := by
    intro h
    have hu := (hR u.val).mp u.property
    have hv := (hR v.val).mp v.property
    rw [h, hinv v.val] at hu
    exact lt_asymm hv hu
  let side : ↥R ⊕ ↥R → Fin n := Sum.elim Subtype.val (fun v => mate v.val)
  have side_bij : Function.Bijective side := by
    constructor
    · rintro (u | u) (v | v) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hSeparate u v h).elim
      · exact (hSeparate v u h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (hinv.injective h))
    · intro v
      by_cases hv : v < mate v
      · exact ⟨.inl ⟨v, (hR v).mpr hv⟩, rfl⟩
      · have hm : mate v < v := lt_of_le_of_ne (le_of_not_gt hv) (hne v)
        have hr : mate v ∈ R := (hR (mate v)).mpr (by simpa only [hinv v] using hm)
        exact ⟨.inr ⟨mate v, hr⟩, hinv v⟩
  let m := Fintype.card ↥R
  let rep : ↥R ≃ Fin m := Fintype.equivFin ↥R
  let e : Fin m ⊕ Fin m ≃ Fin n := (Equiv.sumCongr rep rep).symm.trans (Equiv.ofBijective side side_bij)
  have hsize : m + m = n := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  letI : NeZero (m + m) := ⟨by omega⟩
  let raw : Fin m ⊕ Fin m → ℕ := Sum.elim Fin.val (fun i => i.val + m)
  have raw_lt (x : Fin m ⊕ Fin m) : raw x < m + m := by
    rcases x with (i | i)
    · change i.val < m + m
      have := i.isLt
      omega
    · change i.val + m < m + m
      have := i.isLt
      omega
  have raw_inj : Function.Injective raw := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Fin.ext h)
    · change i.val = j.val + m at h
      have := i.isLt
      omega
    · change i.val + m = j.val at h
      have := j.isLt
      omega
    · change i.val + m = j.val + m at h
      exact congrArg Sum.inr (Fin.ext (by omega))
  let f (v : Fin n) : ZMod (m + m) := (raw (e.symm v) : ℕ)
  have hf : Function.Injective f := by
    intro x y h
    have hval (z : Fin n) : (f z).val = raw (e.symm z) := ZMod.val_natCast_of_lt (raw_lt _)
    exact e.symm.injective (raw_inj ((hval x).symm.trans ((congrArg ZMod.val h).trans (hval y))))
  let index : Fin m ⊕ Fin m → Fin m := Sum.elim id id
  have hdbl (x : Fin m ⊕ Fin m) :
      (raw x : ZMod (m + m)) + (raw x : ZMod (m + m)) = (2 * (index x).val : ℕ) := by
    rcases x with (i | i)
    · change (i.val : ZMod (m + m)) + (i.val : ZMod (m + m)) = (2 * i.val : ℕ)
      push_cast
      ring
    · change (↑(i.val + m) : ZMod (m + m)) + ↑(i.val + m) = (2 * i.val : ℕ)
      calc
        _ = (↑(2 * i.val + (m + m)) : ZMod (m + m)) := by push_cast; ring
        _ = _ := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have noAdj (x y : Fin m ⊕ Fin m) (he : index x = index y) : ¬ G.Adj (e x) (e y) := by
    rcases x with (i | i) <;> rcases y with (j | j) <;> change i = j at he <;> subst j
    · exact fun h => h.ne rfl
    · exact hnadj (rep.symm i).val
    · exact fun h => hnadj (rep.symm i).val h.symm
    · exact fun h => h.ne rfl
  have hProper (u v : Fin n) (ha : G.Adj u v) : f u + f u ≠ f v + f v := by
    intro h
    let i := index (e.symm u)
    let j := index (e.symm v)
    have hmul : (↑(2 * i.val) : ZMod (m + m)) = (↑(2 * j.val) : ZMod (m + m)) :=
      (hdbl (e.symm u)).symm.trans (h.trans (hdbl (e.symm v)))
    have hi : 2 * i.val < m + m := by have := i.isLt; omega
    have hj : 2 * j.val < m + m := by have := j.isLt; omega
    have hv : 2 * i.val = 2 * j.val := by
      simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val hmul
    have he : i = j := Fin.ext (by omega)
    exact noAdj (e.symm u) (e.symm v) he (by simpa using ha)
  exact (modular_coloring G f hf hProper).trans_eq hsize

private theorem dense_regular {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = Δ) (hn : n ≤ Δ + 2) : G.totalChromaticNumber ≤ Δ + 2 := by
  classical
  by_cases h : n ≤ Δ + 1
  · exact (odd_palette (q := 2 * (n / 2) + 1) G (odd_two_mul_add_one _) (by omega)).trans (by omega)
  · have hd (v : Fin n) : Gᶜ.degree v = 1 := by
      rw [G.degree_compl v, hreg v, Fintype.card_fin]
      omega
    have hMate (v : Fin n) : ∃! w, Gᶜ.Adj v w := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hd v)
    choose mate hAdj hOnly using hMate
    have hinv : Function.Involutive mate := fun v => (hOnly (mate v) v (hAdj v).symm).symm
    have hne (v : Fin n) : mate v ≠ v := (hAdj v).ne.symm
    have hnadj (v : Fin n) : ¬ G.Adj v (mate v) := ((G.compl_adj v (mate v)).mp (hAdj v)).2
    exact (paired_palette G (by omega) mate hinv hne hnadj).trans hn

/-- Larger regular graphs of even degree. -/
def H1 : Prop :=
  ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    6 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) → Δ + 3 ≤ n → Even Δ →
    G.totalChromaticNumber ≤ Δ + 2

/-- Larger regular graphs of odd degree. -/
def H2 : Prop :=
  ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    6 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) → Δ + 3 ≤ n → Odd Δ →
    G.totalChromaticNumber ≤ Δ + 2

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 n Δ G _ hΔ hreg
  by_cases h : n ≤ Δ + 2
  · exact dense_regular G hreg h
  · rcases Nat.even_or_odd Δ with he | ho
    · exact h1 n Δ G hΔ hreg (by omega) he
    · exact h2 n Δ G hΔ hreg (by omega) ho

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2
