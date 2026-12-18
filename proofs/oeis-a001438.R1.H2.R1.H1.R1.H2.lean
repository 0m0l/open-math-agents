-- Credit: @MBimrose
import OMAReductions.R_oeis_a001438_R1_H2_R1_H1_R1

/-!
# A001438: exclusion of the `[3,1]` terminal fibre shape (step `R1.H2.R1.H1.R1.H2`)

This file proves `OMA.R_oeis_a001438_R1_H2_R1_H1_R1.H2`: no weight-`(4,4,4,4)` relation
on three pairwise orthogonal Latin squares of order 10 has an `L 2`-symbol fibre
meeting the active set in exactly three cells while all fibres have size at most three.

The proof follows the local parity/transversality argument in `W16C_REPORT.md`:
every selected line contains exactly one active cell; if a fibre `W` contains three
active cells, the fourth active cell `A4` has a selected `L0`-symbol `u4`, and the
unique cell `q` of `W` on `L0 = u4` is non-active.  Its relation parity forces exactly
one of its row, column, or `L1`-symbol to be selected, and each possibility contradicts
injectivity/orthogonality of the Latin squares.
-/

namespace OMA.A001438.W16H2

open OMA.S_oeis_a001438
open scoped BigOperators

private abbrev Cell := Fin 10 × Fin 10

/-- A Latin square of order 10. -/
private abbrev Sq := Fin 10 → Fin 10 → Fin 10

/-- The support `{x | f x = 1}` of a `ZMod 2`-valued function. -/
private def Ones (f : Fin 10 → ZMod 2) : Finset (Fin 10) :=
  Finset.univ.filter fun x => f x = 1

/-- Cells whose `M`-symbol belongs to `T`. -/
private def symClass (M : Sq) (T : Finset (Fin 10)) : Finset Cell :=
  Finset.univ.filter fun p : Cell => M p.1 p.2 ∈ T

private lemma card_symClass (M : Sq) (hM : IsLatin M) (T : Finset (Fin 10)) :
    (symClass M T).card = T.card * 10 := by
  classical
  have hrow : ∀ i s : Fin 10, ∃ j, M i j = s := fun i s => (hM.1 i).2 s
  let jf : Fin 10 → Fin 10 → Fin 10 := fun s i => Classical.choose (hrow i s)
  have hjf : ∀ s i, M i (jf s i) = s := fun s i => Classical.choose_spec (hrow i s)
  have hmaps : ∀ x ∈ T ×ˢ (Finset.univ : Finset (Fin 10)),
      (x.2, jf x.1 x.2) ∈ symClass M T := by
    intro x hx
    rw [Finset.mem_product] at hx
    simp only [symClass, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hjf]
    exact hx.1
  have hinj : ∀ (x1 : Fin 10 × Fin 10) (_ : x1 ∈ T ×ˢ (Finset.univ : Finset (Fin 10)))
      (x2 : Fin 10 × Fin 10) (_ : x2 ∈ T ×ˢ (Finset.univ : Finset (Fin 10))),
      (x1.2, jf x1.1 x1.2) = (x2.2, jf x2.1 x2.2) → x1 = x2 := by
    intro (x1 : Fin 10 × Fin 10) hx1 (x2 : Fin 10 × Fin 10) hx2 h
    have hp := (Prod.mk.injEq x1.2 (jf x1.1 x1.2) x2.2 (jf x2.1 x2.2)).mp h
    have hi : x1.2 = x2.2 := hp.1
    have hj : jf x1.1 x1.2 = jf x2.1 x2.2 := hp.2
    have hseq : x1.1 = x2.1 := by
      calc x1.1 = M x1.2 (jf x1.1 x1.2) := (hjf x1.1 x1.2).symm
        _ = M x2.2 (jf x2.1 x2.2) := by rw [hj, hi]
        _ = x2.1 := hjf x2.1 x2.2
    exact Prod.ext hseq hi
  have hsurj : ∀ b ∈ symClass M T,
      ∃ (x : Fin 10 × Fin 10), ∃ (_ : x ∈ T ×ˢ (Finset.univ : Finset (Fin 10))),
        (x.2, jf x.1 x.2) = b := by
    intro b hb
    simp only [symClass, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(M b.1 b.2, b.1), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨hb, Finset.mem_univ _⟩
    · have hrowinj : Function.Injective (M b.1) := (hM.1 b.1).1
      have hcol : jf (M b.1 b.2) b.1 = b.2 := by
        apply hrowinj
        rw [hjf]
      exact Prod.ext rfl hcol
  have h := Finset.card_bij (fun (x : Fin 10 × Fin 10) _ => (x.2, jf x.1 x.2)) hmaps hinj hsurj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

private lemma card_row_inter_sym (M : Sq) (hM : IsLatin M)
    (R T : Finset (Fin 10)) :
    (Finset.univ.filter fun p : Cell => p.1 ∈ R ∧ M p.1 p.2 ∈ T).card =
      R.card * T.card := by
  classical
  have hrow : ∀ i s : Fin 10, ∃ j, M i j = s := fun i s => (hM.1 i).2 s
  let jf : Fin 10 → Fin 10 → Fin 10 := fun s i => Classical.choose (hrow i s)
  have hjf : ∀ s i, M i (jf s i) = s := fun s i => Classical.choose_spec (hrow i s)
  have hmaps : ∀ x ∈ R ×ˢ T,
      (x.1, jf x.2 x.1) ∈ Finset.univ.filter
        (fun p : Cell => p.1 ∈ R ∧ M p.1 p.2 ∈ T) := by
    intro x hx
    rw [Finset.mem_product] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx.1, by rw [hjf]; exact hx.2⟩
  have hinj : ∀ (x1 : Fin 10 × Fin 10) (_ : x1 ∈ R ×ˢ T)
      (x2 : Fin 10 × Fin 10) (_ : x2 ∈ R ×ˢ T),
      (x1.1, jf x1.2 x1.1) = (x2.1, jf x2.2 x2.1) → x1 = x2 := by
    intro (x1 : Fin 10 × Fin 10) hx1 (x2 : Fin 10 × Fin 10) hx2 h
    have hp := (Prod.mk.injEq x1.1 (jf x1.2 x1.1) x2.1 (jf x2.2 x2.1)).mp h
    have hi : x1.1 = x2.1 := hp.1
    have hj : jf x1.2 x1.1 = jf x2.2 x2.1 := hp.2
    have hseq : x1.2 = x2.2 := by
      calc x1.2 = M x1.1 (jf x1.2 x1.1) := (hjf x1.2 x1.1).symm
        _ = M x2.1 (jf x2.2 x2.1) := by rw [hj, hi]
        _ = x2.2 := hjf x2.2 x2.1
    exact Prod.ext hi hseq
  have hsurj : ∀ b ∈ Finset.univ.filter
      (fun p : Cell => p.1 ∈ R ∧ M p.1 p.2 ∈ T),
      ∃ (x : Fin 10 × Fin 10), ∃ (_ : x ∈ R ×ˢ T),
        (x.1, jf x.2 x.1) = b := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(b.1, M b.1 b.2), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨hb.1, hb.2⟩
    · have hrowinj : Function.Injective (M b.1) := (hM.1 b.1).1
      have hcol : jf (M b.1 b.2) b.1 = b.2 := by
        apply hrowinj
        rw [hjf]
      exact Prod.ext rfl hcol
  have h := Finset.card_bij (fun (x : Fin 10 × Fin 10) _ => (x.1, jf x.2 x.1)) hmaps hinj hsurj
  rw [Finset.card_product] at h
  exact h.symm

private lemma card_col_inter_sym (M : Sq) (hM : IsLatin M)
    (C T : Finset (Fin 10)) :
    (Finset.univ.filter fun p : Cell => p.2 ∈ C ∧ M p.1 p.2 ∈ T).card =
      C.card * T.card := by
  classical
  have hcol : ∀ j s : Fin 10, ∃ i, M i j = s := fun j s => (hM.2 j).2 s
  let ifn : Fin 10 → Fin 10 → Fin 10 := fun s j => Classical.choose (hcol j s)
  have hifn : ∀ s j, M (ifn s j) j = s := fun s j => Classical.choose_spec (hcol j s)
  have hmaps : ∀ x ∈ C ×ˢ T,
      (ifn x.2 x.1, x.1) ∈ Finset.univ.filter
        (fun p : Cell => p.2 ∈ C ∧ M p.1 p.2 ∈ T) := by
    intro x hx
    rw [Finset.mem_product] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx.1, by rw [hifn]; exact hx.2⟩
  have hinj : ∀ (x1 : Fin 10 × Fin 10) (_ : x1 ∈ C ×ˢ T)
      (x2 : Fin 10 × Fin 10) (_ : x2 ∈ C ×ˢ T),
      (ifn x1.2 x1.1, x1.1) = (ifn x2.2 x2.1, x2.1) → x1 = x2 := by
    intro (x1 : Fin 10 × Fin 10) hx1 (x2 : Fin 10 × Fin 10) hx2 h
    have hp := (Prod.mk.injEq (ifn x1.2 x1.1) x1.1 (ifn x2.2 x2.1) x2.1).mp h
    have hj : ifn x1.2 x1.1 = ifn x2.2 x2.1 := hp.1
    have hi : x1.1 = x2.1 := hp.2
    have hseq : x1.2 = x2.2 := by
      calc x1.2 = M (ifn x1.2 x1.1) x1.1 := (hifn x1.2 x1.1).symm
        _ = M (ifn x2.2 x2.1) x2.1 := by rw [hj, hi]
        _ = x2.2 := hifn x2.2 x2.1
    exact Prod.ext hi hseq
  have hsurj : ∀ b ∈ Finset.univ.filter
      (fun p : Cell => p.2 ∈ C ∧ M p.1 p.2 ∈ T),
      ∃ (x : Fin 10 × Fin 10), ∃ (_ : x ∈ C ×ˢ T),
        (ifn x.2 x.1, x.1) = b := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(b.2, M b.1 b.2), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨hb.1, hb.2⟩
    · have hcolinj : Function.Injective (fun i => M i b.2) := (hM.2 b.2).1
      have hrow : ifn (M b.1 b.2) b.2 = b.1 := by
        apply hcolinj
        change M (ifn (M b.1 b.2) b.2) b.2 = M b.1 b.2
        rw [hifn]
      exact Prod.ext hrow rfl
  have h := Finset.card_bij (fun (x : Fin 10 × Fin 10) _ => (ifn x.2 x.1, x.1)) hmaps hinj hsurj
  rw [Finset.card_product] at h
  exact h.symm

private lemma card_sym_inter_sym (L M : Sq) (hO : Orthogonal L M)
    (T U : Finset (Fin 10)) :
    (Finset.univ.filter fun p : Cell => L p.1 p.2 ∈ T ∧ M p.1 p.2 ∈ U).card =
      T.card * U.card := by
  classical
  let phi : Cell → Fin 10 × Fin 10 := fun p => (L p.1 p.2, M p.1 p.2)
  have hbij : Function.Bijective phi := (Finite.injective_iff_bijective).mp hO
  let pre : Fin 10 × Fin 10 → Cell := fun q => Classical.choose (hbij.2 q)
  have hpre : ∀ q, phi (pre q) = q := fun q => Classical.choose_spec (hbij.2 q)
  have hmaps : ∀ x ∈ T ×ˢ U, pre x ∈ Finset.univ.filter
      (fun p : Cell => L p.1 p.2 ∈ T ∧ M p.1 p.2 ∈ U) := by
    intro x hx
    rw [Finset.mem_product] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : L (pre x).1 (pre x).2 = x.1 := by
      simpa [phi] using congrArg Prod.fst (hpre x)
    have h2 : M (pre x).1 (pre x).2 = x.2 := by
      simpa [phi] using congrArg Prod.snd (hpre x)
    rw [h1, h2]
    exact hx
  have hinj : ∀ (x1 : Fin 10 × Fin 10) (_ : x1 ∈ T ×ˢ U)
      (x2 : Fin 10 × Fin 10) (_ : x2 ∈ T ×ˢ U), pre x1 = pre x2 → x1 = x2 := by
    intro (x1 : Fin 10 × Fin 10) hx1 (x2 : Fin 10 × Fin 10) hx2 h
    calc x1 = phi (pre x1) := (hpre x1).symm
      _ = phi (pre x2) := by rw [h]
      _ = x2 := hpre x2
  have hsurj : ∀ b ∈ Finset.univ.filter
      (fun p : Cell => L p.1 p.2 ∈ T ∧ M p.1 p.2 ∈ U),
      ∃ (x : Fin 10 × Fin 10), ∃ (_ : x ∈ T ×ˢ U), pre x = b := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨phi b, ?_, ?_⟩
    · rw [Finset.mem_product]
      exact hb
    · exact hO (hpre (phi b))
  have h := Finset.card_bij (fun (x : Fin 10 × Fin 10) _ => pre x) hmaps hinj hsurj
  rw [Finset.card_product] at h
  exact h.symm

private lemma sum_indicator_eq_card (E : Finset Cell) :
    (∑ p : Cell, (if p ∈ E then (1 : ℤ) else 0)) = E.card := by
  have h := Finset.sum_boole (R := ℤ) (fun p : Cell => p ∈ E) Finset.univ
  have hfilter : (Finset.univ.filter fun p : Cell => p ∈ E) = E := by
    ext p
    simp
  rw [h]
  simp [hfilter]


/-! ### The four defining events and their cells -/

/-- Cells whose row belongs to the support of `r`. -/
private def evRow (r : Fin 10 → ZMod 2) : Finset Cell :=
  Finset.univ.filter fun p : Cell => r p.1 = 1

/-- Cells whose column belongs to the support of `c`. -/
private def evCol (c : Fin 10 → ZMod 2) : Finset Cell :=
  Finset.univ.filter fun p : Cell => c p.2 = 1

/-- Cells where the `M`-value belongs to the support of `f`. -/
private def evSym (M : Sq) (f : Fin 10 → ZMod 2) : Finset Cell :=
  Finset.univ.filter fun p : Cell => f (M p.1 p.2) = 1

/-- The active set `S`: cells where all four defining events hold. -/
private def activeSet (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) : Finset Cell :=
  Finset.univ.filter fun p : Cell =>
    r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1

private lemma card_evRow (r : Fin 10 → ZMod 2) :
    (evRow r).card = (Ones r).card * 10 := by
  have h : evRow r = Ones r ×ˢ (Finset.univ : Finset (Fin 10)) := by
    ext p
    simp [evRow, Ones]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_evCol (c : Fin 10 → ZMod 2) :
    (evCol c).card = 10 * (Ones c).card := by
  have h : evCol c = (Finset.univ : Finset (Fin 10)) ×ˢ Ones c := by
    ext p
    simp [evCol, Ones]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_evSym (M : Sq) (hM : IsLatin M) (f : Fin 10 → ZMod 2) :
    (evSym M f).card = (Ones f).card * 10 := by
  have h : evSym M f = symClass M (Ones f) := by
    ext p
    simp [evSym, symClass, Ones]
  rw [h, card_symClass M hM]

private lemma card_evRow_inter_evCol (r c : Fin 10 → ZMod 2) :
    (evRow r ∩ evCol c).card = (Ones r).card * (Ones c).card := by
  have h : evRow r ∩ evCol c = Ones r ×ˢ Ones c := by
    ext p
    simp [evRow, evCol, Ones]
  rw [h, Finset.card_product]

private lemma card_evRow_inter_evSym (M : Sq) (hM : IsLatin M)
    (r f : Fin 10 → ZMod 2) :
    (evRow r ∩ evSym M f).card = (Ones r).card * (Ones f).card := by
  have h : evRow r ∩ evSym M f =
      Finset.univ.filter fun p : Cell => p.1 ∈ Ones r ∧ M p.1 p.2 ∈ Ones f := by
    ext p
    simp [evRow, evSym, Ones]
  rw [h, card_row_inter_sym M hM]

private lemma card_evCol_inter_evSym (M : Sq) (hM : IsLatin M)
    (c f : Fin 10 → ZMod 2) :
    (evCol c ∩ evSym M f).card = (Ones c).card * (Ones f).card := by
  have h : evCol c ∩ evSym M f =
      Finset.univ.filter fun p : Cell => p.2 ∈ Ones c ∧ M p.1 p.2 ∈ Ones f := by
    ext p
    simp [evCol, evSym, Ones]
  rw [h, card_col_inter_sym M hM]

private lemma card_evSym_inter_evSym (L M : Sq) (hO : Orthogonal L M)
    (f g : Fin 10 → ZMod 2) :
    (evSym L f ∩ evSym M g).card = (Ones f).card * (Ones g).card := by
  have h : evSym L f ∩ evSym M g =
      Finset.univ.filter fun p : Cell =>
        L p.1 p.2 ∈ Ones f ∧ M p.1 p.2 ∈ Ones g := by
    ext p
    simp [evSym, Ones]
  rw [h, card_sym_inter_sym L M hO]


/-! ### Membership bits and cell-class counts -/

/-- The `0/1` indicator of `x = 1` as a natural number. -/
private def bit (x : ZMod 2) : ℕ := if x = 1 then 1 else 0

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma bit_le_one (x : ZMod 2) : bit x ≤ 1 := by
  by_cases h : x = 1 <;> simp [bit, h]

private lemma bit_eq_one_iff (x : ZMod 2) : bit x = 1 ↔ x = 1 := by
  by_cases h : x = 1 <;> simp [bit, h]

private lemma bit_cast (x : ZMod 2) : ((bit x : ℕ) : ZMod 2) = x := by
  rcases zmod2_cases x with hx | hx
  · subst hx
    decide
  · subst hx
    decide

private lemma bit_parity (a b c d : ZMod 2) (h : a + b + c + d = 0) :
    bit a + bit b + bit c + bit d = 0 ∨
    bit a + bit b + bit c + bit d = 2 ∨
    bit a + bit b + bit c + bit d = 4 := by
  rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb
    <;> rcases zmod2_cases c with hc | hc <;> rcases zmod2_cases d with hd | hd
  all_goals
    subst ha
    subst hb
    subst hc
    subst hd
  all_goals
    first
    | (exfalso; revert h; decide)
    | simp_all [bit]

private lemma bit_pointwise_identities (a b c d : ZMod 2) (h : a + b + c + d = 0) :
    let m : ℕ := bit a + bit b + bit c + bit d
    let ps : ℤ := (bit a : ℤ) * bit b + (bit a : ℤ) * bit c + (bit a : ℤ) * bit d
      + (bit b : ℤ) * bit c + (bit b : ℤ) * bit d + (bit c : ℤ) * bit d
    2 * ps - (m : ℤ) = (if m = 4 then (8 : ℤ) else 0) ∧
    (m : ℤ) - (if m = 4 then (4 : ℤ) else 0) =
      (if m = 2 then (2 : ℤ) else 0) := by
  rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb
    <;> rcases zmod2_cases c with hc | hc <;> rcases zmod2_cases d with hd | hd
  all_goals
    subst ha
    subst hb
    subst hc
    subst hd
  all_goals
    first
    | (exfalso; revert h; decide)
    | simp_all [bit]

/-- Number of the four defining events that hold at the cell `p`. -/
private def memCount (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) (p : Cell) : ℕ :=
  bit (r p.1) + bit (c p.2) + bit (u (L 0 p.1 p.2)) + bit (v (L 1 p.1 p.2))

/-- Sum of the six pairwise products of the four membership bits at `p`. -/
private def pairTerm (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) (p : Cell) : ℤ :=
  (bit (r p.1) : ℤ) * bit (c p.2) + (bit (r p.1) : ℤ) * bit (u (L 0 p.1 p.2))
    + (bit (r p.1) : ℤ) * bit (v (L 1 p.1 p.2))
    + (bit (c p.2) : ℤ) * bit (u (L 0 p.1 p.2))
    + (bit (c p.2) : ℤ) * bit (v (L 1 p.1 p.2))
    + (bit (u (L 0 p.1 p.2)) : ℤ) * bit (v (L 1 p.1 p.2))

/-- Number of cells at which exactly `k` of the four events hold. -/
private def cellClass (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Cell => memCount L r c u v p = k).card

private lemma memCount_values (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) (p : Cell) :
    memCount L r c u v p = 0 ∨ memCount L r c u v p = 2 ∨
      memCount L r c u v p = 4 := by
  simpa [memCount] using bit_parity (r p.1) (c p.2) (u (L 0 p.1 p.2))
    (v (L 1 p.1 p.2)) (heq p.1 p.2)

private lemma memCount_pointwise (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) (p : Cell) :
    (2 : ℤ) * pairTerm L r c u v p - (memCount L r c u v p : ℤ) =
        (if memCount L r c u v p = 4 then (8 : ℤ) else 0) ∧
      (memCount L r c u v p : ℤ) -
          (if memCount L r c u v p = 4 then (4 : ℤ) else 0) =
        (if memCount L r c u v p = 2 then (2 : ℤ) else 0) := by
  have h := bit_pointwise_identities (r p.1) (c p.2) (u (L 0 p.1 p.2))
    (v (L 1 p.1 p.2)) (heq p.1 p.2)
  dsimp only [memCount, pairTerm]
  exact h

private lemma cellClass_four_eq_activeSet (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) :
    cellClass L r c u v 4 = (activeSet L r c u v).card := by
  unfold cellClass
  have hset : (Finset.univ.filter fun p : Cell => memCount L r c u v p = 4) =
      activeSet L r c u v := by
    apply Finset.ext
    intro p
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change (memCount L r c u v p = 4) ↔
      (r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1)
    constructor
    · intro h
      unfold memCount at h
      have hb1 := bit_le_one (r p.1)
      have hb2 := bit_le_one (c p.2)
      have hb3 := bit_le_one (u (L 0 p.1 p.2))
      have hb4 := bit_le_one (v (L 1 p.1 p.2))
      have h1 : bit (r p.1) = 1 := by omega
      have h2 : bit (c p.2) = 1 := by omega
      have h3 : bit (u (L 0 p.1 p.2)) = 1 := by omega
      have h4 : bit (v (L 1 p.1 p.2)) = 1 := by omega
      exact ⟨(bit_eq_one_iff _).mp h1, (bit_eq_one_iff _).mp h2,
        (bit_eq_one_iff _).mp h3, (bit_eq_one_iff _).mp h4⟩
    · intro h
      rcases h with ⟨h1, h2, h3, h4⟩
      unfold memCount
      simp [bit, h1, h2, h3, h4]
  rw [hset]


/-! ### Summation of membership bits -/

private lemma sum_zbit_row (r : Fin 10 → ZMod 2) :
    (∑ p : Cell, (bit (r p.1) : ℤ)) = (Ones r).card * 10 := by
  have hcard : ((evRow r).card : ℤ) = ((Ones r).card : ℤ) * 10 := by
    exact_mod_cast card_evRow r
  rw [← hcard, ← sum_indicator_eq_card (evRow r)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : r p.1 = 1 <;> simp [bit, evRow, h]

private lemma sum_zbit_col (c : Fin 10 → ZMod 2) :
    (∑ p : Cell, (bit (c p.2) : ℤ)) = 10 * (Ones c).card := by
  have hcard : ((evCol c).card : ℤ) = 10 * ((Ones c).card : ℤ) := by
    exact_mod_cast card_evCol c
  rw [← hcard, ← sum_indicator_eq_card (evCol c)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : c p.2 = 1 <;> simp [bit, evCol, h]

private lemma sum_zbit_sym (M : Sq) (hM : IsLatin M) (f : Fin 10 → ZMod 2) :
    (∑ p : Cell, (bit (f (M p.1 p.2)) : ℤ)) = (Ones f).card * 10 := by
  have hcard : ((evSym M f).card : ℤ) = ((Ones f).card : ℤ) * 10 := by
    exact_mod_cast card_evSym M hM f
  rw [← hcard, ← sum_indicator_eq_card (evSym M f)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : f (M p.1 p.2) = 1 <;> simp [bit, evSym, h]

private lemma sum_zbit_row_col (r c : Fin 10 → ZMod 2) :
    (∑ p : Cell, (bit (r p.1) : ℤ) * bit (c p.2)) =
      (evRow r ∩ evCol c).card := by
  rw [← sum_indicator_eq_card (evRow r ∩ evCol c)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : r p.1 = 1 <;> by_cases h2 : c p.2 = 1 <;>
    simp [bit, evRow, evCol, h1, h2]

private lemma sum_zbit_row_sym (M : Sq) (r f : Fin 10 → ZMod 2) :
    (∑ p : Cell, (bit (r p.1) : ℤ) * bit (f (M p.1 p.2))) =
      (evRow r ∩ evSym M f).card := by
  rw [← sum_indicator_eq_card (evRow r ∩ evSym M f)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : r p.1 = 1 <;> by_cases h2 : f (M p.1 p.2) = 1 <;>
    simp [bit, evRow, evSym, h1, h2]

private lemma sum_zbit_col_sym (M : Sq) (c f : Fin 10 → ZMod 2) :
    (∑ p : Cell, (bit (c p.2) : ℤ) * bit (f (M p.1 p.2))) =
      (evCol c ∩ evSym M f).card := by
  rw [← sum_indicator_eq_card (evCol c ∩ evSym M f)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : c p.2 = 1 <;> by_cases h2 : f (M p.1 p.2) = 1 <;>
    simp [bit, evCol, evSym, h1, h2]

private lemma sum_zbit_sym_sym (L M : Sq) (f g : Fin 10 → ZMod 2) :
    (∑ p : Cell, (bit (f (L p.1 p.2)) : ℤ) * bit (g (M p.1 p.2))) =
      (evSym L f ∩ evSym M g).card := by
  rw [← sum_indicator_eq_card (evSym L f ∩ evSym M g)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : f (L p.1 p.2) = 1 <;> by_cases h2 : g (M p.1 p.2) = 1 <;>
    simp [bit, evSym, h1, h2]

private lemma sum_ite_memCount_eq_cellClass (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2)
    (k : ℕ) :
    (∑ p : Cell, (if memCount L r c u v p = k then (1 : ℤ) else 0)) =
      (cellClass L r c u v k : ℤ) := by
  unfold cellClass
  rw [← sum_indicator_eq_card
    (Finset.univ.filter fun p : Cell => memCount L r c u v p = k)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : memCount L r c u v p = k <;> simp [h]

private theorem active_count_and_moments
    (L : Fin 3 → Sq)
    (hL : ∀ a, IsLatin (L a))
    (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (hr : (Ones r).card = 4) (hc : (Ones c).card = 4)
    (hu : (Ones u).card = 4) (hv : (Ones v).card = 4) :
    (activeSet L r c u v).card = 4 ∧
      cellClass L r c u v 4 = 4 ∧
        cellClass L r c u v 2 = 72 ∧
          cellClass L r c u v 0 = 24 := by
  have hL0 : IsLatin (L 0) := hL 0
  have hL1 : IsLatin (L 1) := hL 1
  have hO01 : Orthogonal (L 0) (L 1) := hO 0 1 (by decide)
  have hsum_single :
      (∑ p : Cell, ((bit (r p.1) : ℤ) + (bit (c p.2) : ℤ) +
        (bit (u (L 0 p.1 p.2)) : ℤ) + (bit (v (L 1 p.1 p.2)) : ℤ))) = 160 := by
    simp only [Finset.sum_add_distrib]
    rw [sum_zbit_row, sum_zbit_col, sum_zbit_sym (L 0) hL0,
      sum_zbit_sym (L 1) hL1, hr, hc, hu, hv]
    norm_num
  have hsum_mem : (∑ p : Cell, (memCount L r c u v p : ℤ)) = 160 := by
    simpa [memCount] using hsum_single
  have hsum_pair : (∑ p : Cell, pairTerm L r c u v p) = 96 := by
    unfold pairTerm
    simp only [Finset.sum_add_distrib]
    rw [sum_zbit_row_col, sum_zbit_row_sym (L 0),
      sum_zbit_row_sym (L 1), sum_zbit_col_sym (L 0),
      sum_zbit_col_sym (L 1), sum_zbit_sym_sym (L 0) (L 1)]
    have c1 : (evRow r ∩ evCol c).card = 16 := by
      have h := card_evRow_inter_evCol r c
      rw [hr, hc] at h
      norm_num at h
      exact h
    have c2 : (evRow r ∩ evSym (L 0) u).card = 16 := by
      have h := card_evRow_inter_evSym (L 0) hL0 r u
      rw [hr, hu] at h
      norm_num at h
      exact h
    have c3 : (evRow r ∩ evSym (L 1) v).card = 16 := by
      have h := card_evRow_inter_evSym (L 1) hL1 r v
      rw [hr, hv] at h
      norm_num at h
      exact h
    have c4 : (evCol c ∩ evSym (L 0) u).card = 16 := by
      have h := card_evCol_inter_evSym (L 0) hL0 c u
      rw [hc, hu] at h
      norm_num at h
      exact h
    have c5 : (evCol c ∩ evSym (L 1) v).card = 16 := by
      have h := card_evCol_inter_evSym (L 1) hL1 c v
      rw [hc, hv] at h
      norm_num at h
      exact h
    have c6 : (evSym (L 0) u ∩ evSym (L 1) v).card = 16 := by
      have h := card_evSym_inter_evSym (L 0) (L 1) hO01 u v
      rw [hu, hv] at h
      norm_num at h
      exact h
    rw [c1, c2, c3, c4, c5, c6]
    norm_num
  have hfirst :
      (2 : ℤ) * (∑ p : Cell, pairTerm L r c u v p) -
          (∑ p : Cell, (memCount L r c u v p : ℤ)) =
        8 * (cellClass L r c u v 4 : ℤ) := by
    calc
      (2 : ℤ) * (∑ p : Cell, pairTerm L r c u v p) -
          (∑ p : Cell, (memCount L r c u v p : ℤ))
          = ∑ p : Cell, ((2 : ℤ) * pairTerm L r c u v p -
              (memCount L r c u v p : ℤ)) := by
            rw [Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ∑ p : Cell, (if memCount L r c u v p = 4 then (8 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            exact (memCount_pointwise L r c u v heq p).1
      _ = 8 * (∑ p : Cell,
            (if memCount L r c u v p = 4 then (1 : ℤ) else 0)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            by_cases h : memCount L r c u v p = 4 <;> simp [h]
      _ = 8 * (cellClass L r c u v 4 : ℤ) := by
            rw [sum_ite_memCount_eq_cellClass]
  have hcell4 : cellClass L r c u v 4 = 4 := by
    rw [hsum_pair, hsum_mem] at hfirst
    norm_num at hfirst
    have : (cellClass L r c u v 4 : ℤ) = 4 := by omega
    exact_mod_cast this
  have hsecond :
      (∑ p : Cell, (memCount L r c u v p : ℤ)) -
          4 * (cellClass L r c u v 4 : ℤ) =
        2 * (cellClass L r c u v 2 : ℤ) := by
    calc
      (∑ p : Cell, (memCount L r c u v p : ℤ)) -
          4 * (cellClass L r c u v 4 : ℤ)
          = ∑ p : Cell, ((memCount L r c u v p : ℤ) -
              (if memCount L r c u v p = 4 then (4 : ℤ) else 0)) := by
            rw [← sum_ite_memCount_eq_cellClass L r c u v 4, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro p _
            by_cases h : memCount L r c u v p = 4 <;> simp [h]
      _ = ∑ p : Cell, (if memCount L r c u v p = 2 then (2 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            exact (memCount_pointwise L r c u v heq p).2
      _ = 2 * (∑ p : Cell,
            (if memCount L r c u v p = 2 then (1 : ℤ) else 0)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            by_cases h : memCount L r c u v p = 2 <;> simp [h]
      _ = 2 * (cellClass L r c u v 2 : ℤ) := by
            rw [sum_ite_memCount_eq_cellClass]
  have hcell2 : cellClass L r c u v 2 = 72 := by
    rw [hsum_mem, hcell4] at hsecond
    norm_num at hsecond
    have : (cellClass L r c u v 2 : ℤ) = 72 := by omega
    exact_mod_cast this
  have hpart : ∀ p : Cell,
      (1 : ℤ) = (if memCount L r c u v p = 0 then (1 : ℤ) else 0) +
        (if memCount L r c u v p = 2 then (1 : ℤ) else 0) +
        (if memCount L r c u v p = 4 then (1 : ℤ) else 0) := by
    intro p
    rcases memCount_values L r c u v heq p with h | h | h <;> simp [h]
  have htot : (100 : ℤ) =
      (cellClass L r c u v 0 : ℤ) + (cellClass L r c u v 2 : ℤ) +
        (cellClass L r c u v 4 : ℤ) := by
    have h : (∑ p : Cell, (1 : ℤ)) = ∑ p : Cell,
        ((if memCount L r c u v p = 0 then (1 : ℤ) else 0) +
          (if memCount L r c u v p = 2 then (1 : ℤ) else 0) +
          (if memCount L r c u v p = 4 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact hpart p
    have hlhs : (∑ p : Cell, (1 : ℤ)) = 100 := by
      rw [Finset.sum_const]
      have hcard : (Finset.univ : Finset Cell).card = 100 := by
        simp [Fintype.card_prod]
      rw [hcard]
      norm_num
    rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_ite_memCount_eq_cellClass, sum_ite_memCount_eq_cellClass,
      sum_ite_memCount_eq_cellClass] at h
    exact h
  have hcell0 : cellClass L r c u v 0 = 24 := by
    rw [hcell2, hcell4] at htot
    have : (cellClass L r c u v 0 : ℤ) = 24 := by omega
    exact_mod_cast this
  refine ⟨?_, hcell4, hcell2, hcell0⟩
  rw [← cellClass_four_eq_activeSet L r c u v]
  exact hcell4


/-! ### Fibres of the third Latin square on the active set, and H1--H4 -/

/-- Cells of the active set on which the third square takes the value `w`. -/
private def fiberFilter (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) (w : Fin 10) :
    Finset Cell :=
  Finset.univ.filter fun p : Cell =>
    r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
      L 2 p.1 p.2 = w

/-- Size of the `L 2`-fibre over `w` intersected with the active set. -/
private def fiberCount (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) (w : Fin 10) : ℕ :=
  (fiberFilter L r c u v w).card

private lemma fiberCount_eq_active_filter (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2)
    (w : Fin 10) :
    fiberCount L r c u v w =
      ((activeSet L r c u v).filter fun p : Cell => L 2 p.1 p.2 = w).card := by
  unfold fiberCount fiberFilter activeSet
  rw [Finset.filter_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma sum_fiberCount (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) :
    (∑ w : Fin 10, fiberCount L r c u v w) = (activeSet L r c u v).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := activeSet L r c u v)
    (t := (Finset.univ : Finset (Fin 10)))
    (f := fun p : Cell => L 2 p.1 p.2)
    (by intro p hp; simp)
  rw [h]
  apply Finset.sum_congr rfl
  intro w _
  exact fiberCount_eq_active_filter L r c u v w


private lemma zmod2_sum_three_eq_one (a b c : ZMod 2) (h : a + b + c + 1 = 0) :
    a + b + c = 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  calc a + b + c = ((1 : ZMod 2) + 1) + (a + b + c) := by rw [h11]; ring
    _ = 1 + (a + b + c + 1) := by ring
    _ = 1 + 0 := by rw [h]
    _ = 1 := by ring

private lemma zmod2_three_cases (a b c : ZMod 2) (h : a + b + c = 1)
    (hn : ¬ (a = 1 ∧ b = 1 ∧ c = 1)) :
    (a = 1 ∧ b = 0 ∧ c = 0) ∨ (b = 1 ∧ a = 0 ∧ c = 0) ∨
      (c = 1 ∧ a = 0 ∧ b = 0) := by
  rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb <;>
    rcases zmod2_cases c with hc | hc <;> subst ha <;> subst hb <;> subst hc
  all_goals first
    | (exfalso; apply hn; decide)
    | (exfalso; revert h; decide)
    | decide

private lemma filter_comp_card (f : Fin 10 → ZMod 2) {g : Fin 10 → Fin 10}
    (hg : Function.Bijective g) :
    (Finset.univ.filter fun k => f (g k) = 1).card =
      (Finset.univ.filter fun k => f k = 1).card := by
  refine Finset.card_bij (fun k _ => g k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2⟩
  · intro a _ b _ hab
    exact hg.1 hab
  · intro s hs
    rw [Finset.mem_filter] at hs
    rcases hg.2 s with ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hk]; exact hs.2⟩

private lemma sum_indicator_card {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, (if p x then (1 : ℕ) else 0)) = (s.filter p).card := by
  rw [Finset.sum_ite]
  simp

private lemma odd_triple_unique {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.card = 10)
    (f g h : α → ZMod 2)
    (hf : (s.filter fun x => f x = 1).card = 4)
    (hg : (s.filter fun x => g x = 1).card = 4)
    (hh : (s.filter fun x => h x = 1).card = 4)
    (heq : ∀ x ∈ s, f x + g x + h x = 1) :
    (s.filter fun x => f x = 1 ∧ g x = 1 ∧ h x = 1).card = 1 := by
  let T : Finset α := s.filter fun x => f x = 1 ∧ g x = 1 ∧ h x = 1
  have hterm : ∀ x ∈ s,
      (if f x = 1 then (1 : ℕ) else 0) +
        (if g x = 1 then (1 : ℕ) else 0) +
        (if h x = 1 then (1 : ℕ) else 0) =
      1 + 2 * (if f x = 1 ∧ g x = 1 ∧ h x = 1 then (1 : ℕ) else 0) := by
    intro x hx
    have hxe := heq x hx
    rcases zmod2_cases (f x) with hf | hf <;>
      rcases zmod2_cases (g x) with hg | hg <;>
      rcases zmod2_cases (h x) with hh | hh <;>
      rw [hf, hg, hh] at hxe ⊢
    all_goals first
      | (exfalso; revert hxe; decide)
      | decide
  have hsum1 : (∑ x ∈ s,
      ((if f x = 1 then (1 : ℕ) else 0) +
        (if g x = 1 then (1 : ℕ) else 0) +
        (if h x = 1 then (1 : ℕ) else 0))) = 12 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_indicator_card s (fun x => f x = 1),
      sum_indicator_card s (fun x => g x = 1),
      sum_indicator_card s (fun x => h x = 1), hf, hg, hh]
  have hsum2 : (∑ x ∈ s,
      (1 + 2 * (if f x = 1 ∧ g x = 1 ∧ h x = 1 then (1 : ℕ) else 0))) =
      10 + 2 * T.card := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hs]
    rw [← Finset.mul_sum]
    have hid : (∑ x ∈ s, (if f x = 1 ∧ g x = 1 ∧ h x = 1 then (1 : ℕ) else 0)) = T.card :=
      sum_indicator_card s (fun x => f x = 1 ∧ g x = 1 ∧ h x = 1)
    rw [hid]
    norm_num
  have hsum_eq : (∑ x ∈ s,
      ((if f x = 1 then (1 : ℕ) else 0) +
        (if g x = 1 then (1 : ℕ) else 0) +
        (if h x = 1 then (1 : ℕ) else 0))) =
      (∑ x ∈ s,
        (1 + 2 * (if f x = 1 ∧ g x = 1 ∧ h x = 1 then (1 : ℕ) else 0))) :=
    Finset.sum_congr rfl hterm
  rw [hsum1, hsum2] at hsum_eq
  change T.card = 1
  omega


private lemma mem_activeSet (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) (p : Cell) :
    p ∈ activeSet L r c u v ↔
      r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 := by
  simp [activeSet]

private lemma eq_of_card_one {α : Type*} [DecidableEq α] {C : Finset α}
    (hC : C.card = 1) {x y : α} (hx : x ∈ C) (hy : y ∈ C) : x = y := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hC
  rw [hz] at hx hy
  simp only [Finset.mem_singleton] at hx hy
  exact hx.trans hy.symm

private lemma row_active_unique
    (L : Fin 3 → Sq) (hL : ∀ a, IsLatin (L a))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (hc : (Ones c).card = 4) (hu : (Ones u).card = 4) (hv : (Ones v).card = 4)
    (i : Fin 10) (hi : r i = 1) :
    ((Finset.univ : Finset Cell).filter fun p =>
      p.1 = i ∧ p ∈ activeSet L r c u v).card = 1 := by
  have hj : (Finset.univ.filter fun j : Fin 10 =>
      c j = 1 ∧ u (L 0 i j) = 1 ∧ v (L 1 i j) = 1).card = 1 := by
    refine odd_triple_unique (Finset.univ : Finset (Fin 10)) (by simp)
      (fun j => c j) (fun j => u (L 0 i j)) (fun j => v (L 1 i j)) ?_ ?_ ?_ ?_
    · simpa [Ones] using hc
    · rw [filter_comp_card u ((hL 0).1 i)]; simpa [Ones] using hu
    · rw [filter_comp_card v ((hL 1).1 i)]; simpa [Ones] using hv
    · intro j _
      have h1 := heq i j
      rw [hi] at h1
      have h2 : c j + u (L 0 i j) + v (L 1 i j) + 1 = 0 := by
        calc c j + u (L 0 i j) + v (L 1 i j) + 1
            = 1 + c j + u (L 0 i j) + v (L 1 i j) := by ring
          _ = 0 := h1
      exact zmod2_sum_three_eq_one _ _ _ h2
  rw [← hj]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨_, hp1, hpA⟩ := hp
    have hpa := (mem_activeSet L r c u v p).mp hpA
    rw [hp1] at hpa
    exact ⟨Finset.mem_univ _, hpa.2.1, hpa.2.2.1, hpa.2.2.2⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.1.trans hq.2.1.symm) hpq
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, (mem_activeSet L r c u v (i, j)).mpr ⟨hi, hj.2.1, hj.2.2.1, hj.2.2.2⟩⟩

private lemma col_active_unique
    (L : Fin 3 → Sq) (hL : ∀ a, IsLatin (L a))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (hr : (Ones r).card = 4) (hu : (Ones u).card = 4) (hv : (Ones v).card = 4)
    (j : Fin 10) (hj : c j = 1) :
    ((Finset.univ : Finset Cell).filter fun p =>
      p.2 = j ∧ p ∈ activeSet L r c u v).card = 1 := by
  have hi : (Finset.univ.filter fun i : Fin 10 =>
      r i = 1 ∧ u (L 0 i j) = 1 ∧ v (L 1 i j) = 1).card = 1 := by
    refine odd_triple_unique (Finset.univ : Finset (Fin 10)) (by simp)
      (fun i => r i) (fun i => u (L 0 i j)) (fun i => v (L 1 i j)) ?_ ?_ ?_ ?_
    · simpa [Ones] using hr
    · rw [filter_comp_card u ((hL 0).2 j)]; simpa [Ones] using hu
    · rw [filter_comp_card v ((hL 1).2 j)]; simpa [Ones] using hv
    · intro i _
      have h1 := heq i j
      rw [hj] at h1
      have h2 : r i + u (L 0 i j) + v (L 1 i j) + 1 = 0 := by
        calc r i + u (L 0 i j) + v (L 1 i j) + 1
            = r i + 1 + u (L 0 i j) + v (L 1 i j) := by ring
          _ = 0 := h1
      exact zmod2_sum_three_eq_one _ _ _ h2
  rw [← hi]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨_, hp2, hpA⟩ := hp
    have hpa := (mem_activeSet L r c u v p).mp hpA
    rw [hp2] at hpa
    exact ⟨Finset.mem_univ _, hpa.1, hpa.2.2.1, hpa.2.2.2⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    exact Prod.ext hpq (hp.2.1.trans hq.2.1.symm)
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, (mem_activeSet L r c u v (i, j)).mpr ⟨hi.2.1, hj, hi.2.2.1, hi.2.2.2⟩⟩

private lemma l0_active_unique
    (L : Fin 3 → Sq) (hL : ∀ a, IsLatin (L a))
    (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (hr : (Ones r).card = 4) (hc : (Ones c).card = 4)
    (hu : (Ones u).card = 4) (hv : (Ones v).card = 4)
    (s : Fin 10) (hs : u s = 1) :
    ((Finset.univ : Finset Cell).filter fun p =>
      L 0 p.1 p.2 = s ∧ p ∈ activeSet L r c u v).card = 1 := by
  let Y : Finset Cell := Finset.univ.filter fun p : Cell => L 0 p.1 p.2 = s
  have hYcard : Y.card = 10 := by
    have h := card_symClass (L 0) (hL 0) ({s} : Finset (Fin 10))
    have hY : Y = symClass (L 0) ({s} : Finset (Fin 10)) := by
      ext p; simp [Y, symClass]
    rw [hY, h]; norm_num
  have hodd : (Y.filter fun p =>
      r p.1 = 1 ∧ c p.2 = 1 ∧ v (L 1 p.1 p.2) = 1).card = 1 := by
    refine odd_triple_unique Y hYcard (fun p => r p.1) (fun p => c p.2)
      (fun p => v (L 1 p.1 p.2)) ?_ ?_ ?_ ?_
    · have h := card_row_inter_sym (L 0) (hL 0) (Ones r) ({s} : Finset (Fin 10))
      rw [hr] at h
      norm_num at h
      have hset : (Y.filter fun p => r p.1 = 1) =
          (Finset.univ.filter fun p : Cell =>
            p.1 ∈ Ones r ∧ L 0 p.1 p.2 ∈ ({s} : Finset (Fin 10))) := by
        ext p; simp [Y, Ones, and_comm, and_left_comm, and_assoc]
      rw [hset]; simpa using h
    · have h := card_col_inter_sym (L 0) (hL 0) (Ones c) ({s} : Finset (Fin 10))
      rw [hc] at h
      norm_num at h
      have hset : (Y.filter fun p => c p.2 = 1) =
          (Finset.univ.filter fun p : Cell =>
            p.2 ∈ Ones c ∧ L 0 p.1 p.2 ∈ ({s} : Finset (Fin 10))) := by
        ext p; simp [Y, Ones, and_comm, and_left_comm, and_assoc]
      rw [hset]; simpa using h
    · have h := card_sym_inter_sym (L 1) (L 0) (hO 1 0 (by decide))
        (Ones v) ({s} : Finset (Fin 10))
      rw [hv] at h
      norm_num at h
      have hset : (Y.filter fun p => v (L 1 p.1 p.2) = 1) =
          (Finset.univ.filter fun p : Cell =>
            L 1 p.1 p.2 ∈ Ones v ∧ L 0 p.1 p.2 ∈ ({s} : Finset (Fin 10))) := by
        ext p; simp [Y, Ones, and_comm, and_left_comm, and_assoc]
      rw [hset]; simpa using h
    · intro p hp
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h1 := heq p.1 p.2
      rw [hp, hs] at h1
      have h2 : r p.1 + c p.2 + v (L 1 p.1 p.2) + 1 = 0 := by
        calc r p.1 + c p.2 + v (L 1 p.1 p.2) + 1
            = r p.1 + c p.2 + 1 + v (L 1 p.1 p.2) := by ring
          _ = 0 := h1
      exact zmod2_sum_three_eq_one _ _ _ h2
  have hset : ((Finset.univ : Finset Cell).filter fun p =>
      L 0 p.1 p.2 = s ∧ p ∈ activeSet L r c u v) =
      (Y.filter fun p => r p.1 = 1 ∧ c p.2 = 1 ∧ v (L 1 p.1 p.2) = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y]
    constructor
    · intro h
      obtain ⟨hp0, hpA⟩ := h
      have hpa := (mem_activeSet L r c u v p).mp hpA
      exact ⟨hp0, hpa.1, hpa.2.1, hpa.2.2.2⟩
    · intro h
      obtain ⟨hp0, hr1, hc1, hv1⟩ := h
      refine ⟨hp0, (mem_activeSet L r c u v p).mpr ⟨hr1, hc1, ?_, hv1⟩⟩
      rw [hp0]; exact hs
  rw [hset]; simpa using hodd

private lemma l1_active_unique
    (L : Fin 3 → Sq) (hL : ∀ a, IsLatin (L a))
    (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (hr : (Ones r).card = 4) (hc : (Ones c).card = 4)
    (hu : (Ones u).card = 4) (hv : (Ones v).card = 4)
    (t : Fin 10) (ht : v t = 1) :
    ((Finset.univ : Finset Cell).filter fun p =>
      L 1 p.1 p.2 = t ∧ p ∈ activeSet L r c u v).card = 1 := by
  let Y : Finset Cell := Finset.univ.filter fun p : Cell => L 1 p.1 p.2 = t
  have hYcard : Y.card = 10 := by
    have h := card_symClass (L 1) (hL 1) ({t} : Finset (Fin 10))
    have hY : Y = symClass (L 1) ({t} : Finset (Fin 10)) := by
      ext p; simp [Y, symClass]
    rw [hY, h]; norm_num
  have hodd : (Y.filter fun p =>
      r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1).card = 1 := by
    refine odd_triple_unique Y hYcard (fun p => r p.1) (fun p => c p.2)
      (fun p => u (L 0 p.1 p.2)) ?_ ?_ ?_ ?_
    · have h := card_row_inter_sym (L 1) (hL 1) (Ones r) ({t} : Finset (Fin 10))
      rw [hr] at h
      norm_num at h
      have hset : (Y.filter fun p => r p.1 = 1) =
          (Finset.univ.filter fun p : Cell =>
            p.1 ∈ Ones r ∧ L 1 p.1 p.2 ∈ ({t} : Finset (Fin 10))) := by
        ext p; simp [Y, Ones, and_comm, and_left_comm, and_assoc]
      rw [hset]; simpa using h
    · have h := card_col_inter_sym (L 1) (hL 1) (Ones c) ({t} : Finset (Fin 10))
      rw [hc] at h
      norm_num at h
      have hset : (Y.filter fun p => c p.2 = 1) =
          (Finset.univ.filter fun p : Cell =>
            p.2 ∈ Ones c ∧ L 1 p.1 p.2 ∈ ({t} : Finset (Fin 10))) := by
        ext p; simp [Y, Ones, and_comm, and_left_comm, and_assoc]
      rw [hset]; simpa using h
    · have h := card_sym_inter_sym (L 0) (L 1) (hO 0 1 (by decide))
        (Ones u) ({t} : Finset (Fin 10))
      rw [hu] at h
      norm_num at h
      have hset : (Y.filter fun p => u (L 0 p.1 p.2) = 1) =
          (Finset.univ.filter fun p : Cell =>
            L 0 p.1 p.2 ∈ Ones u ∧ L 1 p.1 p.2 ∈ ({t} : Finset (Fin 10))) := by
        ext p; simp [Y, Ones, and_comm, and_left_comm, and_assoc]
      rw [hset]; simpa using h
    · intro p hp
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h1 := heq p.1 p.2
      rw [hp, ht] at h1
      have h2 : r p.1 + c p.2 + u (L 0 p.1 p.2) + 1 = 0 := by
        calc r p.1 + c p.2 + u (L 0 p.1 p.2) + 1
            = r p.1 + c p.2 + u (L 0 p.1 p.2) + 1 := rfl
          _ = 0 := h1
      exact zmod2_sum_three_eq_one _ _ _ h2
  have hset : ((Finset.univ : Finset Cell).filter fun p =>
      L 1 p.1 p.2 = t ∧ p ∈ activeSet L r c u v) =
      (Y.filter fun p => r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y]
    constructor
    · intro h
      obtain ⟨hp1, hpA⟩ := h
      have hpa := (mem_activeSet L r c u v p).mp hpA
      exact ⟨hp1, hpa.1, hpa.2.1, hpa.2.2.1⟩
    · intro h
      obtain ⟨hp1, hr1, hc1, hu1⟩ := h
      refine ⟨hp1, (mem_activeSet L r c u v p).mpr ⟨hr1, hc1, hu1, ?_⟩⟩
      rw [hp1]; exact ht
  rw [hset]; simpa using hodd


private lemma mem_Ones {f : Fin 10 → ZMod 2} {x : Fin 10} (h : f x = 1) :
    x ∈ Ones f := by
  rw [Ones, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h⟩

private lemma H2_proved
    (L : Fin 3 → Fin 10 → Fin 10 → Fin 10)
    (hL : ∀ a, IsLatin (L a)) (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (hr : (Ones r).card = 4) (hc : (Ones c).card = 4)
    (hu : (Ones u).card = 4) (hv : (Ones v).card = 4)
    (hle : ∀ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
      r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
      L 2 p.1 p.2 = w).card ≤ 3)
    (h3 : ∃ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
      r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
      L 2 p.1 p.2 = w).card = 3) : False := by
  classical
  obtain ⟨w, hw3⟩ := h3
  let A : Finset Cell := activeSet L r c u v
  have hA4 : A.card = 4 :=
    (active_count_and_moments L hL hO r c u v heq hr hc hu hv).1
  let AW : Finset Cell := A.filter fun p : Cell => L 2 p.1 p.2 = w
  have hAW_eq : AW = (Finset.univ.filter fun p : Cell =>
      r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
      L 2 p.1 p.2 = w) := by
    ext p; simp [AW, A, activeSet, and_assoc]
  have hAW_card : AW.card = 3 := by rw [hAW_eq]; exact hw3
  let Aout : Finset Cell := A.filter fun p : Cell => L 2 p.1 p.2 ≠ w
  have hAout_card : Aout.card = 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (p := fun p : Cell => L 2 p.1 p.2 = w)
    have h1 : A.filter (fun p : Cell => L 2 p.1 p.2 = w) = AW := rfl
    have h2 : A.filter (fun p : Cell => ¬ L 2 p.1 p.2 = w) = Aout := by
      ext p; simp [Aout, ne_eq]
    rw [h1, h2, hAW_card, hA4] at hsplit
    omega
  have hAout_pos : 0 < Aout.card := by omega
  obtain ⟨a4, ha4out⟩ := Finset.card_pos.mp hAout_pos
  have ha4A : a4 ∈ A := (Finset.mem_filter.mp ha4out).1
  have ha4_l2n : L 2 a4.1 a4.2 ≠ w := (Finset.mem_filter.mp ha4out).2
  have ha4_act : r a4.1 = 1 ∧ c a4.2 = 1 ∧ u (L 0 a4.1 a4.2) = 1 ∧
      v (L 1 a4.1 a4.2) = 1 := by
    have : a4 ∈ activeSet L r c u v := by simpa [A] using ha4A
    exact (mem_activeSet L r c u v a4).mp this
  let phi : Cell → Fin 10 × Fin 10 := fun p => (L 2 p.1 p.2, L 0 p.1 p.2)
  have hbij : Function.Bijective phi :=
    Finite.injective_iff_bijective.mp (hO 2 0 (by decide))
  rcases hbij.2 (w, L 0 a4.1 a4.2) with ⟨q, hq⟩
  have hq_l2 : L 2 q.1 q.2 = w := congrArg Prod.fst hq
  have hq_l0 : L 0 q.1 q.2 = L 0 a4.1 a4.2 := congrArg Prod.snd hq
  have hq_notA : q ∉ A := by
    intro hqA
    let C : Finset Cell := (Finset.univ : Finset Cell).filter fun p =>
      L 0 p.1 p.2 = L 0 a4.1 a4.2 ∧ p ∈ activeSet L r c u v
    have hC1 : C.card = 1 :=
      l0_active_unique L hL hO r c u v heq hr hc hu hv (L 0 a4.1 a4.2) ha4_act.2.2.1
    have ha4C : a4 ∈ C := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, by simpa [A] using ha4A⟩
    have hqC : q ∈ C := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hq_l0, by simpa [A] using hqA⟩
    have hqa4 : q = a4 := eq_of_card_one hC1 hqC ha4C
    apply ha4_l2n
    rw [← hqa4]; exact hq_l2
  have hq_act_not : ¬ (r q.1 = 1 ∧ c q.2 = 1 ∧ v (L 1 q.1 q.2) = 1) := by
    intro h
    apply hq_notA
    have huq : u (L 0 q.1 q.2) = 1 := by
      rw [hq_l0]; exact ha4_act.2.2.1
    rw [show q ∈ A ↔ q ∈ activeSet L r c u v from Iff.rfl]
    exact (mem_activeSet L r c u v q).mpr ⟨h.1, h.2.1, huq, h.2.2⟩
  have hq_rel : r q.1 + c q.2 + v (L 1 q.1 q.2) = 1 := by
    have h1 := heq q.1 q.2
    have huq : u (L 0 q.1 q.2) = 1 := by
      rw [hq_l0]; exact ha4_act.2.2.1
    rw [huq] at h1
    have h2 : r q.1 + c q.2 + v (L 1 q.1 q.2) + 1 = 0 := by
      calc r q.1 + c q.2 + v (L 1 q.1 q.2) + 1
          = r q.1 + c q.2 + 1 + v (L 1 q.1 q.2) := by ring
        _ = 0 := h1
    exact zmod2_sum_three_eq_one _ _ _ h2
  have hcases := zmod2_three_cases (r q.1) (c q.2) (v (L 1 q.1 q.2)) hq_rel hq_act_not
  rcases hcases with hrq | hcq | hvq
  · -- selected row
    have hrow_act := hrq.1
    let RowsAW : Finset (Fin 10) := AW.image fun p : Cell => p.1
    have hRows_inj : Set.InjOn (fun p : Cell => p.1) (AW : Set Cell) := by
      intro p hp q hq hpq
      have hpq' : p.1 = q.1 := hpq
      have hpAW : p ∈ AW := hp
      have hqAW : q ∈ AW := hq
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hqA := (Finset.mem_filter.mp hqAW).1
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      have hq_l2 : L 2 q.1 q.2 = w := (Finset.mem_filter.mp hqAW).2
      have hinj2 := ((hL 2).1 p.1).1
      have hval : L 2 p.1 p.2 = L 2 p.1 q.2 := by
        calc L 2 p.1 p.2 = w := hp_l2
          _ = L 2 q.1 q.2 := hq_l2.symm
          _ = L 2 p.1 q.2 := by rw [hpq']
      exact Prod.ext hpq' (hinj2 hval)
    have hRows_card : RowsAW.card = 3 := by
      rw [Finset.card_image_of_injOn hRows_inj, hAW_card]
    have hRows_sub : RowsAW ⊆ Ones r := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hpAW, rfl⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_act : r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧
          v (L 1 p.1 p.2) = 1 := by
        have : p ∈ activeSet L r c u v := by simpa [A] using hpA
        exact (mem_activeSet L r c u v p).mp this
      exact mem_Ones hp_act.1
    have hqrow : q.1 ∈ Ones r \ RowsAW := by
      rw [Finset.mem_sdiff]
      refine ⟨mem_Ones hrow_act, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hpAW, hpq1⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      have hinj2 := ((hL 2).1 p.1).1
      have hval : L 2 p.1 p.2 = L 2 p.1 q.2 := by
        calc L 2 p.1 p.2 = w := hp_l2
          _ = L 2 q.1 q.2 := hq_l2.symm
          _ = L 2 p.1 q.2 := by rw [hpq1]
      have hp_eq_q : p = q := Prod.ext hpq1 (hinj2 hval)
      apply hq_notA
      rw [← hp_eq_q]
      exact hpA
    have ha4row : a4.1 ∈ Ones r \ RowsAW := by
      rw [Finset.mem_sdiff]
      refine ⟨mem_Ones ha4_act.1, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hpAW, hpq1⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      let Craw : Finset Cell := (Finset.univ : Finset Cell).filter fun p =>
        p.1 = a4.1 ∧ p ∈ activeSet L r c u v
      have hC1 : Craw.card = 1 :=
        row_active_unique L hL r c u v heq hc hu hv a4.1 ha4_act.1
      have hpC : p ∈ Craw := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hpq1, by simpa [A] using hpA⟩
      have ha4C : a4 ∈ Craw := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl, by simpa [A] using ha4A⟩
      have hpa4 : p = a4 := eq_of_card_one hC1 hpC ha4C
      apply ha4_l2n
      rw [← hpa4]; exact hp_l2
    have hsdiff : (Ones r \ RowsAW).card = 1 := by
      rw [Finset.card_sdiff_of_subset hRows_sub, hr, hRows_card]
    have hq1_eq : q.1 = a4.1 := eq_of_card_one hsdiff hqrow ha4row
    have hcol : q.2 = a4.2 := by
      apply ((hL 0).1 q.1).1
      calc L 0 q.1 q.2 = L 0 a4.1 a4.2 := hq_l0
        _ = L 0 q.1 a4.2 := by rw [hq1_eq]
    have hqa4 : q = a4 := Prod.ext hq1_eq hcol
    apply ha4_l2n
    rw [← hqa4]; exact hq_l2
  · -- selected column
    have hcol_act := hcq.1
    let ColsAW : Finset (Fin 10) := AW.image fun p : Cell => p.2
    have hCols_inj : Set.InjOn (fun p : Cell => p.2) (AW : Set Cell) := by
      intro p hp q hq hpq
      have hpq' : p.2 = q.2 := hpq
      have hpAW : p ∈ AW := hp
      have hqAW : q ∈ AW := hq
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      have hq_l2 : L 2 q.1 q.2 = w := (Finset.mem_filter.mp hqAW).2
      have hinj2 := ((hL 2).2 p.2).1
      have hval : L 2 p.1 p.2 = L 2 q.1 p.2 := by
        calc L 2 p.1 p.2 = w := hp_l2
          _ = L 2 q.1 q.2 := hq_l2.symm
          _ = L 2 q.1 p.2 := by rw [hpq']
      exact Prod.ext (hinj2 hval) hpq' 
    have hCols_card : ColsAW.card = 3 := by
      rw [Finset.card_image_of_injOn hCols_inj, hAW_card]
    have hCols_sub : ColsAW ⊆ Ones c := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hpAW, rfl⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_act : r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧
          v (L 1 p.1 p.2) = 1 := by
        have : p ∈ activeSet L r c u v := by simpa [A] using hpA
        exact (mem_activeSet L r c u v p).mp this
      exact mem_Ones hp_act.2.1
    have hqcol : q.2 ∈ Ones c \ ColsAW := by
      rw [Finset.mem_sdiff]
      refine ⟨mem_Ones hcol_act, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hpAW, hpq2⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      have hinj2 := ((hL 2).2 p.2).1
      have hval : L 2 p.1 p.2 = L 2 q.1 p.2 := by
        calc L 2 p.1 p.2 = w := hp_l2
          _ = L 2 q.1 q.2 := hq_l2.symm
          _ = L 2 q.1 p.2 := by rw [hpq2]
      have hp_eq_q : p = q := Prod.ext (hinj2 hval) hpq2
      apply hq_notA
      rw [← hp_eq_q]
      exact hpA
    have ha4col : a4.2 ∈ Ones c \ ColsAW := by
      rw [Finset.mem_sdiff]
      refine ⟨mem_Ones ha4_act.2.1, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hpAW, hpq2⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      let Ccol : Finset Cell := (Finset.univ : Finset Cell).filter fun p =>
        p.2 = a4.2 ∧ p ∈ activeSet L r c u v
      have hC1 : Ccol.card = 1 :=
        col_active_unique L hL r c u v heq hr hu hv a4.2 ha4_act.2.1
      have hpC : p ∈ Ccol := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hpq2, by simpa [A] using hpA⟩
      have ha4C : a4 ∈ Ccol := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl, by simpa [A] using ha4A⟩
      have hpa4 : p = a4 := eq_of_card_one hC1 hpC ha4C
      apply ha4_l2n
      rw [← hpa4]; exact hp_l2
    have hsdiff : (Ones c \ ColsAW).card = 1 := by
      rw [Finset.card_sdiff_of_subset hCols_sub, hc, hCols_card]
    have hq2_eq : q.2 = a4.2 := eq_of_card_one hsdiff hqcol ha4col
    have hrow : q.1 = a4.1 := by
      apply ((hL 0).2 q.2).1
      calc L 0 q.1 q.2 = L 0 a4.1 a4.2 := hq_l0
        _ = L 0 a4.1 q.2 := by rw [hq2_eq]
    have hqa4 : q = a4 := Prod.ext hrow hq2_eq
    apply ha4_l2n
    rw [← hqa4]; exact hq_l2
  · -- selected L1-symbol
    have hsym_act := hvq.1
    let SymsAW : Finset (Fin 10) := AW.image fun p : Cell => L 1 p.1 p.2
    have hSyms_inj : Set.InjOn (fun p : Cell => L 1 p.1 p.2) (AW : Set Cell) := by
      intro p hp q hq hpq
      have hpAW : p ∈ AW := hp
      have hqAW : q ∈ AW := hq
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      have hq_l2 : L 2 q.1 q.2 = w := (Finset.mem_filter.mp hqAW).2
      exact (hO 2 1 (by decide)) (Prod.ext (hp_l2.trans hq_l2.symm) hpq)
    have hSyms_card : SymsAW.card = 3 := by
      rw [Finset.card_image_of_injOn hSyms_inj, hAW_card]
    have hSyms_sub : SymsAW ⊆ Ones v := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hpAW, rfl⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_act : r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧
          v (L 1 p.1 p.2) = 1 := by
        have : p ∈ activeSet L r c u v := by simpa [A] using hpA
        exact (mem_activeSet L r c u v p).mp this
      exact mem_Ones hp_act.2.2.2
    have hqsym : L 1 q.1 q.2 ∈ Ones v \ SymsAW := by
      rw [Finset.mem_sdiff]
      refine ⟨mem_Ones hsym_act, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hpAW, hpq1⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      have hp_eq_q : p = q :=
        (hO 2 1 (by decide)) (Prod.ext (hp_l2.trans hq_l2.symm) hpq1)
      apply hq_notA
      rw [← hp_eq_q]
      exact hpA
    have ha4sym : L 1 a4.1 a4.2 ∈ Ones v \ SymsAW := by
      rw [Finset.mem_sdiff]
      refine ⟨mem_Ones ha4_act.2.2.2, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hpAW, hpq1⟩
      have hpA := (Finset.mem_filter.mp hpAW).1
      have hp_l2 : L 2 p.1 p.2 = w := (Finset.mem_filter.mp hpAW).2
      let Csym : Finset Cell := (Finset.univ : Finset Cell).filter fun p =>
        L 1 p.1 p.2 = L 1 a4.1 a4.2 ∧ p ∈ activeSet L r c u v
      have hC1 : Csym.card = 1 :=
        l1_active_unique L hL hO r c u v heq hr hc hu hv (L 1 a4.1 a4.2)
          ha4_act.2.2.2
      have hpC : p ∈ Csym := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hpq1, by simpa [A] using hpA⟩
      have ha4C : a4 ∈ Csym := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl, by simpa [A] using ha4A⟩
      have hpa4 : p = a4 := eq_of_card_one hC1 hpC ha4C
      apply ha4_l2n
      rw [← hpa4]; exact hp_l2
    have hsdiff : (Ones v \ SymsAW).card = 1 := by
      rw [Finset.card_sdiff_of_subset hSyms_sub, hv, hSyms_card]
    have hsym_eq : L 1 q.1 q.2 = L 1 a4.1 a4.2 :=
      eq_of_card_one hsdiff hqsym ha4sym
    have hqa4 : q = a4 :=
      (hO 0 1 (by decide)) (Prod.ext hq_l0 hsym_eq)
    apply ha4_l2n
    rw [← hqa4]; exact hq_l2

end OMA.A001438.W16H2

theorem OMA.solution : OMA.R_oeis_a001438_R1_H2_R1_H1_R1.H2 :=
  OMA.A001438.W16H2.H2_proved
