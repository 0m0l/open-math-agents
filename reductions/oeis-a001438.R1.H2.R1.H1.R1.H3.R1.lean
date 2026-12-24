-- Credit: @MBimrose
import OMAReductions.R_oeis_a001438_R1_H2_R1_H1_R1

/-!
# A001438: splitting the terminal `[2,2]`/`[2,1,1]` case of `R1.H2.R1.H1.R1.H3`

The parent step `OMA.R_oeis_a001438_R1_H2_R1_H1_R1.H3` excludes configurations of
three pairwise orthogonal Latin squares of order `10` with a weight-`(4,4,4,4)`
binary relation for which every `L 2`-fibre on the active set has size at most
`2` and at least one fibre has size `2`.

This reduction splits that step by exact fibre shape.  The double-counting
identities give four active cells, hence the ten `L 2`-fibre counts sum to `4`;
the five partitions of `4` are `[4]`, `[3,1]`, `[2,2]`, `[2,1,1]`, `[1,1,1,1]`,
and the maximum-`2` assumption leaves precisely the two shapes `[2,2]` and
`[2,1,1]`.  We isolate both as explicit hypotheses:

* `H1`: no configuration with `L 2`-fibre shape `[2,2]` (`Shape22`);
* `H2`: no configuration with `L 2`-fibre shape `[2,1,1]` (`Shape211`).

`main` proves that `H1` and `H2` together imply the parent terminal step, using
the proved active-cell count, the fibre-sum identity, and the partition
dichotomy of four.

The double-counting and fibre-moment development below follows the author's
formalization (@MBimrose) of the weight-`(4,4,4,4)` relation.
-/

namespace OMA.R_oeis_a001438_R1_H2_R1_H1_R1_H3_R1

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

/-- Terminal shape `[4]` for the `L 2`-fibres on the active set. -/
private def Shape4 (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) : Prop :=
  ∃ w : Fin 10, fiberCount L r c u v w = 4

/-- Terminal shape `[3,1]` for the `L 2`-fibres on the active set. -/
private def Shape31 (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) : Prop :=
  ∃ w₁ w₂ : Fin 10, w₁ ≠ w₂ ∧ fiberCount L r c u v w₁ = 3 ∧
    fiberCount L r c u v w₂ = 1 ∧ ∀ w : Fin 10, fiberCount L r c u v w ≤ 3

/-- Terminal shape `[2,2]` for the `L 2`-fibres on the active set. -/
private def Shape22 (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) : Prop :=
  ∃ w₁ w₂ : Fin 10, w₁ ≠ w₂ ∧ fiberCount L r c u v w₁ = 2 ∧
    fiberCount L r c u v w₂ = 2 ∧ ∀ w : Fin 10, fiberCount L r c u v w ≤ 2

/-- Terminal shape `[2,1,1]` for the `L 2`-fibres on the active set. -/
private def Shape211 (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) : Prop :=
  ∃ w₁ w₂ w₃ : Fin 10, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
    fiberCount L r c u v w₁ = 2 ∧ fiberCount L r c u v w₂ = 1 ∧
    fiberCount L r c u v w₃ = 1 ∧ ∀ w : Fin 10, fiberCount L r c u v w ≤ 2

/-- Terminal shape `[1,1,1,1]` for the `L 2`-fibres on the active set. -/
private def Shape1111 (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2) : Prop :=
  (∀ w : Fin 10, fiberCount L r c u v w ≤ 1) ∧
    ∃ w₁ w₂ w₃ w₄ : Fin 10, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧
      w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      fiberCount L r c u v w₁ = 1 ∧ fiberCount L r c u v w₂ = 1 ∧
      fiberCount L r c u v w₃ = 1 ∧ fiberCount L r c u v w₄ = 1

/-! ### The terminal Props `H1`--`H4` of `R1.H2.R1.H1.R1` (restated using `Cell`) -/

private lemma nat_sum_four_dichotomy (f : Fin 10 → ℕ)
    (hsum : (∑ w : Fin 10, f w) = 4) :
    (∃ w : Fin 10, f w = 4) ∨
    (∃ a b : Fin 10, a ≠ b ∧ f a = 3 ∧ f b = 1 ∧ ∀ w : Fin 10, f w ≤ 3) ∨
    (∃ a b : Fin 10, a ≠ b ∧ f a = 2 ∧ f b = 2 ∧ ∀ w : Fin 10, f w ≤ 2) ∨
    (∃ a b c : Fin 10, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a = 2 ∧ f b = 1 ∧
      f c = 1 ∧ ∀ w : Fin 10, f w ≤ 2) ∨
    ((∀ w : Fin 10, f w ≤ 1) ∧
      ∃ a b c d : Fin 10, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        f a = 1 ∧ f b = 1 ∧ f c = 1 ∧ f d = 1) := by
  let supp : Finset (Fin 10) := Finset.univ.filter fun w => f w ≠ 0
  have hsub : supp ⊆ (Finset.univ : Finset (Fin 10)) := by intro x _; simp
  have hzero_out : ∀ x ∈ (Finset.univ : Finset (Fin 10)), x ∉ supp → f x = 0 := by
    intro x _ hx
    by_contra hne
    exact hx (by simp [supp, hne])
  have hsum_supp : (∑ w ∈ supp, f w) = 4 := by
    rw [Finset.sum_subset (f := f) hsub hzero_out]
    exact hsum
  have mem_supp : ∀ {w : Fin 10}, w ∈ supp → 1 ≤ f w := by
    intro w hw
    have hne : f w ≠ 0 := by simpa [supp] using hw
    omega
  have out_supp : ∀ {w : Fin 10}, w ∉ supp → f w = 0 := by
    intro w hw
    by_contra hne
    exact hw (by simp [supp, hne])
  have hcard_le : supp.card ≤ 4 := by
    have h1 : supp.card ≤ ∑ w ∈ supp, f w := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro w hw
      exact mem_supp hw
    omega
  have hcard_pos : 1 ≤ supp.card := by
    by_contra hlt
    have hzero : supp.card = 0 := by omega
    have hempty : supp = ∅ := Finset.card_eq_zero.mp hzero
    rw [hempty] at hsum_supp
    simp at hsum_supp
  have hcases : supp.card = 1 ∨ supp.card = 2 ∨ supp.card = 3 ∨ supp.card = 4 := by
    omega
  rcases hcases with hc1 | hc2 | hc3 | hc4
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have hfa : f a = 4 := by
      have h := hsum_supp
      rw [ha] at h
      simpa using h
    exact Or.inl ⟨a, hfa⟩
  · obtain ⟨a, b, hab, hab_set⟩ := Finset.card_eq_two.mp hc2
    have hsum_ab : f a + f b = 4 := by
      have h := hsum_supp
      rw [hab_set, Finset.sum_pair hab] at h
      exact h
    have hpa : 1 ≤ f a := mem_supp (by rw [hab_set]; simp)
    have hpb : 1 ≤ f b := mem_supp (by rw [hab_set]; simp)
    have hcases2 : (f a = 3 ∧ f b = 1) ∨ (f a = 2 ∧ f b = 2) ∨
        (f a = 1 ∧ f b = 3) := by omega
    rcases hcases2 with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
    · have hmax : ∀ w : Fin 10, f w ≤ 3 := by
        intro w
        by_cases hw : w ∈ supp
        · rw [hab_set] at hw
          simp at hw
          rcases hw with rfl | rfl <;> omega
        · rw [out_supp hw]; omega
      exact Or.inr (Or.inl ⟨a, b, hab, hfa, hfb, hmax⟩)
    · have hmax : ∀ w : Fin 10, f w ≤ 2 := by
        intro w
        by_cases hw : w ∈ supp
        · rw [hab_set] at hw
          simp at hw
          rcases hw with rfl | rfl <;> omega
        · rw [out_supp hw]; omega
      exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, hfa, hfb, hmax⟩))
    · have hmax : ∀ w : Fin 10, f w ≤ 3 := by
        intro w
        by_cases hw : w ∈ supp
        · rw [hab_set] at hw
          simp at hw
          rcases hw with rfl | rfl <;> omega
        · rw [out_supp hw]; omega
      exact Or.inr (Or.inl ⟨b, a, hab.symm, hfb, hfa, hmax⟩)
  · obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.mp hc3
    have hsum_abc : f a + f b + f c = 4 := by
      have h := hsum_supp
      rw [habc] at h
      simp [hab, hac, hbc] at h
      omega
    have hpa : 1 ≤ f a := mem_supp (by rw [habc]; simp)
    have hpb : 1 ≤ f b := mem_supp (by rw [habc]; simp)
    have hpc : 1 ≤ f c := mem_supp (by rw [habc]; simp)
    have hdisj : (f a = 2 ∧ f b = 1 ∧ f c = 1) ∨
        (f b = 2 ∧ f a = 1 ∧ f c = 1) ∨
        (f c = 2 ∧ f a = 1 ∧ f b = 1) := by omega
    have hmax : ∀ w : Fin 10, f w ≤ 2 := by
      intro w
      by_cases hw : w ∈ supp
      · rw [habc] at hw
        simp at hw
        rcases hw with rfl | rfl | rfl <;> omega
      · rw [out_supp hw]; omega
    rcases hdisj with ⟨hfa, hfb, hfc⟩ | ⟨hfb, hfa, hfc⟩ | ⟨hfc, hfa, hfb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, b, c, hab, hac, hbc, hfa, hfb, hfc, hmax⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨b, a, c, hab.symm, hbc, hac, hfb, hfa, hfc, hmax⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, a, b, hac.symm, hbc.symm, hab, hfc, hfa, hfb, hmax⟩)))
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, habcd⟩ :=
      Finset.card_eq_four.mp hc4
    have hsum4 : f a + f b + f c + f d = 4 := by
      have h := hsum_supp
      rw [habcd] at h
      simp [hab, hac, had, hbc, hbd, hcd] at h
      omega
    have hpa : 1 ≤ f a := mem_supp (by rw [habcd]; simp)
    have hpb : 1 ≤ f b := mem_supp (by rw [habcd]; simp)
    have hpc : 1 ≤ f c := mem_supp (by rw [habcd]; simp)
    have hpd : 1 ≤ f d := mem_supp (by rw [habcd]; simp)
    have hfa : f a = 1 := by omega
    have hfb : f b = 1 := by omega
    have hfc : f c = 1 := by omega
    have hfd : f d = 1 := by omega
    have hmax : ∀ w : Fin 10, f w ≤ 1 := by
      intro w
      by_cases hw : w ∈ supp
      · rw [habcd] at hw
        simp at hw
        rcases hw with rfl | rfl | rfl | rfl <;> omega
      · rw [out_supp hw]; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hmax, a, b, c, d, hab, hac, had, hbc, hbd, hcd, hfa, hfb, hfc, hfd⟩)))

private lemma shape_dichotomy (L : Fin 3 → Sq) (r c u v : Fin 10 → ZMod 2)
    (hS : (activeSet L r c u v).card = 4) :
    Shape4 L r c u v ∨ Shape31 L r c u v ∨ Shape22 L r c u v ∨
      Shape211 L r c u v ∨ Shape1111 L r c u v := by
  have hsum := sum_fiberCount L r c u v
  rw [hS] at hsum
  exact nat_sum_four_dichotomy (fun w => fiberCount L r c u v w) hsum

/-! ### Links with the terminal Props `H1`--`H4` -/

/-! ### The two reduced hypotheses -/

/-- No configuration with `L 2`-fibre shape `[2,2]` on the active set. -/
def H1 : Prop :=
  ∀ L : Fin 3 → Sq,
    (∀ a, IsLatin (L a)) → (∀ a b, a ≠ b → Orthogonal (L a) (L b)) →
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) →
      (Ones r).card = 4 → (Ones c).card = 4 →
      (Ones u).card = 4 → (Ones v).card = 4 →
      Shape22 L r c u v → False

/-- No configuration with `L 2`-fibre shape `[2,1,1]` on the active set. -/
def H2 : Prop :=
  ∀ L : Fin 3 → Sq,
    (∀ a, IsLatin (L a)) → (∀ a b, a ≠ b → Orthogonal (L a) (L b)) →
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) →
      (Ones r).card = 4 → (Ones c).card = 4 →
      (Ones u).card = 4 → (Ones v).card = 4 →
      Shape211 L r c u v → False

theorem main : H1 → H2 → OMA.R_oeis_a001438_R1_H2_R1_H1_R1.H3 := by
  intro hH1 hH2 L hL hO r c u v heq hr hc hu hv hmax hex
  have hr' : (Ones r).card = 4 := by simpa [Ones] using hr
  have hc' : (Ones c).card = 4 := by simpa [Ones] using hc
  have hu' : (Ones u).card = 4 := by simpa [Ones] using hu
  have hv' : (Ones v).card = 4 := by simpa [Ones] using hv
  have hmom := active_count_and_moments L hL hO r c u v heq hr' hc' hu' hv'
  have hS : (activeSet L r c u v).card = 4 := hmom.1
  have hshape := shape_dichotomy L r c u v hS
  have hfiber_eq : ∀ w : Fin 10,
      fiberCount L r c u v w =
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
            L 2 p.1 p.2 = w).card := by
    intro w
    rfl
  have hmax' : ∀ w : Fin 10, fiberCount L r c u v w ≤ 2 := by
    intro w
    rw [hfiber_eq w]
    exact hmax w
  have hex' : ∃ w : Fin 10, fiberCount L r c u v w = 2 := by
    rcases hex with ⟨w, hw⟩
    exact ⟨w, by rw [hfiber_eq w]; exact hw⟩
  rcases hshape with h4 | h31 | h22 | h211 | h1111
  · rcases h4 with ⟨w, hw⟩
    have := hmax' w
    omega
  · rcases h31 with ⟨a, b, _, ha, _, _⟩
    have := hmax' a
    omega
  · exact hH1 L hL hO r c u v heq hr' hc' hu' hv' h22
  · exact hH2 L hL hO r c u v heq hr' hc' hu' hv' h211
  · rcases h1111 with ⟨hle, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hex' with ⟨w, hw⟩
    have := hle w
    omega

end OMA.R_oeis_a001438_R1_H2_R1_H1_R1_H3_R1
