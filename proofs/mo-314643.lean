/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit 8a6bc157d7fefdb0dc3c240b9a925c24cb18f373).
Proof from @apullin (PR #185886, commit 650384d5f7f3ed3320ba1fcc8ee0438594963892).
Source: https://github.com/apullin/open-math-agents/blob/650384d5f7f3ed3320ba1fcc8ee0438594963892/proofs/mo-314643.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_314643

-- Problem: mo-314643
-- Credit: @apullin
-- For the quantifier elimination strategy, see Françoise Point,
-- On the Expansion (N,+,2^x) of Presburger Arithmetic, Theorem 3.1.
-- Here the factorial scale makes the ratio of adjacent scales unbounded.

namespace Mo314643Pool

open Function

/-- Disjoint infinite chains obtained by using a pairing injection twice. -/
def chain (f : ℕ × ℕ → ℕ) (v : (ℕ × ℕ) × ℕ) : ℕ := f (f v.1, v.2)

theorem chain_injective {f : ℕ × ℕ → ℕ} (hf : Injective f) : Injective (chain f) := by
  intro ⟨a, k⟩ ⟨b, l⟩ h
  obtain ⟨hab, hkl⟩ := Prod.mk.inj (hf h)
  exact Prod.ext (hf hab) hkl

/-- Shift each occupied chain one step, and leave everything else fixed. -/
noncomputable def shift (f : ℕ × ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ v, chain f v = n then
    chain f ((Classical.choose h).1, (Classical.choose h).2 + 1) else n

theorem shift_chain {f : ℕ × ℕ → ℕ} (hf : Injective f) (v : ℕ × ℕ) (k : ℕ) :
    shift f (chain f (v, k)) = chain f (v, k + 1) := by
  classical
  have h : ∃ w, chain f w = chain f (v, k) := ⟨(v, k), rfl⟩
  have e := chain_injective hf (Classical.choose_spec h)
  simp only [shift, dif_pos h, e]

theorem shift_fixed {f : ℕ × ℕ → ℕ} {n : ℕ} (hn : ¬ ∃ v, chain f v = n) :
    shift f n = n := by
  classical
  simp [shift, hn]

theorem shift_injective {f : ℕ × ℕ → ℕ} (hf : Injective f) : Injective (shift f) := by
  intro m n h
  by_cases hm : ∃ v, chain f v = m
  · obtain ⟨⟨v, k⟩, rfl⟩ := hm
    rw [shift_chain hf] at h
    by_cases hn : ∃ v, chain f v = n
    · obtain ⟨⟨w, l⟩, rfl⟩ := hn
      rw [shift_chain hf] at h
      obtain ⟨he, hk⟩ := Prod.mk.inj (chain_injective hf h)
      obtain rfl : k = l := by omega
      rw [he]
    · rw [shift_fixed hn] at h
      exact (hn ⟨_, h⟩).elim
  · rw [shift_fixed hm] at h
    by_cases hn : ∃ v, chain f v = n
    · obtain ⟨⟨w, l⟩, rfl⟩ := hn
      rw [shift_chain hf] at h
      exact (hm ⟨_, h.symm⟩).elim
    · simpa [shift_fixed hn] using h

theorem shift_ne_head {f : ℕ × ℕ → ℕ} (hf : Injective f) (v : ℕ × ℕ) (n : ℕ) :
    shift f n ≠ chain f (v, 0) := by
  intro h
  by_cases hn : ∃ w, chain f w = n
  · obtain ⟨⟨w, k⟩, rfl⟩ := hn
    rw [shift_chain hf] at h
    have e := congrArg Prod.snd (chain_injective hf h)
    simp at e
  · rw [shift_fixed hn] at h
    exact hn ⟨_, h.symm⟩

/-- The zeroth row enumerates the complement of the chain heads. -/
noncomputable def completeMap (f : ℕ × ℕ → ℕ) (v : ℕ × ℕ) : ℕ :=
  match v.1 with
  | 0 => shift f v.2
  | a + 1 => chain f ((a, v.2), 0)

theorem completeMap_bijective {f : ℕ × ℕ → ℕ} (hf : Injective f) :
    Bijective (completeMap f) := by
  constructor
  · rintro ⟨(_ | a), b⟩ ⟨(_ | c), d⟩ h
    · exact Prod.ext rfl (shift_injective hf h)
    · exact (shift_ne_head hf _ _ h).elim
    · exact (shift_ne_head hf _ _ h.symm).elim
    · have e : ((a, b), 0) = ((c, d), 0) := chain_injective hf h
      simpa using congrArg (fun v : (ℕ × ℕ) × ℕ => (v.1.1 + 1, v.1.2)) e
  · intro n
    by_cases hn : ∃ v, chain f v = n
    · obtain ⟨⟨⟨a, b⟩, (_ | k)⟩, rfl⟩ := hn
      · exact ⟨(a + 1, b), rfl⟩
      · exact ⟨(0, chain f ((a, b), k)), shift_chain hf (a, b) k⟩
    · exact ⟨(0, n), shift_fixed hn⟩

noncomputable def completePair (f : ℕ × ℕ → ℕ) (hf : Injective f) :
    (ℕ × ℕ) ≃ ℕ := Equiv.ofBijective (completeMap f) (completeMap_bijective hf)

/-- The graph of the bijection uses just the graph of the injection and successor. -/
theorem completePair_graph {f : ℕ × ℕ → ℕ} (hf : Injective f) (a b c : ℕ) :
    completePair f hf (a, b) = c ↔
      (a = 0 ∧ ((¬ ∃ v, chain f v = b) ∧ b = c ∨
        ∃ v k, chain f (v, k) = b ∧ chain f (v, k + 1) = c)) ∨
      ∃ a', a = a' + 1 ∧ chain f ((a', b), 0) = c := by
  change completeMap f (a, b) = c ↔ _
  cases a with
  | zero =>
    simp only [completeMap, true_and, Nat.zero_ne_add_one,
      false_and, exists_false, or_false]
    by_cases hb : ∃ v, chain f v = b
    · obtain ⟨⟨v, k⟩, rfl⟩ := hb
      rw [shift_chain hf]
      constructor
      · exact fun h => Or.inr ⟨v, k, rfl, h⟩
      · rintro (⟨hn, _⟩ | ⟨w, l, he, hc⟩)
        · exact (hn ⟨_, rfl⟩).elim
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (chain_injective hf he)
          exact hc
    · rw [shift_fixed hb]
      constructor
      · exact fun h => Or.inl ⟨hb, h⟩
      · rintro (⟨_, h⟩ | ⟨v, k, he, _⟩)
        · exact h
        · exact (hb ⟨(v, k), he⟩).elim
  | succ a => simp [completeMap]


open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-- Finite shattering formulation on the standard domain, for any language. -/
def NipOnNat (L : Language) [L.Structure ℕ] : Prop :=
  ∀ a b (φ : L.Formula (Fin a ⊕ Fin b)), ∃ k : ℕ,
    ¬ ∃ points : Fin k → Fin a → ℕ,
      ∀ s : Set (Fin k), ∃ y : Fin b → ℕ,
        ∀ i : Fin k, φ.Realize (Sum.elim (points i) y) ↔ i ∈ s

section DefinableReduct

variable {L K : Language} [L.Structure ℕ] [K.Structure ℕ]

private theorem realizeTerm_definable
    (hf : ∀ {n} (f : L.Functions n),
      (∅ : Set ℕ).DefinableFun K (Structure.funMap f))
    {α : Type} (t : L.Term α) : (∅ : Set ℕ).DefinableFun K t.realize := by
  induction t with
  | var i => exact K.definableFun_var i
  | func f ts h => exact (hf f).comp h

/-- A definable change of signature preserves definability of realizations. -/
theorem realizeFormula_definable
    (hf : ∀ {n} (f : L.Functions n),
      (∅ : Set ℕ).DefinableFun K (Structure.funMap f))
    (hr : ∀ {n} (r : L.Relations n),
      (∅ : Set ℕ).Definable K {v | Structure.RelMap r v})
    {α : Type} {n : ℕ} (φ : L.BoundedFormula α n) :
    (∅ : Set ℕ).Definable K {v : (α ⊕ Fin n) → ℕ |
      φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr)} := by
  induction φ with
  | falsum => exact Set.definable_empty
  | equal t u =>
    simpa only [BoundedFormula.Realize, Sum.elim_comp_inl_inr] using
      (realizeTerm_definable hf t).ofPred_eq (realizeTerm_definable hf u)
  | rel r ts =>
    simpa only [BoundedFormula.Realize, Sum.elim_comp_inl_inr, Set.preimage_ofPred_eq] using
      (hr r).preimage_map (fun i => realizeTerm_definable hf (ts i))
  | imp φ ψ hφ hψ =>
    convert hψ.union hφ.compl using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
      BoundedFormula.realize_imp]
    tauto
  | @all n φ ih =>
    let f : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Unit :=
      Sum.elim (Sum.inl ∘ Sum.inl)
        (Fin.lastCases (Sum.inr ()) (Sum.inl ∘ Sum.inr))
    have eq1 (v : (α ⊕ Fin n) → ℕ) (u : Unit → ℕ) :
        (Sum.elim v u ∘ f) ∘ Sum.inl = v ∘ Sum.inl := rfl
    have eq2 (v : (α ⊕ Fin n) → ℕ) (u : Unit → ℕ) :
        (Sum.elim v u ∘ f) ∘ Sum.inr = Fin.snoc (v ∘ Sum.inr) (u ()) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [f, Function.comp_def, Fin.snoc_last]
      · simp [f, Function.comp_def, Fin.snoc_castSucc]
    have h := (ih.preimage_comp f).forall_of_finite (β := Unit)
    convert h using 1
    ext v
    simp only [BoundedFormula.realize_all, Set.mem_ofPred_eq, Set.mem_preimage, eq1, eq2]
    constructor
    · exact fun H u => H (u ())
    · exact fun H a => H (fun _ => a)

/-- NIP descends to a signature whose operations and relations are definable. -/
theorem nipOfDefinableReduct
    (hf : ∀ {n} (f : L.Functions n),
      (∅ : Set ℕ).DefinableFun K (Structure.funMap f))
    (hr : ∀ {n} (r : L.Relations n),
      (∅ : Set ℕ).Definable K {v | Structure.RelMap r v})
    (hn : NipOnNat K) : NipOnNat L := by
  intro a b φ
  have hd := (realizeFormula_definable hf hr φ).preimage_comp
    (Sum.elim id Fin.elim0)
  obtain ⟨ψ, hψ⟩ := Set.empty_definable_iff.mp hd
  have h (v : (Fin a ⊕ Fin b) → ℕ) : φ.Realize v ↔ ψ.Realize v := by
    have hv := Set.ext_iff.mp hψ v
    change BoundedFormula.Realize φ v
      (v ∘ (Fin.elim0 : Fin 0 → Fin a ⊕ Fin b)) ↔ ψ.Realize v at hv
    have inst (u w : Fin 0 → ℕ) :
        BoundedFormula.Realize φ v u ↔ BoundedFormula.Realize φ v w := by
      rw [Subsingleton.elim u w]
    unfold Formula.Realize
    exact (inst _ _).trans hv
  obtain ⟨k, hk⟩ := hn a b ψ
  refine ⟨k, ?_⟩
  rintro ⟨pts, hpts⟩
  refine hk ⟨pts, fun s => ?_⟩
  obtain ⟨y, hy⟩ := hpts s
  exact ⟨y, fun i => (h _).symm.trans (hy i)⟩

end DefinableReduct

/-- For an additive term on a finite sample, one closest point approximates all
magnitudes within a factor of two. -/
theorem closestPoint_twoSided {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℤ) (b : ℤ) : ∃ j, ∀ i,
      let d := (a i - b).natAbs
      let m := max (a i - a j).natAbs (a j - b).natAbs
      d ≤ 2 * m ∧ m ≤ 2 * d := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => (a i - b).natAbs) Finset.univ_nonempty
  refine ⟨j, fun i => ?_⟩
  dsimp
  have hj' := hj i (Finset.mem_univ i)
  have hsum := Int.natAbs_add_le (a i - a j) (a j - b)
  have hsub := Int.natAbs_sub_le (a i - b) (a j - b)
  rw [show a i - a j + (a j - b) = a i - b by ring] at hsum
  rw [show a i - b - (a j - b) = a i - a j by ring] at hsub
  constructor
  · have := le_max_left (a i - a j).natAbs (a j - b).natAbs
    have := le_max_right (a i - a j).natAbs (a j - b).natAbs
    omega
  · exact max_le (by omega) (by omega)

/-- A floor cut for a doubling sequence is piecewise one of two separated terms
plus a bounded offset. The result applies to `Nat.log 2`. -/
theorem cut_near_sampleAnchor {ι : Type*} [Fintype ι] [Nonempty ι]
    (cut : ℕ → ℕ) (hm : Monotone cut) (h₂ : ∀ n, cut (2 * n) ≤ cut n + 1)
    (a : ι → ℤ) (b : ℤ) : ∃ j, ∀ i, ∃ r : Fin 3,
      cut (a i - b).natAbs + 1 =
        max (cut (a i - a j).natAbs) (cut (a j - b).natAbs) + r.val := by
  obtain ⟨j, hj⟩ := closestPoint_twoSided a b
  refine ⟨j, fun i => ?_⟩
  obtain ⟨hl, hr⟩ := hj i
  have hleft := (hm hl).trans (h₂ _)
  have hright := (hm hr).trans (h₂ _)
  rw [hm.map_max] at hleft hright
  refine ⟨⟨cut (a i - b).natAbs + 1 -
    max (cut (a i - a j).natAbs) (cut (a j - b).natAbs), by omega⟩, ?_⟩
  dsimp
  omega

/-- A faster alternative to base two exponentiation; the large gap between
successive values simplifies leading term estimates. -/
def fast (n : ℕ) : ℕ := (n+1).factorial

theorem fast_pos (n : ℕ) : 0 < fast n := Nat.factorial_pos _
theorem lt_fast (n : ℕ) : n < fast n := by
  have := Nat.self_le_factorial (n+1)
  exact lt_of_lt_of_le (Nat.lt_succ_self n) this

theorem fast_succ (n : ℕ) : fast (n+1) = (n+2) * fast n := Nat.factorial_succ _

theorem fast_strictMono : StrictMono fast := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [fast_succ, show fast n = 1 * fast n by simp, one_mul]
  exact lt_mul_of_one_lt_left (by exact_mod_cast fast_pos n) (by omega)

/-- Lower cut of the factorial scale, with value zero below its first point. -/
def fastCut (r : ℕ) : ℕ := Nat.findGreatest (fun n => fast n ≤ r) r

theorem fastCut_mono : Monotone fastCut := by
  intro m n h
  exact Nat.findGreatest_mono (fun _ q => q.trans h) h

theorem le_fastCut_iff {n r : ℕ} (hr : r ≠ 0) : n ≤ fastCut r ↔ fast n ≤ r := by
  constructor
  · intro hn
    refine (fast_strictMono.monotone hn).trans ?_
    exact Nat.findGreatest_spec (P := fun z => fast z ≤ r) (m := 0)
      (Nat.zero_le _) (by simp [fast]; omega)
  · intro h
    exact Nat.le_findGreatest ((lt_fast _).le.trans h) h

theorem lt_fast_of_fastCut_lt {n r : ℕ} (h : fastCut r < n) : r < fast n := by
  by_cases hr : r = 0
  · simpa [hr] using fast_pos n
  · exact lt_of_not_ge (fun hn => (not_le_of_gt h) ((le_fastCut_iff hr).mpr hn))

theorem fastCut_double (r : ℕ) : fastCut (2*r) ≤ fastCut r + 1 := by
  by_cases hr : r = 0
  · simp [hr, fastCut]
  have h := lt_fast_of_fastCut_lt (r := r) (n := fastCut r + 1) (by omega)
  have hh : 2 * r < fast (fastCut r + 1 + 1) := by
    rw [fast_succ]
    exact (Nat.mul_lt_mul_of_pos_left h (by decide)).trans_le
      (Nat.mul_le_mul_right _ (by omega))
  apply le_of_not_gt
  intro hc
  apply hh.not_ge
  exact (le_fastCut_iff (by omega)).mp (by omega)

theorem fastCut_near_sampleAnchor {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℤ) (b : ℤ) : ∃ j, ∀ i, ∃ r : Fin 3,
      fastCut (a i - b).natAbs + 1 =
        max (fastCut (a i - a j).natAbs) (fastCut (a j - b).natAbs) + r.val :=
  cut_near_sampleAnchor _ fastCut_mono fastCut_double a b

/-- Below the two boundary indices of the cutoff, the constant term controls
the sign of an affine factorial expression. Above them, the leading
factorial coefficient controls the sign. -/
theorem fast_sign_off_boundary (n C : ℕ) (a r t : ℤ) (ha : a ≠ 0)
    (hn : C + a.natAbs + 2 ≤ n) (hr : |r| ≤ (C : ℤ) * (n.factorial : ℤ)) :
    (n < fastCut t.natAbs → (a * (fast n : ℤ) + r + t ≤ 0 ↔ t ≤ 0)) ∧
    (fastCut t.natAbs + 1 < n → (a * (fast n : ℤ) + r + t ≤ 0 ↔ a ≤ 0)) := by
  have Fpos : (0 : ℤ) < fast n := by exact_mod_cast fast_pos n
  have ppos : (0 : ℤ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have fp : (fast n : ℤ) = (n + 1) * (n.factorial : ℤ) := by
    simp [fast, Nat.factorial_succ]
  have hC : (C : ℤ) ≤ n := by omega
  have aC : |a| + C < (n : ℤ) + 2 := by rw [Int.abs_eq_natAbs]; omega
  constructor
  · intro ht
    have htnz : t.natAbs ≠ 0 := by
      intro hz
      simp [hz, fastCut] at ht
    have hbound : (fast (n+1) : ℤ) ≤ |t| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_fastCut_iff htnz).mp ht
    have hbig : |a * (fast n : ℤ) + r| < (fast (n+1) : ℤ) := by
      calc
        _ ≤ |a * (fast n : ℤ)| + |r| := abs_add_le ..
        _ ≤ |a| * (fast n : ℤ) + (C : ℤ) * (n.factorial : ℤ) := by
          simpa [abs_mul, abs_of_pos Fpos] using add_le_add_left hr |a * (fast n : ℤ)|
        _ ≤ (|a| + C) * (fast n : ℤ) := by
          rw [add_mul]
          gcongr
          exact_mod_cast Nat.factorial_le (Nat.le_succ n)
        _ < _ := by
          rw [fast_succ, Nat.cast_mul, Nat.cast_add]
          exact mul_lt_mul_of_pos_right (by simpa using aC) Fpos
    have h := (abs_lt.mp (hbig.trans_le hbound))
    rcases le_total t 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at h
      omega
    · rw [abs_of_nonneg hpos] at h
      omega
  · intro ht
    have hpred : fast (n-1) = n.factorial := by
      unfold fast
      congr 1
      omega
    have hT : |t| < (n.factorial : ℤ) := by
      rw [Int.abs_eq_natAbs, ← hpred]
      exact_mod_cast lt_fast_of_fastCut_lt (show fastCut t.natAbs < n - 1 by omega)
    have hbig : |r + t| < (fast n : ℤ) := by
      calc
        _ ≤ |r| + |t| := abs_add_le ..
        _ < (C : ℤ) * (n.factorial : ℤ) + (n.factorial : ℤ) := add_lt_add_of_le_of_lt hr hT
        _ ≤ _ := by
          rw [fp, ← add_one_mul]
          exact mul_le_mul_of_nonneg_right (by omega) ppos.le
    have h := abs_lt.mp hbig
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hh := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) Fpos.le
      rw [neg_one_mul] at hh
      omega
    · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) Fpos.le
      rw [one_mul] at hh
      omega


def lowerCoeff {ι : Type*} (a : ι → ℤ) : Option ι → ℤ
  | none => 1
  | some i => -a i
def lowerConst {ι : Type*} (b : ι → ℤ) : Option ι → ℤ
  | none => 0
  | some i => b i

/-- A conjunction of linear inequalities and fixed modulus tests admits a
finite candidate witness list. At a minimum witness, stepping back by a
common period violates either nonnegativity or a lower bound. -/
theorem linear_exists_via_lower_bound {ι κ : Type*}
    (a b : ι → ℤ) (d e f : κ → ℤ) (M : ℕ) (hM : 0 < M)
    (hd : ∀ j, d j ∣ (M : ℤ)) :
    (∃ x : ℕ, (∀ i, a i * (x : ℤ) + b i ≤ 0) ∧
      (∀ j, d j ∣ e j * (x : ℤ) + f j)) ↔
    ∃ i : Option ι, 0 < lowerCoeff a i ∧
      ∃ r : Fin ((lowerCoeff a i).natAbs * M),
        let t := lowerConst b i + (r.val : ℤ)
        0 ≤ t ∧ lowerCoeff a i ∣ t ∧
        (∀ k, a k * t + lowerCoeff a i * b k ≤ 0) ∧
        (∀ j, lowerCoeff a i * d j ∣ e j * t + lowerCoeff a i * f j) := by
  classical
  constructor
  · intro h
    let x := Nat.find h
    obtain ⟨hx, hxmod⟩ := Nat.find_spec h
    change ∀ i, a i * (x : ℤ) + b i ≤ 0 at hx
    change ∀ j, d j ∣ e j * (x : ℤ) + f j at hxmod
    have hit : ∃ i : Option ι, 0 < lowerCoeff a i ∧
        0 ≤ lowerCoeff a i * (x : ℤ) - lowerConst b i ∧
        lowerCoeff a i * (x : ℤ) - lowerConst b i < lowerCoeff a i * (M : ℤ) := by
      by_cases hsmall : x < M
      · exact ⟨none, by simp [lowerCoeff], by simp [lowerCoeff, lowerConst],
          by simpa [lowerCoeff, lowerConst] using hsmall⟩
      have hxb : x - M < x := by omega
      have hxBM : (↑(x - M) : ℤ) = (x : ℤ) - (M : ℤ) := by omega
      have hbmod (j) : d j ∣ e j * (↑(x - M) : ℤ) + f j := by
        rw [hxBM, mul_sub, sub_add_eq_add_sub]
        exact dvd_sub (hxmod j) (dvd_mul_of_dvd_right (hd j) _)
      have hfail : ∃ i, 0 < a i * ((x : ℤ) - (M : ℤ)) + b i := by
        by_contra! hh
        exact Nat.find_min h hxb ⟨fun i => by simpa [hxBM] using hh i, hbmod⟩
      obtain ⟨i, hf⟩ := hfail
      have hv := hx i
      rw [mul_sub] at hf
      have ha : a i < 0 := by
        by_contra! ha
        have hg := mul_nonneg ha (show (0 : ℤ) ≤ M by positivity)
        omega
      refine ⟨some i, by simp [lowerCoeff, ha], ?_, ?_⟩ <;>
        simp only [lowerCoeff, lowerConst, neg_mul] <;> omega
    obtain ⟨i, hi, h0, h1⟩ := hit
    let D := lowerCoeff a i
    let r := D * (x : ℤ) - lowerConst b i
    change 0 < D at hi
    change 0 ≤ r at h0
    change r < D * (M : ℤ) at h1
    have hr : r.toNat < D.natAbs * M := by
      zify
      rw [Int.toNat_of_nonneg h0, abs_of_pos hi]
      exact h1
    have et : lowerConst b i + (r.toNat : ℤ) = D * (x : ℤ) := by
      rw [Int.toNat_of_nonneg h0]
      dsimp [r]
      omega
    refine ⟨i, hi, ⟨r.toNat, hr⟩, ?_⟩
    dsimp only
    rw [et]
    refine ⟨mul_nonneg hi.le (by positivity), dvd_mul_right _ _, ?_, ?_⟩
    · intro k
      rw [show a k * (D * (x : ℤ)) + D * b k = D * (a k * (x : ℤ) + b k) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hi.le (hx k)
    · intro j
      rw [show e j * (D * (x : ℤ)) + D * f j = D * (e j * (x : ℤ) + f j) by ring]
      exact mul_dvd_mul_left _ (hxmod j)
  · rintro ⟨i, hi, r, ht, ⟨z, hz⟩, hs, hm⟩
    let D := lowerCoeff a i
    let t := lowerConst b i + (r.val : ℤ)
    change 0 < D at hi
    change 0 ≤ t at ht
    change t = D * z at hz
    have hz0 : 0 ≤ z := by
      by_contra! h
      exact (mul_neg_of_pos_of_neg hi h).not_ge (hz ▸ ht)
    refine ⟨z.toNat, ?_, ?_⟩
    · intro k
      have hu := hs k
      change a k * t + D * b k ≤ 0 at hu
      rw [hz, show a k * (D * z) + D * b k = (a k * z + b k) * D by ring] at hu
      simpa [Int.toNat_of_nonneg hz0] using nonpos_of_mul_nonpos_left hu hi
    · intro j
      have hv := hm j
      change D * d j ∣ e j * t + D * f j at hv
      rw [hz, show e j * (D * z) + D * f j = D * (e j * z + f j) by ring] at hv
      rw [Int.toNat_of_nonneg hz0]
      obtain ⟨l, hl⟩ := hv
      exact ⟨l, mul_left_cancel₀ hi.ne' (by simpa [mul_assoc] using hl)⟩


open scoped BigOperators

/-- One row of an affine factorial system, separating the distinguished
coordinate from the remaining coordinates. -/
structure FastRow (ι : Type*) where
  leading : ℤ
  linear : ℤ
  factCoeff : ι → ℤ
  linCoeff : ι → ℤ

namespace FastRow

variable {ι : Type*} [Fintype ι]

def tail (a : FastRow ι) (w : ι → ℕ) : ℤ :=
  ∑ i, (a.factCoeff i * (fast (w i) : ℤ) + a.linCoeff i * (w i : ℤ))

def eval (a : FastRow ι) (w : ι → ℕ) (t : ℤ) (x : ℕ) : ℤ :=
  a.leading * (fast x : ℤ) + (a.linear * (x : ℤ) + a.tail w) + t

def bound (a : FastRow ι) : ℕ := a.linear.natAbs + ∑ i,
  ((a.factCoeff i).natAbs + (a.linCoeff i).natAbs)

theorem remainder_le (a : FastRow ι) (w : ι → ℕ) (x : ℕ) (hw : ∀ i, w i < x) :
    |a.linear * (x : ℤ) + a.tail w| ≤ (a.bound : ℤ) * (x.factorial : ℤ) := by
  have hF (i : ι) : (fast (w i) : ℤ) ≤ x.factorial := by
    exact_mod_cast Nat.factorial_le (hw i)
  have hX : (x : ℤ) ≤ x.factorial := by exact_mod_cast Nat.self_le_factorial x
  have hW (i : ι) : (w i : ℤ) ≤ x.factorial := (by exact_mod_cast (hw i).le : (w i : ℤ) ≤ x).trans hX
  have hb (i : ι) : |a.factCoeff i * (fast (w i) : ℤ) + a.linCoeff i * (w i : ℤ)| ≤
      (|a.factCoeff i| + |a.linCoeff i|) * (x.factorial : ℤ) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (fast (w i) : ℤ)),
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (w i : ℤ)), add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hF i) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hW i) (abs_nonneg _))
  have hh : |a.tail w| ≤ (∑ i, (|a.factCoeff i| + |a.linCoeff i|)) * (x.factorial : ℤ) := by
    unfold tail
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => hb i))
  refine (abs_add_le ..).trans ?_
  rw [bound, Nat.cast_add, Nat.cast_sum, add_mul, ← Int.abs_eq_natAbs,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ x)]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left hX (abs_nonneg _)) hh

theorem eval_le_between (a : FastRow ι) (w : ι → ℕ) (t : ℤ) (x : ℕ)
    (hw : ∀ i, w i < x) (hb : a.bound + a.leading.natAbs + 2 ≤ x)
    (hn : a.leading ≠ 0) :
    (x < fastCut t.natAbs → (a.eval w t x ≤ 0 ↔ t ≤ 0)) ∧
      (fastCut t.natAbs+1 < x → (a.eval w t x ≤ 0 ↔ a.leading ≤ 0)) :=
  fast_sign_off_boundary x a.bound a.leading _ t hn hb (a.remainder_le w x hw)

theorem dvd_eval_iff (a : FastRow ι) (w : ι → ℕ) (t : ℤ) (x m : ℕ)
    (hm : 0 < m) (hx : m ≤ x+1) :
    ((m : ℤ) ∣ a.eval w t x) ↔ (m : ℤ) ∣ a.linear * (x : ℤ) + a.tail w + t := by
  have hf : (m : ℤ) ∣ (fast x : ℤ) := by exact_mod_cast Nat.dvd_factorial hm hx
  have ha : (m : ℤ) ∣ a.leading * (fast x : ℤ) := dvd_mul_of_dvd_right hf _
  rw [eval, add_assoc]
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using dvd_sub h ha
  · exact dvd_add ha

end FastRow

/-- The exceptional choices for a largest coordinate are a finite initial
segment, one of the existing coordinates, or one of the two cut boundaries
of an inequality. All other branches are linear in that coordinate. -/
theorem mixed_largest_step {ι I J : Type*} [Fintype ι]
    (A : I → FastRow ι) (B : J → FastRow ι) (m : J → ℕ)
    (w : ι → ℕ) (t : I → ℤ) (s : J → ℤ) (N : ℕ)
    (hN : ∀ i, (A i).bound + (A i).leading.natAbs + 2 ≤ N)
    (hm : ∀ j, 0 < m j ∧ m j ≤ N + 1) :
    let admissible := fun x : ℕ => (∀ i, w i ≤ x) ∧
      (∀ i, (A i).eval w (t i) x ≤ 0) ∧ (∀ j, (m j : ℤ) ∣ (B j).eval w (s j) x)
    (∃ x, admissible x) ↔
      (∃ x < N, admissible x) ∨ (∃ i, admissible (w i)) ∨
      (∃ i, admissible (fastCut (t i).natAbs) ∨ admissible (fastCut (t i).natAbs+1)) ∨
      ∃ x ≥ N, (∀ i, w i < x) ∧
      (∀ i, if (A i).leading = 0 then (A i).linear * (x : ℤ) + (A i).tail w + t i ≤ 0
        else (x < fastCut (t i).natAbs ∧ t i ≤ 0) ∨
          (fastCut (t i).natAbs+1 < x ∧ (A i).leading ≤ 0)) ∧
      (∀ j, (m j : ℤ) ∣ (B j).linear * (x : ℤ) + (B j).tail w + s j) := by
  classical
  dsimp only
  constructor
  · rintro ⟨x, hw, hI, hJ⟩
    by_cases hx : x < N
    · exact Or.inl ⟨x, hx, hw, hI, hJ⟩
    refine Or.inr ?_
    by_cases he : ∃ i, x = w i
    · obtain ⟨i, rfl⟩ := he
      exact Or.inl ⟨i, hw, hI, hJ⟩
    refine Or.inr ?_
    by_cases ht : ∃ i, x = fastCut (t i).natAbs ∨ x = fastCut (t i).natAbs + 1
    · obtain ⟨i, hi | hi⟩ := ht
      · exact Or.inl ⟨i, Or.inl (hi ▸ ⟨hw, hI, hJ⟩)⟩
      · exact Or.inl ⟨i, Or.inr (hi ▸ ⟨hw, hI, hJ⟩)⟩
    have hlt (i) : w i < x := lt_of_le_of_ne (hw i) (fun h => he ⟨i, h.symm⟩)
    refine Or.inr ⟨x, by omega, hlt, ?_, ?_⟩
    · intro i
      split_ifs with hzero
      · simpa [FastRow.eval, hzero] using hI i
      have hb := (A i).eval_le_between w (t i) x hlt ((hN i).trans (by omega)) hzero
      have hh : x ≠ fastCut (t i).natAbs ∧ x ≠ fastCut (t i).natAbs + 1 :=
        not_or.mp (fun h => ht ⟨i, h⟩)
      by_cases hi : x < fastCut (t i).natAbs
      · exact Or.inl ⟨hi, (hb.1 hi).mp (hI i)⟩
      · have hj : fastCut (t i).natAbs + 1 < x := by omega
        exact Or.inr ⟨hj, (hb.2 hj).mp (hI i)⟩
    · exact fun j => ((B j).dvd_eval_iff w (s j) x (m j) (hm j).1 (by have := (hm j).2; omega)).mp (hJ j)
  · rintro (⟨x, _, hx⟩ | ⟨i, hi⟩ | ⟨i, hi | hi⟩ | ⟨x, hx, hw, hI, hJ⟩)
    · exact ⟨x, hx⟩
    · exact ⟨w i, hi⟩
    · exact ⟨_, hi⟩
    · exact ⟨_, hi⟩
    · refine ⟨x, fun i => (hw i).le, ?_, ?_⟩
      · intro i
        have hi := hI i
        split_ifs at hi with hzero
        · simpa [FastRow.eval, hzero] using hi
        have hb := (A i).eval_le_between w (t i) x hw ((hN i).trans hx) hzero
        rcases hi with ⟨h, hn⟩ | ⟨h, hn⟩
        · exact (hb.1 h).mpr hn
        · exact (hb.2 h).mpr hn
      · exact fun j => ((B j).dvd_eval_iff w (s j) x (m j) (hm j).1 (by have := (hm j).2; omega)).mpr (hJ j)


/-- A cut in a finite list is determined by one of its largest included
entries, with an extra code for the empty cut. -/
def thresholdPattern {ι : Type*} (a : ι → ℤ) (c : Option ι) (i : ι) : Prop :=
  match c with
  | none => False
  | some j => a i ≤ a j

theorem thresholdPattern_complete {ι : Type*} [Fintype ι] (a : ι → ℤ) (b : ℤ) :
    ∃ c, ∀ i, thresholdPattern a c i ↔ a i ≤ b := by
  classical
  let s := Finset.univ.filter (fun i => a i ≤ b)
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s a hs
    have hJ : a j ≤ b := (Finset.mem_filter.mp hj).2
    exact ⟨some j, fun i => ⟨fun h => h.trans hJ,
      fun h => hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
  · refine ⟨none, fun i => ⟨False.elim, fun h => ?_⟩⟩
    exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- Polynomially many tables; a table has a fixed number of pieces, and each
piece can be translated by an arbitrary integer depending on the parameter. -/
def TableBound {X Y : Type*} (f : X → Y → ℤ) : Prop :=
  ∃ (c d : ℕ) (τ : Type) (_ : Fintype τ), ∀ n (pts : Fin n → X),
    ∃ (W : Type) (_ : Fintype W), Fintype.card W ≤ c * (n+1)^d ∧
    ∃ (u : W → Fin n → ℤ) (g : W → Fin n → τ),
      ∀ y, ∃ (w : W) (b : τ → ℤ), ∀ i, f (pts i) y = u w i + b (g w i)

theorem TableBound.left {X Y : Type*} (f : X → ℤ) : TableBound fun x (_ : Y) => f x := by
  refine ⟨1, 0, Unit, inferInstance, fun n pts => ?_⟩
  exact ⟨Unit, inferInstance, by simp, fun _ i => f (pts i), fun _ _ => (),
    fun _ => ⟨(), fun _ => 0, fun i => (add_zero _).symm⟩⟩

theorem TableBound.right {X Y : Type*} (f : Y → ℤ) : TableBound fun (_ : X) y => f y := by
  refine ⟨1, 0, Unit, inferInstance, fun _ _ => ?_⟩
  exact ⟨Unit, inferInstance, by simp, fun _ _ => 0, fun _ _ => (),
    fun y => ⟨(), fun _ => f y, fun _ => (zero_add _).symm⟩⟩

theorem TableBound.add {X Y : Type*} {f g : X → Y → ℤ} (hf : TableBound f) (hg : TableBound g) :
    TableBound fun x y => f x y + g x y := by
  obtain ⟨c, d, τ, _, hf⟩ := hf
  obtain ⟨C, D, σ, _, hg⟩ := hg
  refine ⟨c*C, d+D, τ × σ, inferInstance, fun n pts => ?_⟩
  obtain ⟨U, _, hu, u, e, hp⟩ := hf n pts
  obtain ⟨V, _, hv, v, j, hq⟩ := hg n pts
  refine ⟨U × V, inferInstance, ?_, fun w i => u w.1 i + v w.2 i,
    fun w i => (e w.1 i, j w.2 i), fun y => ?_⟩
  · rw [Fintype.card_prod, pow_add, show c * C * ((n+1)^d * (n+1)^D) =
      c * (n+1)^d * (C * (n+1)^D) by ring]
    exact Nat.mul_le_mul hu hv
  obtain ⟨p, b, hp⟩ := hp y
  obtain ⟨q, B, hq⟩ := hq y
  refine ⟨(p,q), fun x => b x.1 + B x.2, fun i => ?_⟩
  change f (pts i) y + g (pts i) y = u p i + v q i + (b (e p i) + B (j q i))
  rw [hp i, hq i]
  ring

theorem TableBound.smul {X Y : Type*} {f : X → Y → ℤ} (hf : TableBound f) (k : ℤ) :
    TableBound fun x y => k * f x y := by
  obtain ⟨c, d, τ, _, hf⟩ := hf
  refine ⟨c, d, τ, inferInstance, fun n pts => ?_⟩
  obtain ⟨W, _, hw, u, e, hp⟩ := hf n pts
  refine ⟨W, inferInstance, hw, fun w i => k * u w i, e, fun y => ?_⟩
  obtain ⟨w, b, h⟩ := hp y
  refine ⟨w, fun q => k * b q, fun i => ?_⟩
  change k * f (pts i) y = k * u w i + k * b (e w i)
  rw [h i, mul_add]

/-- Predicate traces described by polynomially many tables with no remaining
parameters. -/
def TraceBound {X Y : Type*} (r : X → Y → Prop) : Prop :=
  ∃ c d : ℕ, ∀ n (pts : Fin n → X),
    ∃ (W : Type) (_ : Fintype W), Fintype.card W ≤ c * (n+1)^d ∧
    ∃ v : W → Fin n → Prop, ∀ y, ∃ w, ∀ i, r (pts i) y ↔ v w i

theorem TraceBound.not {X Y : Type*} {r : X → Y → Prop} (hr : TraceBound r) :
    TraceBound fun x y => ¬ r x y := by
  obtain ⟨c, d, hr⟩ := hr
  refine ⟨c, d, fun n pts => ?_⟩
  obtain ⟨W, _, hw, v, hv⟩ := hr n pts
  refine ⟨W, inferInstance, hw, fun w i => ¬ v w i, fun y => ?_⟩
  obtain ⟨w, h⟩ := hv y
  exact ⟨w, fun i => (h i).not⟩

theorem TraceBound.and {X Y : Type*} {r s : X → Y → Prop}
    (hr : TraceBound r) (hs : TraceBound s) : TraceBound fun x y => r x y ∧ s x y := by
  obtain ⟨c, d, hr⟩ := hr
  obtain ⟨C, D, hs⟩ := hs
  refine ⟨c*C, d+D, fun n pts => ?_⟩
  obtain ⟨U, _, hu, u, hpu⟩ := hr n pts
  obtain ⟨V, _, hv, v, hpv⟩ := hs n pts
  refine ⟨U × V, inferInstance, ?_, fun w i => u w.1 i ∧ v w.2 i, fun y => ?_⟩
  · rw [Fintype.card_prod, pow_add, show c * C * ((n+1)^d * (n+1)^D) =
      c * (n+1)^d * (C * (n+1)^D) by ring]
    exact Nat.mul_le_mul hu hv
  obtain ⟨p, hp⟩ := hpu y
  obtain ⟨q, hq⟩ := hpv y
  exact ⟨(p, q), fun i => (hp i).and (hq i)⟩

theorem TableBound.nonpos {X Y : Type*} {f : X → Y → ℤ} (hf : TableBound f) :
    TraceBound fun x y => f x y ≤ 0 := by
  classical
  obtain ⟨c, d, τ, _, hf⟩ := hf
  refine ⟨c, d + Fintype.card τ, fun n pts => ?_⟩
  obtain ⟨W, _, hw, u, g, h⟩ := hf n pts
  refine ⟨W × (τ → Option (Fin n)), inferInstance, ?_,
    fun w i => thresholdPattern (u w.1) (w.2 (g w.1 i)) i, fun y => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, pow_add]
    exact (Nat.mul_le_mul_right _ hw).trans_eq (mul_assoc _ _ _)
  obtain ⟨w, b, hb⟩ := h y
  choose j hj using fun t : τ => thresholdPattern_complete (u w) (-b t)
  refine ⟨(w, j), fun i => ?_⟩
  change f (pts i) y ≤ 0 ↔ thresholdPattern (u w) (j (g w i)) i
  rw [hb i, hj]
  omega

theorem TableBound.dvd {X Y : Type*} {f : X → Y → ℤ} (hf : TableBound f)
    (m : ℕ) (hm : 0 < m) : TraceBound fun x y => (m : ℤ) ∣ f x y := by
  classical
  obtain ⟨c, d, τ, _, hf⟩ := hf
  refine ⟨c*m^Fintype.card τ, d, fun n pts => ?_⟩
  obtain ⟨W, _, hw, u, g, h⟩ := hf n pts
  refine ⟨W × (τ → Fin m), inferInstance, ?_,
    fun w i => (m : ℤ) ∣ u w.1 i + ((w.2 (g w.1 i)).val : ℤ), fun y => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hw).trans_eq (by ring)
  obtain ⟨w, b, hb⟩ := h y
  let c (t : τ) : Fin m := ⟨(b t % (m : ℤ)).toNat, by
    have e := Int.emod_lt_of_pos (b t) (show (0 : ℤ) < m by exact_mod_cast hm)
    omega⟩
  refine ⟨(w, c), fun i => ?_⟩
  change ((m : ℤ) ∣ f (pts i) y) ↔ (m : ℤ) ∣ u w i + ((c (g w i)).val : ℤ)
  rw [hb i]
  have he : ((c (g w i)).val : ℤ) = b (g w i) % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [he, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
    Int.add_emod (u w i) (b (g w i)), Int.add_emod (u w i) (b (g w i) % (m : ℤ)),
    Int.emod_emod]


private abbrev CutCandidate := Bool × Fin 3
private abbrev CutTest := CutCandidate × Bool × Bool

private def nearCut (r : ℕ) (k : Fin 3) : ℕ := fastCut r + k.val - 1
private def cutEdge (z : ℕ) (upper : Bool) : ℤ :=
  if upper then fast (z + 1) else if z = 0 then 0 else fast z
private def cutValue (v : CutCandidate) (a p b : ℤ) : ℕ :=
  nearCut (if v.1 then (a - p).natAbs else (p + b).natAbs) v.2

private def cutTestVector {ι : Type*} (a : ι → ℤ) (p : ℤ) (t : CutTest) (i : ι) : ℤ :=
  if t.1.1 then
    let f := cutEdge (nearCut (a i - p).natAbs t.1.2) t.2.1
    if t.2.2 then f - a i else a i + f
  else if t.2.2 then -a i else a i

private def cutTestThreshold (p b : ℤ) (t : CutTest) : ℤ :=
  if t.1.1 then if t.2.2 then b else -b
  else
    let f := cutEdge (nearCut (p + b).natAbs t.1.2) t.2.1
    if t.2.2 then b - f else -f - b

private theorem cutTest_iff {ι : Type*} (a : ι → ℤ) (p b : ℤ) (v : CutCandidate)
    (i : ι) (u q : Bool) :
    cutTestVector a p (v,u,q) i ≤ cutTestThreshold p b (v,u,q) ↔
      if q then cutEdge (cutValue v (a i) p b) u ≤ a i + b
      else a i + b ≤ -cutEdge (cutValue v (a i) p b) u := by
  obtain ⟨s,k⟩ := v
  cases s <;> cases q <;> simp [cutTestVector, cutTestThreshold, cutValue] <;> omega

private theorem cutEdge_iff (z : ℤ) (n : ℕ) : fastCut z.natAbs = n ↔
    (cutEdge n false ≤ z ∨ z ≤ -cutEdge n false) ∧
      ¬ (cutEdge n true ≤ z ∨ z ≤ -cutEdge n true) := by
  have h (k : ℕ) : k ≤ fastCut z.natAbs ↔ k = 0 ∨ fast k ≤ z.natAbs := by
    by_cases hz : z.natAbs = 0
    · simp [hz, fastCut, (fast_pos k).not_ge]
    · rw [le_fastCut_iff hz]
      by_cases hk : k = 0
      · subst k
        simp [fast]
        omega
      · simp [hk]
  have abs_test (v : ℤ) : (v ≤ z ∨ z ≤ -v) ↔ v ≤ |z| := by
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz]; omega
    · rw [abs_of_nonneg hz]; omega
  simp only [abs_test]
  have low : n ≤ fastCut z.natAbs ↔ cutEdge n false ≤ |z| := by
    rw [h n]
    by_cases hn : n = 0
    · simp [cutEdge, hn]
    · rw [Int.abs_eq_natAbs]
      simp [cutEdge, hn, -Nat.cast_natAbs]
  have high : n + 1 ≤ fastCut z.natAbs ↔ cutEdge n true ≤ |z| := by
    rw [h (n + 1)]
    simp only [Nat.add_one_ne_zero, false_or, cutEdge, ↓reduceIte]
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Iff.rfl
  rw [← low, ← high]
  omega

private def testCut (mask : CutTest → Prop) (v : CutCandidate) : Prop :=
  (mask (v,false,true) ∨ mask (v,false,false)) ∧
    ¬ (mask (v,true,true) ∨ mask (v,true,false))

private noncomputable def chooseCut (mask : CutTest → Prop) : CutCandidate := by
  classical
  exact if h : ∃ v, testCut mask v then Classical.choose h else (false, 0)

private theorem chooseCut_spec (mask : CutTest → Prop) (h : ∃ v, testCut mask v) :
    testCut mask (chooseCut mask) := by
  classical
  simpa [chooseCut, h] using Classical.choose_spec h

/-- Applying an arbitrary function to a factorial cut preserves the polynomial
bound. For every piece, store one nearest sample point and the threshold
codes that determine which of six candidates is the exact cut. -/
theorem TableBound.post_fastCut {X Y : Type*} {f : X → Y → ℤ} (hf : TableBound f)
    (post : ℕ → ℤ) : TableBound fun x y => post (fastCut (f x y).natAbs) := by
  classical
  obtain ⟨c, d, τ, _, hf⟩ := hf
  let D := Fintype.card τ + Fintype.card τ * Fintype.card CutTest
  refine ⟨c, d + D, τ × CutCandidate, inferInstance, fun n pts => ?_⟩
  obtain ⟨W, _, hw, a, g, ha⟩ := hf n pts
  let Cards := W × (τ → Option (Fin n)) × (τ → CutTest → Option (Fin n))
  let piv (C : Cards) (t : τ) : ℤ := (C.2.1 t).elim 0 (a C.1)
  let cv (C : Cards) (i : Fin n) : CutCandidate :=
    let t := g C.1 i
    chooseCut (fun k => thresholdPattern (cutTestVector (a C.1) (piv C t) k) (C.2.2 t k) i)
  let table (C : Cards) (i : Fin n) : ℤ :=
    if (cv C i).1 then post (nearCut (a C.1 i - piv C (g C.1 i)).natAbs (cv C i).2) else 0
  refine ⟨Cards, inferInstance, ?_, table, fun C i => (g C.1 i, cv C i), fun y => ?_⟩
  · change Fintype.card (W × (τ → Option (Fin n)) × (τ → CutTest → Option (Fin n))) ≤
      c * (n+1)^(d+D)
    have hCT : Fintype.card (CutTest → Option (Fin n)) = (n+1)^Fintype.card CutTest := by
      simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun (β := CutTest → Option (Fin n)),
      hCT]
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      ← pow_mul, mul_comm (Fintype.card CutTest) (Fintype.card τ), ← pow_add]
    change Fintype.card W * (n+1)^D ≤ c * (n+1)^(d+D)
    rw [pow_add (n+1) d D, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨w, b, hb⟩ := ha y
  have hp (t : τ) : ∃ j : Option (Fin n), ∀ i, g w i = t →
      ∃ k : CutCandidate, fastCut (a w i + b t).natAbs =
        cutValue k (a w i) (j.elim 0 (a w)) (b t) := by
    let S := {i : Fin n // g w i = t}
    by_cases hs : Nonempty S
    · let : Nonempty S := hs
      obtain ⟨j, hj⟩ := fastCut_near_sampleAnchor (ι := S) (fun i => a w i.val) (-b t)
      refine ⟨some j.val, fun i hi => ?_⟩
      obtain ⟨r, hr⟩ := hj ⟨i,hi⟩
      change fastCut (a w i - -b t).natAbs + 1 =
        max (fastCut (a w i - a w j.val).natAbs) (fastCut (a w j.val - -b t).natAbs) + r.val at hr
      simp only [sub_neg_eq_add] at hr
      rcases le_total (fastCut (a w i - a w j.val).natAbs)
        (fastCut (a w j.val + b t).natAbs) with h | h
      · refine ⟨(false,r), ?_⟩
        simp only [cutValue, Bool.false_eq_true, ↓reduceIte, Option.elim_some, nearCut]
        rw [max_eq_right h] at hr
        omega
      · refine ⟨(true,r), ?_⟩
        simp only [cutValue, ↓reduceIte, Option.elim_some, nearCut]
        rw [max_eq_left h] at hr
        omega
    · exact ⟨none, fun i hi => (hs ⟨⟨i,hi⟩⟩).elim⟩
  choose j hj using hp
  choose v hv using fun t k => thresholdPattern_complete
    (cutTestVector (a w) ((j t).elim 0 (a w)) k) (cutTestThreshold ((j t).elim 0 (a w)) (b t) k)
  let C : Cards := (w, j, v)
  refine ⟨C, fun t => if t.2.1 then 0 else post (nearCut (piv C t.1 + b t.1).natAbs t.2.2), fun i => ?_⟩
  let t := g w i
  let mask : CutTest → Prop := fun k => thresholdPattern (cutTestVector (a w) (piv C t) k) (v t k) i
  have he (q : CutCandidate) : testCut mask q ↔
      fastCut (a w i + b t).natAbs = cutValue q (a w i) (piv C t) (b t) := by
    simp only [testCut, mask, piv, C, hv, cutTest_iff, Bool.false_eq_true, ↓reduceIte, cutEdge_iff]
  have hwit : ∃ q, testCut mask q := by
    obtain ⟨q, hq⟩ := hj t i rfl
    exact ⟨q, (he q).mpr hq⟩
  have hcv : cv C i = chooseCut mask := rfl
  have hval := (he _).mp (chooseCut_spec mask hwit)
  rw [← hcv] at hval
  change post (fastCut (f (pts i) y).natAbs) = table C i + _
  rw [hb i, hval]
  cases hside : (cv C i).1 <;> simp [table, cutValue, hside, C, t]

end Mo314643Pool

namespace Mo314643Pool

open Function
open scoped BigOperators

/-- Integer terms in the auxiliary language. A cut may be followed by a
fixed shift and by the factorial scale. -/
inductive CutTerm (α : Type) where
  | lit : ℤ → CutTerm α
  | var : α → CutTerm α
  | fac : α → CutTerm α
  | add : CutTerm α → CutTerm α → CutTerm α
  | smul : ℤ → CutTerm α → CutTerm α
  | cut : CutTerm α → ℕ → Bool → CutTerm α

@[simp] def CutTerm.eval {α : Type} (v : α → ℕ) : CutTerm α → ℤ
  | .lit z => z
  | .var i => v i
  | .fac i => fast (v i)
  | .add t s => t.eval v + s.eval v
  | .smul c t => c * t.eval v
  | .cut t d f => if f then (fast (fastCut (t.eval v).natAbs + d) : ℤ)
      else (fastCut (t.eval v).natAbs + d : ℕ)

def CutTerm.sub {α : Type} (t s : CutTerm α) : CutTerm α :=
  .add t (.smul (-1) s)

@[simp] theorem CutTerm.eval_sub {α : Type} (v : α → ℕ) (t s : CutTerm α) :
    (t.sub s).eval v = t.eval v - s.eval v := by simp [CutTerm.sub, sub_eq_add_neg]

@[simp] def CutTerm.rename {α β : Type} (f : α → β) : CutTerm α → CutTerm β
  | .lit z => .lit z
  | .var i => .var (f i)
  | .fac i => .fac (f i)
  | .add t s => .add (t.rename f) (s.rename f)
  | .smul c t => .smul c (t.rename f)
  | .cut t d b => .cut (t.rename f) d b

@[simp] theorem CutTerm.eval_rename {α β : Type} (f : α → β)
    (t : CutTerm α) (v : β → ℕ) : (t.rename f).eval v = t.eval (v ∘ f) := by
  induction t <;> simp_all

/-- The semantic class of quantifier-free predicates of the auxiliary language. -/
inductive CutOpen {α : Type} : ((α → ℕ) → Prop) → Prop where
  | le (t : CutTerm α) : CutOpen fun v => t.eval v ≤ 0
  | dvd (m : ℕ) (hm : 0 < m) (t : CutTerm α) : CutOpen fun v => (m : ℤ) ∣ t.eval v
  | falsum : CutOpen fun _ => False
  | not {p} : CutOpen p → CutOpen fun v => ¬ p v
  | and {p q} : CutOpen p → CutOpen q → CutOpen fun v => p v ∧ q v

namespace CutOpen

variable {α : Type} {p q : (α → ℕ) → Prop}

theorem congr (hp : CutOpen p) (h : ∀ v, p v ↔ q v) : CutOpen q :=
  (funext (fun v => propext (h v))) ▸ hp

theorem or (hp : CutOpen p) (hq : CutOpen q) : CutOpen fun v => p v ∨ q v := by
  classical
  exact ((hp.not.and hq.not).not).congr (fun _ => by tauto)

theorem verum : CutOpen (fun _ : α → ℕ => True) :=
  falsum.not.congr (fun _ => by simp)

theorem constant (p : Prop) : CutOpen (fun _ : α → ℕ => p) := by
  by_cases h : p
  · exact verum.congr (fun _ => by simp [h])
  · exact falsum.congr (fun _ => by simp [h])

theorem eq (t s : CutTerm α) : CutOpen fun v => t.eval v = s.eval v := by
  refine ((le (t.sub s)).and (le (s.sub t))).congr (fun v => ?_)
  simp only [CutTerm.eval_sub]
  omega

theorem allFinset {ι : Type} (s : Finset ι) (P : ι → (α → ℕ) → Prop)
    (H : ∀ i, CutOpen (P i)) : CutOpen fun v => ∀ i ∈ s, P i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact verum.congr (fun _ => by simp)
  | insert i s _ ih =>
    exact ((H i).and ih).congr (fun _ => by simp)

theorem iAll {ι : Type} [Fintype ι] {P : ι → (α → ℕ) → Prop}
    (H : ∀ i, CutOpen (P i)) : CutOpen fun v => ∀ i, P i v :=
  (allFinset Finset.univ P H).congr (fun _ => by simp)

theorem iEx {ι : Type} [Fintype ι] {P : ι → (α → ℕ) → Prop}
    (H : ∀ i, CutOpen (P i)) : CutOpen fun v => ∃ i, P i v := by
  classical
  exact (iAll (fun i => (H i).not)).not.congr (fun _ => by simp [not_forall])

theorem rename {β : Type} (f : α → β) (hp : CutOpen p) :
    CutOpen fun v => p (v ∘ f) := by
  induction hp with
  | le t => exact (le (t.rename f)).congr (by simp)
  | dvd m hm t => exact (dvd m hm (t.rename f)).congr (by simp)
  | falsum => exact falsum
  | not _ ih => exact ih.not
  | and _ _ ih ih' => exact ih.and ih'

end CutOpen

/-- An affine row in the coordinates to be eliminated. Its constant part
can be any term in the external parameters. -/
structure AffRow (α ι : Type) where
  fact : ι → ℤ
  lin : ι → ℤ
  base : CutTerm α

namespace AffRow

variable {α ι κ : Type}

def aux (fact lin : ι → ℤ) : AffRow α ι := ⟨fact, lin, .lit 0⟩

def constant (t : CutTerm α) : AffRow α ι := ⟨0, 0, t⟩

noncomputable def var (i : ι) : AffRow α ι := by
  classical
  exact aux 0 (fun j => if j = i then 1 else 0)

noncomputable def fac (i : ι) : AffRow α ι := by
  classical
  exact aux (fun j => if j = i then 1 else 0) 0

def add (r s : AffRow α ι) : AffRow α ι :=
  ⟨r.fact + s.fact, r.lin + s.lin, r.base.add s.base⟩

def smul (c : ℤ) (r : AffRow α ι) : AffRow α ι :=
  ⟨c • r.fact, c • r.lin, r.base.smul c⟩

def sub (r s : AffRow α ι) : AffRow α ι := r.add (s.smul (-1))

def tail [Fintype ι] (r : AffRow α ι) (w : ι → ℕ) : ℤ :=
  ∑ i, (r.fact i * (fast (w i) : ℤ) + r.lin i * (w i : ℤ))

def eval [Fintype ι] (r : AffRow α ι) (v : α → ℕ) (w : ι → ℕ) : ℤ :=
  r.tail w + r.base.eval v

variable [Fintype ι]

@[simp] theorem eval_constant (t : CutTerm α) (v : α → ℕ) (w : ι → ℕ) :
    (constant t).eval v w = t.eval v := by simp [eval, tail, constant]

@[simp] theorem eval_var (i : ι) (v : α → ℕ) (w : ι → ℕ) :
    (var i).eval v w = w i := by
  classical
  simp [var, aux, eval, tail, Finset.sum_ite_eq']

@[simp] theorem eval_fac (i : ι) (v : α → ℕ) (w : ι → ℕ) :
    (fac i).eval v w = fast (w i) := by
  classical
  simp [fac, aux, eval, tail, Finset.sum_ite_eq']

@[simp] theorem eval_add (r s : AffRow α ι) (v : α → ℕ) (w : ι → ℕ) :
    (r.add s).eval v w = r.eval v w + s.eval v w := by
  simp only [add, eval, tail, CutTerm.eval, Pi.add_apply, add_mul]
  rw [show (∑ x, (r.fact x * (fast (w x) : ℤ) + s.fact x * (fast (w x) : ℤ) +
       (r.lin x * (w x : ℤ) + s.lin x * (w x : ℤ)))) =
      ∑ x, ((r.fact x * (fast (w x) : ℤ) + r.lin x * (w x : ℤ)) +
        (s.fact x * (fast (w x) : ℤ) + s.lin x * (w x : ℤ))) by
          apply Finset.sum_congr rfl
          intros
          ring, Finset.sum_add_distrib]
  ring

@[simp] theorem eval_smul (r : AffRow α ι) (c : ℤ) (v : α → ℕ) (w : ι → ℕ) :
    (r.smul c).eval v w = c * r.eval v w := by
  simp only [smul, eval, tail, CutTerm.eval, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

@[simp] theorem eval_sub (r s : AffRow α ι) (v : α → ℕ) (w : ι → ℕ) :
    (r.sub s).eval v w = r.eval v w - s.eval v w := by simp [sub, sub_eq_add_neg]

end AffRow

/-- A finite conjunction of affine inequalities and fixed modulus constraints. -/
structure AffSystem (α ι : Type) where
  I : Type
  J : Type
  finI : Fintype I
  finJ : Fintype J
  A : I → AffRow α ι
  B : J → AffRow α ι
  m : J → ℕ
  hm : ∀ j, 0 < m j

def AffSystem.holds {α ι : Type} [Fintype ι] (S : AffSystem α ι)
    (v : α → ℕ) (w : ι → ℕ) : Prop :=
  (∀ i, (S.A i).eval v w ≤ 0) ∧ (∀ j, (S.m j : ℤ) ∣ (S.B j).eval v w)

end Mo314643Pool

namespace Mo314643Pool

open Function
open scoped BigOperators

/-- Fixing a natural coordinate splits out its linear and factorial parts. -/
def insertCoord {ι : Type} [DecidableEq ι] (k : ι) (w : {j : ι // j ≠ k} → ℕ)
    (x : ℕ) (j : ι) : ℕ :=
  if h : j = k then x else w ⟨j, h⟩

@[simp] theorem insertCoord_same {ι : Type} [DecidableEq ι] (k : ι)
    (w : {j : ι // j ≠ k} → ℕ) (x : ℕ) : insertCoord k w x k = x := by
  simp [insertCoord]

@[simp] theorem insertCoord_other {ι : Type} [DecidableEq ι] (k : ι)
    (w : {j : ι // j ≠ k} → ℕ) (x : ℕ) (j : {j : ι // j ≠ k}) :
    insertCoord k w x j.val = w j := by simp [insertCoord, j.property]

def AffRow.rest {α ι : Type} (r : AffRow α ι) (k : ι) :
    AffRow α {j : ι // j ≠ k} :=
  ⟨fun j => r.fact j.val, fun j => r.lin j.val, r.base⟩

def AffRow.split {α ι : Type} (r : AffRow α ι) (k : ι) :
    FastRow {j : ι // j ≠ k} :=
  ⟨r.fact k, r.lin k, fun j => r.fact j.val, fun j => r.lin j.val⟩

theorem AffRow.eval_insert {α ι : Type} [Fintype ι] [DecidableEq ι]
    (r : AffRow α ι) (k : ι) (v : α → ℕ) (w : {j : ι // j ≠ k} → ℕ) (x : ℕ) :
    r.eval v (insertCoord k w x) = (r.split k).eval w (r.base.eval v) x := by
  unfold AffRow.eval AffRow.tail
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
  simp only [insertCoord_same, insertCoord_other, FastRow.eval, AffRow.split, FastRow.tail]
  ring

def AffRow.plug {α ι : Type} (r : AffRow α ι) (k : ι)
    (l f : AffRow α {j : ι // j ≠ k}) : AffRow α {j : ι // j ≠ k} :=
  ((r.rest k).add (l.smul (r.lin k))).add (f.smul (r.fact k))

theorem AffRow.eval_plug {α ι : Type} [Fintype ι] [DecidableEq ι]
    (r : AffRow α ι) (k : ι) (l f : AffRow α {j : ι // j ≠ k})
    (v : α → ℕ) (w : {j : ι // j ≠ k} → ℕ) (x : ℕ)
    (hl : l.eval v w = x) (hf : f.eval v w = fast x) :
    (r.plug k l f).eval v w = r.eval v (insertCoord k w x) := by
  rw [r.eval_insert]
  simp only [AffRow.plug, AffRow.eval_add, AffRow.eval_smul, hl, hf]
  simp only [AffRow.eval, AffRow.rest, AffRow.tail, FastRow.eval, AffRow.split, FastRow.tail]
  ring

def AffSystem.largest {α ι : Type} [Fintype ι] [DecidableEq ι] (S : AffSystem α ι)
    (k : ι) (v : α → ℕ) (w : {j : ι // j ≠ k} → ℕ) (x : ℕ) : Prop :=
  (∀ j, w j ≤ x) ∧ S.holds v (insertCoord k w x)

noncomputable def AffSystem.plug {α ι : Type} [Fintype ι] [DecidableEq ι]
    (S : AffSystem α ι) (k : ι) (l f : AffRow α {j : ι // j ≠ k}) :
    AffSystem α {j : ι // j ≠ k} where
  I := {j : ι // j ≠ k} ⊕ S.I
  J := S.J
  finI := @instFintypeSum _ _ inferInstance S.finI
  finJ := S.finJ
  A := Sum.elim (fun i => (AffRow.var i).sub l) (fun i => (S.A i).plug k l f)
  B := fun j => (S.B j).plug k l f
  m := S.m
  hm := S.hm

theorem AffSystem.holds_plug {α ι : Type} [Fintype ι] [DecidableEq ι]
    (S : AffSystem α ι) (k : ι) (l f : AffRow α {j : ι // j ≠ k})
    (v : α → ℕ) (w : {j : ι // j ≠ k} → ℕ) (x : ℕ)
    (hl : l.eval v w = x) (hf : f.eval v w = fast x) :
    (S.plug k l f).holds v w ↔ S.largest k v w x := by
  simp only [AffSystem.holds, AffSystem.plug, AffSystem.largest, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, AffRow.eval_sub, AffRow.eval_var, hl,
    AffRow.eval_plug _ _ _ _ _ _ _ hl hf]
  simp only [sub_nonpos, Nat.cast_le, and_assoc]

/-- Eliminate one linear coordinate from a system, with arbitrary affine
rows in the other coordinates serving as its constant terms. -/
theorem elimLinear {α ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
    (Q : ∀ S : AffSystem α ι, CutOpen fun v => ∃ w, S.holds v w)
    (a : I → ℤ) (A : I → AffRow α ι) (b : J → ℤ) (B : J → AffRow α ι)
    (m : J → ℕ) (hm : ∀ j, 0 < m j) :
    CutOpen fun v => ∃ (w : ι → ℕ) (x : ℕ),
      (∀ i, a i * (x : ℤ) + (A i).eval v w ≤ 0) ∧
      (∀ j, (m j : ℤ) ∣ b j * (x : ℤ) + (B j).eval v w) := by
  classical
  let M := ∏ j, m j
  have hM : 0 < M := Finset.prod_pos (fun j _ => hm j)
  have hdiv (j : J) : (m j : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem m (Finset.mem_univ j)
  let Choice := {i : Option I // 0 < lowerCoeff a i}
  let D (i : Choice) := lowerCoeff a i.val
  let lower (i : Choice) : AffRow α ι := i.val.elim (.constant (.lit 0)) A
  let t (i : Choice) (r : Fin ((D i).natAbs * M)) := (lower i).add (.constant (.lit r.val))
  let branch (i : Choice) (r : Fin ((D i).natAbs * M)) : AffSystem α ι :=
    ⟨Unit ⊕ I, Unit ⊕ J, inferInstance, inferInstance,
     Sum.elim (fun _ => (t i r).smul (-1)) (fun k => ((t i r).smul (a k)).add ((A k).smul (D i))),
     Sum.elim (fun _ => t i r) (fun j => ((t i r).smul (b j)).add ((B j).smul (D i))),
     Sum.elim (fun _ => (D i).natAbs) (fun j => (D i).natAbs * m j),
     fun j => by
       have hD : 0 < (D i).natAbs := Int.natAbs_pos.mpr i.property.ne'
       cases j with
       | inl u => exact hD
       | inr j => exact Nat.mul_pos hD (hm j)⟩
  refine (CutOpen.iEx (fun i : Choice => CutOpen.iEx (fun r : Fin ((D i).natAbs * M) =>
    Q (branch i r)))).congr (fun v => ?_)
  have hb (i : Choice) (r : Fin ((D i).natAbs * M)) (w : ι → ℕ) :
      (branch i r).holds v w ↔
        let z := lowerConst (fun j => (A j).eval v w) i.val + (r.val : ℤ)
        0 ≤ z ∧ D i ∣ z ∧
        (∀ k, a k * z + D i * (A k).eval v w ≤ 0) ∧
        (∀ j, D i * (m j : ℤ) ∣ b j * z + D i * (B j).eval v w) := by
    have hD : 0 ≤ D i := i.property.le
    have hc : ((D i).natAbs : ℤ) = D i := by simp [abs_of_nonneg hD]
    have ht : (t i r).eval v w =
        lowerConst (fun j => (A j).eval v w) i.val + (r.val : ℤ) := by
      simp only [t, lower, AffRow.eval_add, AffRow.eval_constant, CutTerm.eval]
      cases i.val <;> simp [lowerConst]
    simp only [AffSystem.holds, branch, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      AffRow.eval_smul, AffRow.eval_add, Nat.cast_mul, ht, hc, neg_one_mul,
      neg_nonpos, forall_const]
    tauto
  constructor
  · rintro ⟨i, r, w, hw⟩
    refine ⟨w, (linear_exists_via_lower_bound a (fun j => (A j).eval v w)
      (fun j => (m j : ℤ)) b (fun j => (B j).eval v w) M hM hdiv).mpr ?_⟩
    exact ⟨i.val, i.property, r, (hb i r w).mp hw⟩
  · rintro ⟨w, hx⟩
    obtain ⟨i, hi, r, h⟩ := (linear_exists_via_lower_bound a (fun j => (A j).eval v w)
      (fun j => (m j : ℤ)) b (fun j => (B j).eval v w) M hM hdiv).mp hx
    exact ⟨⟨i,hi⟩, r, w, (hb ⟨i,hi⟩ r w).mpr h⟩

/-- Replace the nonexceptional part of the largest-coordinate step by
finitely many linear systems and eliminate the distinguished coordinate. -/
theorem elimResidual {α ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
    (Q : ∀ S : AffSystem α ι, CutOpen fun v => ∃ w, S.holds v w)
    (a b : I → ℤ) (A : I → AffRow α ι) (d : J → ℤ) (B : J → AffRow α ι)
    (m : J → ℕ) (hm : ∀ j, 0 < m j) (N : ℕ) :
    CutOpen fun v => ∃ (w : ι → ℕ) (x : ℕ), N ≤ x ∧ (∀ i, w i < x) ∧
      (∀ i, if a i = 0 then b i * (x : ℤ) + (A i).eval v w ≤ 0
        else (x < fastCut ((A i).base.eval v).natAbs ∧ (A i).base.eval v ≤ 0) ∨
          (fastCut ((A i).base.eval v).natAbs + 1 < x ∧ a i ≤ 0)) ∧
      (∀ j, (m j : ℤ) ∣ d j * (x : ℤ) + (B j).eval v w) := by
  classical
  let R (σ : I → Bool) (i : I) : ℤ × AffRow α ι :=
    if a i = 0 then (b i, A i)
    else if σ i then (1, .constant ((CutTerm.lit 1).sub (.cut (A i).base 0 false)))
      else (-1, .constant (.cut (A i).base 2 false))
  let G (σ : I → Bool) (i : I) : AffRow α ι :=
    .constant (if a i = 0 then .lit 0 else if σ i then (A i).base else .lit (a i))
  let Rows (σ : I → Bool) : I ⊕ (I ⊕ (ι ⊕ Unit)) → ℤ × AffRow α ι :=
    Sum.elim (R σ) (Sum.elim (fun i => (0, G σ i))
      (Sum.elim (fun j => (-1, (AffRow.var j).add (.constant (.lit 1))))
        (fun _ => (-1, .constant (.lit N)))))
  have hcore (σ : I → Bool) (v : α → ℕ) (w : ι → ℕ) (x : ℕ) :
      (∀ i, (Rows σ i).1 * (x : ℤ) + (Rows σ i).2.eval v w ≤ 0) ↔
      N ≤ x ∧ (∀ i, w i < x) ∧
      (∀ i, if a i = 0 then b i * (x : ℤ) + (A i).eval v w ≤ 0
        else if σ i then x < fastCut ((A i).base.eval v).natAbs ∧ (A i).base.eval v ≤ 0
        else fastCut ((A i).base.eval v).natAbs + 1 < x ∧ a i ≤ 0) := by
    have hr (i : I) :
        ((R σ i).1 * (x : ℤ) + (R σ i).2.eval v w ≤ 0 ∧ (G σ i).eval v w ≤ 0) ↔
        (if a i = 0 then b i * (x : ℤ) + (A i).eval v w ≤ 0
          else if σ i then x < fastCut ((A i).base.eval v).natAbs ∧ (A i).base.eval v ≤ 0
          else fastCut ((A i).base.eval v).natAbs + 1 < x ∧ a i ≤ 0) := by
      by_cases ha : a i = 0
      · simp [R, G, ha]
      · cases hs : σ i <;> simp [R, G, ha, hs] <;> omega
    simp only [Rows, Sum.forall, Sum.elim_inl, Sum.elim_inr, zero_mul, zero_add,
      neg_one_mul, AffRow.eval_add, AffRow.eval_var, AffRow.eval_constant, CutTerm.eval,
      forall_const]
    have hx (j : ι) : -(x : ℤ) + ((w j : ℤ) + 1) ≤ 0 ↔ w j < x := by omega
    have hN : -(x : ℤ) + (N : ℤ) ≤ 0 ↔ N ≤ x := by omega
    simp only [hx, hN]
    constructor
    · rintro ⟨h₁,h₂,hw,hx⟩
      exact ⟨hx, hw, fun i => (hr i).mp ⟨h₁ i,h₂ i⟩⟩
    · rintro ⟨hx,hw,hg⟩
      exact ⟨fun i => ((hr i).mpr (hg i)).1, fun i => ((hr i).mpr (hg i)).2, hw, hx⟩
  refine (CutOpen.iEx (fun σ : I → Bool =>
    elimLinear Q (fun i => (Rows σ i).1) (fun i => (Rows σ i).2) d B m hm)).congr ?_
  intro v
  constructor
  · rintro ⟨σ, w, x, h, hmod⟩
    obtain ⟨hx, hw, hi⟩ := (hcore σ v w x).mp h
    refine ⟨w, x, hx, hw, fun i => ?_, hmod⟩
    by_cases ha : a i = 0
    · simpa [ha] using hi i
    · have h := hi i
      cases hs : σ i <;> simp [ha, hs] at h ⊢
      · exact Or.inr h
      · exact Or.inl h
  · rintro ⟨w, x, hx, hw, h, hd⟩
    let σ (i : I) : Bool := decide (x < fastCut ((A i).base.eval v).natAbs)
    refine ⟨σ, w, x, (hcore σ v w x).mpr ⟨hx, hw, fun i => ?_⟩, hd⟩
    by_cases ha : a i = 0
    · simpa [ha] using h i
    · have hi := h i
      simp only [ha, ↓reduceIte] at hi ⊢
      rcases hi with h₁ | h₂
      · simpa [σ, h₁.1] using h₁
      · have hn : ¬ x < fastCut ((A i).base.eval v).natAbs := by omega
        simpa [σ, hn] using h₂

/-- Eliminate one coordinate known to be maximal among the private variables. -/
theorem AffSystem.projectLargest {α ι : Type} [Fintype ι] [DecidableEq ι]
    (S : AffSystem α ι) (k : ι)
    (Q : ∀ T : AffSystem α {j : ι // j ≠ k}, CutOpen fun v => ∃ w, T.holds v w) :
    CutOpen fun v => ∃ w x, S.largest k v w x := by
  classical
  let := S.finI
  let := S.finJ
  let A (i : S.I) := (S.A i).split k
  let B (j : S.J) := (S.B j).split k
  let N := (∑ i, ((A i).bound + (A i).leading.natAbs + 2)) + ∑ j, S.m j
  have hN (i : S.I) : (A i).bound + (A i).leading.natAbs + 2 ≤ N := by
    exact (Finset.single_le_sum (f := fun i => (A i).bound + (A i).leading.natAbs + 2)
      (fun x _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right ..)
  have hm (j : S.J) : 0 < S.m j ∧ S.m j ≤ N+1 := by
    refine ⟨S.hm j, ?_⟩
    have hh := Finset.single_le_sum (f := S.m) (fun x _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp [N]
    omega
  have H₀ : CutOpen fun v => ∃ w, ∃ x < N, S.largest k v w x := by
    refine (CutOpen.iEx (fun x : Fin N =>
      Q (S.plug k (.constant (.lit x.val)) (.constant (.lit (fast x.val)))))).congr ?_
    intro v
    have he (x : Fin N) (w : {j : ι // j ≠ k} → ℕ) := S.holds_plug k
      (.constant (.lit x.val)) (.constant (.lit (fast x.val))) v w x.val (by simp) (by simp)
    simp only [he]
    exact ⟨fun ⟨x,w,h⟩ => ⟨w,x.val,x.isLt,h⟩, fun ⟨w,x,hx,h⟩ => ⟨⟨x,hx⟩,w,h⟩⟩
  have H₁ : CutOpen fun v => ∃ w, ∃ j, S.largest k v w (w j) := by
    refine (CutOpen.iEx (fun j : {j : ι // j ≠ k} =>
      Q (S.plug k (.var j) (.fac j)))).congr ?_
    intro v
    simp only [AffSystem.holds_plug _ _ _ _ _ _ _ (AffRow.eval_var ..) (AffRow.eval_fac ..)]
    exact exists_comm
  have H₂ (d : ℕ) : CutOpen fun v => ∃ w, ∃ i,
      S.largest k v w (fastCut ((S.A i).base.eval v).natAbs + d) := by
    refine (CutOpen.iEx (fun i : S.I => Q (S.plug k
      (.constant (.cut (S.A i).base d false)) (.constant (.cut (S.A i).base d true))))).congr ?_
    intro v
    have he (i : S.I) (w : {j : ι // j ≠ k} → ℕ) := S.holds_plug k
      (.constant (.cut (S.A i).base d false)) (.constant (.cut (S.A i).base d true))
      v w (fastCut ((S.A i).base.eval v).natAbs + d) (by simp) (by simp)
    simp only [he]
    exact exists_comm
  have H₃ := elimResidual Q (fun i => (A i).leading) (fun i => (A i).linear)
    (fun i => (S.A i).rest k) (fun j => (B j).linear) (fun j => (S.B j).rest k) S.m S.hm N
  refine (H₀.or (H₁.or ((H₂ 0).or ((H₂ 1).or H₃)))).congr (fun v => ?_)
  have he (w : {j : ι // j ≠ k} → ℕ) (x : ℕ) :
      S.largest k v w x ↔ (∀ j, w j ≤ x) ∧
        (∀ i, (A i).eval w ((S.A i).base.eval v) x ≤ 0) ∧
        (∀ j, (S.m j : ℤ) ∣ (B j).eval w ((S.B j).base.eval v) x) := by
    simp [AffSystem.largest, AffSystem.holds, AffRow.eval_insert, A, B]
  have h (w : {j : ι // j ≠ k} → ℕ) :=
    mixed_largest_step A B S.m w (fun i => (S.A i).base.eval v)
      (fun j => (S.B j).base.eval v) N hN hm
  simp only [he] at ⊢
  simp only [AffRow.eval, AffRow.rest, AffRow.tail] at ⊢
  simp only [FastRow.tail, A, B, AffRow.split] at h
  simp only [A, B, AffRow.split, add_zero] at ⊢
  constructor
  · rintro (⟨w,x,hx,hh⟩ | ⟨w,i,hh⟩ | ⟨w,i,hh⟩ | ⟨w,i,hh⟩ | ⟨w,x,hx,hw,hi,hj⟩)
    · exact ⟨w, (h w).mpr (Or.inl ⟨x,hx,hh⟩)⟩
    · exact ⟨w, (h w).mpr (Or.inr (Or.inl ⟨i,hh⟩))⟩
    · exact ⟨w, (h w).mpr (Or.inr (Or.inr (Or.inl ⟨i, Or.inl hh⟩)))⟩
    · exact ⟨w, (h w).mpr (Or.inr (Or.inr (Or.inl ⟨i, Or.inr hh⟩)))⟩
    · refine ⟨w, (h w).mpr (Or.inr (Or.inr (Or.inr ⟨x,hx,hw,?_,?_⟩)))⟩
      · intro i
        by_cases e : (S.A i).fact k = 0 <;> simpa [e, add_assoc] using hi i
      · simpa only [add_assoc] using hj
  · rintro ⟨w, hw⟩
    rcases (h w).mp hw with (⟨x,hx,hh⟩ | ⟨i,hh⟩ | ⟨i,hi | hi⟩ | ⟨x,hx,hw,hi,hj⟩)
    · exact Or.inl ⟨w,x,hx,hh⟩
    · exact Or.inr (Or.inl ⟨w,i,hh⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w,i,hi⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w,i,hi⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w,x,hx,hw,
        by
          intro i
          by_cases e : (S.A i).fact k = 0 <;> simpa [e, add_assoc] using hi i,
        by simpa only [add_assoc] using hj⟩)))

/-- Projection of a finite affine factorial system is quantifier-free. -/
theorem AffSystem.project {α ι : Type} [Fintype ι] (S : AffSystem α ι) :
    CutOpen fun v => ∃ w, S.holds v w := by
  classical
  let P (n : ℕ) := ∀ (κ : Type) [Fintype κ], Fintype.card κ = n →
    ∀ T : AffSystem α κ, CutOpen fun v => ∃ w, T.holds v w
  suffices h : ∀ n, P n from h _ _ rfl S
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro κ fκ hc T
    let := T.finI
    let := T.finJ
    rcases isEmpty_or_nonempty κ with he | hn
    · let := he
      refine ((CutOpen.iAll (fun i => CutOpen.le (T.A i).base)).and
        (CutOpen.iAll (fun j => CutOpen.dvd (T.m j) (T.hm j) (T.B j).base))).congr ?_
      intro v
      simp only [AffSystem.holds, AffRow.eval, AffRow.tail, Finset.univ_eq_empty,
        Finset.sum_empty, zero_add]
      exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_,h⟩ => h⟩
    · let := hn
      refine (CutOpen.iEx (fun k : κ => T.projectLargest k
        (ih _ ((Fintype.card_subtype_lt (p := fun j => j ≠ k) (x := k) (by simp)).trans_eq hc) _ rfl))).congr ?_
      intro v
      constructor
      · rintro ⟨k,w,x,_,h⟩
        exact ⟨insertCoord k w x, h⟩
      · rintro ⟨w, hw⟩
        obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
        refine ⟨k, fun j => w j.val, w k, fun j => hk j.val (Finset.mem_univ _), ?_⟩
        convert hw using 2
        funext j
        by_cases h : j = k
        · subst j
          simp
        · simp [insertCoord, h]

end Mo314643Pool

namespace Mo314643Pool

open Function
open scoped BigOperators

noncomputable def AffRow.embed {α ι κ : Type} (r : AffRow α ι) (e : ι ↪ κ) :
    AffRow α κ := ⟨extend e r.fact 0, extend e r.lin 0, r.base⟩

@[simp] theorem AffRow.eval_embed {α ι κ : Type} [Fintype ι] [Fintype κ]
    (r : AffRow α ι) (e : ι ↪ κ) (v : α → ℕ) (w : κ → ℕ) :
    (r.embed e).eval v w = r.eval v (w ∘ e) := by
  classical
  let f (j : κ) := extend e r.fact 0 j * (fast (w j) : ℤ) + extend e r.lin 0 j * (w j : ℤ)
  have h : (∑ j ∈ Finset.univ.map e, f j) = ∑ j, f j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
      have he : ¬ ∃ i, e i = j := by simpa using hj
      simp [f, extend_apply' _ _ j he])
  change (∑ j, f j) + r.base.eval v = _ 
  rw [← h, Finset.sum_map]
  simp [f, AffRow.eval, AffRow.tail, e.injective.extend_apply]

def AffSystem.meet {α ι : Type} (S T : AffSystem α ι) : AffSystem α ι :=
  ⟨S.I ⊕ T.I, S.J ⊕ T.J, @instFintypeSum _ _ S.finI T.finI,
    @instFintypeSum _ _ S.finJ T.finJ, Sum.elim S.A T.A, Sum.elim S.B T.B,
    Sum.elim S.m T.m, fun j => by cases j with
    | inl j => exact S.hm j
    | inr j => exact T.hm j⟩

theorem AffSystem.holds_meet {α ι : Type} [Fintype ι] (S T : AffSystem α ι)
    (v : α → ℕ) (w : ι → ℕ) :
    (S.meet T).holds v w ↔ S.holds v w ∧ T.holds v w := by
  simp only [AffSystem.meet, AffSystem.holds, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  tauto

/-- The positive Boolean combinations of affine constraints. They distribute
into a finite disjunction of systems. -/
inductive Positive {α ι : Type} [Fintype ι] :
    ((α → ℕ) → (ι → ℕ) → Prop) → Prop where
  | le (r : AffRow α ι) : Positive fun v w => r.eval v w ≤ 0
  | dvd (m : ℕ) (hm : 0 < m) (r : AffRow α ι) : Positive fun v w => (m : ℤ) ∣ r.eval v w
  | falsum : Positive fun _ _ => False
  | and {p q} : Positive p → Positive q → Positive fun v w => p v w ∧ q v w
  | or {p q} : Positive p → Positive q → Positive fun v w => p v w ∨ q v w

namespace Positive

variable {α ι : Type} [Fintype ι] {p q : (α → ℕ) → (ι → ℕ) → Prop}

theorem congr (hp : Positive p) (h : ∀ v w, p v w ↔ q v w) : Positive q :=
  (funext (fun v => funext (fun w => propext (h v w)))) ▸ hp

theorem verum : Positive (fun (_ : α → ℕ) (_ : ι → ℕ) => True) :=
  (le (.constant (.lit 0))).congr (by simp)

theorem negLe (r : AffRow α ι) : Positive fun v w => ¬ r.eval v w ≤ 0 := by
  refine (le ((AffRow.constant (.lit 1)).sub r)).congr (fun v w => ?_)
  simp only [AffRow.eval_sub, AffRow.eval_constant, CutTerm.eval]
  omega

theorem eq (r s : AffRow α ι) : Positive fun v w => r.eval v w = s.eval v w := by
  refine ((le (r.sub s)).and (le (s.sub r))).congr (fun v w => ?_)
  simp only [AffRow.eval_sub]
  omega

theorem lt (r s : AffRow α ι) : Positive fun v w => r.eval v w < s.eval v w :=
  (negLe (s.sub r)).congr (fun v w => by simp)

theorem iEx {κ : Type} [Fintype κ] {P : κ → (α → ℕ) → (ι → ℕ) → Prop}
    (H : ∀ i, Positive (P i)) : Positive fun v w => ∃ i, P i v w := by
  classical
  suffices h : ∀ s : Finset κ, Positive fun v w => ∃ i ∈ s, P i v w by
    exact (h Finset.univ).congr (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact falsum.congr (by simp)
  | insert i s _ ih =>
    exact ((H i).or ih).congr (by simp)

theorem negDvd (m : ℕ) (hm : 0 < m) (r : AffRow α ι) :
    Positive fun v w => ¬ (m : ℤ) ∣ r.eval v w := by
  classical
  let R := {j : Fin m // j.val ≠ 0}
  refine (iEx (fun j : R => dvd m hm (r.sub (.constant (.lit (j.val.val : ℤ)))))).congr ?_
  intro v w
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  let a := r.eval v w
  have hk (j : R) : ((m : ℤ) ∣ a - (j.val.val : ℤ)) ↔
      a % (m : ℤ) = (j.val.val : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (a := (j.val.val : ℤ)) (by positivity) (by exact_mod_cast j.val.isLt)]
  simp only [AffRow.eval_sub, AffRow.eval_constant, CutTerm.eval]
  change (∃ j : R, (m : ℤ) ∣ a - (j.val.val : ℤ)) ↔ ¬ (m : ℤ) ∣ a
  simp only [hk, Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨j,h⟩ hz
    have hj := j.property
    omega
  · intro h
    let b := a % (m : ℤ)
    change b ≠ 0 at h
    have hb₀ : 0 ≤ b := Int.emod_nonneg _ hmz.ne'
    have hb₁ : b < (m : ℤ) := Int.emod_lt_of_pos _ hmz
    have he := Int.toNat_of_nonneg hb₀
    exact ⟨⟨⟨b.toNat, by omega⟩, by change b.toNat ≠ 0; omega⟩, he.symm⟩

theorem embed {κ : Type} [Fintype κ] (hp : Positive p) (e : ι ↪ κ) :
    Positive fun v w => p v (w ∘ e) := by
  induction hp with
  | le r => exact (le (r.embed e)).congr (by simp)
  | dvd m hm r => exact (dvd m hm (r.embed e)).congr (by simp)
  | falsum => exact falsum
  | and _ _ ha hb => exact ha.and hb
  | or _ _ ha hb => exact ha.or hb

theorem dnf (hp : Positive p) :
    ∃ (K : Type) (_ : Fintype K) (S : K → AffSystem α ι),
      ∀ v w, p v w ↔ ∃ k, (S k).holds v w := by
  induction hp with
  | le r =>
    let S : AffSystem α ι :=
      ⟨Unit, Empty, inferInstance, inferInstance, fun _ => r, Empty.elim, Empty.elim,
        fun x => x.elim⟩
    exact ⟨Unit, inferInstance, fun _ => S, fun v w => by simp [S, AffSystem.holds]⟩
  | dvd m hm r =>
    let S : AffSystem α ι :=
      ⟨Empty, Unit, inferInstance, inferInstance, Empty.elim, fun _ => r, fun _ => m,
        fun _ => hm⟩
    exact ⟨Unit, inferInstance, fun _ => S, fun v w => by simp [S, AffSystem.holds]⟩
  | falsum => exact ⟨Empty, inferInstance, Empty.elim, fun _ _ => by simp⟩
  | and _ _ ha hb =>
    obtain ⟨I, _, S, hS⟩ := ha
    obtain ⟨J, _, T, hT⟩ := hb
    refine ⟨I × J, inferInstance, fun k => (S k.1).meet (T k.2), fun v w => ?_⟩
    simp only [AffSystem.holds_meet, hS, hT]
    exact ⟨fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨(i,j),hi,hj⟩,
      fun ⟨⟨i,j⟩,hi,hj⟩ => ⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩
  | or _ _ ha hb =>
    obtain ⟨I, _, S, hS⟩ := ha
    obtain ⟨J, _, T, hT⟩ := hb
    refine ⟨I ⊕ J, inferInstance, Sum.elim S T, fun v w => ?_⟩
    simp [Sum.exists, hS, hT]

end Positive

/-- Add room for a second family of witnesses without changing the original
private coordinates. -/
def liftLeft (ι η κ : Type) : (ι ⊕ η) ↪ (ι ⊕ (η ⊕ κ)) :=
  (Embedding.refl ι).sumMap Embedding.inl

def liftRight (ι η κ : Type) : (ι ⊕ κ) ↪ (ι ⊕ (η ⊕ κ)) :=
  (Embedding.refl ι).sumMap Embedding.inr

theorem elim_comp_left {ι η κ : Type} (w : ι → ℕ) (u : η ⊕ κ → ℕ) :
    Sum.elim w u ∘ liftLeft ι η κ = Sum.elim w (u ∘ Sum.inl) := by
  funext j
  cases j <;> rfl

theorem elim_comp_right {ι η κ : Type} (w : ι → ℕ) (u : η ⊕ κ → ℕ) :
    Sum.elim w u ∘ liftRight ι η κ = Sum.elim w (u ∘ Sum.inr) := by
  funext j
  cases j <;> rfl

theorem elim_split {ι η κ : Type} (w : (ι ⊕ (η ⊕ κ)) → ℕ) :
    Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
  exact Sum.elim_comp_inl_inr w

end Mo314643Pool

namespace Mo314643Pool

open Function

/-- A graph for an absolute factorial cut, using both adjacent bounds. -/
theorem fastCut_graph (z : ℤ) (k : ℕ) :
    fastCut z.natAbs = k ↔
      (k = 0 ∨ (fast k : ℤ) ≤ z ∨ z ≤ -(fast k : ℤ)) ∧
      -(fast (k+1) : ℤ) < z ∧ z < (fast (k+1) : ℤ) := by
  have hk (n : ℕ) : n ≤ fastCut z.natAbs ↔ n = 0 ∨ fast n ≤ z.natAbs := by
    by_cases h : z.natAbs = 0
    · simp [h, fastCut, (fast_pos n).not_ge]
    · rw [le_fastCut_iff h]
      by_cases e : n = 0
      · subst n
        simp [fast]
        omega
      · simp [e]
  have ha (n : ℕ) : fast n ≤ z.natAbs ↔ (fast n : ℤ) ≤ z ∨ z ≤ -(fast n : ℤ) := by
    have hz : fast n ≤ z.natAbs ↔ (fast n : ℤ) ≤ |z| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Iff.rfl
    rw [hz]
    rcases le_total z 0 with h | h
    · rw [abs_of_nonpos h]
      omega
    · rw [abs_of_nonneg h]
      omega
  have he : fastCut z.natAbs = k ↔ k ≤ fastCut z.natAbs ∧ ¬ k+1 ≤ fastCut z.natAbs := by
    omega
  rw [he, hk k, hk (k+1), ha k, ha (k+1)]
  simp only [Nat.add_one_ne_zero, false_or, not_or, not_le, and_comm]

theorem Positive.cutWitness {α ι : Type} [Fintype ι]
    (r : AffRow α ι) (x y z : ι) (d : ℕ) :
    Positive fun v w =>
      w y = w x + 1 ∧ w z = w x + d ∧
      (w x = 0 ∨ (fast (w x) : ℤ) ≤ r.eval v w ∨ r.eval v w ≤ -(fast (w x) : ℤ)) ∧
      -(fast (w y) : ℤ) < r.eval v w ∧ r.eval v w < (fast (w y) : ℤ) := by
  let c (n : ℕ) : AffRow α ι := .constant (.lit n)
  let vx := AffRow.var (α := α) x
  let fx := AffRow.fac (α := α) x
  let fy := AffRow.fac (α := α) y
  have e₁ := eq (.var y) (vx.add (c 1))
  have e₂ := eq (.var z) (vx.add (c d))
  have e₃ := (eq vx (c 0)).or ((le (fx.sub r)).or (le (r.add fx)))
  have e₄ := (lt (fy.smul (-1)) r).and (lt r fy)
  refine (e₁.and (e₂.and (e₃.and e₄))).congr ?_
  intro v w
  simp [vx, fx, fy, c]
  omega

/-- An auxiliary tuple assigns a natural coordinate to every cut.
Outside these graphs, each term is an affine row. -/
def TermLift {α ι : Type} [Fintype ι] (t : CutTerm (α ⊕ ι)) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (r : AffRow α (ι ⊕ η))
      (C : (α → ℕ) → ((ι ⊕ η) → ℕ) → Prop),
    Positive C ∧
    (∀ v w, ∃ u, C v (Sum.elim w u)) ∧
    ∀ v w u, C v (Sum.elim w u) → r.eval v (Sum.elim w u) = t.eval (Sum.elim v w)

theorem TermLift.trivial {α ι : Type} [Fintype ι] {t : CutTerm (α ⊕ ι)}
    (r : AffRow α (ι ⊕ Empty))
    (h : ∀ v w, r.eval v (Sum.elim w Empty.elim) = t.eval (Sum.elim v w)) : TermLift t := by
  refine ⟨Empty, inferInstance, r, fun _ _ => True, Positive.verum,
    fun _ _ => ⟨Empty.elim, True.intro⟩, fun v w u _ => ?_⟩
  have e : u = Empty.elim := funext (fun i => i.elim)
  simpa only [e] using h v w

theorem CutTerm.lift {α ι : Type} [Fintype ι] (t : CutTerm (α ⊕ ι)) :
    TermLift t := by
  induction t with
  | lit z => exact TermLift.trivial (.constant (.lit z)) (by simp)
  | var i =>
    cases i with
    | inl i => exact TermLift.trivial (.constant (.var i)) (by simp)
    | inr i => exact TermLift.trivial (.var (Sum.inl i)) (by simp)
  | fac i =>
    cases i with
    | inl i => exact TermLift.trivial (.constant (.fac i)) (by simp)
    | inr i => exact TermLift.trivial (.fac (Sum.inl i)) (by simp)
  | smul c t ih =>
    obtain ⟨η, _, r, C, hC, ht, hr⟩ := ih
    exact ⟨η, inferInstance, r.smul c, C, hC, ht,
      fun v w u h => by simp [hr v w u h]⟩
  | add t s ht hs =>
    obtain ⟨η, _, r, C, hC, ht, hr⟩ := ht
    obtain ⟨κ, _, q, D, hD, hs, hq⟩ := hs
    let e := liftLeft ι η κ
    let f := liftRight ι η κ
    refine ⟨η ⊕ κ, inferInstance, (r.embed e).add (q.embed f),
      _, (hC.embed e).and (hD.embed f), ?_, ?_⟩
    · intro v w
      obtain ⟨u, hu⟩ := ht v w
      obtain ⟨z, hz⟩ := hs v w
      exact ⟨Sum.elim u z, by
        simp only [e, f, elim_comp_left, elim_comp_right]
        exact ⟨hu, hz⟩⟩
    · intro v w u h
      simp only [e, f, elim_comp_left, elim_comp_right] at h
      simp [e, f, elim_comp_left, elim_comp_right,
        hr v w (u ∘ Sum.inl) h.1, hq v w (u ∘ Sum.inr) h.2]
  | cut t d b ih =>
    obtain ⟨η, _, r, C, hC, ht, hr⟩ := ih
    let e := liftLeft ι η (Fin 3)
    let ix (k : Fin 3) : ι ⊕ (η ⊕ Fin 3) := Sum.inr (Sum.inr k)
    let out : AffRow α (ι ⊕ (η ⊕ Fin 3)) :=
      if b then .fac (ix 2) else .var (ix 2)
    refine ⟨η ⊕ Fin 3, inferInstance, out, _,
      (hC.embed e).and (Positive.cutWitness (r.embed e) (ix 0) (ix 1) (ix 2) d), ?_, ?_⟩
    · intro v w
      obtain ⟨u, hu⟩ := ht v w
      let a := t.eval (Sum.elim v w)
      let n := fastCut a.natAbs
      let z : Fin 3 → ℕ := ![n, n+1, n+d]
      have hn := (fastCut_graph a n).mp rfl
      refine ⟨Sum.elim u z, ?_⟩
      have he : Sum.elim w (Sum.elim u z) ∘ e = Sum.elim w u := elim_comp_left .. 
      have hr' : r.eval v (Sum.elim w u) = a := hr v w u hu
      simpa [he, ix, z, hr', a] using And.intro hu hn
    · intro v w u h
      have he : Sum.elim w u ∘ e = Sum.elim w (u ∘ Sum.inl) := elim_comp_left ..
      simp only [he, ix, Sum.elim_inr, AffRow.eval_embed] at h
      have ha := hr v w (u ∘ Sum.inl) h.1
      obtain ⟨h₁,h₂,h₃⟩ := h.2
      rw [ha, h₁] at h₃
      have hn := (fastCut_graph _ _).mpr h₃
      cases b <;> simp [out, ix, h₂, hn]

/-- Both signs of a quantifier-free predicate become positive formulas
once its cut graphs have been imposed. -/
def OpenLift {α ι : Type} [Fintype ι] (p : ((α ⊕ ι) → ℕ) → Prop) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (C P N : (α → ℕ) → ((ι ⊕ η) → ℕ) → Prop),
    Positive C ∧ Positive P ∧ Positive N ∧ (∀ v w, ∃ u, C v (Sum.elim w u)) ∧
    ∀ v w u, C v (Sum.elim w u) →
      (P v (Sum.elim w u) ↔ p (Sum.elim v w)) ∧
        (N v (Sum.elim w u) ↔ ¬ p (Sum.elim v w))

theorem CutOpen.lift {α ι : Type} [Fintype ι] {p : ((α ⊕ ι) → ℕ) → Prop}
    (h : CutOpen p) : OpenLift p := by
  induction h with
  | falsum =>
    exact ⟨Empty, inferInstance, _, _, _, Positive.verum, Positive.falsum, Positive.verum,
      fun _ _ => ⟨Empty.elim, trivial⟩, fun _ _ _ _ => by simp⟩
  | le t =>
    obtain ⟨η, _, r, C, hC, ht, hr⟩ := t.lift
    exact ⟨η, inferInstance, C, _, _, hC, Positive.le r, Positive.negLe r, ht,
      fun v w u h => by simp [hr v w u h]⟩
  | dvd m hm t =>
    obtain ⟨η, _, r, C, hC, ht, hr⟩ := t.lift
    exact ⟨η, inferInstance, C, _, _, hC, Positive.dvd m hm r, Positive.negDvd m hm r, ht,
      fun v w u h => by simp [hr v w u h]⟩
  | not _ ih =>
    classical
    obtain ⟨η, _, C, P, N, hC, hP, hN, ht, hr⟩ := ih
    exact ⟨η, inferInstance, C, N, P, hC, hN, hP, ht, fun v w u h => by
      rw [not_not]
      exact ⟨(hr v w u h).2, (hr v w u h).1⟩⟩
  | and _ _ hp hq =>
    classical
    obtain ⟨η, _, C, P, N, hC, hP, hN, ht, hr⟩ := hp
    obtain ⟨κ, _, D, Q, M, hD, hQ, hM, htot, hs⟩ := hq
    let e := liftLeft ι η κ
    let f := liftRight ι η κ
    refine ⟨η ⊕ κ, inferInstance, _, _, _, (hC.embed e).and (hD.embed f),
      (hP.embed e).and (hQ.embed f), (hN.embed e).or (hM.embed f), ?_, ?_⟩
    · intro v w
      obtain ⟨u, hu⟩ := ht v w
      obtain ⟨z, hz⟩ := htot v w
      exact ⟨Sum.elim u z, by
        simp only [e, f, elim_comp_left, elim_comp_right]
        exact ⟨hu, hz⟩⟩
    · intro v w u h
      simp only [e, f, elim_comp_left, elim_comp_right] at h ⊢
      have h₁ := hr v w (u ∘ Sum.inl) h.1
      have h₂ := hs v w (u ∘ Sum.inr) h.2
      tauto

/-- Elimination of a block of natural number quantifiers. -/
theorem CutOpen.quantify {α ι : Type} [Fintype ι] {p : ((α ⊕ ι) → ℕ) → Prop}
    (h : CutOpen p) : CutOpen fun v => ∃ w, p (Sum.elim v w) := by
  obtain ⟨η, _, C, P, _, hC, hP, _, ht, hr⟩ := h.lift
  obtain ⟨K, _, S, hS⟩ := (hC.and hP).dnf
  refine (CutOpen.iEx (fun k : K => (S k).project)).congr (fun v => ?_)
  constructor
  · rintro ⟨k, w, hw⟩
    have hh := (hS v w).mpr ⟨k,hw⟩
    let w₀ := w ∘ Sum.inl
    let u := w ∘ Sum.inr
    have he : Sum.elim w₀ u = w := Sum.elim_comp_inl_inr w
    refine ⟨w₀, (hr v w₀ u (he.symm ▸ hh.1)).1.mp ?_⟩
    rw [he]
    exact hh.2
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := ht v w
    obtain ⟨k,hk⟩ := (hS v (Sum.elim w u)).mp ⟨hu, (hr v w u hu).1.mpr hw⟩
    exact ⟨k, _, hk⟩

end Mo314643Pool

namespace Mo314643Pool

open Function Filter
open scoped Topology

/-- Exponential growth eventually exceeds every polynomial trace bound. -/
theorem exists_large_sample (c d : ℕ) : ∃ k : ℕ, c * (k+1)^d < 2^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)).comp
    (tendsto_add_atTop_nat 1)
  have h' := (tendsto_const_nhds (x := (c : ℝ) * 2) (f := atTop)).mul h
  rw [mul_zero] at h'
  obtain ⟨k,hk⟩ := (h'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  change (c : ℝ) * 2 * ((↑(k+1) : ℝ)^d / (2 : ℝ)^(k+1)) < 1 at hk
  rw [← mul_div_assoc] at hk
  have hh := (div_lt_one (by positivity : 0 < (2 : ℝ)^(k+1))).mp hk
  rw [pow_succ] at hh
  refine ⟨k, ?_⟩
  exact_mod_cast (show (c : ℝ) * (↑(k+1) : ℝ)^d < (2 : ℝ)^k by linarith)

theorem TraceBound.no_shattering {X Y : Type} {r : X → Y → Prop} (h : TraceBound r) :
    ∃ k : ℕ, ¬ ∃ pts : Fin k → X,
      ∀ s : Set (Fin k), ∃ y : Y, ∀ i, r (pts i) y ↔ i ∈ s := by
  classical
  obtain ⟨c,d,h⟩ := h
  obtain ⟨k,hk⟩ := exists_large_sample c d
  refine ⟨k, ?_⟩
  rintro ⟨pts, hs⟩
  obtain ⟨W, _, hW, v, hv⟩ := h k pts
  let tr (w : W) : Set (Fin k) := {i | v w i}
  have ht : Surjective tr := by
    intro s
    obtain ⟨y, hy⟩ := hs s
    obtain ⟨w, hw⟩ := hv y
    exact ⟨w, Set.ext fun i => (hw i).symm.trans (hy i)⟩
  have hc := Fintype.card_le_of_surjective tr ht
  rw [Fintype.card_set, Fintype.card_fin] at hc
  exact (hc.trans hW).not_gt hk

theorem CutTerm.tableBound {α β : Type} (t : CutTerm (α ⊕ β)) :
    TableBound fun (x : α → ℕ) (y : β → ℕ) => t.eval (Sum.elim x y) := by
  induction t with
  | lit z => exact TableBound.left (fun _ => z)
  | var i =>
    cases i with
    | inl i => exact TableBound.left (fun x : α → ℕ => x i)
    | inr i => exact TableBound.right (fun y : β → ℕ => y i)
  | fac i =>
    cases i with
    | inl i => exact TableBound.left (fun x : α → ℕ => fast (x i))
    | inr i => exact TableBound.right (fun y : β → ℕ => fast (y i))
  | add _ _ ht hs => exact ht.add hs
  | smul c _ ht => exact ht.smul c
  | cut _ d b ht =>
    exact ht.post_fastCut (fun n => if b then (fast (n+d) : ℤ) else (n+d : ℕ))

theorem CutOpen.traceBound {α β : Type} {p : ((α ⊕ β) → ℕ) → Prop} (h : CutOpen p) :
    TraceBound fun x y => p (Sum.elim x y) := by
  induction h with
  | le t => exact t.tableBound.nonpos
  | dvd m hm t => exact t.tableBound.dvd m hm
  | falsum =>
    exact ⟨1, 0, fun _ _ => ⟨Unit, inferInstance, by simp, fun _ _ => False,
      fun _ => ⟨(), fun _ => Iff.rfl⟩⟩⟩
  | not _ ih => exact ih.not
  | and _ _ hp hq => exact hp.and hq

end Mo314643Pool

namespace Mo314643Pool

open Function FirstOrder FirstOrder.Language
open scoped FirstOrder

def fastCode (v : ℕ × ℕ) : ℕ := fast (v.1 + v.2) + v.1

theorem fastCode_injective : Injective fastCode := by
  have block (n : ℕ) : fast n + n < fast (n + 1) := by
    rw [fast_succ, show n+2 = 1+(n+1) by omega, add_mul, one_mul]
    have h : fast n ≤ (n+1)*fast n := by
      simpa using Nat.mul_le_mul_right (fast n) (show 1 ≤ n+1 by omega)
    have hh := lt_fast n
    omega
  intro ⟨a, b⟩ ⟨c, d⟩ eq
  change fast (a + b) + a = fast (c + d) + c at eq
  have order (x y u v : ℕ) (h : x + y < u + v) :
      fast (x + y) + x < fast (u + v) + u := by
    calc
      fast (x + y) + x ≤ fast (x + y) + (x + y) := by omega
      _ < fast (x + y + 1) := block _
      _ ≤ fast (u + v) := fast_strictMono.monotone h
      _ ≤ _ := by omega
  have hsum : a + b = c + d :=
    le_antisymm (le_of_not_gt fun h => (order c d a b h).ne eq.symm)
      (le_of_not_gt fun h => (order a b c d h).ne eq)
  rw [hsum] at eq
  exact Prod.ext (by omega) (by omega)

/-- The factorial structure, with zero, one, addition, and strict order. -/
inductive FastFunction : ℕ → Type
  | zero : FastFunction 0
  | one : FastFunction 0
  | fac : FastFunction 1
  | add : FastFunction 2

abbrev fastLanguage : Language := ⟨FastFunction, OMA.S_mo_314643.RelationSymbol⟩

instance fastStructure : fastLanguage.Structure ℕ where
  funMap := fun {_} f => match f with
    | .zero => fun _ => 0
    | .one => fun _ => 1
    | .fac => fun v => fast (v 0)
    | .add => fun v => v 0 + v 1
  RelMap := fun {_} r => match r with
    | .lt => fun v => v 0 < v 1

private def fZero {α : Type} : fastLanguage.Term α := .func FastFunction.zero Fin.elim0
private def fOne {α : Type} : fastLanguage.Term α := .func FastFunction.one Fin.elim0
private def fFactorial {α : Type} (x : fastLanguage.Term α) : fastLanguage.Term α :=
  .func FastFunction.fac (fun _ => x)
private def fAdd {α : Type} (x y : fastLanguage.Term α) : fastLanguage.Term α :=
  .func FastFunction.add ![x,y]
private def fCode {α : Type} (x y : fastLanguage.Term α) : fastLanguage.Term α :=
  fAdd (fFactorial (fAdd x y)) x
private def fChain {α : Type} (x y k : fastLanguage.Term α) : fastLanguage.Term α :=
  fCode (fCode x y) k

@[simp] private theorem realize_fZero {α : Type} (v : α → ℕ) : fZero.realize v = 0 := rfl
@[simp] private theorem realize_fOne {α : Type} (v : α → ℕ) : fOne.realize v = 1 := rfl
@[simp] private theorem realize_fChain {α : Type} (v : α → ℕ)
    (x y k : fastLanguage.Term α) : (fChain x y k).realize v =
      chain fastCode ((x.realize v, y.realize v), k.realize v) := rfl
@[simp] private theorem realize_fAdd {α : Type} (v : α → ℕ) (x y : fastLanguage.Term α) :
    (fAdd x y).realize v = x.realize v + y.realize v := rfl

/-- A formula for the graph of the completed factorial pairing. -/
noncomputable def fastPairGraph : fastLanguage.Formula (Option (Fin 2)) :=
  let a : fastLanguage.Term (Option (Fin 2)) := .var (some 0)
  let b : fastLanguage.Term (Option (Fin 2)) := .var (some 1)
  let c : fastLanguage.Term (Option (Fin 2)) := .var none
  let b' := b.relabel (Sum.inl : _ → _ ⊕ Fin 3)
  let c' := c.relabel (Sum.inl : _ → _ ⊕ Fin 3)
  let p₁ : fastLanguage.Term (_ ⊕ Fin 3) := .var (Sum.inr 0)
  let p₂ : fastLanguage.Term (_ ⊕ Fin 3) := .var (Sum.inr 1)
  let k : fastLanguage.Term (_ ⊕ Fin 3) := .var (Sum.inr 2)
  let occup := Formula.iExs (Fin 3) ((fChain p₁ p₂ k).equal b')
  let sh := Formula.iExs (Fin 3)
    (((fChain p₁ p₂ k).equal b') ⊓ ((fChain p₁ p₂ (fAdd k fOne)).equal c'))
  let head := Formula.iExs Unit
    (((a.relabel Sum.inl).equal (fAdd (.var (Sum.inr ())) fOne)) ⊓
     ((fChain (.var (Sum.inr ())) (b.relabel Sum.inl) fZero).equal (c.relabel Sum.inl)))
  (a.equal fZero ⊓ ((occup.not ⊓ b.equal c) ⊔ sh)) ⊔ head

private theorem exists_fast_chain_iff (b : ℕ) :
    (∃ v : Fin 3 → ℕ, chain fastCode ((v 0, v 1), v 2) = b) ↔ ∃ v, chain fastCode v = b := by
  constructor
  · rintro ⟨v, h⟩; exact ⟨((v 0, v 1), v 2), h⟩
  · rintro ⟨⟨⟨a, b⟩, k⟩, h⟩; exact ⟨![a, b, k], h⟩

private theorem exists_fast_shift_iff (b c : ℕ) :
    (∃ v : Fin 3 → ℕ, chain fastCode ((v 0, v 1), v 2) = b ∧
      chain fastCode ((v 0, v 1), v 2 + 1) = c) ↔
    ∃ w k, chain fastCode (w, k) = b ∧ chain fastCode (w, k + 1) = c := by
  constructor
  · rintro ⟨v, h, h'⟩; exact ⟨(v 0, v 1), v 2, h, h'⟩
  · rintro ⟨⟨a, b⟩, k, h, h'⟩; exact ⟨![a, b, k], h, h'⟩

theorem fastPairGraph_realize (v : Option (Fin 2) → ℕ) : fastPairGraph.Realize v ↔
    completePair fastCode fastCode_injective (v (some 0), v (some 1)) = v none := by
  rw [completePair_graph]
  simp only [fastPairGraph, Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    Term.realize_var, Formula.realize_not, Formula.realize_iExs, realize_fZero, realize_fOne,
    realize_fChain, realize_fAdd, Term.realize_relabel, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, exists_fast_chain_iff, exists_fast_shift_iff]
  constructor
  · exact fun h => h.imp_right (fun ⟨u, hu⟩ => ⟨u (), hu⟩)
  · exact fun h => h.imp_right (fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩)

/-- The completed factorial pairing is a definable function in the factorial structure. -/
theorem fastPair_definable :
    (∅ : Set ℕ).DefinableFun fastLanguage
      (fun v : Fin 2 → ℕ => completePair fastCode fastCode_injective (v 0, v 1)) := by
  rw [Set.empty_definableFun_iff]
  refine ⟨fastPairGraph, ?_⟩
  ext v
  exact (fastPairGraph_realize v).symm

theorem fastPair_hasNIP (hn : NipOnNat fastLanguage) :
    OMA.S_mo_314643.HasNIP (completePair fastCode fastCode_injective) := by
  change @NipOnNat OMA.S_mo_314643.pairingLanguage
    (OMA.S_mo_314643.pairingStructure (completePair fastCode fastCode_injective))
  refine @nipOfDefinableReduct _ fastLanguage
    (OMA.S_mo_314643.pairingStructure (completePair fastCode fastCode_injective))
    fastStructure ?_ ?_ hn
  · intro n f
    cases f with
    | add => exact Set.DefinableFun.fun_symbol (L := fastLanguage) FastFunction.add
    | pair => exact fastPair_definable
  · intro n r
    cases r with
    | lt =>
      apply Set.empty_definable_iff.mpr
      refine ⟨Relations.formula (L := fastLanguage) OMA.S_mo_314643.RelationSymbol.lt Term.var, ?_⟩
      rfl


end Mo314643Pool

namespace Mo314643Pool

open Function FirstOrder FirstOrder.Language

theorem CutOpen.lt {α : Type} (t s : CutTerm α) :
    CutOpen fun v => t.eval v < s.eval v :=
  (le (s.sub t)).not.congr (fun v => by simp)

/-- Substitute finitely many natural-valued functions given by their graphs. -/
theorem CutOpen.graphSubst {α ι : Type} [Fintype ι]
    (f : ι → (α → ℕ) → ℕ)
    (hf : ∀ i, CutOpen fun v : (α ⊕ Unit) → ℕ => f i (v ∘ Sum.inl) = v (Sum.inr ()))
    {p : ((α ⊕ ι) → ℕ) → Prop} (hp : CutOpen p) :
    CutOpen fun v => p (Sum.elim v (fun i => f i v)) := by
  let g (i : ι) : α ⊕ Unit → α ⊕ ι := Sum.elim Sum.inl (fun _ => Sum.inr i)
  have h : CutOpen fun v : (α ⊕ ι) → ℕ => ∀ i, f i (v ∘ Sum.inl) = v (Sum.inr i) :=
    iAll (fun i => ((hf i).rename (g i)).congr (fun _ => Iff.rfl))
  refine (h.and hp).quantify.congr (fun v => ?_)
  change (∃ w : ι → ℕ, (∀ i, f i v = w i) ∧ p (Sum.elim v w)) ↔ _
  constructor
  · rintro ⟨w, hw, h⟩
    simpa only [← funext hw] using h
  · exact fun hv => ⟨_, fun _ => rfl, hv⟩

private theorem CutOpen.fastSymbolGraph {α : Type} {n : ℕ} (f : fastLanguage.Functions n) :
    CutOpen fun v : ((α ⊕ Unit) ⊕ Fin n) → ℕ =>
      Structure.funMap (L := fastLanguage) f (v ∘ Sum.inr) = v (Sum.inl (Sum.inr ())) := by
  cases f with
  | zero =>
    refine (eq (.lit 0) (.var (Sum.inl (Sum.inr ())))).congr (fun v => ?_)
    change (0 : ℤ) = (v _ : ℤ) ↔ (0 : ℕ) = v _
    exact_mod_cast Iff.rfl
  | one =>
    refine (eq (.lit 1) (.var (Sum.inl (Sum.inr ())))).congr (fun v => ?_)
    change (1 : ℤ) = (v _ : ℤ) ↔ (1 : ℕ) = v _
    exact_mod_cast Iff.rfl
  | fac =>
    refine (eq (.fac (Sum.inr 0)) (.var (Sum.inl (Sum.inr ())))).congr (fun v => ?_)
    change ((fast (v (Sum.inr 0)) : ℤ) = (v _ : ℤ)) ↔ fast (v (Sum.inr 0)) = v _
    exact_mod_cast Iff.rfl
  | add =>
    refine (eq (.add (.var (Sum.inr 0)) (.var (Sum.inr 1))) (.var (Sum.inl (Sum.inr ())))).congr
      (fun v => ?_)
    change ((v (Sum.inr 0) : ℤ) + (v (Sum.inr 1) : ℤ) = (v _ : ℤ)) ↔
      v (Sum.inr 0) + v (Sum.inr 1) = v _
    exact_mod_cast Iff.rfl

theorem CutOpen.fastTermGraph {α : Type} (t : fastLanguage.Term α) :
    CutOpen fun v : (α ⊕ Unit) → ℕ => t.realize (v ∘ Sum.inl) = v (Sum.inr ()) := by
  induction t with
  | var i =>
    refine (eq (.var (Sum.inl i)) (.var (Sum.inr ()))).congr (fun v => ?_)
    change (v (Sum.inl i) : ℤ) = v (Sum.inr ()) ↔ v (Sum.inl i) = v (Sum.inr ())
    exact_mod_cast Iff.rfl
  | @func n f ts ih =>
    let g : α ⊕ Unit → (α ⊕ Unit) ⊕ Unit := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    have hf (i : Fin n) : CutOpen fun v : ((α ⊕ Unit) ⊕ Unit) → ℕ =>
        (ts i).realize ((v ∘ Sum.inl) ∘ Sum.inl) = v (Sum.inr ()) :=
      ((ih i).rename g).congr (fun _ => Iff.rfl)
    exact (graphSubst (fun i v => (ts i).realize (v ∘ Sum.inl)) hf
      (fastSymbolGraph f)).congr (fun _ => Iff.rfl)

/-- Every first-order formula in the factorial structure evaluates to a
quantifier-free predicate in the cut language. -/
theorem CutOpen.fastBoundedFormula {α : Type} {n : ℕ} (φ : fastLanguage.BoundedFormula α n) :
    CutOpen fun v : (α ⊕ Fin n) → ℕ => φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  induction φ with
  | falsum => exact falsum
  | @equal n t s =>
    let ts : Fin 2 → fastLanguage.Term (α ⊕ Fin n) := ![t,s]
    have h : CutOpen fun v : ((α ⊕ Fin n) ⊕ Fin 2) → ℕ =>
        v (Sum.inr 0) = v (Sum.inr 1) := by
      refine (eq (.var (Sum.inr 0)) (.var (Sum.inr 1))).congr (fun v => ?_)
      change (v (Sum.inr 0) : ℤ) = (v (Sum.inr 1) : ℤ) ↔ v (Sum.inr 0) = v (Sum.inr 1)
      exact_mod_cast Iff.rfl
    refine (graphSubst (fun i v => (ts i).realize v) (fun i => fastTermGraph (ts i)) h).congr ?_
    intro v
    simp [BoundedFormula.Realize, Sum.elim_comp_inl_inr, ts]
  | @rel n l r ts =>
    cases r with
    | lt =>
      have h : CutOpen fun v : ((α ⊕ Fin n) ⊕ Fin 2) → ℕ =>
          v (Sum.inr 0) < v (Sum.inr 1) := by
        refine (lt (.var (Sum.inr 0)) (.var (Sum.inr 1))).congr (fun v => ?_)
        change (v (Sum.inr 0) : ℤ) < (v (Sum.inr 1) : ℤ) ↔ v (Sum.inr 0) < v (Sum.inr 1)
        exact_mod_cast Iff.rfl
      refine (graphSubst (fun i v => (ts i).realize v) (fun i => fastTermGraph (ts i)) h).congr ?_
      intro v
      simp only [BoundedFormula.Realize, Sum.elim_comp_inl_inr, Sum.elim_inr]
      rfl
  | imp φ ψ hφ hψ =>
    classical
    exact (hφ.not.or hψ).congr (fun v => by simp [BoundedFormula.realize_imp, imp_iff_not_or])
  | @all n φ ih =>
    classical
    let g : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Unit :=
      Sum.elim (Sum.inl ∘ Sum.inl)
        (Fin.lastCases (Sum.inr ()) (Sum.inl ∘ Sum.inr))
    refine (((ih.rename g).not.quantify).not).congr (fun v => ?_)
    have he (u : Unit → ℕ) :
        (Sum.elim v u ∘ g) ∘ Sum.inr = Fin.snoc (v ∘ Sum.inr) (u ()) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [g, Function.comp_def, Fin.snoc_last]
      · simp [g, Function.comp_def, Fin.snoc_castSucc]
    have hl (u : Unit → ℕ) : (Sum.elim v u ∘ g) ∘ Sum.inl = v ∘ Sum.inl := rfl
    simp only [hl, he, not_exists, not_not, BoundedFormula.realize_all]
    exact ⟨fun h x => h (fun _ => x), fun h u => h (u ())⟩

theorem CutOpen.fastFormula {α : Type} (φ : fastLanguage.Formula α) :
    CutOpen fun v => φ.Realize v := by
  refine ((fastBoundedFormula φ).rename (Sum.elim id Fin.elim0)).congr (fun v => ?_)
  unfold Formula.Realize
  rw [show (v ∘ Sum.elim id (Fin.elim0 : Fin 0 → α)) ∘ Sum.inl = v by rfl]
  exact (congrArg (fun w : Fin 0 → ℕ => BoundedFormula.Realize φ v w)
    (Subsingleton.elim _ _)).to_iff

theorem fast_hasNIP : NipOnNat fastLanguage := by
  intro a b φ
  exact (CutOpen.fastFormula φ).traceBound.no_shattering

theorem factorial_pair_hasNIP :
    OMA.S_mo_314643.HasNIP (completePair fastCode fastCode_injective) :=
  fastPair_hasNIP fast_hasNIP

end Mo314643Pool

theorem OMA.solution : type_of% @OMA.S_mo_314643.main := by
  exact ⟨Mo314643Pool.completePair Mo314643Pool.fastCode Mo314643Pool.fastCode_injective,
    Mo314643Pool.factorial_pair_hasNIP⟩
