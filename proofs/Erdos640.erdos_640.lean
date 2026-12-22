import FormalConjectures.ErdosProblems.«640»
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Log
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Unconditional Disproof of Erdos Problem 640 and Gyarfas's Path-Colour Conjecture

We resolve Erdos Problem 640 (posed by Paul Erdos and Andras Hajnal in 1997) and Andras
Gyarfas's 1997 Path-Colour Conjecture in the negative. Using a completely deterministic
antipodal sphere-graded Zykov-Burling tower over the `l_infty` unit sphere `Sigma^D` —
powered by an asymmetric compact cover subadditivity inequality for symmetric category
(evaluated without algebraic topology via a self-contained finite cubical Tucker-Fan parity
proof) and recursive signed antipodal drift — we construct, for all integers `N ≥ 3`,
`t ≥ 1`, and `g ≥ 3`, a finite connected simple graph `G` of chromatic number `N` and odd
girth strictly greater than `g` (in particular triangle-free) in which every union of at most
`t` simple paths induces a `3`-colorable subgraph, and hence every simple cycle (odd or even)
induces a subgraph of chromatic number at most `3`.

Consequently `Erdos640.erdos_640` is false (failing for every `k ≥ 4` and holding if and only
if `k = 3`, with sharp threshold `N = 3`), Gyarfas's Path-Colour Conjecture (1997,
Conjecture 2; 2023, Question 1.6; Cameron-Clow 2025, Conjecture 1.1) is false even for
connected graphs of arbitrarily large odd girth, and Cameron-Clow Conjecture 7.6 (2025) holds
in the strong fixed-`r(G) = 3` form. We complement these constructions with the exact closed
form of the category-dimension sequence `d_M`, a parity-lossless pointwise reduction from odd
cycles to paths, a finite-order depth-first heavy-path bound `χ(G) ≤ r(G) (⌊log_2 n⌋ + 1)`
sharpening the Randerath-Schiermeyer base `8/7` to `2`, and sharp positive `χ`-bounds for
bounded independence number and induced-`P_l`-free graphs.
-/

open SimpleGraph

namespace Erdos640

/- ### Public definitions -/

/-- A vertex subset `X` is a union of the supports of at most `t` simple paths in `G`. -/
def IsPathUnion {V : Type*} (G : SimpleGraph V) (t : ℕ) (X : Set V) : Prop :=
  ∃ m : ℕ, m ≤ t ∧ ∃ (a b : Fin m → V) (p : ∀ i : Fin m, G.Walk (a i) (b i)),
    (∀ i : Fin m, (p i).IsPath) ∧ X = {x : V | ∃ i : Fin m, x ∈ (p i).support}

/-- Every union of at most `t` simple paths in `G` induces an `r`-colorable subgraph. -/
def HasBoundedMultiPathChromatic {V : Type*} (G : SimpleGraph V) (t r : ℕ) : Prop :=
  ∀ X : Set V, IsPathUnion G t X → (G.induce X).Colorable r

/-- Every simple path in `G` induces an `r`-colorable subgraph (Gyarfas's invariant `r(G) ≤ r`). -/
def HasBoundedPathChromatic {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → (G.induce {x | x ∈ p.support}).Colorable r

/-- Every odd cycle in `G` has length strictly greater than `g`. -/
def HasOddGirthGt {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → g < p.length

/-- The graph `G` contains no induced path on `l` vertices. -/
def IsInducedPathFree {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ¬ ∃ f : Fin l → V, Function.Injective f ∧
    ∀ i j : Fin l, G.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

/-- The category-dimension recursion `d_2 = 0`, `d_{M+1} = M * d_M + M * (M - 1) / 2` (`M ≥ 2`),
extended by `d_0 = d_1 = 0`. -/
def categoryDim : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | M + 3 => (M + 2) * categoryDim (M + 2) + (M + 2) * (M + 1) / 2

/- ### Section 1: Self-contained finite cubical Tucker-Fan parity theorem -/

private def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

private theorem boolSign_abs (b : Bool) : |boolSign b| = 1 := by
  cases b <;> rfl

private theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> rfl

private theorem boolSign_inj {a b : Bool} (h : boolSign a = boolSign b) : a = b := by
  cases a <;> cases b <;> simp [boolSign] at h ⊢

private theorem card_even_of_fpf_invol {α : Type*} (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases he : S = ∅
    · subst he; rw [Finset.card_empty] at hn; subst hn; exact Even.zero
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let T : Finset α := (S.erase x).erase (f x)
      have hxT : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
      have hcard : S.card = T.card + 2 := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : T.card + 1 = (S.erase x).card := Finset.card_erase_add_one hxT
        omega
      have hTmem : ∀ y ∈ T, f y ∈ T := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro h; apply hy2; rw [← hinv y hyS, h, hinv x hx]
        · intro h; apply hy1; rw [← hinv y hyS, h]
      have hTev : Even T.card := ih T.card (by omega) T
        hTmem (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy => hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) rfl
      rw [← hn, hcard]
      exact hTev.add ⟨1, rfl⟩

private def isValidCoord (K : ℕ) (b : ℤ) (s : Bool) : Prop :=
  0 ≤ boolSign s * b ∧ |b + boolSign s| ≤ (K : ℤ)

private theorem isValidCoord_bounds {K : ℕ} {b : ℤ} {s : Bool} (h : isValidCoord K b s) :
    |b| < (K : ℤ) ∧ |b| ≤ (K : ℤ) := by
  obtain ⟨h1, h2⟩ := h
  cases s
  · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h1 h2
    rw [abs_le] at h2
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩
  · simp only [boolSign, ↓reduceIte, one_mul] at h1 h2
    rw [abs_le] at h2
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩

private theorem isValidCoord_compat {K : ℕ} {b : ℤ} {s : Bool} (h : isValidCoord K b s)
    (c1 c2 : Bool) :
    |(b + if c1 then boolSign s else 0) - (b + if c2 then boolSign s else 0)| ≤ 1 ∧
      0 ≤ (b + if c1 then boolSign s else 0) * (b + if c2 then boolSign s else 0) := by
  obtain ⟨h1, _⟩ := h
  cases s <;> cases c1 <;> cases c2 <;> simp only [boolSign, Bool.false_eq_true, ↓reduceIte,
    add_zero, sub_self, abs_zero, zero_le_one, true_and] at h1 ⊢
  · exact mul_self_nonneg b
  · exact ⟨by rw [abs_le]; omega, mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)⟩
  · exact ⟨by rw [abs_le]; omega, mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)⟩
  · exact mul_self_nonneg (b + -1)
  · exact mul_self_nonneg b
  · exact ⟨by rw [abs_le]; omega, mul_nonneg (by omega) (by omega)⟩
  · exact ⟨by rw [abs_le]; omega, mul_nonneg (by omega) (by omega)⟩
  · exact mul_self_nonneg (b + 1)

private noncomputable def permFinset (d : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  ((Finset.univ : Finset (Fin d → Fin d)).filter Function.Bijective).attach.image
    fun f => Equiv.ofBijective f.1 (Finset.mem_filter.mp f.2).2

private theorem mem_permFinset {d : ℕ} (p : Equiv.Perm (Fin d)) : p ∈ permFinset d := by
  have hp : (p : Fin d → Fin d) ∈ (Finset.univ : Finset (Fin d → Fin d)).filter Function.Bijective
    :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.bijective⟩
  refine Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, ?_⟩
  ext x; rfl

private abbrev OrthoRaw (d : ℕ) := (Fin d → ℤ) × (Fin d → Bool) × Equiv.Perm (Fin d)

private def isOrtho (d K : ℕ) (o : OrthoRaw d) : Prop :=
  ∀ i : Fin d, isValidCoord K (o.1 i) (o.2.1 i)

private instance instDecidableIsValidCoord (K : ℕ) (b : ℤ) (s : Bool) :
    Decidable (isValidCoord K b s) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance instDecidableIsOrtho (d K : ℕ) (o : OrthoRaw d) :
    Decidable (isOrtho d K o) :=
  inferInstanceAs (Decidable (∀ _, _))

private noncomputable def orthoFinset (d K : ℕ) : Finset (OrthoRaw d) :=
  ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ
    (Finset.univ ×ˢ permFinset d)).filter (isOrtho d K)

private theorem mem_orthoFinset {d K : ℕ} {o : OrthoRaw d} :
    o ∈ orthoFinset d K ↔ isOrtho d K o := by
  simp only [orthoFinset, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_univ, mem_permFinset, and_true]
  exact ⟨fun h => h.2, fun h => ⟨fun i => abs_le.mp (isValidCoord_bounds (h i)).2, h⟩⟩

private def orthoVert {d : ℕ} (o : OrthoRaw d) (t : Fin (d + 1)) (i : Fin d) : ℤ :=
  o.1 i + if (o.2.2.symm i).1 < t.1 then boolSign (o.2.1 i) else 0

private theorem orthoVert_in_cube {d K : ℕ} {o : OrthoRaw d} (ho : isOrtho d K o)
    (t : Fin (d + 1)) (i : Fin d) : |orthoVert o t i| ≤ (K : ℤ) := by
  unfold orthoVert
  split_ifs
  · exact (ho i).2
  · rw [add_zero]; exact (isValidCoord_bounds (ho i)).2

private theorem orthoVert_compat {d K : ℕ} {o : OrthoRaw d} (ho : isOrtho d K o)
    (t1 t2 : Fin (d + 1)) (i : Fin d) :
    |orthoVert o t1 i - orthoVert o t2 i| ≤ 1 ∧ 0 ≤ orthoVert o t1 i * orthoVert o t2 i := by
  have hc := isValidCoord_compat (ho i)
    (if (o.2.2.symm i).1 < t1.1 then true else false)
    (if (o.2.2.symm i).1 < t2.1 then true else false)
  dsimp only [orthoVert]
  by_cases h1 : (o.2.2.symm i).1 < t1.1 <;> by_cases h2 : (o.2.2.symm i).1 < t2.1 <;>
    simpa only [h1, h2, ↓reduceIte, Bool.false_eq_true] using hc

private def rotLeftPerm (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : k.1 < d then ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else 0
  invFun k := if k.1 = 0 then Fin.last d else ⟨k.1 - 1, by have := k.2; omega⟩
  left_inv k := by
    have hk := k.2; dsimp only
    by_cases h1 : k.1 < d
    · have hs : (if h : k.1 < d then (⟨k.1 + 1, Nat.succ_lt_succ h⟩ : Fin (d + 1)) else 0) =
          ⟨k.1 + 1, Nat.succ_lt_succ h1⟩ := dif_pos h1
      rw [hs]; ext; dsimp
    · have hs : (if h : k.1 < d then (⟨k.1 + 1, Nat.succ_lt_succ h⟩ : Fin (d + 1)) else 0) = 0 :=
        dif_neg h1
      rw [hs]; ext; simp only [Fin.val_zero, ↓reduceIte, Fin.val_last]; omega
  right_inv k := by
    have hk := k.2; dsimp only
    by_cases h1 : k.1 = 0
    · have hs : (if k.1 = 0 then Fin.last d else (⟨k.1 - 1, by omega⟩ : Fin (d + 1))) =
          Fin.last d := if_pos h1
      rw [hs]; ext; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_zero]; omega
    · have hs : (if k.1 = 0 then Fin.last d else (⟨k.1 - 1, by omega⟩ : Fin (d + 1))) =
          ⟨k.1 - 1, by omega⟩ := if_neg h1
      rw [hs]; have hlt : k.1 - 1 < d := by omega
      rw [dif_pos hlt]; ext; dsimp; omega

private def isBulkBdry {d : ℕ} (K : ℕ) (x : OrthoRaw (d + 1) × Fin (d + 2)) : Prop :=
  x.2 = 0 ∧ |x.1.1 (x.1.2.2 0) + boolSign (x.1.2.1 (x.1.2.2 0))| = (K : ℤ)

private instance instDecidableIsBulkBdry {d : ℕ} (K : ℕ)
    (x : OrthoRaw (d + 1) × Fin (d + 2)) : Decidable (isBulkBdry K x) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def bulkInv {d : ℕ} (x : OrthoRaw (d + 1) × Fin (d + 2)) :
    OrthoRaw (d + 1) × Fin (d + 2) :=
  let b := x.1.1
  let s := x.1.2.1
  let p := x.1.2.2
  let r := x.2
  if hr0 : r.1 = 0 then
    let j0 := p 0
    ((Function.update b j0 (b j0 + boolSign (s j0)), s, p * rotLeftPerm d), Fin.last (d + 1))
  else if hrl : r.1 < d + 1 then
    let a : Fin (d + 1) := ⟨r.1 - 1, by omega⟩
    let c : Fin (d + 1) := ⟨r.1, hrl⟩
    ((b, s, p * Equiv.swap a c), r)
  else
    let jd := p (Fin.last d)
    if b jd = 0 then
      ((b, Function.update s jd (!s jd), p), Fin.last (d + 1))
    else
      ((Function.update b jd (b jd - boolSign (s jd)), s, p * (rotLeftPerm d).symm), 0)

private theorem orthoVert_inj {d : ℕ} (o : OrthoRaw d) : Function.Injective (orthoVert o) := by
  intro t1 t2 h
  by_contra hne
  wlog hlt : t1.1 < t2.1 generalizing t1 t2
  · exact this h.symm (Ne.symm hne) (by omega)
  have hk : t1.1 < d := by omega
  let i := o.2.2 ⟨t1.1, hk⟩
  have hsym : (o.2.2.symm i).1 = t1.1 := by simp only [i, Equiv.symm_apply_apply]
  have hi := congrFun h i
  simp only [orthoVert, hsym, lt_self_iff_false, ↓reduceIte, hlt, add_zero] at hi
  have habs := boolSign_abs (o.2.1 i)
  have hi' : boolSign (o.2.1 i) = 0 := by linarith
  rw [hi'] at habs; norm_num at habs

private theorem bulkInv_props {d K : ℕ} (hK : 1 ≤ K) (x : OrthoRaw (d + 1) × Fin (d + 2))
    (ho : isOrtho (d + 1) K x.1) (hnb : ¬ isBulkBdry K x) :
    isOrtho (d + 1) K (bulkInv x).1 ∧ ¬ isBulkBdry K (bulkInv x) ∧
      bulkInv (bulkInv x) = x ∧ bulkInv x ≠ x ∧
      (∀ t : Fin (d + 1),
        orthoVert (bulkInv x).1 ((bulkInv x).2.succAbove t) =
          orthoVert x.1 (x.2.succAbove t)) := by
  rcases x with ⟨⟨b, s, p⟩, r⟩
  by_cases hr0 : r.1 = 0
  · have hr_eq : r = 0 := Fin.ext hr0
    have hnb' : |b (p 0) + boolSign (s (p 0))| ≠ (K : ℤ) := fun hc => hnb ⟨hr_eq, hc⟩
    have hj0 := ho (p 0)
    have hltK : |b (p 0) + boolSign (s (p 0))| < (K : ℤ) := lt_of_le_of_ne hj0.2 hnb'
    have hne0 : b (p 0) + boolSign (s (p 0)) ≠ 0 := by
      obtain ⟨h1, _⟩ := hj0
      cases hs : s (p 0) <;> simp [hs, boolSign] at h1 ⊢ <;> omega
    have ho' : isOrtho (d + 1) K
        (Function.update b (p 0) (b (p 0) + boolSign (s (p 0))), s, p * rotLeftPerm d) := by
      intro i
      by_cases hi : i = p 0
      · subst hi; simp only [Function.update_self, isValidCoord]
        obtain ⟨h1, _⟩ := hj0
        have hKz : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
        cases hs : s (p 0)
        · simp only [hs, boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h1 hltK ⊢
          rw [abs_lt] at hltK
          exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith⟩
        · simp only [hs, boolSign, ↓reduceIte, one_mul] at h1 hltK ⊢
          rw [abs_lt] at hltK
          exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith⟩
      · simp only [Function.update_of_ne hi]; exact ho i
    have hlast_ne : (Fin.last (d + 1) : Fin (d + 2)).1 ≠ 0 := by simp [Fin.last]
    have hlast_nlt : ¬ (Fin.last (d + 1) : Fin (d + 2)).1 < d + 1 := by simp [Fin.last]
    have hrot_last : (p * rotLeftPerm d) (Fin.last d) = p 0 := by
      simp [Equiv.Perm.mul_apply, rotLeftPerm, Fin.last]
    have hbx : bulkInv ((b, s, p), r) =
        ((Function.update b (p 0) (b (p 0) + boolSign (s (p 0))), s, p * rotLeftPerm d),
          Fin.last (d + 1)) := by simp [bulkInv, hr0]
    refine ⟨by rw [hbx]; exact ho', ?_, ?_, ?_, ?_⟩
    · rw [hbx]; rintro ⟨h1, _⟩; exact hlast_ne (congrArg Fin.val h1)
    · rw [hbx]
      simp only [bulkInv, hlast_ne, ↓reduceDIte, hlast_nlt, hrot_last, Function.update_self,
        hne0, ↓reduceIte, add_sub_cancel_right, hr_eq]
      have hupd : Function.update (Function.update b (p 0) (b (p 0) + boolSign (s (p 0))))
          (p 0) (b (p 0)) = b := by
        rw [Function.update_idem, Function.update_eq_self]
      have hpmul : p * rotLeftPerm d * (rotLeftPerm d).symm = p := by
        ext k; simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
      rw [hupd, hpmul]
    · rw [hbx]; intro heq
      have := congrArg (fun z => z.2.1) heq; simp [hr0, Fin.last] at this
    · intro t; rw [hbx]; subst hr_eq; ext i
      simp only [orthoVert, Fin.succAbove_last, Fin.succAbove_zero, Fin.val_castSucc,
        Fin.val_succ, Equiv.Perm.mul_def]
      by_cases hi : i = p 0
      · subst hi
        have ht := t.2
        have hsym : ((rotLeftPerm d).symm (p.symm (p 0))).1 = d := by
          simp only [Equiv.symm_apply_apply]; rfl
        have hsym0 : (p.symm (p 0)).1 = 0 := by simp only [Equiv.symm_apply_apply, Fin.val_zero]
        have hnd : ¬ d < t.1 := by omega
        have h0lt : 0 < t.1 + 1 := Nat.succ_pos t.1
        simp only [Function.update_self, Equiv.symm_trans_apply, hsym, hnd, ↓reduceIte, add_zero,
          hsym0, h0lt]
      · have hne_p0 : p.symm i ≠ 0 := fun hc => hi (by simpa using congrArg p hc)
        have hpos : 0 < (p.symm i).1 := Nat.pos_of_ne_zero (fun hc => hne_p0 (Fin.ext hc))
        have hne0' : (p.symm i).1 ≠ 0 := by omega
        have hsym : ((rotLeftPerm d).symm (p.symm i)).1 = (p.symm i).1 - 1 := by
          change (if (p.symm i).1 = 0 then Fin.last d else ⟨(p.symm i).1 - 1, _⟩).1 = _
          simp only [hne0', ↓reduceIte]
        simp only [Function.update_of_ne hi, Equiv.symm_trans_apply, hsym]
        congr 1
        by_cases hcmp : (p.symm i).1 - 1 < t.1
        · have hcmp2 : (p.symm i).1 < t.1 + 1 := by omega
          simp only [hcmp, hcmp2, ↓reduceIte]
        · have hcmp2 : ¬ (p.symm i).1 < t.1 + 1 := by omega
          simp only [hcmp, hcmp2, ↓reduceIte]
  · by_cases hrl : r.1 < d + 1
    · let a : Fin (d + 1) := ⟨r.1 - 1, by omega⟩
      let c : Fin (d + 1) := ⟨r.1, hrl⟩
      have hac : a ≠ c := fun hc => by have := congrArg Fin.val hc; dsimp [a, c] at this; omega
      have hbx : bulkInv ((b, s, p), r) = ((b, s, p * Equiv.swap a c), r) := by
        simp [bulkInv, hr0, hrl, a, c]
      refine ⟨by rw [hbx]; exact ho, ?_, ?_, ?_, ?_⟩
      · rw [hbx]; rintro ⟨h1, _⟩; exact hr0 (congrArg Fin.val h1)
      · rw [hbx]; simp [bulkInv, hr0, hrl, a, c, mul_assoc]
      · rw [hbx]; intro heq
        have hp : p * Equiv.swap a c = p := by
          have := congrArg (fun z => z.1.2.2) heq; exact this
        have hsw : Equiv.swap a c = 1 := mul_left_cancel (hp.trans (mul_one p).symm)
        have := Equiv.Perm.ext_iff.mp hsw a
        simp [Equiv.swap_apply_left] at this
        exact hac this.symm
      · intro t; rw [hbx]; ext i
        simp only [orthoVert, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
        congr 1
        have hiff : (Equiv.swap a c (p.symm i)).1 < (r.succAbove t).1 ↔
            (p.symm i).1 < (r.succAbove t).1 := by
          have hne_r : (r.succAbove t).1 ≠ r.1 := fun hc =>
            Fin.succAbove_ne r t (Fin.ext hc)
          by_cases h1 : p.symm i = a
          · rw [h1, Equiv.swap_apply_left]; dsimp [a, c]; omega
          · by_cases h2 : p.symm i = c
            · rw [h2, Equiv.swap_apply_right]; dsimp [a, c]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp only [hiff]
    · have hr_val : r.1 = d + 1 := by omega
      have hr_eq : r = Fin.last (d + 1) := Fin.ext hr_val
      let jd := p (Fin.last d)
      by_cases hbz : b jd = 0
      · have hbx : bulkInv ((b, s, p), r) =
            ((b, Function.update s jd (!s jd), p), Fin.last (d + 1)) := by
          simp [bulkInv, hr0, hrl, jd, hbz]
        have ho' : isOrtho (d + 1) K (b, Function.update s jd (!s jd), p) := by
          intro i
          by_cases hi : i = jd
          · subst hi
            simp only [isValidCoord, Function.update_self, hbz, mul_zero, le_refl, zero_add,
              boolSign_abs, true_and]
            exact_mod_cast hK
          · simp only [Function.update_of_ne hi]; exact ho i
        refine ⟨by rw [hbx]; exact ho', ?_, ?_, ?_, ?_⟩
        · rw [hbx]; rintro ⟨h1, _⟩; simp [Fin.last] at h1
        · rw [hbx]
          have h1 : ¬ (Fin.last (d + 1) : Fin (d + 2)).1 = 0 := by simp [Fin.last]
          have h2 : ¬ (Fin.last (d + 1) : Fin (d + 2)).1 < d + 1 := by simp [Fin.last]
          have hbz' : b (p (Fin.last d)) = 0 := hbz
          simp only [bulkInv, h1, ↓reduceDIte, h2, hbz', ↓reduceIte, hr_eq]
          have hupd : Function.update (Function.update s jd (!s jd)) jd
              (!Function.update s jd (!s jd) jd) = s := by
            rw [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
          rw [hupd]
        · rw [hbx]; intro heq
          have hs := congrFun (congrArg (fun z => z.1.2.1) heq) jd
          simp [Function.update_self] at hs
        · intro t; rw [hbx, hr_eq]; ext i
          simp only [orthoVert, Fin.succAbove_last, Fin.val_castSucc]
          by_cases hi : i = jd
          · subst hi
            have hsym : (p.symm jd).1 = d := by simp [jd, Fin.last]
            simp [hsym, show ¬ d < t.1 by omega]
          · simp [Function.update_of_ne hi]
      · have hbx : bulkInv ((b, s, p), r) =
            ((Function.update b jd (b jd - boolSign (s jd)), s, p * (rotLeftPerm d).symm), 0) := by
          simp [bulkInv, hr0, hrl, jd, hbz]
        have hjd := ho jd
        have hbj_lt : |b jd| < (K : ℤ) := (isValidCoord_bounds hjd).1
        have ho' : isOrtho (d + 1) K
            (Function.update b jd (b jd - boolSign (s jd)), s, p * (rotLeftPerm d).symm) := by
          intro i
          by_cases hi : i = jd
          · subst hi
            simp only [isValidCoord, Function.update_self, sub_add_cancel]
            refine ⟨?_, le_of_lt hbj_lt⟩
            obtain ⟨h1, _⟩ := hjd
            cases hs : s jd <;> simp [hs, boolSign] at h1 ⊢ <;> omega
          · simp only [Function.update_of_ne hi]; exact ho i
        have hrot0 : (p * (rotLeftPerm d).symm) 0 = jd := by
          simp [Equiv.Perm.mul_apply, rotLeftPerm, jd]
        refine ⟨by rw [hbx]; exact ho', ?_, ?_, ?_, ?_⟩
        · rw [hbx]; rintro ⟨_, hc⟩
          simp only [hrot0, Function.update_self, sub_add_cancel] at hc
          exact ne_of_lt hbj_lt hc
        · rw [hbx]
          simp only [bulkInv, Fin.val_zero, ↓reduceDIte, hrot0, Function.update_self,
            sub_add_cancel, hr_eq]
          have hupd : Function.update (Function.update b jd (b jd - boolSign (s jd))) jd (b jd) =
              b := by rw [Function.update_idem, Function.update_eq_self]
          have hpmul : p * (rotLeftPerm d).symm * rotLeftPerm d = p := by
            ext k; simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
          rw [hupd, hpmul]
        · rw [hbx]; intro heq
          have := congrArg (fun z => z.2.1) heq; simp [hr_val] at this
        · intro t; rw [hbx, hr_eq]; ext i
          simp only [orthoVert, Fin.succAbove_zero, Fin.succAbove_last, Fin.val_succ,
            Fin.val_castSucc, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_symm]
          by_cases hi : i = jd
          · subst hi
            have hsym : (p.symm jd).1 = d := by simp [jd, Fin.last]
            have hrot_d : (rotLeftPerm d (p.symm jd)).1 = 0 := by
              simp [rotLeftPerm, hsym]
            simp [Function.update_self, hrot_d, hsym, show ¬ d < t.1 by omega]
          · have hne_l : (p.symm i).1 < d := by
              by_contra hge
              have hl : p.symm i = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
              exact hi (by simpa [jd] using congrArg p hl)
            have hrot_i : (rotLeftPerm d (p.symm i)).1 = (p.symm i).1 + 1 := by
              simp [rotLeftPerm, hne_l]
            simp only [Function.update_of_ne hi, hrot_i, Nat.add_lt_add_iff_right]

private abbrev BdryRaw (d : ℕ) := Fin (d + 1) × Bool × OrthoRaw d

private def isBdry (d K : ℕ) (β : BdryRaw d) : Prop :=
  isOrtho d K β.2.2

private instance instDecidableIsBdry (d K : ℕ) (β : BdryRaw d) : Decidable (isBdry d K β) :=
  inferInstanceAs (Decidable (isOrtho d K β.2.2))

private noncomputable def bdryFinset (d K : ℕ) : Finset (BdryRaw d) :=
  Finset.univ.product (Finset.univ ×ˢ (orthoFinset d K))

private theorem mem_bdryFinset {d K : ℕ} {β : BdryRaw d} :
    β ∈ bdryFinset d K ↔ isBdry d K β := by
  simp [bdryFinset, isBdry, mem_orthoFinset]

private def bdryVert {d : ℕ} (K : ℕ) (β : BdryRaw d) (t : Fin (d + 1)) : Fin (d + 1) → ℤ :=
  β.1.insertNth (boolSign β.2.1 * (K : ℤ)) (orthoVert β.2.2 t)

private theorem bdryVert_in_bdry {d K : ℕ} (hK : 1 ≤ K) {β : BdryRaw d} (hβ : isBdry d K β)
    (t : Fin (d + 1)) :
    (∀ i, |bdryVert K β t i| ≤ (K : ℤ)) ∧ ∃ i, |bdryVert K β t i| = (K : ℤ) := by
  refine ⟨?_, ⟨β.1, ?_⟩⟩
  · intro i
    refine β.1.succAboveCases ?_ ?_ i
    · simp only [bdryVert, Fin.insertNth_apply_same, abs_mul, boolSign_abs, one_mul,
        abs_of_nonneg (Int.natCast_nonneg K), le_refl]
    · intro j; simp only [bdryVert, Fin.insertNth_apply_succAbove]
      exact orthoVert_in_cube hβ t j
  · simp [bdryVert, abs_mul, boolSign_abs, abs_of_nonneg (show (0 : ℤ) ≤ K by omega)]

private theorem bdryVert_compat {d K : ℕ} {β : BdryRaw d} (hβ : isBdry d K β)
    (t1 t2 : Fin (d + 1)) (i : Fin (d + 1)) :
    |bdryVert K β t1 i - bdryVert K β t2 i| ≤ 1 ∧ 0 ≤ bdryVert K β t1 i * bdryVert K β t2 i := by
  refine β.1.succAboveCases ?_ ?_ i
  · simp [bdryVert, mul_self_nonneg]
  · intro j; simp only [bdryVert, Fin.insertNth_apply_succAbove]
    exact orthoVert_compat hβ t1 t2 j

private theorem bdryVert_inj {d K : ℕ} (β : BdryRaw d) : Function.Injective (bdryVert K β) := by
  intro t1 t2 h
  apply orthoVert_inj β.2.2
  ext j
  have := congrFun h (β.1.succAbove j)
  simpa [bdryVert] using this

private def negBdry {d : ℕ} (β : BdryRaw d) : BdryRaw d :=
  (β.1, !β.2.1, (-β.2.2.1, fun j => !β.2.2.2.1 j, β.2.2.2.2))

private theorem negBdry_invol {d : ℕ} (β : BdryRaw d) : negBdry (negBdry β) = β := by
  rcases β with ⟨i0, s0, b, s, p⟩
  simp [negBdry]

private theorem negBdry_isBdry {d K : ℕ} {β : BdryRaw d} (hβ : isBdry d K β) :
    isBdry d K (negBdry β) := by
  intro j
  obtain ⟨h1, h2⟩ := hβ j
  refine ⟨?_, ?_⟩
  · simp [negBdry, boolSign_not, h1]
  · simp only [negBdry, Pi.neg_apply, boolSign_not]
    have heq : -β.2.2.1 j + -boolSign (β.2.2.2.1 j) = -(β.2.2.1 j + boolSign (β.2.2.2.1 j)) := by
      ring
    rw [heq, abs_neg]; exact h2

private theorem bdryVert_neg {d K : ℕ} (β : BdryRaw d) (t : Fin (d + 1)) :
    bdryVert K (negBdry β) t = -bdryVert K β t := by
  ext i
  refine β.1.succAboveCases ?_ ?_ i
  · simp [bdryVert, negBdry, boolSign_not]
  · intro j
    simp only [bdryVert, negBdry, Fin.insertNth_apply_succAbove, Pi.neg_apply, orthoVert,
      boolSign_not]
    split_ifs <;> ring

private noncomputable def bdryToBulk {d : ℕ} (K : ℕ) (β : BdryRaw d) : OrthoRaw (d + 1) :=
  let i0 := β.1
  let s0 := β.2.1
  let b := β.2.2.1
  let s := β.2.2.2.1
  let p := β.2.2.2.2
  let b' : Fin (d + 1) → ℤ := i0.insertNth (boolSign s0 * ((K : ℤ) - 1)) b
  let s' : Fin (d + 1) → Bool := i0.insertNth s0 s
  let f : Fin (d + 1) → Fin (d + 1) := Fin.cases i0 (fun j => i0.succAbove (p j))
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    intro x y hxy
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ jy => exact absurd hxy.symm (Fin.succAbove_ne i0 (p jy))
    | succ jx =>
      cases y using Fin.cases with
      | zero => exact absurd hxy (Fin.succAbove_ne i0 (p jx))
      | succ jy => exact congrArg Fin.succ (p.injective (Fin.succAbove_right_injective hxy))
  (b', s', Equiv.ofBijective f hf)

private theorem bdryToBulk_spec {d K : ℕ} (hK : 1 ≤ K) (β : BdryRaw d) (hβ : isBdry d K β) :
    isOrtho (d + 1) K (bdryToBulk K β) ∧ isBulkBdry K (bdryToBulk K β, 0) ∧
      ∀ t : Fin (d + 1), orthoVert (bdryToBulk K β) t.succ = bdryVert K β t := by
  rcases β with ⟨i0, s0, b, s, p⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine i0.succAboveCases ?_ ?_ i
    · simp only [bdryToBulk, isValidCoord, Fin.insertNth_apply_same]
      have hKz : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
      cases s0
      · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith⟩
      · simp only [boolSign, ↓reduceIte, one_mul]
        exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith⟩
    · intro j; simpa [bdryToBulk] using hβ j
  · refine ⟨rfl, ?_⟩
    have hKz : (0 : ℤ) ≤ (K : ℤ) := by positivity
    have hval : (bdryToBulk K (i0, s0, b, s, p)).1 ((bdryToBulk K (i0, s0, b, s, p)).2.2 0) +
        boolSign ((bdryToBulk K (i0, s0, b, s, p)).2.1 ((bdryToBulk K (i0, s0, b, s, p)).2.2 0)) =
        boolSign s0 * (K : ℤ) := by
      simp only [bdryToBulk, Equiv.ofBijective_apply, Fin.cases_zero, Fin.insertNth_apply_same]
      ring
    change |(bdryToBulk K (i0, s0, b, s, p)).1 ((bdryToBulk K (i0, s0, b, s, p)).2.2 0) +
      boolSign ((bdryToBulk K (i0, s0, b, s, p)).2.1 ((bdryToBulk K (i0, s0, b, s, p)).2.2 0))| =
      (K : ℤ)
    rw [hval, abs_mul, boolSign_abs, one_mul, abs_of_nonneg hKz]
  · intro t; ext i
    refine i0.succAboveCases ?_ ?_ i
    · have hsym : (bdryToBulk K (i0, s0, b, s, p)).2.2.symm i0 = 0 := by
        apply (bdryToBulk K (i0, s0, b, s, p)).2.2.injective; simp [bdryToBulk]
      simp only [orthoVert, hsym, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        bdryVert, Fin.insertNth_apply_same]
      simp only [bdryToBulk, Fin.insertNth_apply_same]; ring
    · intro j
      have hsym : (bdryToBulk K (i0, s0, b, s, p)).2.2.symm (i0.succAbove j) = (p.symm j).succ := by
        apply (bdryToBulk K (i0, s0, b, s, p)).2.2.injective
        simp [bdryToBulk]
      simp only [orthoVert, hsym, Fin.val_succ, Nat.add_lt_add_iff_right, bdryVert,
        Fin.insertNth_apply_succAbove]
      simp [bdryToBulk]

private theorem bdryToBulk_bij {d K : ℕ} (hK : 1 ≤ K) :
    (∀ β1 β2 : BdryRaw d, bdryToBulk K β1 = bdryToBulk K β2 → β1 = β2) ∧
      ∀ o : OrthoRaw (d + 1), isOrtho (d + 1) K o → isBulkBdry K (o, 0) →
        ∃ β : BdryRaw d, isBdry d K β ∧ bdryToBulk K β = o := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i1, s1, b1, s1', p1⟩ ⟨i2, s2, b2, s2', p2⟩ h
    have hi : i1 = i2 := by
      have hp := congrArg (fun o : OrthoRaw (d + 1) => o.2.2 0) h
      simpa [bdryToBulk] using hp
    subst hi
    have hs : s1 = s2 := by
      have hs0 := congrFun (congrArg (fun o : OrthoRaw (d + 1) => o.2.1) h) i1
      simpa [bdryToBulk] using hs0
    subst hs
    have hb : b1 = b2 := by
      ext j
      have := congrFun (congrArg (fun o : OrthoRaw (d + 1) => o.1) h) (i1.succAbove j)
      simpa [bdryToBulk] using this
    have hs' : s1' = s2' := by
      ext j
      have := congrFun (congrArg (fun o : OrthoRaw (d + 1) => o.2.1) h) (i1.succAbove j)
      simpa [bdryToBulk] using this
    have hp' : p1 = p2 := by
      ext j
      have := congrArg (fun o : OrthoRaw (d + 1) => o.2.2 j.succ) h
      simp only [bdryToBulk, Equiv.ofBijective_apply, Fin.cases_succ] at this
      exact congrArg Fin.val (Fin.succAbove_right_injective this)
    simp [hb, hs', hp']
  · rintro ⟨b, s, p⟩ ho ⟨_, hbd⟩
    let i0 := p 0
    let s0 := s i0
    have hbi0 : b i0 = boolSign s0 * ((K : ℤ) - 1) := by
      have ⟨h1, _⟩ := ho i0
      change 0 ≤ boolSign s0 * b i0 at h1
      change |b i0 + boolSign s0| = (K : ℤ) at hbd
      have hKz : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
      cases hs0 : s0
      · simp only [hs0, boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h1 hbd ⊢
        rcases eq_or_eq_neg_of_abs_eq hbd with h | h <;> linarith
      · simp only [hs0, boolSign, ↓reduceIte, one_mul] at h1 hbd ⊢
        rcases eq_or_eq_neg_of_abs_eq hbd with h | h <;> linarith
    have hsucc : ∀ j : Fin d, ∃ k : Fin d, i0.succAbove k = p j.succ := by
      intro j
      have hne : p j.succ ≠ i0 := fun hc => Fin.succ_ne_zero j (p.injective hc)
      exact Fin.exists_succAbove_eq hne
    let g : Fin d → Fin d := fun j =>
      if h : (p j.succ).1 < i0.1 then ⟨(p j.succ).1, by have := i0.2; omega⟩
      else ⟨(p j.succ).1 - 1, by
        have := (p j.succ).2
        have hne : (p j.succ).1 ≠ i0.1 := fun hc =>
          Fin.succ_ne_zero j (p.injective (Fin.ext hc))
        omega⟩
    have hg_spec : ∀ j : Fin d, i0.succAbove (g j) = p j.succ := by
      intro j
      have hpj := (p j.succ).2; have hi0b := i0.2
      have hne : (p j.succ).1 ≠ i0.1 := fun hc =>
        Fin.succ_ne_zero j (p.injective (Fin.ext hc))
      ext; simp only [g, Fin.succAbove]
      split_ifs with h1 h2 h2 <;>
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢ <;> omega
    have hg_bij : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, rfl⟩
      intro j1 j2 hj
      have := (hg_spec j1).symm.trans ((congrArg i0.succAbove hj).trans (hg_spec j2))
      exact Fin.succ_injective _ (p.injective this)
    let β : BdryRaw d :=
      (i0, s0, (fun j => b (i0.succAbove j), fun j => s (i0.succAbove j),
        Equiv.ofBijective g hg_bij))
    refine ⟨β, fun j => ho (i0.succAbove j), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; refine i0.succAboveCases ?_ ?_ i
      · simp [bdryToBulk, β, hbi0]
      · intro j; simp [bdryToBulk, β]
    · ext i; refine i0.succAboveCases ?_ ?_ i
      · simp [bdryToBulk, β, s0]
      · intro j; simp [bdryToBulk, β]
    · ext k; refine Fin.cases ?_ (fun j => ?_) k
      · simp [bdryToBulk, β, i0]
      · simp [bdryToBulk, β, hg_spec]

private def isHplus {d : ℕ} (β : BdryRaw (d + 1)) : Prop :=
  if β.1 = Fin.last (d + 1) then β.2.1 = true
  else β.2.2.2.1 (Fin.last d) = true

private instance instDecidableIsHplus {d : ℕ} (β : BdryRaw (d + 1)) : Decidable (isHplus β) := by
  unfold isHplus; infer_instance

private theorem isHplus_neg_iff {d : ℕ} (β : BdryRaw (d + 1)) :
    isHplus (negBdry β) ↔ ¬ isHplus β := by
  unfold isHplus negBdry; dsimp
  split_ifs <;> cases β.2.1 <;> cases β.2.2.2.1 (Fin.last d) <;> simp

private def isEquator {d : ℕ} (x : BdryRaw (d + 1) × Fin (d + 2)) : Prop :=
  x.1.1 ≠ Fin.last (d + 1) ∧ x.2 = Fin.last (d + 1) ∧
    x.1.2.2.2.2 (Fin.last d) = Fin.last d ∧ x.1.2.2.1 (Fin.last d) = 0

private instance instDecidableIsEquator {d : ℕ} (x : BdryRaw (d + 1) × Fin (d + 2)) :
    Decidable (isEquator x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def removeIdx {m : ℕ} {α : Type*} (i : Fin (m + 1)) (v : Fin (m + 1) → α) : Fin m → α :=
  fun j => v (i.succAbove j)

private def idxAfterRemove {m : ℕ} (i x : Fin (m + 1)) (h : x ≠ i) : Fin m :=
  if hx : x.1 < i.1 then ⟨x.1, by have := i.2; omega⟩
  else ⟨x.1 - 1, by have := x.2; have : x.1 ≠ i.1 := fun hc => h (Fin.ext hc); omega⟩

private theorem succAbove_idxAfterRemove {m : ℕ} (i x : Fin (m + 1)) (h : x ≠ i) :
    i.succAbove (idxAfterRemove i x h) = x := by
  have hx := x.2; have hi := i.2
  have hne : x.1 ≠ i.1 := fun hc => h (Fin.ext hc)
  ext; simp only [idxAfterRemove, Fin.succAbove]
  split_ifs with h1 h2 h2 <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢ <;> omega

private noncomputable def cornerSwap {d : ℕ} (K : ℕ) (β : BdryRaw (d + 1)) : BdryRaw (d + 1) :=
  let i0 := β.1
  let s0 := β.2.1
  let b := β.2.2.1
  let s := β.2.2.2.1
  let p := β.2.2.2.2
  let j0 := p 0
  let s1 := s j0
  let i1 := i0.succAbove j0
  let vFull : Fin (d + 2) → ℤ :=
    i0.insertNth (boolSign s0 * ((K : ℤ) - 1)) (Function.update b j0 (boolSign s1 * (K : ℤ)))
  let sFull : Fin (d + 2) → Bool := i0.insertNth s0 s
  let f : Fin (d + 1) → Fin (d + 1) :=
    Fin.cases (idxAfterRemove i1 i0 (Fin.succAbove_ne i0 j0).symm) (fun k =>
      idxAfterRemove i1 (i0.succAbove (p k.succ)) (fun hc =>
        Fin.succ_ne_zero k (p.injective (Fin.succAbove_right_injective hc))))
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    intro x y hxy
    have hinj : ∀ (u w : Fin (d + 2)) (hu : u ≠ i1) (hw : w ≠ i1),
        idxAfterRemove i1 u hu = idxAfterRemove i1 w hw → u = w := fun u w hu hw h => by
      rw [← succAbove_idxAfterRemove i1 u hu, h, succAbove_idxAfterRemove]
    have hne_s : ∀ m : Fin d, i0.succAbove (p m.succ) ≠ i1 := fun m hc =>
      Fin.succ_ne_zero m (p.injective (Fin.succAbove_right_injective hc))
    revert hxy
    refine Fin.cases ?_ (fun kx => ?_) x
    · refine Fin.cases (fun _ => rfl) (fun ky hxy => ?_) y
      exact absurd (hinj i0 (i0.succAbove (p ky.succ)) (Fin.succAbove_ne i0 j0).symm
        (hne_s ky) hxy).symm (Fin.succAbove_ne i0 (p ky.succ))
    · refine Fin.cases (fun hxy => ?_) (fun ky hxy => ?_) y
      · exact absurd (hinj (i0.succAbove (p kx.succ)) i0 (hne_s kx)
          (Fin.succAbove_ne i0 j0).symm hxy)
          (Fin.succAbove_ne i0 (p kx.succ))
      · exact congrArg Fin.succ (Fin.succ_injective _
          (p.injective (Fin.succAbove_right_injective
            (hinj _ _ (hne_s kx) (hne_s ky) hxy))))
  (i1, s1, (removeIdx i1 vFull, removeIdx i1 sFull, Equiv.ofBijective f hf))

private theorem cornerSwap_props {d K : ℕ} (hK : 1 ≤ K) (β : BdryRaw (d + 1))
    (hβ : isBdry (d + 1) K β) (hhp : isHplus β) (hbd : isBulkBdry K (β.2.2, 0)) :
    isBdry (d + 1) K (cornerSwap K β) ∧ isHplus (cornerSwap K β) ∧
      isBulkBdry K ((cornerSwap K β).2.2, 0) ∧
      cornerSwap K (cornerSwap K β) = β ∧ cornerSwap K β ≠ β ∧
      ∀ t : Fin (d + 1), bdryVert K (cornerSwap K β) t.succ = bdryVert K β t.succ := by
  rcases β with ⟨i0, s0, b, s, p⟩
  let j0 := p 0
  let s1 := s j0
  let i1 := i0.succAbove j0
  have hne10 : i1 ≠ i0 := Fin.succAbove_ne i0 j0
  have hbj0_sum : b j0 + boolSign s1 = boolSign s1 * (K : ℤ) := by
    have ⟨h1, _⟩ := hβ j0
    have h2 : |b j0 + boolSign s1| = (K : ℤ) := hbd.2
    change 0 ≤ boolSign s1 * b j0 at h1
    have hKz : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    cases hs1 : s1
    · simp only [hs1, boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h1 h2 ⊢
      rcases eq_or_eq_neg_of_abs_eq h2 with h | h <;> linarith
    · simp only [hs1, boolSign, ↓reduceIte, one_mul] at h1 h2 ⊢
      rcases eq_or_eq_neg_of_abs_eq h2 with h | h <;> linarith
  have hbj0 : b j0 = boolSign s1 * ((K : ℤ) - 1) := by
    cases hs1 : s1 <;> simp [hs1, boolSign] at hbj0_sum ⊢ <;> omega
  let vFull : Fin (d + 2) → ℤ :=
    i0.insertNth (boolSign s0 * ((K : ℤ) - 1)) (Function.update b j0 (boolSign s1 * (K : ℤ)))
  let sFull : Fin (d + 2) → Bool := i0.insertNth s0 s
  have hvalid : ∀ u : Fin (d + 2), u ≠ i1 → isValidCoord K (vFull u) (sFull u) := by
    intro u
    refine i0.succAboveCases ?_ ?_ u
    · intro _; simp only [vFull, sFull, Fin.insertNth_apply_same, isValidCoord]
      have hKz : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
      cases s0
      · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith⟩
      · simp only [boolSign, ↓reduceIte, one_mul]
        exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith⟩
    · intro j hj
      have hjj0 : j ≠ j0 := fun hc => hj (congrArg i0.succAbove hc)
      simp only [vFull, sFull, Fin.insertNth_apply_succAbove, Function.update_of_ne hjj0]
      exact hβ j
  have hcs_bdry : isBdry (d + 1) K (cornerSwap K (i0, s0, b, s, p)) := fun j => by
    simpa only [cornerSwap, removeIdx] using hvalid (i1.succAbove j) (Fin.succAbove_ne i1 j)
  have hlast_succ : ∀ (i : Fin (d + 2)), i ≠ Fin.last (d + 1) →
      i.succAbove (Fin.last d) = Fin.last (d + 1) := by
    intro i hi; ext
    have hlt : i.1 < d + 1 := by
      have := i.2; have hne : i.1 ≠ d + 1 := fun hc => hi (Fin.ext hc); omega
    simp only [Fin.succAbove, Fin.last]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢; omega
  have hsFull_last : sFull (Fin.last (d + 1)) = true := by
    unfold isHplus at hhp; dsimp at hhp
    by_cases hi0 : i0 = Fin.last (d + 1)
    · rw [if_pos hi0] at hhp; simp [sFull, ← hi0, hhp]
    · rw [if_neg hi0] at hhp
      rw [← hlast_succ i0 hi0]; simp [sFull, hhp]
  have hcs_hp : isHplus (cornerSwap K (i0, s0, b, s, p)) := by
    unfold isHplus
    have h1 : (cornerSwap K (i0, s0, b, s, p)).1 = i1 := by simp only [cornerSwap, i1, j0]
    have h2 : (cornerSwap K (i0, s0, b, s, p)).2.1 = s1 := by simp only [cornerSwap, s1, j0]
    rw [h1, h2]
    split_ifs with hi1
    · have : sFull i1 = s1 := by simp [sFull, i1, s1]
      rw [← this, hi1]; exact hsFull_last
    · change sFull (i1.succAbove (Fin.last d)) = true
      rw [hlast_succ i1 hi1]; exact hsFull_last
  let r0 : Fin (d + 1) := idxAfterRemove i1 i0 hne10.symm
  have hr0_sa : i1.succAbove r0 = i0 := succAbove_idxAfterRemove i1 i0 hne10.symm
  have hcs_p0 : (cornerSwap K (i0, s0, b, s, p)).2.2.2.2 0 = r0 := by
    simp only [cornerSwap, Equiv.ofBijective_apply, Fin.cases_zero, r0, i1, j0]
  have hcs_bb : isBulkBdry K ((cornerSwap K (i0, s0, b, s, p)).2.2, 0) := by
    refine ⟨rfl, ?_⟩
    rw [hcs_p0]
    change |vFull (i1.succAbove r0) + boolSign (sFull (i1.succAbove r0))| = (K : ℤ)
    rw [hr0_sa]; simp only [vFull, sFull, Fin.insertNth_apply_same]
    have hKz : (0 : ℤ) ≤ (K : ℤ) := by positivity
    have hsum : boolSign s0 * ((K : ℤ) - 1) + boolSign s0 = boolSign s0 * (K : ℤ) := by ring
    rw [hsum, abs_mul, boolSign_abs, one_mul, abs_of_nonneg hKz]
  have hcs_ne : cornerSwap K (i0, s0, b, s, p) ≠ (i0, s0, b, s, p) := fun hc =>
    hne10 (congrArg Prod.fst hc)
  have hcs_inv : cornerSwap K (cornerSwap K (i0, s0, b, s, p)) = (i0, s0, b, s, p) := by
    set β' := cornerSwap K (i0, s0, b, s, p)
    have hβ'1 : β'.1 = i1 := rfl
    have hβ'2 : β'.2.1 = s1 := rfl
    have hi0' : (cornerSwap K β').1 = i0 := hr0_sa
    have hs0' : (cornerSwap K β').2.1 = s0 := by
      change sFull (i1.succAbove r0) = s0; rw [hr0_sa]; simp [sFull]
    refine Prod.ext hi0' (Prod.ext hs0' (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext j
      let v2 : Fin (d + 2) → ℤ := i1.insertNth (boolSign s1 * ((K : ℤ) - 1))
        (Function.update (removeIdx i1 vFull) r0 (boolSign s0 * (K : ℤ)))
      have hLHS : (cornerSwap K β').2.2.1 j = v2 (i0.succAbove j) := by
        let r0' : Fin (d + 1) := β'.2.2.2.2 0
        let v2' : Fin (d + 2) → ℤ := i1.insertNth (boolSign s1 * ((K : ℤ) - 1))
          (Function.update (removeIdx i1 vFull) r0'
            (boolSign (sFull (i1.succAbove r0')) * (K : ℤ)))
        have h1 : (cornerSwap K β').2.2.1 j = v2' ((i1.succAbove r0').succAbove j) := rfl
        have hv2eq : v2' = v2 := by
          dsimp only [v2', v2]
          have hr0' : r0' = r0 := hcs_p0
          have hs0'' : sFull (i1.succAbove r0) = s0 := hs0'
          rw [hr0', hs0'']
        have hi0'' : i1.succAbove r0' = i0 := by dsimp only [r0']; rw [hcs_p0, hr0_sa]
        rw [h1, hv2eq, hi0'']
      rw [hLHS]
      by_cases hjj0 : j = j0
      · subst hjj0
        change v2 i1 = b j0
        simp only [v2, Fin.insertNth_apply_same, hbj0]
      · have hne_i1 : i0.succAbove j ≠ i1 := fun hc =>
          hjj0 (Fin.succAbove_right_injective hc)
        let k := idxAfterRemove i1 (i0.succAbove j) hne_i1
        have hk : i1.succAbove k = i0.succAbove j :=
          succAbove_idxAfterRemove i1 (i0.succAbove j) hne_i1
        have hkr0 : k ≠ r0 := fun hc => by
          have := hk.symm.trans (by rw [hc, hr0_sa])
          exact Fin.succAbove_ne i0 j this
        rw [← hk]
        simp only [v2, Fin.insertNth_apply_succAbove, Function.update_of_ne hkr0]
        change vFull (i1.succAbove k) = b j
        rw [hk]; simp only [vFull, Fin.insertNth_apply_succAbove, Function.update_of_ne hjj0]
    · funext j
      let s2 : Fin (d + 2) → Bool := i1.insertNth s1 (removeIdx i1 sFull)
      have hLHS : (cornerSwap K β').2.2.2.1 j = s2 (i0.succAbove j) := by
        let r0' : Fin (d + 1) := β'.2.2.2.2 0
        have hr0' : r0' = r0 := hcs_p0
        have h1 : (cornerSwap K β').2.2.2.1 j = s2 ((i1.succAbove r0').succAbove j) := rfl
        rw [h1, hr0', hr0_sa]
      rw [hLHS]
      by_cases hjj0 : j = j0
      · subst hjj0; change s2 i1 = s j0
        simp only [s2, Fin.insertNth_apply_same, s1]
      · have hne_i1 : i0.succAbove j ≠ i1 := fun hc =>
          hjj0 (Fin.succAbove_right_injective hc)
        rw [← succAbove_idxAfterRemove i1 (i0.succAbove j) hne_i1]
        simp only [s2, Fin.insertNth_apply_succAbove]
        change sFull (i1.succAbove _) = s j
        rw [succAbove_idxAfterRemove]; simp [sFull]
    · apply Equiv.ext; intro k
      apply Fin.succAbove_right_injective (p := i0)
      have hgoal : i0.succAbove ((cornerSwap K β').2.2.2.2 k) = i0.succAbove (p k) := by
        refine Fin.cases ?_ (fun m => ?_) k
        · let r0' : Fin (d + 1) := β'.2.2.2.2 0
          have hi0'' : i1.succAbove r0' = i0 := by dsimp only [r0']; rw [hcs_p0, hr0_sa]
          have h0 : (i1.succAbove r0').succAbove ((cornerSwap K β').2.2.2.2 0) = i1 :=
            succAbove_idxAfterRemove (i1.succAbove r0') i1 (Fin.succAbove_ne i1 r0').symm
          rw [hi0''] at h0; exact h0
        · let r0' : Fin (d + 1) := β'.2.2.2.2 0
          have hi0'' : i1.succAbove r0' = i0 := by dsimp only [r0']; rw [hcs_p0, hr0_sa]
          have hm : β'.2.2.2.2 m.succ = idxAfterRemove i1 (i0.succAbove (p m.succ))
              (fun hc => Fin.succ_ne_zero m
                (p.injective (Fin.succAbove_right_injective hc))) := rfl
          have hstep : i1.succAbove (β'.2.2.2.2 m.succ) = i0.succAbove (p m.succ) := by
            rw [hm, succAbove_idxAfterRemove]
          have hms : (i1.succAbove r0').succAbove ((cornerSwap K β').2.2.2.2 m.succ) =
              i1.succAbove (β'.2.2.2.2 m.succ) :=
            succAbove_idxAfterRemove (i1.succAbove r0') (i1.succAbove (β'.2.2.2.2 m.succ))
              (fun hc => Fin.succ_ne_zero m
                (β'.2.2.2.2.injective (Fin.succAbove_right_injective hc)))
          rw [hi0''] at hms; exact hms.trans hstep
      exact hgoal
  refine ⟨hcs_bdry, hcs_hp, hcs_bb, hcs_inv, hcs_ne, ?_⟩
  intro t; ext u
  set β' := cornerSwap K (i0, s0, b, s, p)
  by_cases hu1 : u = i1
  · subst hu1
    have hL : bdryVert K β' t.succ i1 = boolSign s1 * (K : ℤ) := Fin.insertNth_apply_same ..
    have hsym0 : p.symm j0 = 0 := by simp [j0]
    have hR : bdryVert K (i0, s0, b, s, p) t.succ i1 = boolSign s1 * (K : ℤ) := by
      simp only [i1, bdryVert, Fin.insertNth_apply_succAbove, orthoVert, hsym0, Fin.val_zero,
        Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
      simpa only [s1] using hbj0_sum
    rw [hL, hR]
  · rw [← succAbove_idxAfterRemove i1 u hu1]
    set k := idxAfterRemove i1 u hu1
    have hk : i1.succAbove k = u := succAbove_idxAfterRemove i1 u hu1
    simp only [bdryVert, show β'.1 = i1 from rfl, show β'.2.1 = s1 from rfl,
      Fin.insertNth_apply_succAbove]
    by_cases hu0 : u = i0
    · have hkr0 : k = r0 := Fin.succAbove_right_injective (by rw [hk, hu0, hr0_sa])
      have hsym' : β'.2.2.2.2.symm k = 0 := by
        apply β'.2.2.2.2.injective; simp [hkr0, hcs_p0]
      rw [hk, hu0, Fin.insertNth_apply_same]
      change vFull (i1.succAbove k) +
          (if (β'.2.2.2.2.symm k).1 < t.succ.1 then boolSign (sFull (i1.succAbove k)) else 0) =
        boolSign s0 * (K : ℤ)
      rw [hsym', hk, hu0]; simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        vFull, sFull, Fin.insertNth_apply_same]; ring
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hu0
      have hjj0 : j ≠ j0 := fun hc => hu1 (by rw [← hj, hc])
      have hps : p.symm j ≠ 0 := fun hc => hjj0 (by simpa [j0] using congrArg p hc)
      obtain ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero hps
      have hpm : p m.succ = j := by rw [← hm, Equiv.apply_symm_apply]
      have hsym' : β'.2.2.2.2.symm k = m.succ := by
        apply β'.2.2.2.2.injective; rw [Equiv.apply_symm_apply]
        have hm' : β'.2.2.2.2 m.succ = idxAfterRemove i1 (i0.succAbove (p m.succ))
            (fun hc => Fin.succ_ne_zero m
              (p.injective (Fin.succAbove_right_injective hc))) := rfl
        apply Fin.succAbove_right_injective (p := i1)
        have hms : i1.succAbove (β'.2.2.2.2 m.succ) = i0.succAbove (p m.succ) := by
          rw [hm', succAbove_idxAfterRemove]
        rw [hms, hpm, hj, hk]
      rw [hk, ← hj, Fin.insertNth_apply_succAbove]
      change vFull (i1.succAbove k) +
          (if (β'.2.2.2.2.symm k).1 < t.succ.1 then boolSign (sFull (i1.succAbove k)) else 0) =
        orthoVert (b, s, p) t.succ j
      rw [hsym', hk, ← hj]
      simp only [vFull, sFull, Fin.insertNth_apply_succAbove, Function.update_of_ne hjj0,
        orthoVert, hm]

private noncomputable def hplusInv {d : ℕ} (K : ℕ) (x : BdryRaw (d + 1) × Fin (d + 2)) :
    BdryRaw (d + 1) × Fin (d + 2) :=
  if isBulkBdry K (x.1.2.2, x.2) then
    (cornerSwap K x.1, 0)
  else
    let y := bulkInv (x.1.2.2, x.2)
    ((x.1.1, x.1.2.1, y.1), y.2)

private theorem hplusInv_props {d K : ℕ} (hK : 1 ≤ K) (x : BdryRaw (d + 1) × Fin (d + 2))
    (hβ : isBdry (d + 1) K x.1) (hhp : isHplus x.1) (hne_eq : ¬ isEquator x) :
    isBdry (d + 1) K (hplusInv K x).1 ∧ isHplus (hplusInv K x).1 ∧
      ¬ isEquator (hplusInv K x) ∧ hplusInv K (hplusInv K x) = x ∧ hplusInv K x ≠ x ∧
      ∀ t : Fin (d + 1),
        bdryVert K (hplusInv K x).1 ((hplusInv K x).2.succAbove t) =
          bdryVert K x.1 (x.2.succAbove t) := by
  rcases x with ⟨β, r⟩
  by_cases hbb : isBulkBdry K (β.2.2, r)
  · have hr0 : r = 0 := hbb.1; subst hr0
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cornerSwap_props hK β hβ hhp hbb
    have hhx : hplusInv K (β, 0) = (cornerSwap K β, 0) := if_pos hbb
    refine ⟨by rw [hhx]; exact h1, by rw [hhx]; exact h2, ?_, ?_, ?_, ?_⟩
    · rw [hhx]; rintro ⟨_, hc, _⟩; simp [Fin.last] at hc
    · rw [hhx, hplusInv, if_pos h3, h4]
    · rw [hhx]; intro hc; exact h5 (congrArg Prod.fst hc)
    · intro t; rw [hhx]; exact h6 t
  · obtain ⟨h1, h2, h3, h4, h5⟩ := bulkInv_props hK (β.2.2, r) hβ hbb
    have hhx : hplusInv K (β, r) = ((β.1, β.2.1, (bulkInv (β.2.2, r)).1),
        (bulkInv (β.2.2, r)).2) := if_neg hbb
    have hhp' : isHplus (β.1, β.2.1, (bulkInv (β.2.2, r)).1) := by
      unfold isHplus at hhp ⊢; dsimp at hhp ⊢
      split_ifs with hi0
      · rwa [if_pos hi0] at hhp
      · rw [if_neg hi0] at hhp
        rcases β with ⟨i0, s0, b, s, p⟩
        dsimp at hi0 hhp hne_eq ⊢
        unfold bulkInv
        by_cases c1 : r.1 = 0
        · simp only [c1, ↓reduceDIte, hhp]
        · by_cases c2 : r.1 < d + 1
          · simp only [c1, ↓reduceDIte, c2, hhp]
          · by_cases c3 : b (p (Fin.last d)) = 0
            · simp only [c1, ↓reduceDIte, c2, c3, ↓reduceIte]
              have hr_eq : r = Fin.last (d + 1) := Fin.ext (by
                have := r.2; simp only [Fin.last]; omega)
              have hne_l : p (Fin.last d) ≠ Fin.last d := fun hc =>
                hne_eq ⟨hi0, hr_eq, hc, hc ▸ c3⟩
              simp only [Function.update_of_ne (Ne.symm hne_l), hhp]
            · simp only [c1, ↓reduceDIte, c2, c3, ↓reduceIte, hhp]
    have hne_eq' : ¬ isEquator ((β.1, β.2.1, (bulkInv (β.2.2, r)).1),
        (bulkInv (β.2.2, r)).2) := by
      rintro ⟨hi0, hr', hp', hb'⟩
      rcases β with ⟨i0, s0, b, s, p⟩
      dsimp at hi0 hr' hp' hb' hbb ⊢
      unfold bulkInv at hr' hp' hb'
      by_cases c1 : r.1 = 0
      · simp only [c1, ↓reduceDIte] at hp' hb'
        have hp0 : p 0 = Fin.last d := by
          have : (p * rotLeftPerm d) (Fin.last d) = p 0 := by
            simp [Equiv.Perm.mul_apply, rotLeftPerm, Fin.last]
          rw [← this]; exact hp'
        rw [← hp0, Function.update_self] at hb'
        have ⟨hv, _⟩ := hβ (p 0)
        dsimp at hv
        cases hs : s (p 0) <;> simp [hs, boolSign] at hv hb' <;> omega
      · by_cases c2 : r.1 < d + 1
        · simp only [c1, ↓reduceDIte, c2] at hr'
          have := congrArg Fin.val hr'; simp [Fin.last] at this; omega
        · by_cases c3 : b (p (Fin.last d)) = 0
          · simp only [c1, ↓reduceDIte, c2, c3, ↓reduceIte] at hp'
            have hr_eq : r = Fin.last (d + 1) := Fin.ext (by
              have := r.2; simp only [Fin.last]; omega)
            rw [hp'] at c3
            exact hne_eq ⟨hi0, hr_eq, hp', c3⟩
          · simp only [c1, ↓reduceDIte, c2, c3, ↓reduceIte] at hr'
            simp [Fin.last] at hr'
    refine ⟨by rw [hhx]; exact h1, by rw [hhx]; exact hhp', by rw [hhx]; exact hne_eq', ?_, ?_, ?_⟩
    · rw [hhx, hplusInv, if_neg h2]; dsimp; rw [h3]
    · rw [hhx]; intro hc
      apply h4
      exact Prod.ext (congrArg (fun z : BdryRaw (d + 1) × Fin (d + 2) => z.1.2.2) hc)
        (congrArg (fun z : BdryRaw (d + 1) × Fin (d + 2) => z.2) hc)
    · intro t; rw [hhx]; dsimp [bdryVert]; rw [h5 t]

private def permSnoc {d : ℕ} (p : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.lastCases (Fin.last d) (fun j => (p j).castSucc)
  invFun := Fin.lastCases (Fin.last d) (fun j => (p.symm j).castSucc)
  left_inv k := Fin.lastCases (by simp) (fun j => by simp) k
  right_inv k := Fin.lastCases (by simp) (fun j => by simp) k

private def eqToHplus {d : ℕ} (γ : BdryRaw d) : BdryRaw (d + 1) :=
  (γ.1.castSucc, γ.2.1, (Fin.snoc γ.2.2.1 0, Fin.snoc γ.2.2.2.1 true, permSnoc γ.2.2.2.2))

private theorem castSucc_insertNth_snoc {d : ℕ} {α : Type*} (i0 : Fin (d + 1)) (a : α)
    (u : Fin d → α) (z : α) :
    @Fin.insertNth (d + 1) (fun _ => α) i0.castSucc a (@Fin.snoc d (fun _ => α) u z) =
      @Fin.snoc (d + 1) (fun _ => α) (@Fin.insertNth d (fun _ => α) i0 a u) z := by
  ext k
  refine Fin.lastCases ?_ (fun m => ?_) k
  · have hlast : i0.castSucc.succAbove (Fin.last d) = Fin.last (d + 1) := by
      ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
      rw [if_neg (not_lt.mpr (Nat.le_of_lt_succ i0.2))]; rfl
    rw [← hlast, Fin.insertNth_apply_succAbove, Fin.snoc_last, hlast, Fin.snoc_last]
  · refine i0.succAboveCases ?_ ?_ m
    · rw [Fin.insertNth_apply_same, Fin.snoc_castSucc, Fin.insertNth_apply_same]
    · intro j
      have hsa : i0.castSucc.succAbove j.castSucc = (i0.succAbove j).castSucc := by
        ext; have := i0.2; have := j.2
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        by_cases h1 : j.1 < i0.1
        · rw [if_pos h1, if_pos h1]; rfl
        · rw [if_neg h1, if_neg h1]; rfl
      rw [← hsa, Fin.insertNth_apply_succAbove, Fin.snoc_castSucc, hsa,
        Fin.snoc_castSucc, Fin.insertNth_apply_succAbove]

private theorem eqToHplus_spec {d K : ℕ} (hK : 1 ≤ K) :
    (∀ γ : BdryRaw d, isBdry d K γ →
      isBdry (d + 1) K (eqToHplus γ) ∧ isHplus (eqToHplus γ) ∧
        isEquator (eqToHplus γ, Fin.last (d + 1)) ∧
        ∀ t : Fin (d + 1),
          bdryVert K (eqToHplus γ) t.castSucc = Fin.snoc (bdryVert K γ t) 0) ∧
    (∀ γ1 γ2 : BdryRaw d, eqToHplus γ1 = eqToHplus γ2 → γ1 = γ2) ∧
    (∀ x : BdryRaw (d + 1) × Fin (d + 2), isBdry (d + 1) K x.1 → isHplus x.1 → isEquator x →
      ∃ γ : BdryRaw d, isBdry d K γ ∧ (eqToHplus γ, Fin.last (d + 1)) = x) := by
  have hvia_cast : ∀ (p : Equiv.Perm (Fin d)) (j : Fin d),
      permSnoc p j.castSucc = (p j).castSucc := fun _ j => by simp [permSnoc]
  have hvia_last : ∀ (p : Equiv.Perm (Fin d)),
      permSnoc p (Fin.last d) = Fin.last d := fun _ => by simp [permSnoc]
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ
    rcases γ with ⟨i0, s0, b, s, p⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [eqToHplus, isValidCoord, Fin.snoc_last, mul_zero, le_refl, zero_add,
          boolSign_abs, true_and]
        exact_mod_cast hK
      · simpa [eqToHplus] using hγ j
    · unfold isHplus eqToHplus; dsimp
      rw [if_neg (Fin.castSucc_ne_last i0), Fin.snoc_last]
    · exact ⟨Fin.castSucc_ne_last i0, rfl, hvia_last p, by simp [eqToHplus]⟩
    · intro t
      have hov : orthoVert (eqToHplus (i0, s0, b, s, p)).2.2 t.castSucc =
          Fin.snoc (orthoVert (b, s, p) t) 0 := by
        ext k; refine Fin.lastCases ?_ (fun j => ?_) k
        · have hsym : (permSnoc p).symm (Fin.last d) = Fin.last d := by simp [permSnoc]
          have hnd : ¬ d < t.1 := by have := t.2; omega
          have hL : orthoVert (eqToHplus (i0, s0, b, s, p)).2.2 t.castSucc (Fin.last d) = 0 := by
            dsimp only [orthoVert, eqToHplus]
            rw [hsym, Fin.val_last, Fin.val_castSucc, if_neg hnd, add_zero, Fin.snoc_last]
          rw [hL, Fin.snoc_last]
        · have hsym : (permSnoc p).symm j.castSucc = (p.symm j).castSucc := by simp [permSnoc]
          simp only [eqToHplus, orthoVert, Fin.snoc_castSucc, hsym, Fin.val_castSucc]
      simp only [bdryVert, hov]
      exact castSucc_insertNth_snoc i0 (boolSign s0 * (K : ℤ)) (orthoVert (b, s, p) t) 0
  · rintro ⟨i1, s1, b1, s1', p1⟩ ⟨i2, s2, b2, s2', p2⟩ h
    have hi : i1 = i2 := Fin.castSucc_injective _ (congrArg Prod.fst h)
    have hs : s1 = s2 := congrArg (fun z => z.2.1) h
    have hb : b1 = b2 := by
      ext j
      have := congrFun (congrArg (fun z => z.2.2.1) h) j.castSucc
      simpa [eqToHplus] using this
    have hs' : s1' = s2' := by
      ext j
      have := congrFun (congrArg (fun z => z.2.2.2.1) h) j.castSucc
      simpa [eqToHplus] using this
    have hp : p1 = p2 := by
      ext j
      have := congrArg (fun z : BdryRaw (d + 1) => z.2.2.2.2 j.castSucc) h
      simp only [eqToHplus, hvia_cast] at this
      exact congrArg Fin.val (Fin.castSucc_injective _ this)
    simp [hi, hs, hb, hs', hp]
  · rintro ⟨⟨i0, s0, b, s, p⟩, r⟩ hβ hhp ⟨hi0, hr, hpl, hbl⟩
    subst hr
    have hsl : s (Fin.last d) = true := by
      unfold isHplus at hhp; dsimp at hhp; rwa [if_neg hi0] at hhp
    obtain ⟨i0', rfl⟩ := Fin.eq_castSucc_of_ne_last hi0
    have hp_lt : ∀ j : Fin d, p j.castSucc ≠ Fin.last d := fun j hc =>
      Fin.castSucc_ne_last j (p.injective (hc.trans hpl.symm))
    let qf : Fin d → Fin d := fun j => ⟨(p j.castSucc).1, by
      have := (p j.castSucc).2
      have hne : (p j.castSucc).1 ≠ d := fun hc => hp_lt j (Fin.ext hc)
      omega⟩
    have hqf_cast : ∀ j : Fin d, (qf j).castSucc = p j.castSucc := fun j => Fin.ext rfl
    have hqf_bij : Function.Bijective qf := by
      refine (Fintype.bijective_iff_injective_and_card qf).mpr ⟨?_, rfl⟩
      intro j1 j2 hj
      exact Fin.castSucc_injective _ (p.injective
        ((hqf_cast j1).symm.trans ((congrArg Fin.castSucc hj).trans (hqf_cast j2))))
    let γ : BdryRaw d :=
      (i0', s0, (fun j => b j.castSucc, fun j => s j.castSucc, Equiv.ofBijective qf hqf_bij))
    refine ⟨γ, fun j => hβ j.castSucc, Prod.ext ?_ rfl⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext k; refine Fin.lastCases (by simp only [eqToHplus, γ, Fin.snoc_last]; exact hbl.symm)
        (fun j => by simp [eqToHplus, γ]) k
    · funext k; refine Fin.lastCases (by simp only [eqToHplus, γ, Fin.snoc_last]; exact hsl.symm)
        (fun j => by simp [eqToHplus, γ]) k
    · apply Equiv.ext; intro k
      refine Fin.lastCases (by simp [eqToHplus, γ, hvia_last, hpl]) (fun j => ?_) k
      simp [eqToHplus, γ, hvia_cast, hqf_cast]

/- #### Combinatorial label-parity counting (C1 and C2) -/

private def isAltTuple {m : ℕ} (z : Fin (m + 1) → ℤ) (posFirst : Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin (m + 1)),
    (∀ k : Fin m, |z (σ k.castSucc)| < |z (σ k.succ)|) ∧
    (∀ k : Fin (m + 1), 0 < z (σ k) ↔ (if posFirst then Even k.1 else Odd k.1))

private theorem isAltTuple_perm {m : ℕ} (z : Fin (m + 1) → ℤ) (τ : Equiv.Perm (Fin (m + 1)))
    (pf : Bool) : isAltTuple (z ∘ τ) pf ↔ isAltTuple z pf := by
  refine ⟨fun ⟨σ, h1, h2⟩ => ⟨τ * σ, h1, h2⟩, fun ⟨σ, h1, h2⟩ => ⟨τ.symm * σ, ?_, ?_⟩⟩
  · intro k; simpa [Equiv.Perm.mul_apply] using h1 k
  · intro k; simpa [Equiv.Perm.mul_apply] using h2 k

private theorem isAltTuple_congr_set {m : ℕ} {z1 z2 : Fin (m + 1) → ℤ}
    (h : ∀ k, z1 k = z2 k) (pf : Bool) : isAltTuple z1 pf ↔ isAltTuple z2 pf := by
  rw [show z1 = z2 from funext h]

private theorem isAltTuple_neg {m : ℕ} (z : Fin (m + 1) → ℤ) (hnz : ∀ k, z k ≠ 0) :
    isAltTuple (-z) true ↔ isAltTuple z false := by
  have hflip : ∀ (σ : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)),
      0 < -z (σ k) ↔ ¬ 0 < z (σ k) := fun σ k => by
    have := hnz (σ k); constructor <;> intro h <;> omega
  refine ⟨fun ⟨σ, h1, h2⟩ => ⟨σ, by simpa using h1, fun k => ?_⟩,
    fun ⟨σ, h1, h2⟩ => ⟨σ, by simpa using h1, fun k => ?_⟩⟩
  · have hk := h2 k
    simp only [Pi.neg_apply, ↓reduceIte, Bool.false_eq_true, ← Nat.not_even_iff_odd] at hk ⊢
    rw [← hk, hflip, not_not]
  · have hk := h2 k
    simp only [Pi.neg_apply, ↓reduceIte, Bool.false_eq_true, ← Nat.not_even_iff_odd] at hk ⊢
    rw [hflip, hk, not_not]

private noncomputable instance instDecidableIsAltTuple {m : ℕ} (z : Fin (m + 1) → ℤ) (pf : Bool) :
    Decidable (isAltTuple z pf) :=
  Classical.propDecidable _

private theorem bulk_fiber_even {d : ℕ} (z : Fin (d + 2) → ℤ)
    (hrange : ∀ k, z k ≠ 0 ∧ |z k| ≤ (d + 1 : ℤ))
    (hnocomp : ∀ a b, z a ≠ -z b) :
    Even (Finset.univ.filter fun r : Fin (d + 2) =>
      isAltTuple (fun t : Fin (d + 1) => z (r.succAbove t)) true).card := by
  set S := Finset.univ.filter fun r : Fin (d + 2) =>
    isAltTuple (fun t : Fin (d + 1) => z (r.succAbove t)) true
  by_cases he : S = ∅
  · rw [he]; exact Even.zero
  · obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨σ, hinc, hsgn⟩ := (Finset.mem_filter.mp hr0).2
    have hmag : ∀ k : Fin (d + 1), |z (r0.succAbove (σ k))| = (k.1 : ℤ) + 1 := by
      have hlo : ∀ j : ℕ, (hj : j < d + 1) → (j : ℤ) + 1 ≤ |z (r0.succAbove (σ ⟨j, hj⟩))| := by
        intro j; induction j with
        | zero =>
          intro hj
          have := abs_pos.mpr (hrange (r0.succAbove (σ ⟨0, hj⟩))).1
          omega
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          have h2 := hinc ⟨j, by omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk] at h2; omega
      have hhi : ∀ j : ℕ, (hj : j < d + 1) → |z (r0.succAbove (σ ⟨j, hj⟩))| ≤ (j : ℤ) + 1 := by
        intro j hj
        suffices ∀ s : ℕ, (hs : j + s < d + 1) →
            |z (r0.succAbove (σ ⟨j, hj⟩))| + (s : ℤ) ≤ |z (r0.succAbove (σ ⟨j + s, hs⟩))| by
          have := this (d - j) (by omega)
          have hub := (hrange (r0.succAbove (σ ⟨j + (d - j), by omega⟩))).2
          omega
        intro s; induction s with
        | zero => intro _; simp
        | succ s ih =>
          intro hs
          have h1 := ih (by omega)
          have h2 : |z (r0.succAbove (σ ⟨j + s, by omega⟩))| <
              |z (r0.succAbove (σ ⟨j + (s + 1), hs⟩))| := by
            have := hinc ⟨j + s, by omega⟩
            simpa only [Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc] using this
          omega
      intro k; exact le_antisymm (hhi k.1 k.2) (hlo k.1 k.2)
    have ⟨hr0_nz, hr0_ub⟩ := hrange r0
    have hr0_pos : 1 ≤ |z r0| := by have := abs_pos.mpr hr0_nz; omega
    have hk0_lt : (|z r0| - 1).toNat < d + 1 := by omega
    let k0 : Fin (d + 1) := ⟨(|z r0| - 1).toNat, hk0_lt⟩
    let r1 : Fin (d + 2) := r0.succAbove (σ k0)
    have hne : r1 ≠ r0 := Fin.succAbove_ne r0 (σ k0)
    have habs_eq : |z r1| = |z r0| := by
      change |z (r0.succAbove (σ k0))| = |z r0|
      rw [hmag k0]; dsimp [k0]; omega
    have hz_eq : z r1 = z r0 := by
      rcases abs_eq_abs.mp habs_eq with h | h
      · exact h
      · exact absurd h (hnocomp r1 r0)
    have hS_eq : S = {r0, r1} := by
      ext r; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hr => ?_, fun hr => ?_⟩
      · by_contra hnr
        have hnr0 : r ≠ r0 := fun h => hnr (Or.inl h)
        have hnr1 : r ≠ r1 := fun h => hnr (Or.inr h)
        obtain ⟨τ, hinc', _⟩ := hr
        have hdif : ∀ a b : Fin (d + 1), a ≠ b → |z (r.succAbove a)| ≠ |z (r.succAbove b)| := by
          intro a b hab
          have hne_t : τ.symm a ≠ τ.symm b := fun hc => hab (τ.symm.injective hc)
          have hmono : StrictMono (fun k : Fin (d + 1) => |z (r.succAbove (τ k))|) :=
            Fin.strictMono_iff_lt_succ.mpr hinc'
          rcases lt_or_gt_of_ne hne_t with hlt | hlt
          · simpa using ne_of_lt (hmono hlt)
          · simpa using ne_of_gt (hmono hlt)
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hnr0.symm
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hnr1.symm
        have hab : a ≠ b := fun hc => hne (hb.symm.trans ((congrArg r.succAbove hc).symm.trans ha))
        exact hdif a b hab (by rw [ha, hb, hz_eq])
      · rcases hr with rfl | rfl
        · exact ⟨σ, hinc, hsgn⟩
        · have hf : ∀ t : Fin (d + 1), ∃ u : Fin (d + 1),
              r1.succAbove u = if t = σ k0 then r0 else r0.succAbove t := by
            intro t; split_ifs with ht
            · exact Fin.exists_succAbove_eq hne.symm
            · exact Fin.exists_succAbove_eq (fun hc => ht (Fin.succAbove_right_injective hc))
          let g : Fin (d + 1) → Fin (d + 1) := fun t =>
            idxAfterRemove r1 (if t = σ k0 then r0 else r0.succAbove t) (by
              split_ifs with ht
              · exact hne.symm
              · exact fun hc => ht (Fin.succAbove_right_injective hc))
          have hg : ∀ t, r1.succAbove (g t) = if t = σ k0 then r0 else r0.succAbove t :=
            fun t => succAbove_idxAfterRemove ..
          have hgbij : Function.Bijective g := by
            refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, rfl⟩
            intro t1 t2 h
            have he := (hg t1).symm.trans ((congrArg r1.succAbove h).trans (hg t2))
            split_ifs at he with c1 c2 c2
            · rw [c1, c2]
            · exact absurd he.symm (Fin.succAbove_ne r0 t2)
            · exact absurd he (Fin.succAbove_ne r0 t1)
            · exact Fin.succAbove_right_injective he
          have hval : ∀ t, z (r1.succAbove (g t)) = z (r0.succAbove t) := by
            intro t; rw [hg]; split_ifs with ht
            · rw [ht, ← hz_eq]
            · rfl
          refine ⟨Equiv.ofBijective g hgbij * σ, ?_, ?_⟩
          · intro k; simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply, hval]; exact hinc k
          · intro k; simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply, hval]; exact hsgn k
    rw [hS_eq, Finset.card_pair hne.symm]
    exact ⟨1, rfl⟩

private theorem sorted_alt_deletions {d : ℕ} (w : Fin (d + 2) → ℤ) (_hnz : ∀ k, w k ≠ 0)
    (hinc : ∀ k : Fin (d + 1), |w k.castSucc| < |w k.succ|) :
    let cnt := (Finset.univ.filter fun r : Fin (d + 2) =>
      isAltTuple (fun t : Fin (d + 1) => w (r.succAbove t)) true).card
    (isAltTuple w true ∨ isAltTuple w false → Odd cnt) ∧
    (¬ (isAltTuple w true ∨ isAltTuple w false) → Even cnt) := by
  have hmono : StrictMono (fun k : Fin (d + 2) => |w k|) := Fin.strictMono_iff_lt_succ.mpr hinc
  have halt_sub : ∀ r : Fin (d + 2),
      isAltTuple (fun t : Fin (d + 1) => w (r.succAbove t)) true ↔
        ∀ t : Fin (d + 1), 0 < w (r.succAbove t) ↔ Even t.1 := by
    intro r; refine ⟨fun ⟨τ, h1, h2⟩ => ?_, fun h => ⟨1, fun k => hmono
      (Fin.succAbove_lt_succAbove_iff.mpr k.castSucc_lt_succ), fun k => by simpa using h k⟩⟩
    have hτ : τ = 1 := by
      have hm1 : StrictMono (fun t : Fin (d + 1) => |w (r.succAbove t)|) :=
        hmono.comp (Fin.strictMono_succAbove r)
      have hm2 : StrictMono (fun t : Fin (d + 1) => |w (r.succAbove (τ t))|) :=
        Fin.strictMono_iff_lt_succ.mpr h1
      have hτm : StrictMono τ := fun a b hab => by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · exact ne_of_lt hab (τ.injective heq.symm)
        · exact not_lt.mpr (le_of_lt (hm1 hlt)) (hm2 hab)
      have hkeq : τ = Equiv.refl _ := by
          have hfg : ∀ x : Fin (d + 1), τ x = x := by
            have hle : ∀ n : ℕ, (hn : n < d + 1) → n ≤ (τ ⟨n, hn⟩).1 := by
              intro n; induction n with
              | zero => intro _; exact Nat.zero_le _
              | succ n ih =>
                intro hn
                have h1 := ih (by omega)
                have h2 : (τ ⟨n, by omega⟩).1 < (τ ⟨n + 1, hn⟩).1 :=
                  hτm (show (⟨n, by omega⟩ : Fin (d + 1)) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
                omega
            have hge : ∀ s n : ℕ, (hn : n + s < d + 1) →
                (τ ⟨n, by omega⟩).1 + s ≤ (τ ⟨n + s, hn⟩).1 := by
              intro s; induction s with
              | zero => intro _ _; simp
              | succ s ih =>
                intro n hn
                have h1 := ih n (by omega)
                have h2 : (τ ⟨n + s, by omega⟩).1 < (τ ⟨n + (s + 1), hn⟩).1 :=
                  hτm (Fin.mk_lt_mk.mpr (by omega))
                omega
            intro x
            have hx2 := x.2
            have h1 : x.1 ≤ (τ x).1 := hle x.1 hx2
            have h2 : (τ x).1 + (d - x.1) ≤ (τ ⟨x.1 + (d - x.1), by omega⟩).1 :=
              hge (d - x.1) x.1 (by omega)
            have h3 : (τ ⟨x.1 + (d - x.1), by omega⟩).1 < d + 1 := (τ _).2
            exact Fin.ext (by omega)
          ext y; exact congrArg Fin.val (hfg y)
      rw [hkeq]; rfl
    subst hτ; simpa using h2
  have halt_full : ∀ pf : Bool, isAltTuple w pf ↔
      ∀ k : Fin (d + 2), 0 < w k ↔ (if pf then Even k.1 else Odd k.1) := by
    intro pf
    refine ⟨fun ⟨τ, h1, h2⟩ => ?_, fun h => ⟨1, hinc, h⟩⟩
    have hm2 : StrictMono (fun k : Fin (d + 2) => |w (τ k)|) :=
      Fin.strictMono_iff_lt_succ.mpr h1
    have hτm : StrictMono τ := fun a b hab => by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · exact ne_of_lt hab (τ.injective heq.symm)
      · exact not_lt.mpr (le_of_lt (hmono hlt)) (hm2 hab)
    have hle : ∀ n : ℕ, (hn : n < d + 2) → n ≤ (τ ⟨n, hn⟩).1 := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn; have := ih (by omega)
        have : (τ ⟨n, by omega⟩).1 < (τ ⟨n + 1, hn⟩).1 :=
          hτm (show (⟨n, by omega⟩ : Fin (d + 2)) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
        omega
    have hge : ∀ s n : ℕ, (hn : n + s < d + 2) →
        (τ ⟨n, by omega⟩).1 + s ≤ (τ ⟨n + s, hn⟩).1 := by
      intro s; induction s with
      | zero => intro _ _; simp
      | succ s ih =>
        intro n hn; have := ih n (by omega)
        have : (τ ⟨n + s, by omega⟩).1 < (τ ⟨n + (s + 1), hn⟩).1 :=
          hτm (show (⟨n + s, by omega⟩ : Fin (d + 2)) < ⟨n + (s + 1), hn⟩ from by
            simp only [Fin.lt_def]; omega)
        omega
    have hfg : ∀ k : Fin (d + 2), τ k = k := fun k => by
      have hk4 := k.2
      have hk1 : k.1 ≤ (τ k).1 := hle k.1 hk4
      have hk2 : (τ k).1 + (d + 1 - k.1) ≤ (τ ⟨k.1 + (d + 1 - k.1), by omega⟩).1 :=
        hge (d + 1 - k.1) k.1 (by omega)
      have hk3 : (τ ⟨k.1 + (d + 1 - k.1), by omega⟩).1 < d + 2 := (τ _).2
      exact Fin.ext (by omega)
    intro k; have := h2 k; rwa [hfg k] at this
  set S := Finset.univ.filter fun r : Fin (d + 2) =>
    isAltTuple (fun t : Fin (d + 1) => w (r.succAbove t)) true
  have hmemS : ∀ r : Fin (d + 2), r ∈ S ↔
      (∀ t : Fin (d + 1), 0 < w (r.succAbove t) ↔ Even t.1) := by
    intro r; simp [S, halt_sub]
  have hpar_succ : ∀ n : ℕ, Even (n + 1) ↔ ¬ Even n := fun n => by
    rw [Nat.even_add_one]
  have hpar_pred : ∀ n : ℕ, 1 ≤ n → (Even (n - 1) ↔ ¬ Even n) := fun n hn => by
    have h := Nat.even_add_one (n := n - 1); rw [Nat.sub_add_cancel hn] at h
    exact ⟨fun h1 h2 => (h.mp h2) h1, fun h2 => by_contra fun h1 => h2 (h.mpr h1)⟩
  have hS_char : ∀ r : Fin (d + 2), r ∈ S ↔
      (∀ k : Fin (d + 2), k.1 < r.1 → (0 < w k ↔ Even k.1)) ∧
      (∀ k : Fin (d + 2), r.1 < k.1 → (0 < w k ↔ Odd k.1)) := by
    intro r; rw [hmemS]; refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ t => ?_⟩
    · intro k hk
      have ht := h ⟨k.1, by omega⟩
      have hsa : r.succAbove ⟨k.1, by omega⟩ = k := by
        ext; simp [Fin.succAbove, Fin.lt_def, show k.1 < r.1 from hk]
      simpa [hsa] using ht
    · intro k hk
      have ht := h ⟨k.1 - 1, by omega⟩
      have hsa : r.succAbove ⟨k.1 - 1, by omega⟩ = k := by
        ext; simp only [Fin.succAbove, Fin.lt_def]
        rw [if_neg (by dsimp; omega)]; dsimp; omega
      rw [hsa] at ht; rw [ht, hpar_pred k.1 (by omega), Nat.not_even_iff_odd]
    · by_cases hlt : t.1 < r.1
      · have hsa : (r.succAbove t).1 = t.1 := by simp [Fin.succAbove, Fin.lt_def, hlt]
        have := h1 (r.succAbove t) (by omega); rwa [hsa] at this
      · have hsa : (r.succAbove t).1 = t.1 + 1 := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; rw [if_neg hlt]; rfl
        have := h2 (r.succAbove t) (by omega)
        rw [this, hsa, ← Nat.not_even_iff_odd, hpar_succ, not_not]
  refine ⟨fun halt => ?_, fun hnalt => ?_⟩
  · rcases halt with hp | hn
    · rw [halt_full true] at hp
      have hSeq : S = {Fin.last (d + 1)} := by
        ext r; rw [hS_char, Finset.mem_singleton]
        refine ⟨fun ⟨_, h2⟩ => ?_, fun hr => ?_⟩
        · by_contra hne
          have hlt : r.1 < d + 1 := by
            have := r.2; have : r.1 ≠ d + 1 := fun hc => hne (Fin.ext hc); omega
          let k : Fin (d + 2) := ⟨r.1 + 1, by omega⟩
          have e1 : 0 < w k ↔ Even k.1 := by simpa using hp k
          have e2 := h2 k (Nat.lt_succ_self r.1)
          rw [← Nat.not_even_iff_odd] at e2
          exact iff_not_self (e1.symm.trans e2)
        · subst hr
          exact ⟨fun k _ => by simpa using hp k,
            fun k hk => absurd hk (by have := k.2; simp only [Fin.val_last]; omega)⟩
      rw [hSeq, Finset.card_singleton]; exact odd_one
    · rw [halt_full false] at hn
      have hSeq : S = {0} := by
        ext r; rw [hS_char, Finset.mem_singleton]
        refine ⟨fun ⟨h1, _⟩ => ?_, fun hr => ?_⟩
        · by_contra hne
          have hpos : 0 < r.1 := Nat.pos_of_ne_zero (fun hc => hne (Fin.ext hc))
          have e1 : 0 < w 0 ↔ Odd (0 : ℕ) := by simpa using hn 0
          have e2 : 0 < w 0 ↔ Even (0 : ℕ) := h1 0 hpos
          rw [← Nat.not_even_iff_odd] at e1
          exact iff_not_self (e2.symm.trans e1)
        · subst hr
          exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k.1), fun k _ => by simpa using hn k⟩
      rw [hSeq, Finset.card_singleton]; exact odd_one
  · by_cases he : S = ∅
    · rw [he]; exact Even.zero
    · obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨h1, h2⟩ := (hS_char r0).mp hr0
      by_cases hw0 : 0 < w (r0) ↔ Even r0.1
      · have hr0_lt : r0.1 < d + 1 := by
          by_contra hge
          apply hnalt; left; rw [halt_full true]; intro k; simp only [↓reduceIte]
          rcases lt_or_eq_of_le (show k.1 ≤ r0.1 by omega) with hlt | heq
          · exact h1 k hlt
          · rwa [show k = r0 from Fin.ext heq]
        let r1 : Fin (d + 2) := ⟨r0.1 + 1, by omega⟩
        have hS_pair : S = {r0, r1} := by
          ext r; rw [hS_char]; simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨g1, g2⟩ => ?_, fun hr => ?_⟩
          · by_cases hlt : r.1 < r0.1
            · have e1 := g2 r0 hlt; rw [← Nat.not_even_iff_odd] at e1
              exact (iff_not_self (hw0.symm.trans e1)).elim
            · by_cases hgt : r1.1 < r.1
              · have e1 := g1 r1 hgt
                have e2 := h2 r1 (Nat.lt_succ_self r0.1); rw [← Nat.not_even_iff_odd] at e2
                exact (iff_not_self (e1.symm.trans e2)).elim
              · rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hlt'
                · exact Or.inl (Fin.ext heq.symm)
                · exact Or.inr (Fin.ext (by dsimp [r1] at hgt ⊢; omega))
          · rcases hr with rfl | rfl
            · exact ⟨h1, h2⟩
            · refine ⟨fun k hk => ?_, fun k hk => h2 k (by dsimp [r1] at hk; omega)⟩
              rcases lt_or_eq_of_le (show k.1 ≤ r0.1 by dsimp [r1] at hk; omega) with hlt | heq
              · exact h1 k hlt
              · rwa [show k = r0 from Fin.ext heq]
        have hne : r0 ≠ r1 := fun hc => by have := congrArg Fin.val hc; dsimp [r1] at this; omega
        rw [hS_pair, Finset.card_pair hne]; exact ⟨1, rfl⟩
      · have hw0' : 0 < w r0 ↔ Odd r0.1 := by
          rw [← Nat.not_even_iff_odd]
          by_cases hp : 0 < w r0 <;> by_cases he' : Even r0.1 <;> simp [hp, he'] at hw0 ⊢
        have hr0_pos : 0 < r0.1 := by
          by_contra hle
          apply hnalt; right; rw [halt_full false]; intro k; simp only [Bool.false_eq_true,
            ↓reduceIte]
          rcases eq_or_lt_of_le (show r0.1 ≤ k.1 by omega) with heq | hlt
          · rwa [show k = r0 from Fin.ext heq.symm]
          · exact h2 k hlt
        let r1 : Fin (d + 2) := ⟨r0.1 - 1, by omega⟩
        have hS_pair : S = {r0, r1} := by
          ext r; rw [hS_char]; simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨g1, g2⟩ => ?_, fun hr => ?_⟩
          · by_cases hgt : r0.1 < r.1
            · have e1 := g1 r0 hgt; rw [← Nat.not_even_iff_odd] at hw0'
              exact (iff_not_self (e1.symm.trans hw0')).elim
            · by_cases hlt : r.1 < r1.1
              · have e1 := g2 r1 hlt; rw [← Nat.not_even_iff_odd] at e1
                have e2 := h1 r1 (by dsimp [r1]; omega)
                exact (iff_not_self (e2.symm.trans e1)).elim
              · rcases eq_or_lt_of_le (not_lt.mp hgt) with heq | hlt'
                · exact Or.inl (Fin.ext heq)
                · exact Or.inr (Fin.ext (by dsimp [r1] at hlt ⊢; omega))
          · rcases hr with rfl | rfl
            · exact ⟨h1, h2⟩
            · refine ⟨fun k hk => h1 k (by dsimp [r1] at hk; omega), fun k hk => ?_⟩
              rcases eq_or_lt_of_le (show r0.1 ≤ k.1 by dsimp [r1] at hk; omega) with heq | hlt
              · rwa [show k = r0 from Fin.ext heq.symm]
              · exact h2 k hlt
        have hne : r0 ≠ r1 := fun hc => by have := congrArg Fin.val hc; dsimp [r1] at this; omega
        rw [hS_pair, Finset.card_pair hne]; exact ⟨1, rfl⟩

private theorem hemi_fiber_parity {d : ℕ} (z : Fin (d + 2) → ℤ) (hnz : ∀ k, z k ≠ 0)
    (hnocomp : ∀ a b, z a ≠ -z b) :
    let cnt := (Finset.univ.filter fun r : Fin (d + 2) =>
      isAltTuple (fun t : Fin (d + 1) => z (r.succAbove t)) true).card
    (isAltTuple z true ∨ isAltTuple z false → Odd cnt) ∧
    (¬ (isAltTuple z true ∨ isAltTuple z false) → Even cnt) := by
  by_cases hinj : Function.Injective (fun k : Fin (d + 2) => |z k|)
  · let cmp : Fin (d + 2) → Fin (d + 2) → Bool := fun a b => if |z a| ≤ |z b| then true else false
    let L : List (Fin (d + 2)) := (List.finRange (d + 2)).mergeSort cmp
    have hlen : L.length = d + 2 := by
      rw [List.length_mergeSort, List.length_finRange]
    let σf : Fin (d + 2) → Fin (d + 2) := fun k => L.get (k.cast hlen.symm)
    have hnodup : L.Nodup :=
      (List.Perm.nodup_iff (List.mergeSort_perm (List.finRange (d + 2)) cmp)).mpr
        (List.nodup_finRange (d + 2))
    have hσbij : Function.Bijective σf := by
      refine (Fintype.bijective_iff_injective_and_card σf).mpr ⟨?_, rfl⟩
      intro a b hab
      have hget := (List.Nodup.get_inj_iff hnodup).mp hab
      exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val hget)
    let σ : Equiv.Perm (Fin (d + 2)) := Equiv.ofBijective σf hσbij
    have hcmp_iff : ∀ a b : Fin (d + 2), cmp a b = true ↔ |z a| ≤ |z b| := fun a b => by
      dsimp only [cmp]; split_ifs with h <;> simp [h]
    have hpw : L.Pairwise (fun a b => cmp a b = true) :=
      List.pairwise_mergeSort (le := cmp)
        (fun a b c h1 h2 =>
          (hcmp_iff a c).mpr (le_trans ((hcmp_iff a b).mp h1) ((hcmp_iff b c).mp h2)))
        (fun a b => by
          rcases le_total |z a| |z b| with h | h
          · exact (Bool.or_eq_true _ _).mpr (Or.inl ((hcmp_iff a b).mpr h))
          · exact (Bool.or_eq_true _ _).mpr (Or.inr ((hcmp_iff b a).mpr h)))
        (List.finRange (d + 2))
    have hinc : ∀ k : Fin (d + 1), |z (σ k.castSucc)| < |z (σ k.succ)| := by
      intro k
      have hcmp : cmp (σ k.castSucc) (σ k.succ) = true :=
        List.pairwise_iff_get.mp hpw (k.castSucc.cast hlen.symm) (k.succ.cast hlen.symm)
          (Fin.mk_lt_mk.mpr k.castSucc_lt_succ)
      have hle : |z (σ k.castSucc)| ≤ |z (σ k.succ)| := (hcmp_iff _ _).mp hcmp
      refine lt_of_le_of_ne hle (fun hc => ?_)
      exact ne_of_lt k.castSucc_lt_succ (σ.injective (hinj hc))
    let w := z ∘ σ
    have hres := sorted_alt_deletions w (fun k => hnz (σ k)) hinc
    have halt_eq : (isAltTuple w true ∨ isAltTuple w false) ↔
        (isAltTuple z true ∨ isAltTuple z false) := by
      rw [isAltTuple_perm, isAltTuple_perm]
    have hcard_eq : (Finset.univ.filter fun r : Fin (d + 2) =>
        isAltTuple (fun t : Fin (d + 1) => w (r.succAbove t)) true).card =
      (Finset.univ.filter fun r : Fin (d + 2) =>
        isAltTuple (fun t : Fin (d + 1) => z (r.succAbove t)) true).card := by
      refine Finset.card_bij (fun r _ => σ r) (fun r hr => ?_)
        (fun _ _ _ _ h => σ.injective h) (fun r hr => ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        let g : Fin (d + 1) → Fin (d + 1) := fun t =>
          idxAfterRemove (σ r) (σ (r.succAbove t))
            (fun hc => Fin.succAbove_ne r t (σ.injective hc))
        have hg : ∀ t, (σ r).succAbove (g t) = σ (r.succAbove t) :=
          fun t => succAbove_idxAfterRemove ..
        have hgb : Function.Bijective g := by
          refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, rfl⟩
          intro a b hab
          exact Fin.succAbove_right_injective (σ.injective
            ((hg a).symm.trans ((congrArg (σ r).succAbove hab).trans (hg b))))
        let τ := Equiv.ofBijective g hgb
        rw [← isAltTuple_perm _ τ]
        exact (isAltTuple_congr_set (fun t => by
          change z ((σ r).succAbove (g t)) = z (σ (r.succAbove t)); rw [hg]) true).mpr hr
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        let r' := σ.symm r
        let g : Fin (d + 1) → Fin (d + 1) := fun t =>
          idxAfterRemove r' (σ.symm (r.succAbove t)) (fun hc =>
            Fin.succAbove_ne r t (by simpa [r'] using congrArg σ hc))
        have hg : ∀ t, r'.succAbove (g t) = σ.symm (r.succAbove t) :=
          fun t => succAbove_idxAfterRemove ..
        have hgb : Function.Bijective g := by
          refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, rfl⟩
          intro a b hab
          exact Fin.succAbove_right_injective (σ.symm.injective
            ((hg a).symm.trans ((congrArg r'.succAbove hab).trans (hg b))))
        let τ := Equiv.ofBijective g hgb
        rw [← isAltTuple_perm _ τ]
        exact (isAltTuple_congr_set (fun t => by
          change z (σ (r'.succAbove (g t))) = z (r.succAbove t); rw [hg, σ.apply_symm_apply])
          true).mpr hr
    rw [← halt_eq, ← hcard_eq]; exact hres
  · have hnoalt : ¬ (isAltTuple z true ∨ isAltTuple z false) := by
      rintro (⟨σ, h1, _⟩ | ⟨σ, h1, _⟩) <;> apply hinj <;> intro a b hab
      · have hm : StrictMono (fun k => |z (σ k)|) := Fin.strictMono_iff_lt_succ.mpr h1
        have hne : σ.symm a = σ.symm b := by
          by_contra hc
          rcases lt_or_gt_of_ne hc with h | h
          · exact ne_of_lt (hm h) (by simpa using hab)
          · exact ne_of_gt (hm h) (by simpa using hab)
        exact σ.symm.injective hne
      · have hm : StrictMono (fun k => |z (σ k)|) := Fin.strictMono_iff_lt_succ.mpr h1
        have hne : σ.symm a = σ.symm b := by
          by_contra hc
          rcases lt_or_gt_of_ne hc with h | h
          · exact ne_of_lt (hm h) (by simpa using hab)
          · exact ne_of_gt (hm h) (by simpa using hab)
        exact σ.symm.injective hne
    refine ⟨fun h => absurd h hnoalt, fun _ => ?_⟩
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨r0, r1, habs, hne⟩ := hinj
    have hzeq : z r1 = z r0 := by
      rcases abs_eq_abs.mp habs.symm with h | h
      · exact h
      · exact absurd h (hnocomp r1 r0)
    set S := Finset.univ.filter fun r : Fin (d + 2) =>
      isAltTuple (fun t : Fin (d + 1) => z (r.succAbove t)) true
    by_cases he : S = ∅
    · rw [he]; exact Even.zero
    · have hsub : S ⊆ {r0, r1} := by
        intro r hr
        by_contra hnr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnr
        obtain ⟨τ, h1, _⟩ := (Finset.mem_filter.mp hr).2
        have hm : StrictMono (fun t => |z (r.succAbove (τ t))|) :=
          Fin.strictMono_iff_lt_succ.mpr h1
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hnr.1)
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm hnr.2)
        have hab : τ.symm a ≠ τ.symm b := fun hc =>
          hne (ha.symm.trans ((congrArg r.succAbove (τ.symm.injective hc)).trans hb))
        have heq : |z (r.succAbove (τ (τ.symm a)))| = |z (r.succAbove (τ (τ.symm b)))| := by
          simp [ha, hb, habs]
        rcases lt_or_gt_of_ne hab with h | h
        · exact ne_of_lt (hm h) heq
        · exact ne_of_gt (hm h) heq
      have hiff : r0 ∈ S ↔ r1 ∈ S := by
        have hsym : ∀ (a b : Fin (d + 2)), a ≠ b → z a = z b → a ∈ S → b ∈ S := by
          intro a b hab hz ha
          obtain ⟨σ, h1, h2⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨t0, ht0⟩ := Fin.exists_succAbove_eq hab.symm
          let g : Fin (d + 1) → Fin (d + 1) := fun t =>
            idxAfterRemove b (if t = t0 then a else a.succAbove t) (by
              split_ifs with ht
              · exact hab
              · exact fun hc => ht (Fin.succAbove_right_injective (hc.trans ht0.symm)))
          have hg : ∀ t, b.succAbove (g t) = if t = t0 then a else a.succAbove t :=
            fun t => succAbove_idxAfterRemove ..
          have hgb : Function.Bijective g := by
            refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, rfl⟩
            intro x y hxy
            have he' := (hg x).symm.trans ((congrArg b.succAbove hxy).trans (hg y))
            split_ifs at he' with c1 c2 c2
            · rw [c1, c2]
            · exact absurd he'.symm (Fin.succAbove_ne a y)
            · exact absurd he' (Fin.succAbove_ne a x)
            · exact Fin.succAbove_right_injective he'
          have hval : ∀ t, z (b.succAbove (g t)) = z (a.succAbove t) := by
            intro t; rw [hg]; split_ifs with ht
            · rw [ht, ht0, hz]
            · rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, Equiv.ofBijective g hgb * σ, ?_, ?_⟩
          · intro k; simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply, hval]; exact h1 k
          · intro k; simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply, hval]; exact h2 k
        exact ⟨hsym r0 r1 hne hzeq.symm, hsym r1 r0 (Ne.symm hne) hzeq⟩
      obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hr0S : r0 ∈ S := by
        rcases Finset.mem_insert.mp (hsub hr) with rfl | h
        · exact hr
        · exact hiff.mpr (by rwa [Finset.mem_singleton.mp h] at hr)
      have hSeq : S = {r0, r1} := Finset.Subset.antisymm hsub (by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
        · exact hr0S
        · rw [Finset.mem_singleton.mp h]; exact hiff.mp hr0S)
      rw [hSeq, Finset.card_pair hne]; exact ⟨1, rfl⟩

private theorem bdry_posAlt_odd : ∀ (d K : ℕ), 1 ≤ K →
    ∀ (lam : (Fin (d + 1) → ℤ) → ℤ),
    (∀ v, (∀ i, |v i| ≤ (K : ℤ)) → (∃ i, |v i| = (K : ℤ)) → lam v ≠ 0) →
    (∀ v, (∀ i, |v i| ≤ (K : ℤ)) → (∃ i, |v i| = (K : ℤ)) → lam (-v) = -lam v) →
    (∀ β : BdryRaw d, isBdry d K β → ∀ t1 t2 : Fin (d + 1),
      lam (bdryVert K β t1) ≠ -lam (bdryVert K β t2)) →
    Odd ((bdryFinset d K).filter fun β => isAltTuple (lam ∘ bdryVert K β) true).card
  | 0, K, hK, lam, hnz, hantip, _ => by
    classical
    let βp : BdryRaw 0 := (0, true, (Fin.elim0, Fin.elim0, Equiv.refl _))
    let βm : BdryRaw 0 := (0, false, (Fin.elim0, Fin.elim0, Equiv.refl _))
    have hne : βp ≠ βm := by intro h; have := congrArg (fun z => z.2.1) h; simp [βp, βm] at this
    have huniv : bdryFinset 0 K = {βp, βm} := by
      ext ⟨i0, s0, b, s, p⟩
      have hi : i0 = 0 := Fin.eq_zero i0
      have hb : b = Fin.elim0 := Subsingleton.elim _ _
      have hs : s = Fin.elim0 := Subsingleton.elim _ _
      have hp : p = Equiv.refl _ := Subsingleton.elim _ _
      subst hi hb hs hp
      cases s0 <;> simp [βp, βm, mem_bdryFinset, isBdry, isOrtho]
    let vp : Fin 1 → ℤ := bdryVert K βp 0
    have hvm : bdryVert K βm 0 = -vp := by
      have hneg : negBdry βp = βm := by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))) <;> ext i <;> exact
          i.elim0
      rw [← hneg]; exact bdryVert_neg (K := K) βp 0
    have hvp_bd := bdryVert_in_bdry hK (show isBdry 0 K βp from fun i => i.elim0) 0
    have hlz : lam vp ≠ 0 := hnz vp hvp_bd.1 hvp_bd.2
    have hlm : lam (bdryVert K βm 0) = -lam vp := by rw [hvm]; exact hantip vp hvp_bd.1 hvp_bd.2
    have halt0 : ∀ β : BdryRaw 0, isAltTuple (lam ∘ bdryVert K β) true ↔ 0 < lam (bdryVert K β 0) :=
      by
      intro β; refine ⟨fun ⟨σ, _, h2⟩ => ?_, fun h => ⟨1, fun k => k.elim0, fun k => ?_⟩⟩
      · have hσ : σ 0 = 0 := Fin.eq_zero (σ 0)
        have h20 := h2 0
        simpa only [hσ, Fin.val_zero, Even.zero, ↓reduceIte, iff_true,
          Function.comp_apply] using h20
      · have hk : k = 0 := Fin.eq_zero k; subst hk; simpa using h
    rw [huniv]
    rcases lt_or_gt_of_ne hlz with hneg | hpos
    · have hfilt : ({βp, βm} : Finset (BdryRaw 0)).filter
          (fun β => isAltTuple (lam ∘ bdryVert K β) true) = {βm} := by
        ext β; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, halt0]
        refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
        · rcases h1 with rfl | rfl
          · change 0 < lam vp at h2; omega
          · rfl
        · subst h; exact ⟨Or.inr rfl, by rw [hlm]; omega⟩
      rw [hfilt, Finset.card_singleton]; exact odd_one
    · have hfilt : ({βp, βm} : Finset (BdryRaw 0)).filter
          (fun β => isAltTuple (lam ∘ bdryVert K β) true) = {βp} := by
        ext β; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, halt0]
        refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
        · rcases h1 with rfl | rfl
          · rfl
          · rw [hlm] at h2; omega
        · subst h; exact ⟨Or.inl rfl, hpos⟩
      rw [hfilt, Finset.card_singleton]; exact odd_one
  | d + 1, K, hK, lam, hnz, hantip, hnocomp => by
    let HP := (bdryFinset (d + 1) K).filter isHplus
    have hp_eq : ((bdryFinset (d + 1) K).filter
        fun β => isAltTuple (lam ∘ bdryVert K β) true).card =
      (HP.filter fun β => isAltTuple (lam ∘ bdryVert K β) true ∨
        isAltTuple (lam ∘ bdryVert K β) false).card := by
      have hsplit : ((bdryFinset (d + 1) K).filter
          fun β => isAltTuple (lam ∘ bdryVert K β) true).card =
        (HP.filter fun β => isAltTuple (lam ∘ bdryVert K β) true).card +
        (((bdryFinset (d + 1) K).filter fun β => ¬ isHplus β).filter
          fun β => isAltTuple (lam ∘ bdryVert K β) true).card := by
        simp only [HP, Finset.filter_filter]
        have := Finset.card_filter_add_card_filter_not
          (s := (bdryFinset (d + 1) K).filter fun β => isAltTuple (lam ∘ bdryVert K β) true)
          (p := isHplus)
        simp only [Finset.filter_filter] at this
        rw [← this]; congr 2 <;> ext β <;> simp [and_comm]
      have hneg_bij : (((bdryFinset (d + 1) K).filter fun β => ¬ isHplus β).filter
          fun β => isAltTuple (lam ∘ bdryVert K β) true).card =
        (HP.filter fun β => isAltTuple (lam ∘ bdryVert K β) false).card := by
        refine Finset.card_bij (fun β _ => negBdry β) (fun β hβ => ?_)
          (fun a _ b _ h => by rw [← negBdry_invol a, h, negBdry_invol])
          (fun β hβ => ⟨negBdry β, ?_, negBdry_invol β⟩)
        · simp only [HP, Finset.mem_filter, mem_bdryFinset] at hβ ⊢
          refine ⟨⟨negBdry_isBdry hβ.1.1, (isHplus_neg_iff β).mpr hβ.1.2⟩, ?_⟩
          have hfn : lam ∘ bdryVert K (negBdry β) = -(lam ∘ bdryVert K β) := by
            ext t; simp only [Function.comp_apply, bdryVert_neg, Pi.neg_apply]
            have hbd := bdryVert_in_bdry hK hβ.1.1 t
            exact hantip _ hbd.1 hbd.2
          have hnz' : ∀ t, (lam ∘ bdryVert K (negBdry β)) t ≠ 0 := fun t => by
            have hbd := bdryVert_in_bdry hK (negBdry_isBdry hβ.1.1) t
            exact hnz _ hbd.1 hbd.2
          have hfn2 : lam ∘ bdryVert K β = -(lam ∘ bdryVert K (negBdry β)) := by
            rw [hfn, neg_neg]
          rw [← isAltTuple_neg _ hnz', ← hfn2]; exact hβ.2
        · simp only [HP, Finset.mem_filter, mem_bdryFinset] at hβ ⊢
          refine ⟨⟨negBdry_isBdry hβ.1.1, (isHplus_neg_iff β).mp.mt (not_not.mpr hβ.1.2)⟩, ?_⟩
          have hfn : lam ∘ bdryVert K (negBdry β) = -(lam ∘ bdryVert K β) := by
            ext t; simp only [Function.comp_apply, bdryVert_neg, Pi.neg_apply]
            have hbd := bdryVert_in_bdry hK hβ.1.1 t
            exact hantip _ hbd.1 hbd.2
          have hnz' : ∀ t, (lam ∘ bdryVert K β) t ≠ 0 := fun t => by
            have hbd := bdryVert_in_bdry hK hβ.1.1 t
            exact hnz _ hbd.1 hbd.2
          rw [hfn, isAltTuple_neg _ hnz']; exact hβ.2
      have hdisj : Disjoint (HP.filter fun β => isAltTuple (lam ∘ bdryVert K β) true)
          (HP.filter fun β => isAltTuple (lam ∘ bdryVert K β) false) := by
        refine Finset.disjoint_left.mpr fun β h1 h2 => ?_
        obtain ⟨σ1, g1, s1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨σ2, g2, s2⟩ := (Finset.mem_filter.mp h2).2
        have hm1 : StrictMono (fun k => |lam (bdryVert K β (σ1 k))|) :=
          Fin.strictMono_iff_lt_succ.mpr g1
        have hm2 : StrictMono (fun k => |lam (bdryVert K β (σ2 k))|) :=
          Fin.strictMono_iff_lt_succ.mpr g2
        have h0eq : σ1 0 = σ2 0 := by
          by_contra hc
          have h1le : |lam (bdryVert K β (σ1 0))| < |lam (bdryVert K β (σ1 (σ1.symm (σ2 0))))| :=
            hm1 (Nat.pos_of_ne_zero fun h0 => hc (by
              have := congrArg σ1 (Fin.ext (show (σ1.symm (σ2 0)).1 = (0 : Fin (d + 2)).1 from h0))
              simpa using this.symm))
          have h2le : |lam (bdryVert K β (σ2 0))| < |lam (bdryVert K β (σ2 (σ2.symm (σ1 0))))| :=
            hm2 (Nat.pos_of_ne_zero fun h0 => hc (by
              have := congrArg σ2 (Fin.ext (show (σ2.symm (σ1 0)).1 = (0 : Fin (d + 2)).1 from h0))
              simpa using this))
          simp at h1le h2le; omega
        have p1 : 0 < lam (bdryVert K β (σ1 0)) := (s1 0).mpr Even.zero
        have p2 : ¬ 0 < lam (bdryVert K β (σ2 0)) := by
          have := s2 0; simp [Nat.not_odd_zero] at this; omega
        rw [h0eq] at p1; exact p2 p1
      classical
      rw [hsplit, hneg_bij, ← Finset.card_union_of_disjoint hdisj, ← Finset.filter_or]
    let P : Finset (BdryRaw (d + 1) × Fin (d + 2)) :=
      (HP ×ˢ Finset.univ).filter fun x =>
        isAltTuple (fun t : Fin (d + 1) => lam (bdryVert K x.1 (x.2.succAbove t))) true
    have hP_fiber : Even (P.card + (HP.filter fun β =>
        isAltTuple (lam ∘ bdryVert K β) true ∨
        isAltTuple (lam ∘ bdryVert K β) false).card) := by
      have hsum : P.card = ∑ β ∈ HP, (Finset.univ.filter fun r : Fin (d + 2) =>
          isAltTuple (fun t : Fin (d + 1) => lam (bdryVert K β (r.succAbove t))) true).card := by
        simp only [P, Finset.card_filter, Finset.sum_product]
      have hsum2 : (HP.filter fun β => isAltTuple (lam ∘ bdryVert K β) true ∨
          isAltTuple (lam ∘ bdryVert K β) false).card =
        ∑ β ∈ HP, if isAltTuple (lam ∘ bdryVert K β) true ∨
          isAltTuple (lam ∘ bdryVert K β) false then 1 else 0 := Finset.card_filter ..
      rw [hsum, hsum2, ← Finset.sum_add_distrib]
      refine Finset.even_sum _ fun β hβ => ?_
      have hβb : isBdry (d + 1) K β := mem_bdryFinset.mp (Finset.mem_filter.mp hβ).1
      have hfp := hemi_fiber_parity (lam ∘ bdryVert K β)
        (fun k => hnz _ (bdryVert_in_bdry hK hβb k).1 (bdryVert_in_bdry hK hβb k).2)
        (hnocomp β hβb)
      split_ifs with ha
      · exact (hfp.1 ha).add_one
      · rw [add_zero]; exact hfp.2 ha
    let Pnon := P.filter fun x => ¬ isEquator x
    let Peq := P.filter isEquator
    have hP_split : P.card = Peq.card + Pnon.card :=
      (Finset.card_filter_add_card_filter_not (s := P) (p := isEquator)).symm
    have hPnon_ev : Even Pnon.card := by
      refine card_even_of_fpf_invol Pnon (hplusInv K) (fun x hx => ?_) (fun x hx => ?_)
        (fun x hx => ?_)
      · simp only [Pnon, P, HP, Finset.mem_filter, Finset.mem_product, mem_bdryFinset,
          Finset.mem_univ, and_true] at hx ⊢
        obtain ⟨h1, h2, h3, _, _, h6⟩ := hplusInv_props hK x hx.1.1.1 hx.1.1.2 hx.2
        refine ⟨⟨⟨h1, h2⟩, ?_⟩, h3⟩
        exact (isAltTuple_congr_set (fun t => by rw [h6 t]) true).mpr hx.1.2
      · simp only [Pnon, P, HP, Finset.mem_filter, Finset.mem_product, mem_bdryFinset,
          Finset.mem_univ, and_true] at hx
        exact (hplusInv_props hK x hx.1.1.1 hx.1.1.2 hx.2).2.2.2.1
      · simp only [Pnon, P, HP, Finset.mem_filter, Finset.mem_product, mem_bdryFinset,
          Finset.mem_univ, and_true] at hx
        exact (hplusInv_props hK x hx.1.1.1 hx.1.1.2 hx.2).2.2.2.2.1
    let lam' : (Fin (d + 1) → ℤ) → ℤ := fun w => lam (Fin.snoc w 0)
    have hsnoc_bd : ∀ w : Fin (d + 1) → ℤ, (∀ i, |w i| ≤ (K : ℤ)) → (∃ i, |w i| = (K : ℤ)) →
        (∀ k, |@Fin.snoc (d + 1) (fun _ => ℤ) w 0 k| ≤ (K : ℤ)) ∧
          ∃ k, |@Fin.snoc (d + 1) (fun _ => ℤ) w 0 k| = (K : ℤ) := by
      intro w h1 ⟨i, hi⟩
      exact ⟨fun k => Fin.lastCases (by simp) (fun j => by simpa using h1 j) k,
        i.castSucc, by simpa using hi⟩
    have hsnoc_neg : ∀ w : Fin (d + 1) → ℤ,
        @Fin.snoc (d + 1) (fun _ => ℤ) (-w) 0 = -@Fin.snoc (d + 1) (fun _ => ℤ) w 0 := by
      intro w; ext k; refine Fin.lastCases (by simp) (fun j => by simp) k
    obtain ⟨heq1, heq2, heq3⟩ := eqToHplus_spec (d := d) hK
    have hPeq_card : Peq.card =
        ((bdryFinset d K).filter fun γ => isAltTuple (lam' ∘ bdryVert K γ) true).card := by
      symm
      refine Finset.card_bij (fun γ _ => (eqToHplus γ, Fin.last (d + 1))) (fun γ hγ => ?_)
        (fun a _ b _ h => heq2 a b (congrArg Prod.fst h)) (fun x hx => ?_)
      · simp only [Finset.mem_filter, mem_bdryFinset, Peq, P, HP, Finset.mem_product,
          Finset.mem_univ, and_true] at hγ ⊢
        obtain ⟨g1, g2, g3, g4⟩ := heq1 γ hγ.1
        refine ⟨⟨⟨g1, g2⟩, ?_⟩, g3⟩
        exact (isAltTuple_congr_set (fun t => by
          simp [Fin.succAbove_last, g4 t, lam']) true).mpr hγ.2
      · simp only [Peq, P, HP, Finset.mem_filter, Finset.mem_product, mem_bdryFinset,
          Finset.mem_univ, and_true] at hx
        obtain ⟨γ, hγb, hγeq⟩ := heq3 x hx.1.1.1 hx.1.1.2 hx.2
        refine ⟨γ, Finset.mem_filter.mpr ⟨mem_bdryFinset.mpr hγb, ?_⟩, hγeq⟩
        have h4 := (heq1 γ hγb).2.2.2
        have hxalt := hx.1.2; rw [← hγeq] at hxalt
        exact (isAltTuple_congr_set (fun t => by
          simp [Fin.succAbove_last, h4 t, lam']) true).mp hxalt
    have hih : Odd Peq.card := by
      rw [hPeq_card]
      refine bdry_posAlt_odd d K hK lam'
        (fun w h1 h2 => hnz _ (hsnoc_bd w h1 h2).1 (hsnoc_bd w h1 h2).2)
        (fun w h1 h2 => by
          simp only [lam', hsnoc_neg]
          exact hantip _ (hsnoc_bd w h1 h2).1 (hsnoc_bd w h1 h2).2)
        (fun γ hγ t1 t2 => ?_)
      obtain ⟨g1, _, _, g4⟩ := heq1 γ hγ
      have := hnocomp (eqToHplus γ) g1 t1.castSucc t2.castSucc
      rwa [g4 t1, g4 t2] at this
    rw [hp_eq]
    rw [hP_split] at hP_fiber
    rcases hih with ⟨a, ha⟩
    rcases hPnon_ev with ⟨b, hb⟩
    rcases hP_fiber with ⟨c, hc⟩
    exact ⟨c - a - b - 1, by omega⟩

/-- Self-contained finite cubical Tucker-Fan theorem: every labeling
`lam : {-K, ..., K}^{n+1} → {±1, ..., ±(n+1)}` that is antipodal on the boundary cube sphere
`{v | max_i |v_i| = K}` admits two sign-compatible grid-neighbors `u, v` (`|u_i - v_i| ≤ 1` and
`0 ≤ u_i * v_i` in every coordinate) with complementary labels `lam u = -lam v`. -/
theorem cubical_tucker_fan (n K : ℕ) (hK : 1 ≤ K)
    (lam : (Fin (n + 1) → ℤ) → ℤ)
    (hrange : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ (K : ℤ)) →
      lam v ≠ 0 ∧ |lam v| ≤ (n + 1 : ℤ))
    (hantip : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ (K : ℤ)) →
      (∃ i, |v i| = (K : ℤ)) → lam (-v) = -lam v) :
    ∃ u v : Fin (n + 1) → ℤ,
      (∀ i, |u i| ≤ (K : ℤ)) ∧ (∀ i, |v i| ≤ (K : ℤ)) ∧
      (∀ i, |u i - v i| ≤ 1 ∧ 0 ≤ u i * v i) ∧ lam u = -lam v := by
  by_contra hno
  have hnocomp : ∀ u v : Fin (n + 1) → ℤ, (∀ i, |u i| ≤ (K : ℤ)) → (∀ i, |v i| ≤ (K : ℤ)) →
      (∀ i, |u i - v i| ≤ 1 ∧ 0 ≤ u i * v i) → lam u ≠ -lam v :=
    fun u v hu hv huv hc => hno ⟨u, v, hu, hv, huv, hc⟩
  let Q : Finset (OrthoRaw (n + 1) × Fin (n + 2)) :=
    ((orthoFinset (n + 1) K) ×ˢ Finset.univ).filter fun x =>
      isAltTuple (fun t : Fin (n + 1) => lam (orthoVert x.1 (x.2.succAbove t))) true
  have hQ_ev : Even Q.card := by
    have hsum : Q.card = ∑ o ∈ orthoFinset (n + 1) K, (Finset.univ.filter fun r : Fin (n + 2) =>
        isAltTuple (fun t : Fin (n + 1) => lam (orthoVert o (r.succAbove t))) true).card := by
      simp only [Q, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    refine Finset.even_sum _ fun o ho => ?_
    have ho' := mem_orthoFinset.mp ho
    exact bulk_fiber_even (lam ∘ orthoVert o)
      (fun k => hrange _ (orthoVert_in_cube ho' k))
      (fun a b => hnocomp _ _ (orthoVert_in_cube ho' a) (orthoVert_in_cube ho' b)
        (orthoVert_compat ho' a b))
  let Qbd := Q.filter (isBulkBdry K)
  let Qint := Q.filter fun x => ¬ isBulkBdry K x
  have hQ_split : Q.card = Qbd.card + Qint.card :=
    (Finset.card_filter_add_card_filter_not (s := Q) (p := isBulkBdry K)).symm
  have hQint_ev : Even Qint.card := by
    refine card_even_of_fpf_invol Qint bulkInv (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · simp only [Qint, Q, Finset.mem_filter, Finset.mem_product, mem_orthoFinset, Finset.mem_univ,
        and_true] at hx ⊢
      obtain ⟨h1, h2, _, _, h5⟩ := bulkInv_props hK x hx.1.1 hx.2
      exact ⟨⟨h1, (isAltTuple_congr_set (fun t => by rw [h5 t]) true).mpr hx.1.2⟩, h2⟩
    · simp only [Qint, Q, Finset.mem_filter, Finset.mem_product, mem_orthoFinset] at hx
      exact (bulkInv_props hK x hx.1.1.1 hx.2).2.2.1
    · simp only [Qint, Q, Finset.mem_filter, Finset.mem_product, mem_orthoFinset] at hx
      exact (bulkInv_props hK x hx.1.1.1 hx.2).2.2.2.1
  obtain ⟨hbij1, hbij2⟩ := bdryToBulk_bij (d := n) hK
  have hQbd_card : Qbd.card =
      ((bdryFinset n K).filter fun β => isAltTuple (lam ∘ bdryVert K β) true).card := by
    symm
    refine Finset.card_bij (fun β _ => (bdryToBulk K β, 0)) (fun β hβ => ?_)
      (fun a _ b _ h => hbij1 a b (congrArg Prod.fst h)) (fun x hx => ?_)
    · simp only [Finset.mem_filter, mem_bdryFinset, Qbd, Q, Finset.mem_product, mem_orthoFinset,
        Finset.mem_univ, and_true] at hβ ⊢
      obtain ⟨g1, g2, g3⟩ := bdryToBulk_spec hK β hβ.1
      exact ⟨⟨g1, (isAltTuple_congr_set (fun t => by
        simp [g3 t]) true).mpr hβ.2⟩, g2⟩
    · simp only [Qbd, Q, Finset.mem_filter, Finset.mem_product, mem_orthoFinset, Finset.mem_univ,
        and_true] at hx
      have hr0 : x.2 = 0 := hx.2.1
      obtain ⟨β, hβb, hβeq⟩ := hbij2 x.1 hx.1.1 ⟨rfl, hr0 ▸ hx.2.2⟩
      refine ⟨β, Finset.mem_filter.mpr ⟨mem_bdryFinset.mpr hβb, ?_⟩, Prod.ext hβeq hr0.symm⟩
      have g3 := (bdryToBulk_spec hK β hβb).2.2
      have hxalt := hx.1.2; rw [hr0, ← hβeq] at hxalt
      exact (isAltTuple_congr_set (fun t => by
        simp [g3 t]) true).mp hxalt
  have hQbd_odd : Odd Qbd.card := by
    rw [hQbd_card]
    exact bdry_posAlt_odd n K hK lam (fun v h1 _ => (hrange v h1).1) hantip
      (fun β hβ t1 t2 => hnocomp _ _ (bdryVert_in_bdry hK hβ t1).1
        (bdryVert_in_bdry hK hβ t2).1 (bdryVert_compat hβ t1 t2))
  rw [hQ_split] at hQ_ev
  rcases hQ_ev with ⟨a, ha⟩
  rcases hQint_ev with ⟨b, hb⟩
  rcases hQbd_odd with ⟨c, hc⟩
  omega

/- ### Section 2: Symmetric category on the `l_infty` sphere and closed form of `d_M` -/

private def linfSphere (D : ℕ) : Set (Fin (D + 1) → ℝ) :=
  {x | (∀ i : Fin (D + 1), |x i| ≤ 1) ∧ ∃ i : Fin (D + 1), |x i| = 1}

private theorem linfSphere_nonempty (D : ℕ) : (linfSphere D).Nonempty := by
  refine ⟨fun i => if i = 0 then 1 else 0, fun i => ?_, 0, by simp⟩
  dsimp only; split_ifs <;> norm_num

private theorem linfSphere_neg {D : ℕ} {x : Fin (D + 1) → ℝ} (hx : x ∈ linfSphere D) :
    -x ∈ linfSphere D :=
  ⟨fun i => by simpa using hx.1 i, let ⟨i, hi⟩ := hx.2; ⟨i, by simpa using hi⟩⟩

private theorem linfSphere_isCompact (D : ℕ) : IsCompact (linfSphere D) := by
  have hsub : linfSphere D ⊆ Set.univ.pi fun _ : Fin (D + 1) => Set.Icc (-1 : ℝ) 1 := by
    intro x hx i _; exact abs_le.mp (hx.1 i)
  have hbox : IsCompact (Set.univ.pi fun _ : Fin (D + 1) => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (linfSphere D) := by
    have h1 : IsClosed {x : Fin (D + 1) → ℝ | ∀ i, |x i| ≤ 1} := by
      have : {x : Fin (D + 1) → ℝ | ∀ i, |x i| ≤ 1} =
          ⋂ i : Fin (D + 1), {x | |x i| ≤ 1} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (continuous_abs.comp (continuous_apply i))
        continuous_const
    have h2 : IsClosed {x : Fin (D + 1) → ℝ | ∃ i, |x i| = 1} := by
      have : {x : Fin (D + 1) → ℝ | ∃ i, |x i| = 1} =
          ⋃ i : Fin (D + 1), {x | |x i| = 1} := by ext x; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq (continuous_abs.comp (continuous_apply i)) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

private theorem dist_neg_neg_pi {D : ℕ} (x y : Fin (D + 1) → ℝ) : dist (-x) (-y) = dist x y := by
  have hle : ∀ a b : Fin (D + 1) → ℝ, dist (-a) (-b) ≤ dist a b := fun a b =>
    (dist_pi_le_iff dist_nonneg).mpr fun i => by
      have h1 : dist ((-a) i) ((-b) i) = dist (a i) (b i) := by
        simp only [Real.dist_eq, Pi.neg_apply]; rw [← abs_neg]; congr 1; ring
      rw [h1]; exact dist_le_pi_dist a b i
  exact le_antisymm (hle x y) (by simpa only [neg_neg] using hle (-x) (-y))

private theorem dist_self_neg_sphere {D : ℕ} {x : Fin (D + 1) → ℝ} (hx : x ∈ linfSphere D) :
    dist x (-x) = 2 := by
  apply le_antisymm
  · refine (dist_pi_le_iff (by norm_num)).mpr fun i => ?_
    rw [Real.dist_eq, Pi.neg_apply, sub_neg_eq_add, ← two_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := hx.1 i; linarith
  · obtain ⟨i, hi⟩ := hx.2
    calc (2 : ℝ) = dist (x i) ((-x) i) := by
          rw [Real.dist_eq, Pi.neg_apply, sub_neg_eq_add, ← two_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), hi, mul_one]
      _ ≤ dist x (-x) := dist_le_pi_dist x (-x) i

private theorem infDist_neg_set {D : ℕ} (x : Fin (D + 1) → ℝ) (S : Set (Fin (D + 1) → ℝ)) :
    Metric.infDist (-x) (-S) = Metric.infDist x S := by
  by_cases hS : S.Nonempty
  · have hmem_neg : ∀ {z : Fin (D + 1) → ℝ}, z ∈ S → -z ∈ -S := fun hz =>
      Set.mem_neg.mpr (by rwa [neg_neg])
    have hS' : (-S).Nonempty := let ⟨z, hz⟩ := hS; ⟨-z, hmem_neg hz⟩
    apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨z, hz, hdz⟩ := (Metric.infDist_lt_iff hS).mp (lt_add_of_pos_right _ hε)
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (hmem_neg hz))
        (by rwa [dist_neg_neg_pi])
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨z, hz, hdz⟩ := (Metric.infDist_lt_iff hS').mp (lt_add_of_pos_right _ hε)
      have hnz : -z ∈ S := Set.mem_neg.mp hz
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hnz)
        (by rwa [← dist_neg_neg_pi x (-z), neg_neg])
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.neg_empty, Metric.infDist_empty,
      Metric.infDist_empty]

private theorem exists_finite_sphere_net (D : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (T : ℕ) (p : Fin (T + 1) → Fin (D + 1) → ℝ),
      (∀ γ : Fin (T + 1), p γ ∈ linfSphere D) ∧
      ∀ y ∈ linfSphere D, ∃ γ : Fin (T + 1), dist y (p γ) ≤ ρ := by
  let K : ℕ := max 1 ⌈1 / ρ⌉₊
  have hK1 : 1 ≤ K := le_max_left ..
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKge : 1 / ρ ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right ..))
  have hinv_le : 1 / (2 * (K : ℝ)) ≤ ρ := by
    have h1 : 1 / (K : ℝ) ≤ ρ := by
      rw [div_le_iff₀ hKpos]
      have := (div_le_iff₀ hρ).mp hKge
      linarith
    have h2 : 1 / (2 * (K : ℝ)) ≤ 1 / (K : ℝ) :=
      one_div_le_one_div_of_le hKpos (by linarith)
    exact le_trans h2 h1
  let G : Finset (Fin (D + 1) → ℤ) :=
    (Fintype.piFinset fun _ : Fin (D + 1) => Finset.Icc (-(K : ℤ)) (K : ℤ)).filter
      fun a => ∃ i : Fin (D + 1), |a i| = (K : ℤ)
  let a0 : Fin (D + 1) → ℤ := fun i => if i = 0 then (K : ℤ) else 0
  have ha0 : a0 ∈ G := by
    simp only [G, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, 0, by simp [a0, abs_of_nonneg (show (0 : ℤ) ≤ K by omega)]⟩
    dsimp [a0]; split_ifs <;> omega
  have hGcard : 0 < G.card := Finset.card_pos.mpr ⟨a0, ha0⟩
  let T : ℕ := G.card - 1
  have hTeq : G.card = T + 1 := by omega
  let e : Fin (T + 1) ≃ {a // a ∈ G} := (Fintype.equivFinOfCardEq (by simp [hTeq])).symm
  let toPt : (Fin (D + 1) → ℤ) → Fin (D + 1) → ℝ := fun a i => (a i : ℝ) / (K : ℝ)
  refine ⟨T, fun γ => toPt (e γ).1, fun γ => ?_, fun y hy => ?_⟩
  · have hmem := (e γ).2
    simp only [G, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hmem
    refine ⟨fun i => ?_, ?_⟩
    · simp only [toPt, abs_div, abs_of_pos hKpos]
      rw [div_le_one hKpos]
      have : |((e γ).1 i)| ≤ (K : ℤ) := abs_le.mpr (hmem.1 i)
      exact_mod_cast this
    · obtain ⟨i, hi⟩ := hmem.2
      refine ⟨i, ?_⟩
      simp only [toPt, abs_div, abs_of_pos hKpos]
      have : |(((e γ).1 i : ℤ) : ℝ)| = (K : ℝ) := by exact_mod_cast hi
      rw [this, div_self (ne_of_gt hKpos)]
  · let a : Fin (D + 1) → ℤ := fun i => ⌊(K : ℝ) * y i + 1 / 2⌋
    have ha_diff : ∀ i : Fin (D + 1), |(K : ℝ) * y i - (a i : ℝ)| ≤ 1 / 2 := by
      intro i
      have h1 : (a i : ℝ) ≤ (K : ℝ) * y i + 1 / 2 := Int.floor_le _
      have h2 : (K : ℝ) * y i + 1 / 2 < (a i : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_le]; constructor <;> linarith
    have ha_bd : ∀ i : Fin (D + 1), -(K : ℤ) ≤ a i ∧ a i ≤ (K : ℤ) := by
      intro i
      have hyi := abs_le.mp (hy.1 i)
      have hlo : (-(K : ℝ)) ≤ (K : ℝ) * y i := by
        have := mul_le_mul_of_nonneg_left hyi.1 (le_of_lt hKpos); linarith
      have hhi : (K : ℝ) * y i ≤ (K : ℝ) := by
        have := mul_le_mul_of_nonneg_left hyi.2 (le_of_lt hKpos); linarith
      have hd := abs_le.mp (ha_diff i)
      have h1 : (-(K : ℤ) : ℝ) - 1 < (a i : ℝ) := by push_cast; linarith
      have h2 : (a i : ℝ) < ((K : ℤ) : ℝ) + 1 := by push_cast; linarith
      have h1' : -(K : ℤ) - 1 < a i := by exact_mod_cast h1
      have h2' : a i < (K : ℤ) + 1 := by exact_mod_cast h2
      omega
    have haG : a ∈ G := by
      simp only [G, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨ha_bd, ?_⟩
      obtain ⟨i0, hi0⟩ := hy.2
      refine ⟨i0, ?_⟩
      have hd := abs_le.mp (ha_diff i0)
      rcases eq_or_eq_neg_of_abs_eq hi0 with hp | hn
      · have h1 : ((K : ℤ) : ℝ) - 1 < (a i0 : ℝ) := by rw [hp] at hd; push_cast; linarith
        have h1' : (K : ℤ) - 1 < a i0 := by exact_mod_cast h1
        have h2' := (ha_bd i0).2
        have heq : a i0 = (K : ℤ) := by omega
        rw [heq, abs_of_nonneg (by omega)]
      · have h2 : (a i0 : ℝ) < (-(K : ℤ) : ℝ) + 1 := by rw [hn] at hd; push_cast; linarith
        have h2' : a i0 < -(K : ℤ) + 1 := by exact_mod_cast h2
        have h1' := (ha_bd i0).1
        have heq : a i0 = -(K : ℤ) := by omega
        rw [heq, abs_neg, abs_of_nonneg (by omega)]
    refine ⟨e.symm ⟨a, haG⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    refine (dist_pi_le_iff (le_of_lt hρ)).mpr fun i => ?_
    rw [Real.dist_eq]
    have hcalc : |y i - (a i : ℝ) / (K : ℝ)| ≤ 1 / (2 * (K : ℝ)) := by
      have heq : y i - (a i : ℝ) / (K : ℝ) = ((K : ℝ) * y i - (a i : ℝ)) / (K : ℝ) := by
        field_simp
      rw [heq, abs_div, abs_of_pos hKpos]
      have := div_le_div_of_nonneg_right (ha_diff i) (le_of_lt hKpos)
      rwa [div_div] at this
    exact le_trans hcalc hinv_le

private def hasSymmCatLe (D : ℕ) (Y : Set (Fin (D + 1) → ℝ)) (k : ℕ) : Prop :=
  ∃ O : Fin k → Set (Fin (D + 1) → ℝ),
    (∀ j : Fin k, IsOpen (O j) ∧ Disjoint (O j) (-O j)) ∧
    Y ⊆ ⋃ j : Fin k, (O j ∪ -O j)

private theorem hasSymmCatLe_mono {D k1 k2 : ℕ} {Y : Set (Fin (D + 1) → ℝ)} (hk : k1 ≤ k2)
    (h : hasSymmCatLe D Y k1) : hasSymmCatLe D Y k2 := by
  obtain ⟨O, hO, hcov⟩ := h
  refine ⟨fun j => if hj : j.1 < k1 then O ⟨j.1, hj⟩ else ∅, fun j => ?_, fun x hx => ?_⟩
  · dsimp only; split_ifs with hj
    · exact hO ⟨j.1, hj⟩
    · simp
  · obtain ⟨j, hjx⟩ := Set.mem_iUnion.mp (hcov hx)
    refine Set.mem_iUnion.mpr ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, ?_⟩
    simpa [j.2] using hjx

private theorem not_hasSymmCatLe_zero_nonempty {D : ℕ} {Y : Set (Fin (D + 1) → ℝ)}
    (h : ¬ hasSymmCatLe D Y 0) : Y.Nonempty := by
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty] at he
  exact h ⟨Fin.elim0, fun j => j.elim0, by simp [he]⟩

/-- The `l_infty` unit sphere `Sigma^D = {x ∈ [-1, 1]^{D+1} | max_i |x_i| = 1}` has symmetric
category `D + 1`: for every `D ≥ 1`, no `D` disjoint antipodal open pairs `(O_j, -O_j)` in
`ℝ^{D+1}` cover `Sigma^D` (proved without homology from `cubical_tucker_fan` via interior
`+(D + 1)` padding). -/
theorem linf_sphere_symm_category (D : ℕ) (hD : 1 ≤ D)
    (O : Fin D → Set (Fin (D + 1) → ℝ))
    (hopen : ∀ j : Fin D, IsOpen (O j))
    (hdisj : ∀ j : Fin D, Disjoint (O j) (-O j)) :
    ¬ ({x : Fin (D + 1) → ℝ | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1} ⊆
        ⋃ j : Fin D, (O j ∪ -O j)) := by
  intro hcov
  change linfSphere D ⊆ _ at hcov
  have hcomp : IsCompact (linfSphere D) := linfSphere_isCompact D
  let Cp : Fin D → Set (Fin (D + 1) → ℝ) := fun j => linfSphere D \ O j
  let Cm : Fin D → Set (Fin (D + 1) → ℝ) := fun j => linfSphere D \ (-O j)
  have hCp_cl : ∀ j, IsClosed (Cp j) := fun j => hcomp.isClosed.sdiff (hopen j)
  have hCp_ne : ∀ j, (Cp j).Nonempty := by
    intro j; by_contra he
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at he
    obtain ⟨x0, hx0⟩ := linfSphere_nonempty D
    have h1 : x0 ∈ O j := he hx0
    have h2 : x0 ∈ -O j := Set.mem_neg.mpr (he (linfSphere_neg hx0))
    exact Set.disjoint_left.mp (hdisj j) h1 h2
  have hCm_eq : ∀ j, Cm j = -Cp j := by
    intro j; ext x; simp only [Cm, Cp, Set.mem_sdiff, Set.mem_neg]
    exact ⟨fun ⟨h1, h2⟩ => ⟨linfSphere_neg h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨by simpa using linfSphere_neg h1, h2⟩⟩
  have hCm_cl : ∀ j, IsClosed (Cm j) := fun j => hcomp.isClosed.sdiff (hopen j).neg
  have hCm_ne : ∀ j, (Cm j).Nonempty := fun j =>
    let ⟨z, hz⟩ := hCp_ne j; ⟨-z, by rw [hCm_eq]; simpa using hz⟩
  let j0 : Fin D := ⟨0, by omega⟩
  let f : (Fin (D + 1) → ℝ) → ℝ := fun x =>
    (Finset.univ.image fun j : Fin D =>
      max (Metric.infDist x (Cp j)) (Metric.infDist x (Cm j))).max'
      (Finset.image_nonempty.mpr ⟨j0, Finset.mem_univ j0⟩)
  have hf_cont : Continuous f := by
    have : ∀ s : Finset (Fin D), (hs : s.Nonempty) → Continuous (fun x : Fin (D + 1) → ℝ =>
        (s.image fun j => max (Metric.infDist x (Cp j)) (Metric.infDist x (Cm j))).max'
          (hs.image _)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton j =>
        simp only [Finset.image_singleton, Finset.max'_singleton]
        exact (Metric.continuous_infDist_pt (Cp j)).max (Metric.continuous_infDist_pt (Cm j))
      | cons j s hjs hs ih =>
        have heq : ∀ x, ((Finset.cons j s hjs).image fun i =>
            max (Metric.infDist x (Cp i)) (Metric.infDist x (Cm i))).max'
              ((Finset.cons_nonempty hjs).image _) =
          max (max (Metric.infDist x (Cp j)) (Metric.infDist x (Cm j)))
            ((s.image fun i => max (Metric.infDist x (Cp i)) (Metric.infDist x (Cm i))).max'
              (hs.image _)) := by
          intro x
          let g : Fin D → ℝ := fun i => max (Metric.infDist x (Cp i)) (Metric.infDist x (Cm i))
          have himg : (Finset.cons j s hjs).image g = insert (g j) (s.image g) := by
            rw [Finset.cons_eq_insert, Finset.image_insert]
          change ((Finset.cons j s hjs).image g).max' _ = max (g j) ((s.image g).max' (hs.image g))
          convert Finset.max'_insert (g j) (s.image g) (hs.image g) using 2
        simp_rw [heq]
        exact ((Metric.continuous_infDist_pt (Cp j)).max
          (Metric.continuous_infDist_pt (Cm j))).max ih
    exact this Finset.univ ⟨j0, Finset.mem_univ j0⟩
  have hf_pos : ∀ x ∈ linfSphere D, 0 < f x := by
    intro x hx
    obtain ⟨j, hjx⟩ := Set.mem_iUnion.mp (hcov hx)
    have hj_pos : 0 < max (Metric.infDist x (Cp j)) (Metric.infDist x (Cm j)) := by
      rcases hjx with hp | hm
      · refine lt_max_of_lt_left (((hCp_cl j).notMem_iff_infDist_pos (hCp_ne j)).mp ?_)
        exact fun hc => hc.2 hp
      · refine lt_max_of_lt_right (((hCm_cl j).notMem_iff_infDist_pos (hCm_ne j)).mp ?_)
        exact fun hc => hc.2 hm
    let g : Fin D → ℝ := fun i => max (Metric.infDist x (Cp i)) (Metric.infDist x (Cm i))
    exact lt_of_lt_of_le hj_pos
      (Finset.le_max' (Finset.univ.image g) (g j) (Finset.mem_image_of_mem g (Finset.mem_univ j)))
  obtain ⟨x0, hx0, hmin⟩ := hcomp.exists_isMinOn (linfSphere_nonempty D) hf_cont.continuousOn
  set η : ℝ := f x0
  have hη : 0 < η := hf_pos x0 hx0
  let K : ℕ := ⌈1 / η⌉₊ + 1
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_lt : 1 / (K : ℝ) < η := by
    rw [div_lt_iff₀ hKpos]
    have h1 : 1 / η < (K : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self ⌈1 / η⌉₊)
    have := (div_lt_iff₀ hη).mp h1; linarith
  have hex_j : ∀ x ∈ linfSphere D, ∃ j : Fin D,
      η ≤ max (Metric.infDist x (Cp j)) (Metric.infDist x (Cm j)) := by
    intro x hx
    have hle : η ≤ f x := hmin hx
    obtain ⟨val, hval, hfeq⟩ := Finset.mem_image.mp (Finset.max'_mem
      (Finset.univ.image fun j : Fin D =>
        max (Metric.infDist x (Cp j)) (Metric.infDist x (Cm j))) _)
    exact ⟨val, by rw [hfeq]; exact hle⟩
  let toPt : (Fin (D + 1) → ℤ) → Fin (D + 1) → ℝ := fun v i => (v i : ℝ) / (K : ℝ)
  have htoPt_mem : ∀ v : Fin (D + 1) → ℤ, (∀ i, |v i| ≤ (K : ℤ)) → (∃ i, |v i| = (K : ℤ)) →
      toPt v ∈ linfSphere D := by
    intro v h1 ⟨i0, hi0⟩
    refine ⟨fun i => ?_, i0, ?_⟩
    · simp only [toPt, abs_div, abs_of_pos hKpos]
      rw [div_le_one hKpos]; exact_mod_cast h1 i
    · simp only [toPt, abs_div, abs_of_pos hKpos]
      have : |((v i0 : ℤ) : ℝ)| = (K : ℝ) := by exact_mod_cast hi0
      rw [this, div_self (ne_of_gt hKpos)]
  have htoPt_neg : ∀ v : Fin (D + 1) → ℤ, toPt (-v) = -toPt v := by
    intro v; ext i; simp [toPt, neg_div]
  have hmax_sym : ∀ (x : Fin (D + 1) → ℝ) (j : Fin D),
      max (Metric.infDist (-x) (Cp j)) (Metric.infDist (-x) (Cm j)) =
      max (Metric.infDist x (Cp j)) (Metric.infDist x (Cm j)) := by
    intro x j
    have e1 : Metric.infDist (-x) (Cm j) = Metric.infDist x (Cp j) := by
      rw [hCm_eq, infDist_neg_set]
    have e2 : Metric.infDist (-x) (Cp j) = Metric.infDist x (Cm j) := by
      have : Cp j = -Cm j := by rw [hCm_eq, neg_neg]
      rw [this, infDist_neg_set]
    rw [e1, e2, max_comm]
  let lam : (Fin (D + 1) → ℤ) → ℤ := fun v =>
    if h : (∀ i, |v i| ≤ (K : ℤ)) ∧ ∃ i, |v i| = (K : ℤ) then
      let S : Finset (Fin D) := Finset.univ.filter fun j =>
        η ≤ max (Metric.infDist (toPt v) (Cp j)) (Metric.infDist (toPt v) (Cm j))
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := hex_j (toPt v) (htoPt_mem v h.1 h.2)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let jm : Fin D := S.min' hSne
      if η ≤ Metric.infDist (toPt v) (Cp jm) then ((jm.1 : ℤ) + 1) else -((jm.1 : ℤ) + 1)
    else (D + 1 : ℤ)
  have hnot_both : ∀ x ∈ linfSphere D, ∀ j : Fin D,
      ¬ (η ≤ Metric.infDist x (Cp j) ∧ η ≤ Metric.infDist x (Cm j)) := by
    rintro x hx j ⟨h1, h2⟩
    have hp : x ∉ Cp j := ((hCp_cl j).notMem_iff_infDist_pos (hCp_ne j)).mpr (lt_of_lt_of_le hη h1)
    have hm : x ∉ Cm j := ((hCm_cl j).notMem_iff_infDist_pos (hCm_ne j)).mpr (lt_of_lt_of_le hη h2)
    have hxO : x ∈ O j := by_contra fun hc => hp ⟨hx, hc⟩
    have hxnO : x ∈ -O j := by_contra fun hc => hm ⟨hx, hc⟩
    exact Set.disjoint_left.mp (hdisj j) hxO hxnO
  obtain ⟨u, v, hu, hv, huv, hcomp_uv⟩ := cubical_tucker_fan D K hK1 lam
    (fun v _ => by
      dsimp only [lam]
      split_ifs with h1 h2
      · refine ⟨by omega, ?_⟩
        rw [abs_of_pos (by omega)]; omega
      · refine ⟨by omega, ?_⟩
        rw [abs_neg, abs_of_pos (by omega)]; omega
      · exact ⟨by omega, by rw [abs_of_pos (by omega)]⟩)
    (fun v hv1 hv2 => by
      have hpos : (∀ i, |v i| ≤ (K : ℤ)) ∧ ∃ i, |v i| = (K : ℤ) := ⟨hv1, hv2⟩
      have hneg : (∀ i, |(-v) i| ≤ (K : ℤ)) ∧ ∃ i, |(-v) i| = (K : ℤ) :=
        ⟨fun i => by simpa using hv1 i, let ⟨i, hi⟩ := hv2; ⟨i, by simpa using hi⟩⟩
      have hSeq : (Finset.univ.filter fun j : Fin D =>
          η ≤ max (Metric.infDist (toPt (-v)) (Cp j)) (Metric.infDist (toPt (-v)) (Cm j))) =
        (Finset.univ.filter fun j : Fin D =>
          η ≤ max (Metric.infDist (toPt v) (Cp j)) (Metric.infDist (toPt v) (Cm j))) := by
        ext j; simp [htoPt_neg, hmax_sym]
      simp only [lam, dif_pos hpos, dif_pos hneg]
      set S1 := Finset.univ.filter fun j : Fin D =>
        η ≤ max (Metric.infDist (toPt (-v)) (Cp j)) (Metric.infDist (toPt (-v)) (Cm j))
      set S2 := Finset.univ.filter fun j : Fin D =>
        η ≤ max (Metric.infDist (toPt v) (Cp j)) (Metric.infDist (toPt v) (Cm j))
      have hjm : S1.min' (by obtain ⟨j, hj⟩ := hex_j _ (htoPt_mem _ hneg.1 hneg.2); exact ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) =
          S2.min' (by obtain ⟨j, hj⟩ := hex_j _ (htoPt_mem _ hpos.1 hpos.2); exact ⟨j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) := by
        congr 1
      set jm := S2.min' (by obtain ⟨j, hj⟩ := hex_j _ (htoPt_mem _ hpos.1 hpos.2); exact ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      rw [hjm]
      have hjm_mem : η ≤ max (Metric.infDist (toPt v) (Cp jm)) (Metric.infDist (toPt v) (Cm jm)) :=
        (Finset.mem_filter.mp (Finset.min'_mem S2 _)).2
      have hflip : Metric.infDist (toPt (-v)) (Cp jm) = Metric.infDist (toPt v) (Cm jm) := by
        have : Cp jm = -Cm jm := by rw [hCm_eq, neg_neg]
        rw [htoPt_neg, this, infDist_neg_set]
      rw [hflip]
      have hnb := hnot_both (toPt v) (htoPt_mem v hv1 hv2) jm
      by_cases hc : η ≤ Metric.infDist (toPt v) (Cp jm)
      · have hnc : ¬ η ≤ Metric.infDist (toPt v) (Cm jm) := fun h2 => hnb ⟨hc, h2⟩
        rw [if_pos hc, if_neg hnc]
      · have hc2 : η ≤ Metric.infDist (toPt v) (Cm jm) :=
          (le_max_iff.mp hjm_mem).resolve_left hc
        rw [if_neg hc, if_pos hc2, neg_neg])
  have hno_neg_top : ∀ w : Fin (D + 1) → ℤ, lam w ≠ -(D + 1 : ℤ) := by
    intro w; dsimp only [lam]; split_ifs <;> omega
  have hu_bd : (∀ i, |u i| ≤ (K : ℤ)) ∧ ∃ i, |u i| = (K : ℤ) := by
    by_contra hnb
    have : lam u = (D + 1 : ℤ) := dif_neg hnb
    exact hno_neg_top v (by omega)
  have hv_bd : (∀ i, |v i| ≤ (K : ℤ)) ∧ ∃ i, |v i| = (K : ℤ) := by
    by_contra hnb
    have : lam v = (D + 1 : ℤ) := dif_neg hnb
    exact hno_neg_top u (by omega)
  have hclose : ∀ (a b : Fin (D + 1) → ℤ),
      (ha : (∀ i, |a i| ≤ (K : ℤ)) ∧ ∃ i, |a i| = (K : ℤ)) →
      (hb : (∀ i, |b i| ≤ (K : ℤ)) ∧ ∃ i, |b i| = (K : ℤ)) →
      (∀ i, |a i - b i| ≤ 1) → 0 < lam a → lam b = -lam a → False := by
    intro a b ha hb hab hpos heq
    have hla : ∃ j : Fin D, lam a = (j.1 : ℤ) + 1 ∧ η ≤ Metric.infDist (toPt a) (Cp j) := by
      simp only [lam, dif_pos ha] at hpos ⊢
      split_ifs at hpos ⊢ with hc
      · exact ⟨_, rfl, hc⟩
      · omega
    obtain ⟨ja, hja1, hja2⟩ := hla
    have hlb : ∃ j : Fin D, lam b = -((j.1 : ℤ) + 1) ∧ η ≤ Metric.infDist (toPt b) (Cm j) := by
      have hneg_b : lam b < 0 := by omega
      simp only [lam, dif_pos hb] at hneg_b ⊢
      split_ifs at hneg_b ⊢ with hc
      · omega
      · refine ⟨_, rfl, ?_⟩
        let Sb : Finset (Fin D) := Finset.univ.filter fun j : Fin D =>
          η ≤ max (Metric.infDist (toPt b) (Cp j)) (Metric.infDist (toPt b) (Cm j))
        have hSb : Sb.Nonempty := let ⟨j, hj⟩ := hex_j (toPt b) (htoPt_mem b hb.1 hb.2);
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hmem := (Finset.mem_filter.mp (Sb.min'_mem hSb)).2
        exact (le_max_iff.mp hmem).resolve_left hc
    obtain ⟨jb, hjb1, hjb2⟩ := hlb
    have hjab : ja = jb := Fin.ext (by omega)
    rw [← hjab] at hjb2
    have hbm : toPt b ∉ Cm ja :=
      ((hCm_cl ja).notMem_iff_infDist_pos (hCm_ne ja)).mpr (lt_of_lt_of_le hη hjb2)
    have hbnO : toPt b ∈ -O ja := by_contra fun hc => hbm ⟨htoPt_mem b hb.1 hb.2, hc⟩
    have hbCp : toPt b ∈ Cp ja :=
      ⟨htoPt_mem b hb.1 hb.2, fun hc => Set.disjoint_left.mp (hdisj ja) hc hbnO⟩
    have hd1 : Metric.infDist (toPt a) (Cp ja) ≤ dist (toPt a) (toPt b) :=
      Metric.infDist_le_dist_of_mem hbCp
    have hd2 : dist (toPt a) (toPt b) ≤ 1 / (K : ℝ) := by
      refine (dist_pi_le_iff (le_of_lt (one_div_pos.mpr hKpos))).mpr fun i => ?_
      rw [Real.dist_eq]; dsimp only [toPt]
      rw [← sub_div, abs_div, abs_of_pos hKpos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hKpos)
      have : |((a i : ℝ) - (b i : ℝ))| ≤ 1 := by exact_mod_cast hab i
      exact this
    linarith
  have hnz_u : lam u ≠ 0 := by dsimp only [lam]; split_ifs <;> omega
  rcases lt_or_gt_of_ne hnz_u with hlt | hgt
  · exact hclose v u hv_bd hu_bd (fun i => by rw [abs_sub_comm]; exact (huv i).1)
      (by omega) (by omega)
  · exact hclose u v hu_bd hv_bd (fun i => (huv i).1) hgt (by omega)

private theorem not_hasSymmCatLe_sphere (D : ℕ) (hD : 1 ≤ D) :
    ¬ hasSymmCatLe D (linfSphere D) D := by
  rintro ⟨O, hO, hcov⟩
  exact linf_sphere_symm_category D hD O (fun j => (hO j).1) (fun j => (hO j).2) hcov

private theorem symmCat_asymm_cover (D m s : ℕ) (_hD : 1 ≤ D) (hm : 1 ≤ m)
    {Y : Set (Fin (D + 1) → ℝ)} (hYc : IsCompact Y) (hYsym : ∀ x ∈ Y, -x ∈ Y)
    (F : Fin m → Set (Fin (D + 1) → ℝ))
    (hFc : ∀ α : Fin m, IsCompact (F α))
    (hFsub : ∀ α : Fin m, F α ⊆ Y)
    (hcov : Y ⊆ ⋃ α : Fin m, F α)
    (hnot : ¬ hasSymmCatLe D Y (m * s + m * (m - 1) / 2)) :
    ∃ α : Fin m, ¬ hasSymmCatLe D (F α ∩ -F α) s := by
  by_contra hall
  have hall' : ∀ α : Fin m, hasSymmCatLe D (F α ∩ -F α) s :=
    fun α => by_contra fun hc => hall ⟨α, hc⟩
  choose O hO hOcov using fun α => hall' α
  let U : Set (Fin (D + 1) → ℝ) := ⋃ α : Fin m, ⋃ j : Fin s, (O α j ∪ -O α j)
  have hUopen : IsOpen U :=
    isOpen_iUnion fun α => isOpen_iUnion fun j => (hO α j).1.union (hO α j).1.neg
  have hUsym : ∀ x ∈ U, -x ∈ U := by
    intro x hx
    obtain ⟨_, ⟨α, rfl⟩, _, ⟨j, rfl⟩, h⟩ := hx
    refine Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    rcases h with hp | hm
    · exact Or.inr (Set.mem_neg.mpr (by simpa using hp))
    · exact Or.inl (Set.mem_neg.mp hm)
  let Y' : Set (Fin (D + 1) → ℝ) := Y \ U
  have hY'c : IsCompact Y' := hYc.diff hUopen
  have hY'sym : ∀ x ∈ Y', -x ∈ Y' := fun x ⟨h1, h2⟩ =>
    ⟨hYsym x h1, fun hc => h2 (by simpa using hUsym (-x) hc)⟩
  let Pset : Finset (Fin m × Fin m) := Finset.univ.filter fun ab => ab.1.1 < ab.2.1
  have hPcard : Pset.card = m * (m - 1) / 2 := by
    have hbij : Pset.card = (Finset.univ : Finset (Fin m)).offDiag.card / 2 := by
      have hpart : (Finset.univ : Finset (Fin m)).offDiag.card =
          Pset.card + (Finset.univ.filter fun ab : Fin m × Fin m => ab.2.1 < ab.1.1).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext ⟨a, b⟩
          simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, Pset,
            Finset.mem_filter]
          have := a.2; have := b.2; simp only [ne_eq, Fin.ext_iff]
          omega
        · refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => ?_
          simp only [Pset, Finset.mem_filter] at h1 h2; omega
      have hswap : (Finset.univ.filter fun ab : Fin m × Fin m => ab.2.1 < ab.1.1).card =
          Pset.card :=
        Finset.card_bij (fun ab _ => (ab.2, ab.1))
          (fun ab h => by
            simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            exact h)
          (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by cases h; rfl)
          (fun ⟨a, b⟩ h => ⟨(b, a), by
            simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            exact h, rfl⟩)
      omega
    have hoff : (Finset.univ : Finset (Fin m)).offDiag.card = m * (m - 1) := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)))
        (p := fun ab : Fin m × Fin m => ab.1 ≠ ab.2)
      have hdiag : (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
          (fun ab : Fin m × Fin m => ¬ ab.1 ≠ ab.2)).card = m := by
        have : ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
            (fun ab : Fin m × Fin m => ¬ ab.1 ≠ ab.2) =
            (Finset.univ : Finset (Fin m)).image (fun a => (a, a)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
          Finset.card_fin]
      have hneq : ((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).filter
          (fun ab : Fin m × Fin m => ab.1 ≠ ab.2) = (Finset.univ : Finset (Fin m)).offDiag := by
        ext ⟨a, b⟩; simp [Finset.mem_offDiag]
      rw [hneq, hdiag, Finset.card_product, Finset.card_fin] at htot
      cases m with
      | zero => omega
      | succ k => simp only [Nat.succ_sub_one, Nat.mul_succ] at htot ⊢; omega
    rw [hbij, hoff]
  have hsep : ∀ ab : {p // p ∈ Pset}, ∃ W : Set (Fin (D + 1) → ℝ),
      IsOpen W ∧ Disjoint W (-W) ∧
      (Y' ∩ F ab.1.1 ∩ -F ab.1.2) ⊆ W ∧ (Y' ∩ F ab.1.2 ∩ -F ab.1.1) ⊆ -W := by
    intro ⟨⟨α, β⟩, hab⟩
    let Kp := Y' ∩ F α ∩ -F β
    let Km := Y' ∩ F β ∩ -F α
    have hKpc : IsCompact Kp := (hY'c.inter_right (hFc α).isClosed).inter_right (hFc β).neg.isClosed
    have hKmeq : Km = -Kp := by
      ext x; simp only [Km, Kp, Set.mem_inter_iff, Set.mem_neg]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hY'sym x h1, h3⟩, by simpa using h2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by simpa using hY'sym (-x) h1, by simpa using h3⟩, h2⟩⟩
    have hKmc : IsCompact Km := hKmeq ▸ hKpc.neg
    have hKdisj : Disjoint Kp Km := by
      refine Set.disjoint_left.mpr fun x h1 h2 => ?_
      have hxA : x ∈ F α ∩ -F α := ⟨h1.1.2, h2.2⟩
      have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨α, hOcov α hxA⟩
      exact h1.1.1.2 hxU
    by_cases hne : Kp.Nonempty
    · have hne_m : Km.Nonempty := let ⟨z, hz⟩ := hne; ⟨-z, by rw [hKmeq]; simpa using hz⟩
      obtain ⟨u0, hu0, hmin⟩ := hKpc.exists_isMinOn hne
        (Metric.continuous_infDist_pt Km).continuousOn
      set η := Metric.infDist u0 Km
      have hη : 0 < η := ((hKmc.isClosed.notMem_iff_infDist_pos hne_m).mp
        fun hc => Set.disjoint_left.mp hKdisj hu0 hc)
      let W : Set (Fin (D + 1) → ℝ) := {z | Metric.infDist z Kp < η / 3}
      have hWo : IsOpen W := isOpen_lt (Metric.continuous_infDist_pt Kp) continuous_const
      have hWneg : -W = {z | Metric.infDist z Km < η / 3} := by
        ext z
        change Metric.infDist (-z) Kp < η / 3 ↔ Metric.infDist z Km < η / 3
        rw [hKmeq, ← infDist_neg_set (-z) Kp, neg_neg]
      refine ⟨W, hWo, ?_, ?_, ?_⟩
      · rw [hWneg]; refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨u, hu, hdu⟩ := (Metric.infDist_lt_iff hne).mp hz1
        obtain ⟨v, hv, hdv⟩ := (Metric.infDist_lt_iff hne_m).mp hz2
        have h1 : η ≤ Metric.infDist u Km := hmin hu
        have h2 : Metric.infDist u Km ≤ dist u v := Metric.infDist_le_dist_of_mem hv
        have h3 : dist u v ≤ dist u z + dist z v := dist_triangle u z v
        rw [dist_comm u z] at h3; linarith
      · intro z hz
        change Metric.infDist z Kp < η / 3
        have : Metric.infDist z Kp ≤ dist z z := Metric.infDist_le_dist_of_mem hz
        rw [_root_.dist_self] at this; linarith
      · rw [hWneg]; intro z hz
        change Metric.infDist z Km < η / 3
        have : Metric.infDist z Km ≤ dist z z := Metric.infDist_le_dist_of_mem hz
        rw [_root_.dist_self] at this; linarith
    · have he : Kp = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hem : Km = ∅ := by rw [hKmeq, he, Set.neg_empty]
      exact ⟨∅, isOpen_empty, by simp, fun x hx => (he ▸ hx : x ∈ (∅ : Set _)),
        fun x hx => by rw [Set.neg_empty]; exact (hem ▸ hx : x ∈ (∅ : Set _))⟩
  choose W hW using hsep
  let e1 : Fin (m * s) ≃ Fin m × Fin s := finProdFinEquiv.symm
  let e2 : Fin (m * (m - 1) / 2) ≃ {p // p ∈ Pset} :=
    (Fintype.equivFinOfCardEq (by simp [hPcard])).symm
  let eall : Fin (m * s + m * (m - 1) / 2) ≃ Fin (m * s) ⊕ Fin (m * (m - 1) / 2) :=
    finSumFinEquiv.symm
  refine hnot ⟨fun k => Sum.elim (fun i => O (e1 i).1 (e1 i).2) (fun i => W (e2 i)) (eall k),
    fun k => ?_, fun x hx => ?_⟩
  · cases h : eall k with
    | inl i => simpa [h] using hO (e1 i).1 (e1 i).2
    | inr i => simpa [h] using ⟨(hW (e2 i)).1, (hW (e2 i)).2.1⟩
  · by_cases hxU : x ∈ U
    · obtain ⟨_, ⟨α, rfl⟩, _, ⟨j, rfl⟩, hxj⟩ := hxU
      let k := eall.symm (Sum.inl (e1.symm (α, j)))
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simpa [k] using hxj
    · have hxY' : x ∈ Y' := ⟨hx, hxU⟩
      have hnxY' : -x ∈ Y' := hY'sym x hxY'
      obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp (hcov hx)
      obtain ⟨β, hnxβ⟩ := Set.mem_iUnion.mp (hcov hnxY'.1)
      have hne : α ≠ β := fun hc => by
        subst hc
        exact hxU (Set.mem_iUnion.mpr ⟨α, hOcov α ⟨hxα, Set.mem_neg.mpr hnxβ⟩⟩)
      rcases lt_or_gt_of_ne (fun hc => hne (Fin.ext hc)) with hlt | hgt
      · have hp : (α, β) ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        let k := eall.symm (Sum.inr (e2.symm ⟨(α, β), hp⟩))
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        simp only [k, Equiv.apply_symm_apply, Sum.elim_inr]
        exact Or.inl ((hW ⟨(α, β), hp⟩).2.2.1 ⟨⟨hxY', hxα⟩, Set.mem_neg.mpr hnxβ⟩)
      · have hp : (β, α) ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        let k := eall.symm (Sum.inr (e2.symm ⟨(β, α), hp⟩))
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        simp only [k, Equiv.apply_symm_apply, Sum.elim_inr]
        exact Or.inr ((hW ⟨(β, α), hp⟩).2.2.2 ⟨⟨hxY', hxα⟩, Set.mem_neg.mpr hnxβ⟩)

/-- Exact closed form of the category-dimension sequence `categoryDim`: for every `M ≥ 3`,
`2 * categoryDim M = ∑_{j=0}^{M-3} (M - 1)! / j!`, giving `d_3 = 1`, `d_4 = 6`, `d_5 = 30`,
`d_6 = 160`, `d_7 = 975`. -/
theorem categoryDim_closed_form (M : ℕ) (hM : 3 ≤ M) :
    2 * categoryDim M = ∑ j ∈ Finset.range (M - 2), (M - 1).factorial / j.factorial := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = k + 3 := ⟨M - 3, by omega⟩
  induction k with
  | zero => simp [categoryDim]
  | succ k ih =>
    have hrec : categoryDim (k + 4) =
        (k + 3) * categoryDim (k + 3) + (k + 3) * (k + 2) / 2 := rfl
    have hev : 2 * ((k + 3) * (k + 2) / 2) = (k + 3) * (k + 2) :=
      Nat.mul_div_cancel' (by
        rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨(2 * a + 3) * (a + 1), by ring⟩
        · exact ⟨(a + 2) * (2 * a + 3), by ring⟩)
    calc 2 * categoryDim (k + 4)
        = (k + 3) * (2 * categoryDim (k + 3)) + 2 * ((k + 3) * (k + 2) / 2) := by
          rw [hrec]; ring
      _ = (k + 3) * (∑ j ∈ Finset.range (k + 1), (k + 2).factorial / j.factorial) +
          (k + 3) * (k + 2) := by
          rw [ih (by omega), hev]; rfl
      _ = (∑ j ∈ Finset.range (k + 1), (k + 3).factorial / j.factorial) +
          (k + 3).factorial / (k + 1).factorial := by
          rw [Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjle : j ≤ k + 2 := by rw [Finset.mem_range] at hj; omega
            have hdvd : j.factorial ∣ (k + 2).factorial := Nat.factorial_dvd_factorial hjle
            rw [← Nat.mul_div_assoc (k + 3) hdvd, show (k + 3).factorial =
              (k + 3) * (k + 2).factorial from Nat.factorial_succ (k + 2)]
          · have hfac : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1).factorial := by
              rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1)]; ring
            rw [hfac, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
      _ = ∑ j ∈ Finset.range (k + 2), (k + 3).factorial / j.factorial :=
          (Finset.sum_range_succ (fun j => (k + 3).factorial / j.factorial) (k + 1)).symm

/- ### Section 3: Signed antipodal drift and the antipodal sphere-graded tower -/

private theorem isChain_imp_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (himp : ∀ {a b : α}, a ∈ l → b ∈ l → R a b → S a b) (h : l.IsChain R) : l.IsChain S := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b bs =>
      obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr
        ⟨himp List.mem_cons_self (List.mem_cons_of_mem a List.mem_cons_self) hab,
          ih (fun ha hb => himp (List.mem_cons_of_mem a ha) (List.mem_cons_of_mem a hb)) hrest⟩

private theorem exists_dup_split {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup → ∃ l1 x l2 l3, l = l1 ++ x :: l2 ++ x :: l3
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · obtain ⟨s, u, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, s, u, by simp⟩
    · have hnt : ¬ t.Nodup := fun ht => h ⟨ha, ht⟩
      obtain ⟨l1, x, l2, l3, rfl⟩ := exists_dup_split hnt
      exact ⟨a :: l1, x, l2, l3, by simp [List.cons_append]⟩

private theorem walk_getVert_dist_le {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      G.dist u (p.getVert k) ≤ k ∧ G.dist (p.getVert k) v ≤ p.length - k
  | _, _, .nil, 0, _ => by simp
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons hab q, 0, _ => ⟨by simp, by simpa using SimpleGraph.dist_le (.cons hab q)⟩
  | _, _, @SimpleGraph.Walk.cons _ _ a b c hab q, k + 1, hk => by
    have hk' : k ≤ q.length := by simpa [SimpleGraph.Walk.length_cons] using hk
    obtain ⟨h1, h2⟩ := walk_getVert_dist_le q k hk'
    refine ⟨?_, by simpa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons] using
      h2⟩
    rw [SimpleGraph.Walk.getVert_cons_succ]
    have hreach : G.Reachable b (q.getVert k) := by
      classical
      exact (q.takeUntil (q.getVert k) (q.getVert_mem_support k)).reachable
    obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_dist
    exact le_trans (SimpleGraph.dist_le (.cons hab r)) (by
      simp only [SimpleGraph.Walk.length_cons]; omega)

private def chainUpWalk {V : Type*} {G : SimpleGraph V} {d : ℕ} (f : Fin (d + 1) → V)
    (hf : ∀ s : Fin d, G.Adj (f s.castSucc) (f s.succ)) :
    ∀ (k : ℕ) (_ : k ≤ d), G.Walk (f ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩) (f (Fin.last d))
  | 0, _ => SimpleGraph.Walk.nil.copy (congrArg f (Fin.ext (Nat.sub_zero d))) rfl
  | k + 1, hk =>
    have hadj : G.Adj (f ⟨d - (k + 1), Nat.lt_succ_of_le (Nat.sub_le d (k + 1))⟩)
        (f ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩) := by
      have h0 := hf ⟨d - (k + 1), by omega⟩
      have e1 : (⟨d - (k + 1), by omega⟩ : Fin d).castSucc =
          ⟨d - (k + 1), Nat.lt_succ_of_le (Nat.sub_le d (k + 1))⟩ := Fin.ext rfl
      have e2 : (⟨d - (k + 1), by omega⟩ : Fin d).succ =
          ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩ := Fin.ext (by simp; omega)
      rwa [e1, e2] at h0
    SimpleGraph.Walk.cons hadj (chainUpWalk f hf k (Nat.le_of_succ_le hk))

private theorem chainUpWalk_spec {V : Type*} {G : SimpleGraph V} {d : ℕ} (v0 : V)
    (f : Fin (d + 1) → V) (hf : ∀ s : Fin d, G.Adj (f s.castSucc) (f s.succ))
    (hdf : ∀ s : Fin (d + 1), G.dist v0 (f s) = s.1) :
    ∀ (k : ℕ) (hk : k ≤ d),
      (chainUpWalk f hf k hk).length = k ∧
      (chainUpWalk f hf k hk).support.Nodup ∧
      ∀ z ∈ (chainUpWalk f hf k hk).support,
        ∃ (s : ℕ) (hs : s ≤ d), d - k ≤ s ∧ z = f ⟨s, Nat.lt_succ_of_le hs⟩
  | 0, _ => by
    simp only [chainUpWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil,
      SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.nodup_singleton,
      List.mem_singleton, true_and]
    intro z hz; exact ⟨d, le_rfl, le_rfl, hz.trans (congrArg f (Fin.ext (Nat.sub_zero d)))⟩
  | k + 1, hk => by
    obtain ⟨ihl, ihnd, ihm⟩ := chainUpWalk_spec v0 f hf hdf k (Nat.le_of_succ_le hk)
    refine ⟨by simp [chainUpWalk, ihl], ?_, ?_⟩
    · simp only [chainUpWalk, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ihnd⟩
      obtain ⟨s, hs, _, hzf⟩ := ihm _ hmem
      have h1 := hdf ⟨d - (k + 1), Nat.lt_succ_of_le (Nat.sub_le d (k + 1))⟩
      have h2 := hdf ⟨s, Nat.lt_succ_of_le hs⟩
      rw [← hzf, h1] at h2; dsimp at h2; omega
    · intro z hz
      simp only [chainUpWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact ⟨d - (k + 1), Nat.sub_le d (k + 1), le_rfl, rfl⟩
      · obtain ⟨s, hs, _, hzf⟩ := ihm z hmem
        exact ⟨s, hs, by omega, hzf⟩

private theorem chrom_le_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : G.chromaticNumber ≤ H.chromaticNumber := by
  cases h : H.chromaticNumber with
  | top => exact le_top
  | coe k =>
    have hc : H.Colorable k := (SimpleGraph.chromaticNumber_le_iff_colorable (n := k)).mp (le_of_eq
      h)
    obtain ⟨col⟩ := hc
    exact SimpleGraph.Colorable.chromaticNumber_le ⟨col.comp f⟩

private def paritySign {D : ℕ} (l : ℕ) (x : Fin (D + 1) → ℝ) : Fin (D + 1) → ℝ :=
  if Even l then x else -x

private theorem paritySign_zero {D : ℕ} (x : Fin (D + 1) → ℝ) : paritySign 0 x = x := by
  simp [paritySign]

private theorem paritySign_one {D : ℕ} (x : Fin (D + 1) → ℝ) : paritySign 1 x = -x := by
  simp [paritySign]

private theorem paritySign_add {D : ℕ} (a b : ℕ) (x : Fin (D + 1) → ℝ) :
    paritySign (a + b) x = paritySign a (paritySign b x) := by
  unfold paritySign
  by_cases ha : Even a <;> by_cases hb : Even b <;>
    simp [ha, hb, Nat.even_add]

private theorem dist_paritySign {D : ℕ} (l : ℕ) (x y : Fin (D + 1) → ℝ) :
    dist (paritySign l x) (paritySign l y) = dist x y := by
  unfold paritySign; split_ifs
  · rfl
  · exact dist_neg_neg_pi x y

private theorem drift_step {D : ℕ} {a b c : Fin (D + 1) → ℝ} {l1 l2 : ℕ} {β1 β2 : ℝ}
    (h1 : dist b (paritySign l1 a) < β1) (h2 : dist c (paritySign l2 b) < β2) :
    dist c (paritySign (l1 + l2) a) < β1 + β2 := by
  rw [add_comm l1 l2, paritySign_add]
  have h1' : dist (paritySign l2 b) (paritySign l2 (paritySign l1 a)) < β1 := by
    rwa [dist_paritySign]
  linarith [dist_triangle c (paritySign l2 b) (paritySign l2 (paritySign l1 a))]

private theorem odd_walk_length_gt {V : Type*} {D : ℕ} (G : SimpleGraph V)
    (pt : V → Fin (D + 1) → ℝ) (hpt : ∀ v, pt v ∈ linfSphere D) {δ : ℝ} (_hδ : 0 < δ)
    (hedge : ∀ u v, G.Adj u v → dist (pt u) (-pt v) < δ) :
    ∀ (v : V) (p : G.Walk v v), Odd p.length → 2 < (p.length : ℝ) * δ := by
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      dist (pt v) (paritySign p.length (pt u)) ≤ (p.length : ℝ) * δ := by
    intro u v p; induction p with
    | nil => simp [paritySign_zero]
    | @cons a b c hab q ih =>
      have h1 : dist (pt b) (paritySign 1 (pt a)) < δ := by
        rw [paritySign_one, ← dist_neg_neg_pi (pt b) (-pt a), neg_neg, _root_.dist_comm]
        exact hedge a b hab
      have h2 : dist (pt c) (paritySign (1 + q.length) (pt a)) ≤
          δ + (q.length : ℝ) * δ := by
        rw [add_comm 1 q.length, paritySign_add]
        have h1' : dist (paritySign q.length (pt b))
            (paritySign q.length (paritySign 1 (pt a))) ≤ δ := by
          rw [dist_paritySign]; exact le_of_lt h1
        linarith [dist_triangle (pt c) (paritySign q.length (pt b))
          (paritySign q.length (paritySign 1 (pt a)))]
      simpa [SimpleGraph.Walk.length_cons, add_comm, add_mul, one_mul] using h2
  have hstrict : ∀ {u v : V} (p : G.Walk u v), 1 ≤ p.length →
      dist (pt v) (paritySign p.length (pt u)) < (p.length : ℝ) * δ := by
    intro u v p hp; cases p with
    | nil => simp at hp
    | @cons _ b _ hab q =>
      have h1 : dist (pt b) (paritySign 1 (pt u)) < δ := by
        rw [paritySign_one, ← dist_neg_neg_pi (pt b) (-pt u), neg_neg, _root_.dist_comm]
        exact hedge u b hab
      have ih := hwalk q
      rw [SimpleGraph.Walk.length_cons, paritySign_add]
      have h1' : dist (paritySign q.length (pt b))
          (paritySign q.length (paritySign 1 (pt u))) < δ := by rwa [dist_paritySign]
      have htr := dist_triangle (pt v) (paritySign q.length (pt b))
        (paritySign q.length (paritySign 1 (pt u)))
      push_cast; linarith
  intro v p hodd
  have hpos : 1 ≤ p.length := by rcases hodd with ⟨k, hk⟩; omega
  have hs := hstrict p hpos
  have hne : ¬ Even p.length := Nat.not_even_iff_odd.mpr hodd
  simp only [paritySign, hne, ↓reduceIte, dist_self_neg_sphere (hpt v)] at hs
  exact hs

private theorem colorable_two_of_no_odd_cycle {V : Type*} (G : SimpleGraph V)
    (hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ Odd p.length) :
    G.Colorable 2 := by
  have hno_walk : ∀ (v : V) (p : G.Walk v v), ¬ Odd p.length := by
    intro v p
    classical
    induction hn : p.length using Nat.strong_induction_on generalizing v p with
    | h k ih =>
      intro hodd
      have hne : p ≠ SimpleGraph.Walk.nil := by
        rintro rfl; rw [SimpleGraph.Walk.length_nil] at hn; subst hn
        rcases hodd with ⟨m, hm⟩; omega
      by_cases hnd : p.support.tail.Nodup
      · cases p with
        | nil => exact hne rfl
        | @cons _ b _ hab q =>
          cases q with
          | nil => exact G.loopless.irrefl v hab
          | @cons _ c _ hbc r =>
            by_cases hcv : c = v
            · subst hcv
              have hr_len : r.length < k := by
                simp [SimpleGraph.Walk.length_cons] at hn; omega
              have hr_odd : Odd r.length := by
                rcases hodd with ⟨m, hm⟩
                simp [SimpleGraph.Walk.length_cons] at hn
                exact ⟨m - 1, by omega⟩
              exact ih r.length hr_len c r rfl hr_odd
            · have hnd' : (SimpleGraph.Walk.cons hbc r).support.Nodup := by
                simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using hnd
              have hq_path : (SimpleGraph.Walk.cons hbc r).IsPath :=
                SimpleGraph.Walk.IsPath.mk' hnd'
              have hcyc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc r)).IsCycle := by
                refine (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr ⟨hq_path, fun hc => ?_⟩
                rcases List.mem_cons.mp hc with h1 | h1
                · rcases Sym2.eq_iff.mp h1 with ⟨e1, _⟩ | ⟨e1, _⟩
                  · exact G.loopless.irrefl v (e1 ▸ hab)
                  · exact hcv e1.symm
                · have hb_mem : b ∈ r.support :=
                    SimpleGraph.Walk.snd_mem_support_of_mem_edges r h1
                  rw [SimpleGraph.Walk.support_cons] at hnd'
                  exact (List.nodup_cons.mp hnd').1 hb_mem
              exact hno v _ hcyc (hn ▸ hodd)
      · cases p with
        | nil => exact hne rfl
        | @cons _ b _ hab q =>
          have hqnd : ¬ q.support.Nodup := by simpa [SimpleGraph.Walk.support_cons] using hnd
          obtain ⟨l1, x, l2, l3, hqsup⟩ := exists_dup_split hqnd
          have hx : x ∈ q.support := by rw [hqsup]; simp
          have htu_cnt : ∀ {a0 b0 : V} (w : G.Walk a0 b0) (hw : x ∈ w.support),
              (w.takeUntil x hw).support.count x ≤ 1 := by
            intro a0 b0 w; induction w with
            | @nil u0 =>
              intro hw
              have he : x = u0 := by
                simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton] using hw
              subst he; simp [SimpleGraph.Walk.takeUntil]
            | @cons u0 v0 w0 huv0 rw ihr =>
              intro hw; dsimp only [SimpleGraph.Walk.takeUntil]
              split_ifs with heq
              · subst heq; simp
              · rw [SimpleGraph.Walk.support_cons, List.count_cons_of_ne heq]
                exact ihr _
          let q1 := q.takeUntil x hx
          let q2 := q.dropUntil x hx
          have hq_eq : q1.append q2 = q := q.take_spec hx
          have hq2_not_nd : ¬ q2.support.Nodup := by
            intro h2nd
            have hcnt : q.support.count x ≥ 2 := by
              rw [hqsup]
              simp only [List.count_append, List.count_cons_self]
              omega
            have hsp : (q1.append q2).support = q1.support ++ q2.support.tail :=
              SimpleGraph.Walk.support_append q1 q2
            have hq1_cnt : q1.support.count x ≤ 1 := htu_cnt q hx
            have hq2t_cnt : q2.support.tail.count x = 0 := by
              have hcons := SimpleGraph.Walk.cons_tail_support q2
              rw [← hcons] at h2nd
              exact List.count_eq_zero.mpr (List.nodup_cons.mp h2nd).1
            have : q.support.count x ≤ 1 := by
              rw [← hq_eq, hsp, List.count_append, hq2t_cnt]; omega
            omega
          cases hq2 : q2 with
          | nil => rw [hq2] at hq2_not_nd; simp at hq2_not_nd
          | @cons _ y _ hxy r =>
            have hxr : x ∈ r.support := by
              by_contra hnx
              have hq2_cnt : q2.support.count x ≥ 2 := by
                have hcnt : q.support.count x ≥ 2 := by
                  rw [hqsup]; simp only [List.count_append, List.count_cons_self]; omega
                have hsp : q.support = q1.support ++ q2.support.tail := by
                  rw [← hq_eq]; exact SimpleGraph.Walk.support_append q1 q2
                have hq1_cnt : q1.support.count x ≤ 1 := htu_cnt q hx
                have hcons : x :: q2.support.tail = q2.support :=
                  SimpleGraph.Walk.cons_tail_support q2
                rw [← hcons, List.count_cons_self]
                rw [hsp, List.count_append] at hcnt; omega
              rw [hq2, SimpleGraph.Walk.support_cons, List.count_cons_self,
                List.count_eq_zero.mpr hnx] at hq2_cnt
              omega
            let r1 := r.takeUntil x hxr
            let r2 := r.dropUntil x hxr
            have hr_eq : r1.append r2 = r := r.take_spec hxr
            let mid : G.Walk x x := SimpleGraph.Walk.cons hxy r1
            let outer : G.Walk v v := SimpleGraph.Walk.cons hab (q1.append r2)
            let mlen : ℕ := mid.length
            have hsum_len : mlen + outer.length = k := by
              have h1 := congrArg SimpleGraph.Walk.length hq_eq
              have h2 := congrArg SimpleGraph.Walk.length hr_eq
              have h3 := congrArg SimpleGraph.Walk.length hq2
              simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
                mlen, mid, outer] at h1 h2 h3 hn ⊢
              omega
            have hmlen_pos : 0 < mlen := by simp [mlen, mid]
            have hout_pos : 0 < outer.length := by simp [outer]
            have hmlen_lt : mlen < k := by omega
            have hout_len : outer.length = k - mlen := by omega
            rcases Nat.even_or_odd mlen with hev | hod
            · have ho_odd : Odd outer.length := by
                rcases hodd with ⟨a, ha⟩; rcases hev with ⟨d, hd⟩
                exact ⟨a - d, by omega⟩
              exact ih outer.length (by omega) v outer rfl ho_odd
            · exact ih mid.length hmlen_lt x mid rfl hod
  choose rep hrep using fun c : G.ConnectedComponent => c.exists_rep
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if Even (G.dist (rep (G.connectedComponentMk v)) v) then 0 else 1) ?_⟩
  intro u v huv
  have hcc : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.eq.mpr ⟨huv.toWalk⟩
  set r := rep (G.connectedComponentMk u)
  have hru : G.Reachable r u := SimpleGraph.ConnectedComponent.exact (hrep _)
  have hrv : G.Reachable r v := hru.trans ⟨huv.toWalk⟩
  obtain ⟨pu, hpu⟩ := hru.exists_walk_length_eq_dist
  obtain ⟨pv, hpv⟩ := hrv.exists_walk_length_eq_dist
  rw [← hcc]
  change (if Even (G.dist r u) then (0 : Fin 2) else 1) ≠
    (if Even (G.dist r v) then 0 else 1)
  have hsame : ¬ (Even (G.dist r u) ↔ Even (G.dist r v)) := by
    intro hiff
    let w : G.Walk r r := pu.append (SimpleGraph.Walk.cons huv pv.reverse)
    have hwlen : w.length = G.dist r u + G.dist r v + 1 := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_reverse, hpu, hpv]
      omega
    have hwodd : Odd w.length := by
      rw [hwlen]
      by_cases he : Even (G.dist r u)
      · have he2 := hiff.mp he
        exact (he.add he2).add_one
      · have ho1 := Nat.not_even_iff_odd.mp he
        have ho2 := Nat.not_even_iff_odd.mp (mt hiff.mpr he)
        exact (ho1.add_odd ho2).add_one
    exact hno_walk r w hwodd
  by_cases h1 : Even (G.dist r u) <;> by_cases h2 : Even (G.dist r v) <;>
    simp [h1, h2] at hsame ⊢

private theorem bipartite_of_low_path_drift {V : Type*} {D : ℕ} (G : SimpleGraph V)
    (pt : V → Fin (D + 1) → ℝ) (hpt : ∀ v, pt v ∈ linfSphere D) {δ : ℝ}
    (hδ1 : δ < 1) (hedge : ∀ u v, G.Adj u v → dist (pt u) (-pt v) < δ)
    (F : Set V)
    (hdrift : ∀ (a b : F) (q : (G.induce F).Walk a b), q.IsPath →
      dist (pt b.1) (paritySign q.length (pt a.1)) < δ) :
    (G.induce F).Colorable 2 := by
  refine colorable_two_of_no_odd_cycle (G.induce F) fun v p hcyc hodd => ?_
  cases p with
  | nil => exact hcyc.ne_nil rfl
  | @cons _ u _ hvu q =>
    obtain ⟨hq_path, _⟩ := (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hcyc
    have hq_ev : Even q.length := by
      simp only [SimpleGraph.Walk.length_cons] at hodd
      rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have hd1 : dist (pt v.1) (pt u.1) < δ := by
      have := hdrift u v q hq_path
      simpa [paritySign, hq_ev] using this
    have hd2 : dist (pt u.1) (-pt v.1) < δ := hedge u.1 v.1 hvu.symm
    have h2 : (2 : ℝ) = dist (pt v.1) (-pt v.1) := (dist_self_neg_sphere (hpt v.1)).symm
    linarith [dist_triangle (pt v.1) (pt u.1) (-pt v.1)]

private theorem isPathUnion_mono_count {V : Type*} {G : SimpleGraph V} {t1 t2 : ℕ} {X : Set V}
    (ht : t1 ≤ t2) (h : IsPathUnion G t1 X) : IsPathUnion G t2 X :=
  let ⟨m, hm, r⟩ := h; ⟨m, le_trans hm ht, r⟩

private def listRunsAux {α : Type*} (pred : α → Bool) : List α → List α × List (List α)
  | [] => ([], [])
  | x :: xs =>
    let p := listRunsAux pred xs
    if pred x then (x :: p.1, p.2)
    else match p.1 with
      | [] => ([], p.2)
      | r => ([], r :: p.2)

private def listRuns {α : Type*} (pred : α → Bool) (l : List α) : List (List α) :=
  let p := listRunsAux pred l
  match p.1 with
  | [] => p.2
  | r => r :: p.2

private theorem listRuns_spec {V : Type*} (G : SimpleGraph V) (pred : V → Bool)
    (l : List V) (hnd : l.Nodup) (hch : l.IsChain G.Adj) :
    (∀ r ∈ listRuns pred l, r ≠ [] ∧ r.Nodup ∧ r.IsChain G.Adj ∧ ∀ x ∈ r, pred x = true) ∧
    (∀ x : V, (∃ r ∈ listRuns pred l, x ∈ r) ↔ x ∈ l ∧ pred x = true) ∧
    (listRuns pred l).length ≤
      (l.zip l.tail).countP (fun ab => pred ab.1 && !pred ab.2) + 1 := by
  have haux : ∀ (s : List V), s.Nodup → s.IsChain G.Adj →
      let p := listRunsAux pred s
      (p.1 ≠ [] → ∃ t, s = p.1 ++ t) ∧
      (p.1 = [] → ∀ a ∈ s.head?, pred a = false) ∧
      (p.1.Nodup ∧ p.1.IsChain G.Adj ∧ ∀ z ∈ p.1, pred z = true) ∧
      (∀ r ∈ p.2, r ≠ [] ∧ r.Nodup ∧ r.IsChain G.Adj ∧ ∀ z ∈ r, pred z = true) ∧
      (∀ z : V, (z ∈ p.1 ∨ ∃ r ∈ p.2, z ∈ r) ↔ z ∈ s ∧ pred z = true) ∧
      ((if p.1 = [] then p.2.length else p.2.length + 1) ≤
        (s.zip s.tail).countP (fun ab => pred ab.1 && !pred ab.2) + 1) := by
    intro s; induction s with
    | nil => simp [listRunsAux]
    | cons x xs ih =>
      intro hsnd hsch
      obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hsnd
      have hch' : xs.IsChain G.Adj := List.IsChain.tail hsch
      obtain ⟨g1, g2, ⟨gp1, gp2, gp3⟩, g4, g5, g6⟩ := ih hnd' hch'
      set p := listRunsAux pred xs
      have hcnt_ge : (xs.zip xs.tail).countP (fun ab => pred ab.1 && !pred ab.2) ≤
          ((x :: xs).zip (x :: xs).tail).countP (fun ab => pred ab.1 && !pred ab.2) := by
        cases xs with
        | nil => simp
        | cons y ys =>
          simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons]; omega
      by_cases hx : pred x = true
      · have heq : listRunsAux pred (x :: xs) = (x :: p.1, p.2) := by
          simp [listRunsAux, hx, ← show p = listRunsAux pred xs from rfl]
        dsimp only; rw [heq]
        have hx_np : x ∉ p.1 := fun hc => hx_not ((g5 x).mp (Or.inl hc)).1
        have hch_xp : (x :: p.1).IsChain G.Adj := by
          cases hp1 : p.1 with
          | nil => exact List.isChain_singleton x
          | cons y ys =>
            obtain ⟨t, hxs⟩ := g1 (by simp [hp1])
            rw [hp1, List.cons_append] at hxs
            rw [hxs] at hsch
            exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hsch).1,
              by rwa [hp1] at gp2⟩
        have hlen_bd : p.2.length + 1 ≤
            ((x :: xs).zip (x :: xs).tail).countP (fun ab => pred ab.1 && !pred ab.2) + 1 := by
          cases hp1 : p.1 with
          | nil =>
            simp only [hp1, ↓reduceIte] at g6
            cases xs with
            | nil =>
              have hp2e : p.2 = [] := by simp [p, listRunsAux]
              simp [hp2e]
            | cons y ys =>
              have hyf : pred y = false := g2 hp1 y rfl
              set c0 := ((y :: ys).zip (y :: ys).tail).countP
                (fun ab => pred ab.1 && !pred ab.2)
              have hg6' : p.2.length ≤ c0 + 1 := g6
              have hstep : ((x :: y :: ys).zip (x :: y :: ys).tail).countP
                  (fun ab => pred ab.1 && !pred ab.2) = 1 + c0 := by
                simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons, hx, hyf,
                  Bool.not_false, Bool.and_self, ↓reduceIte, c0]; omega
              rw [hstep]; omega
          | cons y ys =>
            simp only [hp1, reduceCtorEq, ↓reduceIte] at g6
            omega
        refine ⟨fun _ => ?_, fun h => absurd h (List.cons_ne_nil _ _),
          ⟨List.nodup_cons.mpr ⟨hx_np, gp1⟩, hch_xp, fun z hz => by
            rcases List.mem_cons.mp hz with rfl | h
            · exact hx
            · exact gp3 z h⟩,
          g4, fun z => ?_, by simpa using hlen_bd⟩
        · cases hp1 : p.1 with
          | nil => exact ⟨xs, rfl⟩
          | cons y ys =>
            obtain ⟨t, hxs⟩ := g1 (by simp [hp1])
            exact ⟨t, by rw [← hp1, List.cons_append, ← hxs]⟩
        · simp only [List.mem_cons]
          refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
          · rcases h with (rfl | hpz) | hrz
            · exact ⟨Or.inl rfl, hx⟩
            · exact ⟨Or.inr ((g5 z).mp (Or.inl hpz)).1, ((g5 z).mp (Or.inl hpz)).2⟩
            · exact ⟨Or.inr ((g5 z).mp (Or.inr hrz)).1, ((g5 z).mp (Or.inr hrz)).2⟩
          · rcases h1 with rfl | hxs
            · exact Or.inl (Or.inl rfl)
            · rcases (g5 z).mpr ⟨hxs, h2⟩ with hpz | hrz
              · exact Or.inl (Or.inr hpz)
              · exact Or.inr hrz
      · have hxf : pred x = false := Bool.eq_false_iff.mpr hx
        cases hp1 : p.1 with
        | nil =>
          have heq : listRunsAux pred (x :: xs) = ([], p.2) := by
            simp [listRunsAux, hxf, ← show p = listRunsAux pred xs from rfl, hp1]
          simp only [hp1, ↓reduceIte] at g6
          dsimp only; rw [heq]
          refine ⟨fun h => absurd rfl h,
            fun _ a ha => by rw [List.head?_cons, Option.mem_some_iff] at ha; subst ha; exact hxf,
            by simp, g4, fun z => ?_, by
              simp only [↓reduceIte]; exact le_trans g6 (Nat.succ_le_succ hcnt_ge)⟩
          have hz5 := g5 z; rw [hp1] at hz5
          simp only [List.not_mem_nil, false_or, List.mem_cons] at hz5 ⊢
          rw [hz5]
          exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ =>
            ⟨h1.resolve_left (fun hc => by rw [hc, hxf] at h2; cases h2), h2⟩⟩
        | cons y ys =>
          have heq : listRunsAux pred (x :: xs) = ([], (y :: ys) :: p.2) := by
            simp [listRunsAux, hxf, ← show p = listRunsAux pred xs from rfl, hp1]
          simp only [hp1, reduceCtorEq, ↓reduceIte] at g6
          dsimp only; rw [heq]
          refine ⟨fun h => absurd rfl h,
            fun _ a ha => by rw [List.head?_cons, Option.mem_some_iff] at ha; subst ha; exact hxf,
            by simp, fun r hr => ?_, fun z => ?_,
            by simp only [↓reduceIte, List.length_cons]; omega⟩
          · rcases List.mem_cons.mp hr with rfl | hmem
            · exact ⟨List.cons_ne_nil _ _, by rwa [hp1] at gp1, by rwa [hp1] at gp2,
                fun z hz => gp3 z (by rwa [hp1])⟩
            · exact g4 r hmem
          · have hz5 := g5 z; rw [hp1] at hz5
            simp only [List.not_mem_nil, false_or, List.mem_cons]
            refine ⟨fun ⟨r, hr, hzr⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
            · rcases hr with rfl | hmem
              · have := hz5.mp (Or.inl hzr); exact ⟨Or.inr this.1, this.2⟩
              · have := hz5.mp (Or.inr ⟨r, hmem, hzr⟩); exact ⟨Or.inr this.1, this.2⟩
            · have hxs := h1.resolve_left (fun hc => by rw [hc, hxf] at h2; cases h2)
              rcases hz5.mpr ⟨hxs, h2⟩ with h1' | ⟨r, hmem, hzr⟩
              · exact ⟨y :: ys, Or.inl rfl, h1'⟩
              · exact ⟨r, Or.inr hmem, hzr⟩
  obtain ⟨_, _, ⟨gp1, gp2, gp3⟩, g4, g5, g6⟩ := haux l hnd hch
  dsimp only [listRuns]
  cases hp1 : (listRunsAux pred l).1 with
  | nil =>
    simp only [hp1, ↓reduceIte, List.not_mem_nil, false_or] at g5 g6 ⊢
    exact ⟨g4, g5, g6⟩
  | cons y ys =>
    rw [hp1] at gp1 gp2 gp3 g5 g6
    simp only [reduceCtorEq, ↓reduceIte] at g6
    refine ⟨fun r hr => ?_, fun z => ?_, g6⟩
    · rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨List.cons_ne_nil _ _, gp1, gp2, gp3⟩
      · exact g4 r hmem
    · rw [← g5]
      refine ⟨fun ⟨r, hr, hzr⟩ => ?_, fun h => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hmem
        · exact Or.inl hzr
        · exact Or.inr ⟨r, hmem, hzr⟩
      · rcases h with hz | ⟨r, hmem, hzr⟩
        · exact ⟨y :: ys, List.mem_cons_self, hz⟩
        · exact ⟨r, List.mem_cons_of_mem _ hmem, hzr⟩

private theorem walk_of_chain_nodup {V : Type*} (G : SimpleGraph V) :
    ∀ (l : List V), l ≠ [] → l.Nodup → l.IsChain G.Adj →
      ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.support = l
  | [], h, _, _ => absurd rfl h
  | [x], _, _, _ => ⟨x, x, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  | x :: y :: ys, _, hnd, hch => by
    obtain ⟨a, b, q, hqp, hqs⟩ := walk_of_chain_nodup G (y :: ys) (List.cons_ne_nil _ _)
      (List.nodup_cons.mp hnd).2 (List.isChain_cons_cons.mp hch).2
    have hay : a = y := by
      have hh := congrArg List.head? hqs
      rw [← SimpleGraph.Walk.cons_tail_support q] at hh
      exact Option.some.inj hh
    subst hay
    refine ⟨x, b, SimpleGraph.Walk.cons (List.isChain_cons_cons.mp hch).1 q, ?_, ?_⟩
    · refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_cons, hqs]; exact hnd
    · rw [SimpleGraph.Walk.support_cons, hqs]

private theorem walk_support_chain {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.support.IsChain G.Adj
  | _, _, SimpleGraph.Walk.nil => List.isChain_singleton _
  | _, _, SimpleGraph.Walk.cons hab q => by
    rw [SimpleGraph.Walk.support_cons]
    have hq := walk_support_chain q
    rw [← SimpleGraph.Walk.cons_tail_support q] at hq ⊢
    exact List.isChain_cons_cons.mpr ⟨hab, hq⟩

private structure SphereTower (M D R : ℕ) (δ : ℝ) where
  V : Type
  instFin : Fintype V
  instDec : DecidableEq V
  G : SimpleGraph V
  pt : V → Fin (D + 1) → ℝ
  pt_mem : ∀ v : V, pt v ∈ linfSphere D
  col_M : G.Colorable M
  antip : ∀ u v : V, G.Adj u v → dist (pt u) (-pt v) < δ
  local_chrom : ∀ Y : Set (Fin (D + 1) → ℝ), Y ⊆ linfSphere D → IsCompact Y →
    (∀ y ∈ Y, -y ∈ Y) → ¬ hasSymmCatLe D Y (categoryDim M) →
    ¬ (G.induce {v : V | ∃ y ∈ Y, dist (pt v) y < δ}).Colorable (M - 1)
  path_core : ∀ (X A : Set V), IsPathUnion G R X → A ⊆ X → A.ncard ≤ R →
    ∃ F : Set V, A ⊆ F ∧ F ⊆ X ∧
      (∀ (a b : F) (q : (G.induce F).Walk a b), q.IsPath →
        dist (pt b.1) (paritySign q.length (pt a.1)) < δ) ∧
      ∀ cF : (G.induce F).Coloring (Fin 2),
        ∃ cX : (G.induce X).Coloring (Fin 3),
          ∀ (v : V) (hvF : v ∈ F) (hvX : v ∈ X), (cX ⟨v, hvX⟩).1 = (cF ⟨v, hvF⟩).1

private theorem sphere_tower_base (D R : ℕ) (_hD : 1 ≤ D) {δ : ℝ} (hδ0 : 0 < δ) :
    Nonempty (SphereTower 2 D R δ) := by
  obtain ⟨S, q, hq_mem, hq_net⟩ := exists_finite_sphere_net D (half_pos hδ0)
  let V := Fin (S + 1) × Bool
  let G : SimpleGraph V := SimpleGraph.fromRel fun u v => u.1 = v.1 ∧ u.2 ≠ v.2
  have hGadj : ∀ u v : V, G.Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := by
    intro u v; simp only [G, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨hne, h⟩ => ?_, fun ⟨h1, h2⟩ => ⟨fun hc => h2 (congrArg Prod.snd hc), Or.inl ⟨h1,
      h2⟩⟩⟩
    rcases h with h | h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  let pt : V → Fin (D + 1) → ℝ := fun u => if u.2 then q u.1 else -q u.1
  have hpt_mem : ∀ u : V, pt u ∈ linfSphere D := fun u => by
    dsimp only [pt]; split_ifs
    · exact hq_mem u.1
    · exact linfSphere_neg (hq_mem u.1)
  have hpt_edge : ∀ u v : V, G.Adj u v → pt u = -pt v := by
    intro u v huv; obtain ⟨h1, h2⟩ := (hGadj u v).mp huv
    rcases u with ⟨i, b1⟩; rcases v with ⟨j, b2⟩
    dsimp at h1 h2; subst h1
    cases b1 <;> cases b2 <;> simp [pt] at h2 ⊢
  refine ⟨{
    V := V
    instFin := inferInstance
    instDec := Classical.decEq _
    G := G
    pt := pt
    pt_mem := hpt_mem
    col_M := ⟨SimpleGraph.Coloring.mk (fun u : V => if u.2 then (0 : Fin 2) else 1)
      fun {u v} huv => by
        obtain ⟨_, h2⟩ := (hGadj u v).mp huv
        rcases u with ⟨iu, false | true⟩ <;> rcases v with ⟨iv, false | true⟩ <;> simp at h2 ⊢⟩
    antip := fun u v huv => by rw [hpt_edge u v huv, _root_.dist_self]; exact hδ0
    local_chrom := fun Y hYsub _ hYsym hcat hcol => by
      obtain ⟨y, hy⟩ := not_hasSymmCatLe_zero_nonempty hcat
      obtain ⟨i, hi⟩ := hq_net y (hYsub hy)
      have hu : ((i, true) : V) ∈ {v : V | ∃ z ∈ Y, dist (pt v) z < δ} :=
        ⟨y, hy, by dsimp [pt]; rw [_root_.dist_comm]; linarith⟩
      have hv : ((i, false) : V) ∈ {v : V | ∃ z ∈ Y, dist (pt v) z < δ} :=
        ⟨-y, hYsym y hy, by dsimp [pt]; rw [dist_neg_neg_pi, _root_.dist_comm]; linarith⟩
      have hadj : G.Adj (i, true) (i, false) := (hGadj ..).mpr ⟨rfl, by simp⟩
      obtain ⟨c⟩ := hcol
      have hsame : c ⟨(i, true), hu⟩ = c ⟨(i, false), hv⟩ :=
        Fin.ext (by have := (c ⟨(i, true), hu⟩).2; have := (c ⟨(i, false), hv⟩).2; omega)
      exact c.valid (show (G.induce _).Adj ⟨(i, true), hu⟩ ⟨(i, false), hv⟩ from hadj) hsame
    path_core := fun X A _ hAX _ => by
      refine ⟨X, hAX, Set.Subset.rfl, ?_, fun cF => ?_⟩
      · intro a b p hp
        cases p with
        | nil => simp [paritySign_zero, hδ0]
        | @cons _ w _ haw rest =>
          cases rest with
          | nil =>
            have he := hpt_edge a.1 b.1 haw
            have hpw : pt b.1 = -pt a.1 := by rw [he, neg_neg]
            simp [paritySign_one, hpw, hδ0]
          | @cons _ z _ hwz _ =>
            obtain ⟨h1, h2⟩ := (hGadj a.1 w.1).mp haw
            obtain ⟨h3, h4⟩ := (hGadj w.1 z.1).mp hwz
            have haz : a = z := Subtype.ext (Prod.ext (h1.trans h3) (by
              cases ha2 : a.1.2 <;> cases hw2 : w.1.2 <;> cases hz2 : z.1.2 <;>
                simp_all only [ne_eq, not_true_eq_false]))
            subst haz
            have hnd := hp.support_nodup
            simp [SimpleGraph.Walk.support_cons] at hnd
      · refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨(cF x).1, by have := (cF x).2; omega⟩)
          fun {x y} hxy hc =>
            cF.valid hxy (Fin.ext (congrArg (fun z : Fin 3 => z.1) hc)),
          fun v _ _ => rfl⟩
  }⟩

private def treePrefix {α : Type*} {P m : ℕ} (f : Fin m → α) (k : ℕ) (hk : k ≤ m)
    (hkP : k < P) : Σ s : Fin P, Fin s.1 → α :=
  ⟨⟨k, hkP⟩, fun j => f ⟨j.1, lt_of_lt_of_le j.2 hk⟩⟩

private theorem chain_drift_split {V : Type*} {D : ℕ}
    (G : SimpleGraph V) (pt : V → Fin (D + 1) → ℝ) (isCap : V → Bool) {ε : ℝ} (hε : 0 < ε)
    (hseg : ∀ l : List V, (hl : l ≠ []) → l.Nodup → l.IsChain G.Adj →
      (∀ x ∈ l, isCap x = false) →
      dist (pt (l.getLast hl)) (paritySign (l.length - 1) (pt (l.head hl))) < ε)
    (hcap_edge : ∀ u v : V, G.Adj u v → (isCap u = true ∨ isCap v = true) →
      dist (pt v) (paritySign 1 (pt u)) < 3 * ε / 2) :
    ∀ (k : ℕ) (l : List V), (hl : l ≠ []) → l.Nodup → l.IsChain G.Adj →
      l.countP isCap = k →
      dist (pt (l.getLast hl)) (paritySign (l.length - 1) (pt (l.head hl))) <
        (4 * (k : ℝ) + 1) * ε
  | 0, l, hl, hnd, hch, hk => by
    have hno : ∀ x ∈ l, isCap x = false := by
      intro x hx; by_contra hc
      have hct : isCap x = true := Bool.eq_true_of_not_eq_false hc
      have : 0 < l.countP isCap := List.countP_pos_iff.mpr ⟨x, hx, hct⟩
      omega
    simpa using hseg l hl hnd hch hno
  | k + 1, l, hl, hnd, hch, hk => by
    have hex : ∃ x ∈ l, isCap x = true :=
      List.countP_pos_iff.mp (by omega)
    have hsplit : ∃ (pref : List V) (w : V) (suf : List V),
        l = pref ++ w :: suf ∧ (∀ x ∈ pref, isCap x = false) ∧ isCap w = true := by
      clear hk hnd hch hl
      induction l with
      | nil => simp at hex
      | cons a as ih =>
        by_cases ha : isCap a = true
        · exact ⟨[], a, as, rfl, by simp, ha⟩
        · have haf : isCap a = false := Bool.eq_false_iff.mpr ha
          obtain ⟨x, hx, hxc⟩ := hex
          have hx' : x ∈ as := (List.mem_cons.mp hx).resolve_left fun hc => by
            rw [hc, haf] at hxc; cases hxc
          obtain ⟨p, w, s, heq, hp, hw⟩ := ih ⟨x, hx', hxc⟩
          exact ⟨a :: p, w, s, by simp [heq],
            fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ haf) (hp z), hw⟩
    obtain ⟨pref, w, suf, rfl, hpref_no, hw_cap⟩ := hsplit
    have hpref_cnt : pref.countP isCap = 0 :=
      List.countP_eq_zero.mpr fun x hx => by simp [hpref_no x hx]
    have hsuf_cnt : suf.countP isCap = k := by
      rw [List.countP_append, List.countP_cons, hpref_cnt, hw_cap] at hk; simp at hk; omega
    have hnd_suf : suf.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    have hch_wsuf : (w :: suf).IsChain G.Adj := List.IsChain.right_of_append hch
    cases pref with
    | nil =>
      cases suf with
      | nil =>
        simp only [List.nil_append, List.getLast_singleton, List.length_singleton,
          Nat.sub_self, List.head_cons, paritySign_zero, _root_.dist_self]
        have : (0 : ℝ) < (4 * ((k : ℝ) + 1) + 1) * ε := mul_pos (by positivity) hε
        push_cast; linarith
      | cons y ys =>
        have hwy : G.Adj w y := (List.isChain_cons_cons.mp hch_wsuf).1
        have hch_s : (y :: ys).IsChain G.Adj := (List.isChain_cons_cons.mp hch_wsuf).2
        have h1 : dist (pt y) (paritySign 1 (pt w)) < 3 * ε / 2 :=
          hcap_edge w y hwy (Or.inl hw_cap)
        have h2 := chain_drift_split G pt isCap hε hseg hcap_edge k (y :: ys)
          (List.cons_ne_nil _ _) hnd_suf hch_s hsuf_cnt
        have hstep := drift_step h1 h2
        have hlen : 1 + ((y :: ys).length - 1) = (w :: y :: ys).length - 1 := by simp; omega
        simp only [List.nil_append, List.head_cons] at hstep ⊢
        rw [hlen] at hstep
        have hgl : (w :: y :: ys).getLast (List.cons_ne_nil _ _) =
            (y :: ys).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
        rw [hgl]; push_cast at hstep ⊢; linarith
    | cons a as =>
      have hpne : a :: as ≠ [] := List.cons_ne_nil _ _
      have hnd_p : (a :: as).Nodup := (List.nodup_append.mp hnd).1
      have hch_p : (a :: as).IsChain G.Adj := List.IsChain.left_of_append hch
      have hpw : G.Adj ((a :: as).getLast hpne) w := by
        have := List.isChain_append.mp hch
        exact this.2.2 _ (List.getLast_mem_getLast? hpne) _ rfl
      have hdp := hseg (a :: as) hpne hnd_p hch_p hpref_no
      have hdw := hcap_edge _ w hpw (Or.inr hw_cap)
      have hdpw := drift_step hdp hdw
      cases suf with
      | nil =>
        have hlen : (a :: as).length - 1 + 1 = (a :: as ++ [w]).length - 1 := by simp
        have hgl : (a :: as ++ [w]).getLast hl = w := by simp
        have hhd : (a :: as ++ [w]).head hl = a := rfl
        have hhd_p : (a :: as).head hpne = a := rfl
        rw [hhd_p] at hdpw
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hε)
        rw [hgl, hhd, ← hlen]; push_cast at hdpw ⊢; linarith
      | cons y ys =>
        have hwy : G.Adj w y := (List.isChain_cons_cons.mp hch_wsuf).1
        have hch_s : (y :: ys).IsChain G.Adj := (List.isChain_cons_cons.mp hch_wsuf).2
        have hdwy := hcap_edge w y hwy (Or.inl hw_cap)
        have hds := chain_drift_split G pt isCap hε hseg hcap_edge k (y :: ys)
          (List.cons_ne_nil _ _) hnd_suf hch_s hsuf_cnt
        have h123 := drift_step hdpw hdwy
        have h1234 := drift_step h123 hds
        have hlen : (a :: as).length - 1 + 1 + 1 + ((y :: ys).length - 1) =
            (a :: as ++ w :: y :: ys).length - 1 := by simp; omega
        have hgl : (a :: as ++ w :: y :: ys).getLast hl =
            (y :: ys).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast_cons (List.cons_ne_nil _ _)]
        have hhd : (a :: as ++ w :: y :: ys).head hl = a := rfl
        rw [hgl, hhd, ← hlen]
        have hfin : dist (pt ((y :: ys).getLast (List.cons_ne_nil _ _)))
            (paritySign ((a :: as).length - 1 + 1 + 1 + ((y :: ys).length - 1)) (pt a)) <
            ε + 3 * ε / 2 + 3 * ε / 2 + (4 * (k : ℝ) + 1) * ε := h1234
        push_cast; linarith

private theorem sphere_tower_step (M : ℕ) (hM : 2 ≤ M)
    (ih : ∀ (D R : ℕ), max 1 (categoryDim M) ≤ D → 1 ≤ R → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      Nonempty (SphereTower M D R δ)) :
    ∀ (D R : ℕ), max 1 (categoryDim (M + 1)) ≤ D → 1 ≤ R → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      Nonempty (SphereTower (M + 1) D R δ) := by
  intro D R hD hR δ hδ0 hδ1
  have hd_rec : categoryDim (M + 1) = M * categoryDim M + M * (M - 1) / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩; rfl
  have hd_mono : max 1 (categoryDim M) ≤ D := by
    have h1 : 1 ≤ D := le_trans (le_max_left ..) hD
    have h2 : categoryDim (M + 1) ≤ D := le_trans (le_max_right ..) hD
    have h3 : categoryDim M ≤ M * categoryDim M := Nat.le_mul_of_pos_left _ (by omega)
    exact max_le h1 (by omega)
  have hD1 : 1 ≤ D := le_trans (le_max_left ..) hD
  let ε : ℝ := δ / (10 * ((R : ℝ) + 1))
  have hRpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := div_pos hδ0 (by positivity)
  have hε_le : ε ≤ δ / 20 := by
    refine div_le_div_of_nonneg_left (le_of_lt hδ0) (by norm_num) ?_
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hε1 : ε < 1 := by linarith
  obtain ⟨T0, pnet, hpnet_mem, hpnet_cov⟩ := exists_finite_sphere_net D (half_pos hε0)
  let T : ℕ := T0 + 1
  let P : ℕ := (M - 1) * T + 1
  have hPpos : 1 ≤ P := by omega
  let Rstar : ℕ := R * (2 * P * R + 1)
  have hRs1 : 1 ≤ Rstar := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hR1_le : (2 * P + 1) * R ≤ Rstar := by
    have : (2 * P + 1) * R + 2 * P * R * (R - 1) = Rstar := by
      cases R with
      | zero => omega
      | succ r => dsimp [Rstar]; ring
    omega
  obtain ⟨H⟩ := ih D Rstar hd_mono hRs1 hε0 hε1
  let _ : Fintype H.V := H.instFin
  let _ : DecidableEq H.V := H.instDec
  have hHV_ne : Nonempty H.V := by
    by_contra he
    have _ : IsEmpty H.V := not_nonempty_iff.mp he
    refine H.local_chrom (linfSphere D) Set.Subset.rfl (linfSphere_isCompact D)
      (fun _ hy => linfSphere_neg hy) ?_ ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v.1)
        (fun {v} => isEmptyElim v.1)⟩
    intro hcat
    exact not_hasSymmCatLe_sphere D hD1 (hasSymmCatLe_mono (le_trans (le_max_right ..) hd_mono)
      hcat)
  let TNode := Σ s : Fin P, Fin s.1 → H.V
  let CapSub := {q : (Fin P → H.V) × Finset (Fin P) × Fin T //
    q.2.1.card = M ∧ ∀ r ∈ q.2.1, dist (H.pt (q.1 r)) (pnet q.2.2) < 3 * ε / 2}
  have _ : DecidablePred (fun q : (Fin P → H.V) × Finset (Fin P) × Fin T =>
      q.2.1.card = M ∧ ∀ r ∈ q.2.1, dist (H.pt (q.1 r)) (pnet q.2.2) < 3 * ε / 2) :=
    fun _ => Classical.propDecidable _
  let VG := (TNode × H.V) ⊕ CapSub
  let branchVert : (Fin P → H.V) → Fin P → TNode × H.V := fun τ r =>
    (⟨r, fun j => τ ⟨j.1, lt_trans j.2 r.2⟩⟩, τ r)
  let capAdj : CapSub → TNode × H.V → Prop := fun w u =>
    ∃ r ∈ w.1.2.1, branchVert w.1.1 r = u
  let adjRel : VG → VG → Prop
    | Sum.inl u, Sum.inl v => u.1 = v.1 ∧ H.G.Adj u.2 v.2
    | Sum.inr w, Sum.inl u => capAdj w u
    | Sum.inl u, Sum.inr w => capAdj w u
    | Sum.inr _, Sum.inr _ => False
  have hadj_symm : ∀ a b : VG, adjRel a b → adjRel b a := by
    intro a b hab; cases a <;> cases b
    · exact ⟨hab.1.symm, hab.2.symm⟩
    · exact hab
    · exact hab
    · exact hab
  have hadj_loopless : ∀ a : VG, ¬ adjRel a a := by
    intro a ha; cases a
    · exact H.G.loopless.irrefl _ ha.2
    · exact ha
  let G : SimpleGraph VG :=
    { Adj := adjRel, symm := ⟨hadj_symm⟩, loopless := ⟨hadj_loopless⟩ }
  let pt : VG → Fin (D + 1) → ℝ
    | Sum.inl u => H.pt u.2
    | Sum.inr w => -pnet w.1.2.2
  have hpt_mem : ∀ v : VG, pt v ∈ linfSphere D := by
    rintro (u | w)
    · exact H.pt_mem u.2
    · exact linfSphere_neg (hpnet_mem w.1.2.2)
  have hcol_G : G.Colorable (M + 1) := by
    obtain ⟨cH⟩ := H.col_M
    refine ⟨SimpleGraph.Coloring.mk (fun v => match v with
      | Sum.inl u => (cH u.2).castSucc
      | Sum.inr _ => Fin.last M) ?_⟩
    intro a b hab; cases a <;> cases b
    · exact fun hc => cH.valid hab.2 (Fin.castSucc_injective M hc)
    · exact Fin.castSucc_ne_last _
    · exact (Fin.castSucc_ne_last _).symm
    · exact hab.elim
  have hantip_G : ∀ u v : VG, G.Adj u v → dist (pt u) (-pt v) < δ := by
    intro u v huv; cases u with
    | inl u => cases v with
      | inl v => exact lt_trans (H.antip u.2 v.2 huv.2) (by linarith)
      | inr w =>
        obtain ⟨r, hr, rfl⟩ := huv
        change dist (H.pt (w.1.1 r)) (- -pnet w.1.2.2) < δ
        rw [neg_neg]; exact lt_trans (w.2.2 r hr) (by linarith)
    | inr w => cases v with
      | inl u =>
        obtain ⟨r, hr, rfl⟩ := huv
        change dist (-pnet w.1.2.2) (-H.pt (w.1.1 r)) < δ
        rw [dist_neg_neg_pi, _root_.dist_comm]; exact lt_trans (w.2.2 r hr) (by linarith)
      | inr _ => exact huv.elim
  have hloc_G : ∀ Y : Set (Fin (D + 1) → ℝ), Y ⊆ linfSphere D → IsCompact Y →
      (∀ y ∈ Y, -y ∈ Y) → ¬ hasSymmCatLe D Y (categoryDim (M + 1)) →
      ¬ (G.induce {v : VG | ∃ y ∈ Y, dist (pt v) y < δ}).Colorable M := by
    intro Y hYsub hYc hYsym hcat hcol
    obtain ⟨φ⟩ := hcol
    let VY : Set VG := {v : VG | ∃ y ∈ Y, dist (pt v) y < δ}
    have hclaimA : ∀ σ : TNode, ∃ y ∈ Y, ∀ α : Fin M, ∃ (x : H.V) (hx : Sum.inl (σ, x) ∈ VY),
        dist (H.pt x) y < ε ∧ φ ⟨Sum.inl (σ, x), hx⟩ = α := by
      intro σ; by_contra hno
      let U : Fin M → Set (Fin (D + 1) → ℝ) := fun α =>
        {z | ∃ (x : H.V) (hx : Sum.inl (σ, x) ∈ VY),
          φ ⟨Sum.inl (σ, x), hx⟩ = α ∧ dist (H.pt x) z < ε}
      have hUo : ∀ α : Fin M, IsOpen (U α) := fun α => by
        have : U α = ⋃ x : H.V, ⋃ (hx : Sum.inl (σ, x) ∈ VY),
            ⋃ (_ : φ ⟨Sum.inl (σ, x), hx⟩ = α), Metric.ball (H.pt x) ε := by
          ext z; simp [U, Metric.mem_ball, _root_.dist_comm]
        rw [this]
        exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
          Metric.isOpen_ball
      let F : Fin M → Set (Fin (D + 1) → ℝ) := fun α => Y \ U α
      have hFcov : Y ⊆ ⋃ α : Fin M, F α := by
        intro y hy; by_contra hny
        simp only [Set.mem_iUnion, not_exists] at hny
        refine hno ⟨y, hy, fun α => ?_⟩
        have hyU : y ∈ U α := by_contra fun hc => hny α ⟨hy, hc⟩
        obtain ⟨x, hx, h1, h2⟩ := hyU
        exact ⟨x, hx, h2, h1⟩
      rw [hd_rec] at hcat
      obtain ⟨α0, hα0⟩ := symmCat_asymm_cover D M (categoryDim M) hD1 (by omega) hYc hYsym F
        (fun α => hYc.diff (hUo α)) (fun _ => Set.sdiff_subset) hFcov hcat
      let A0 := F α0 ∩ -F α0
      have hA0sub : A0 ⊆ linfSphere D := Set.Subset.trans
        (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset) hYsub
      have hA0c : IsCompact A0 := (hYc.diff (hUo α0)).inter_right (hYc.diff (hUo α0)).neg.isClosed
      have hA0sym : ∀ z ∈ A0, -z ∈ A0 := fun z ⟨h1, h2⟩ =>
        ⟨Set.mem_neg.mp h2, Set.mem_neg.mpr (by simpa using h1)⟩
      refine H.local_chrom A0 hA0sub hA0c hA0sym hα0 ?_
      let embedColor : {c : Fin M // c ≠ α0} → Fin (M - 1) := fun ⟨c, hc⟩ =>
        if hlt : c.1 < α0.1 then ⟨c.1, by have := α0.2; omega⟩
        else ⟨c.1 - 1, by have := c.2; have : c.1 ≠ α0.1 := fun e => hc (Fin.ext e); omega⟩
      have hemb_inj : Function.Injective embedColor := by
        rintro ⟨c1, h1⟩ ⟨c2, h2⟩ heq
        have hv := congrArg Fin.val heq
        have hn1 : c1.1 ≠ α0.1 := fun hc => h1 (Fin.ext hc)
        have hn2 : c2.1 ≠ α0.1 := fun hc => h2 (Fin.ext hc)
        have := c1.2; have := c2.2; have := α0.2
        have hc1 : c1.1 < M := c1.2
        have hc2 : c2.1 < M := c2.2
        have hα : α0.1 < M := α0.2
        dsimp only [embedColor] at hv
        by_cases g1 : c1.1 < α0.1 <;> by_cases g2 : c2.1 < α0.1
        · rw [dif_pos g1, dif_pos g2] at hv; dsimp at hv; exact Subtype.ext (Fin.ext hv)
        · rw [dif_pos g1, dif_neg g2] at hv; dsimp at hv; omega
        · rw [dif_neg g1, dif_pos g2] at hv; dsimp at hv; omega
        · rw [dif_neg g1, dif_neg g2] at hv
          have hv' : c1.1 - 1 = c2.1 - 1 := hv
          have hp1 : 1 ≤ c1.1 := by omega
          have hp2 : 1 ≤ c2.1 := by omega
          have h12 : c1.1 - 1 + 1 = c2.1 - 1 + 1 := congrArg (· + 1) hv'
          rw [Nat.sub_add_cancel hp1, Nat.sub_add_cancel hp2] at h12
          exact Subtype.ext (Fin.ext h12)
      have hx_in : ∀ x : {v : H.V | ∃ a ∈ A0, dist (H.pt v) a < ε},
          ∃ hx : Sum.inl (σ, x.1) ∈ VY, φ ⟨Sum.inl (σ, x.1), hx⟩ ≠ α0 := by
        rintro ⟨x, a, ha, hda⟩
        have haY : a ∈ Y := ha.1.1
        have hxVY : Sum.inl (σ, x) ∈ VY := ⟨a, haY, lt_trans hda (by linarith)⟩
        refine ⟨hxVY, fun hc => ha.1.2 ⟨x, hxVY, hc, hda⟩⟩
      let rawCol : {v : H.V | ∃ a ∈ A0, dist (H.pt v) a < ε} → {c : Fin M // c ≠ α0} :=
        fun x => ⟨φ ⟨Sum.inl (σ, x.1), (hx_in x).1⟩, (hx_in x).2⟩
      refine ⟨SimpleGraph.Coloring.mk (fun x => embedColor (rawCol x)) ?_⟩
      intro x1 x2 hadj heq
      have hrc : rawCol x1 = rawCol x2 := hemb_inj heq
      have hφeq : φ ⟨Sum.inl (σ, x1.1), (hx_in x1).1⟩ = φ ⟨Sum.inl (σ, x2.1), (hx_in x2).1⟩ :=
        congrArg Subtype.val hrc
      have hGadj : (G.induce VY).Adj ⟨Sum.inl (σ, x1.1), (hx_in x1).1⟩
          ⟨Sum.inl (σ, x2.1), (hx_in x2).1⟩ := ⟨rfl, hadj⟩
      exact φ.valid hGadj hφeq
    choose yσ hyσ hxσ using hclaimA
    choose xfn hxfn using hxσ
    choose γσ hγσ using fun σ : TNode => hpnet_cov (yσ σ) (hYsub (hyσ σ))
    let stepFn : ∀ (k : ℕ), (k ≤ P → Fin k → H.V) → k + 1 ≤ P → Fin (k + 1) → H.V :=
      fun k rec hk =>
        let prev : Fin k → H.V := rec (Nat.le_of_succ_le hk)
        let σk : TNode := ⟨⟨k, hk⟩, prev⟩
        let γk : Fin T := γσ σk
        let cnt : ℕ := (Finset.univ.filter fun q : Fin k =>
          γσ ⟨⟨q.1, lt_trans q.2 hk⟩, fun j => prev ⟨j.1, lt_trans j.2 q.2⟩⟩ = γk).card
        let αk : Fin M := ⟨min (M - 1) cnt, by omega⟩
        Fin.snoc prev (xfn σk αk)
    let buildPrefix : ∀ k : ℕ, k ≤ P → Fin k → H.V :=
      Nat.rec (fun _ => Fin.elim0) stepFn
    have hbp_prefix : ∀ (k1 k2 : ℕ) (h1 : k1 ≤ P) (h2 : k2 ≤ P) (hle : k1 ≤ k2) (j : Fin k1),
        buildPrefix k2 h2 ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = buildPrefix k1 h1 j := by
      intro k1 k2 h1 h2 hle
      induction k2 with
      | zero => intro j; have := j.2; omega
      | succ k2 ihk =>
        intro j
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · have hjlt : j.1 < k2 := by have := j.2; omega
          have hsnoc : buildPrefix (k2 + 1) h2 (⟨j.1, hjlt⟩ : Fin k2).castSucc =
              buildPrefix k2 (Nat.le_of_succ_le h2) ⟨j.1, hjlt⟩ :=
            @Fin.snoc_castSucc k2 (fun _ => H.V) _ _ ⟨j.1, hjlt⟩
          exact hsnoc.trans (ihk (Nat.le_of_succ_le h2) (by omega) j)
    let τ : Fin P → H.V := buildPrefix P le_rfl
    let σr : Fin P → TNode := fun r => ⟨r, fun j => τ ⟨j.1, lt_trans j.2 r.2⟩⟩
    let γr : Fin P → Fin T := fun r => γσ (σr r)
    have hτ_spec : ∀ r : Fin P,
        let cnt := (Finset.univ.filter fun q : Fin P => q.1 < r.1 ∧ γr q = γr r).card
        let αr : Fin M := ⟨min (M - 1) cnt, by omega⟩
        ∃ hx : Sum.inl (branchVert τ r) ∈ VY,
          dist (H.pt (τ r)) (pnet (γr r)) < 3 * ε / 2 ∧
          φ ⟨Sum.inl (branchVert τ r), hx⟩ = αr := by
      intro r
      have hprev : buildPrefix r.1 (le_of_lt r.2) =
          (fun j : Fin r.1 => τ ⟨j.1, lt_trans j.2 r.2⟩) := by
        funext j; exact (hbp_prefix r.1 P (le_of_lt r.2) le_rfl (le_of_lt r.2) j).symm
      have hσeq : (⟨⟨r.1, r.2⟩, buildPrefix r.1 (le_of_lt r.2)⟩ : TNode) = σr r := by
        dsimp only [σr]; congr 1
      have hτr : τ r = buildPrefix (r.1 + 1) r.2 (Fin.last r.1) := by
        have hp := hbp_prefix (r.1 + 1) P r.2 le_rfl r.2 (Fin.last r.1)
        exact (congrArg τ (Fin.ext (show r.1 = (Fin.last r.1).1 from rfl))).trans hp
      have hcnt_eq : (Finset.univ.filter fun q : Fin r.1 =>
          γσ ⟨⟨q.1, lt_trans q.2 r.2⟩, fun j =>
            buildPrefix r.1 (le_of_lt r.2) ⟨j.1, lt_trans j.2 q.2⟩⟩ =
          γσ ⟨⟨r.1, r.2⟩, buildPrefix r.1 (le_of_lt r.2)⟩).card =
        (Finset.univ.filter fun q : Fin P => q.1 < r.1 ∧ γr q = γr r).card := by
        refine Finset.card_bij (fun (q : Fin r.1) _ => (⟨q.1, lt_trans q.2 r.2⟩ : Fin P))
          (fun q hq => ?_)
          (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin P => z.1) h))
          (fun q hq => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          refine ⟨q.2, ?_⟩
          have hsub : (⟨⟨q.1, lt_trans q.2 r.2⟩, fun j : Fin q.1 =>
              buildPrefix r.1 (le_of_lt r.2) ⟨j.1, lt_trans j.2 q.2⟩⟩ : TNode) =
              σr ⟨q.1, lt_trans q.2 r.2⟩ := by
            dsimp only [σr]; congr 1; funext j; exact congrFun hprev ⟨j.1, lt_trans j.2 q.2⟩
          dsimp only [γr]; rw [← hsub, hq, hσeq]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨⟨q.1, hq.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hsub : (⟨⟨q.1, lt_trans hq.1 r.2⟩, fun j : Fin q.1 =>
              buildPrefix r.1 (le_of_lt r.2) ⟨j.1, lt_trans j.2 hq.1⟩⟩ : TNode) = σr q := by
            dsimp only [σr]; congr 1; funext j; exact congrFun hprev ⟨j.1, lt_trans j.2 hq.1⟩
          rw [hsub, hσeq]; exact hq.2
      let cnt := (Finset.univ.filter fun q : Fin P => q.1 < r.1 ∧ γr q = γr r).card
      let αr : Fin M := ⟨min (M - 1) cnt, by omega⟩
      have hlast_eq : τ r = xfn (σr r) αr := by
        have hstep : buildPrefix (r.1 + 1) r.2 (Fin.last r.1) =
            xfn ⟨⟨r.1, r.2⟩, buildPrefix r.1 (le_of_lt r.2)⟩
              ⟨min (M - 1) (Finset.univ.filter fun q : Fin r.1 =>
                γσ ⟨⟨q.1, lt_trans q.2 r.2⟩, fun j =>
                  buildPrefix r.1 (le_of_lt r.2) ⟨j.1, lt_trans j.2 q.2⟩⟩ =
                γσ ⟨⟨r.1, r.2⟩, buildPrefix r.1 (le_of_lt r.2)⟩).card, by omega⟩ :=
          @Fin.snoc_last r.1 (fun _ => H.V) _ _
        rw [hτr, hstep]
        have hcg : ∀ (σ1 σ2 : TNode), σ1 = σ2 → ∀ (c1 c2 : ℕ), c1 = c2 →
            xfn σ1 ⟨min (M - 1) c1, by omega⟩ = xfn σ2 ⟨min (M - 1) c2, by omega⟩ := by
          rintro σ1 _ rfl c1 _ rfl; rfl
        exact hcg _ _ hσeq _ _ hcnt_eq
      have hbv : branchVert τ r = (σr r, xfn (σr r) αr) := Prod.ext rfl hlast_eq
      obtain ⟨hxVY, hdist, hcol_r⟩ := hxfn (σr r) αr
      refine ⟨hbv.symm ▸ hxVY, ?_, ?_⟩
      · rw [hlast_eq]; have h1 := hγσ (σr r)
        linarith [dist_triangle (H.pt (xfn (σr r) αr)) (yσ (σr r)) (pnet (γr r))]
      · have hcast : ∀ (u1 u2 : VG), u1 = u2 → ∀ (h1 : u1 ∈ VY) (h2 : u2 ∈ VY),
            φ ⟨u1, h1⟩ = φ ⟨u2, h2⟩ := by rintro u1 _ rfl _ _; rfl
        exact (hcast _ _ (congrArg Sum.inl hbv) _ hxVY).trans hcol_r
    have hpig : ∃ γ0 : Fin T, M ≤ (Finset.univ.filter fun r : Fin P => γr r = γ0).card := by
      by_contra hall
      have hle : ∀ γ0 : Fin T,
          (Finset.univ.filter fun r : Fin P => γr r = γ0).card ≤ M - 1 := fun γ0 => by
        have := not_le.mp (fun hc => hall ⟨γ0, hc⟩); omega
      have hsum : P = ∑ γ0 : Fin T, (Finset.univ.filter fun r : Fin P => γr r = γ0).card := by
        have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin P)))
          (t := (Finset.univ : Finset (Fin T))) (f := γr) (fun r _ => Finset.mem_univ (γr r))
        simpa only [Finset.card_univ, Fintype.card_fin] using this
      have hub : ∑ γ0 : Fin T, (Finset.univ.filter fun r : Fin P => γr r = γ0).card ≤
          T * (M - 1) := by
        calc _ ≤ ∑ _ : Fin T, (M - 1) := Finset.sum_le_sum fun γ0 _ => hle γ0
          _ = T * (M - 1) := by simp
      have : (M - 1) * T = T * (M - 1) := mul_comm ..
      omega
    obtain ⟨γ0, hγ0⟩ := hpig
    let Sall : Finset (Fin P) := Finset.univ.filter fun r => γr r = γ0
    classical
    let Lsort : List (Fin P) := (List.finRange P).filter (fun r => if r ∈ Sall then true else false)
    have hLnd : Lsort.Nodup := (List.nodup_finRange P).filter _
    have hLmem : ∀ r : Fin P, r ∈ Lsort ↔ r ∈ Sall := fun r => by
      simp only [Lsort, List.mem_filter, List.mem_finRange, true_and]
      split_ifs with h <;> simp [h]
    have hLcard : Lsort.length = Sall.card := by
      have htf : Lsort.toFinset = Sall := by ext r; simp [hLmem]
      rw [← htf, List.toFinset_card_of_nodup hLnd]
    have hLlen : M ≤ Lsort.length := by rw [hLcard]; exact hγ0
    have hLpw : Lsort.Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange P)
    let rfn : Fin M → Fin P := fun l => Lsort[l.1]'(lt_of_lt_of_le l.2 hLlen)
    have hrfn_mono : StrictMono rfn := fun a b hab =>
      List.pairwise_iff_getElem.mp hLpw a.1 b.1 (lt_of_lt_of_le a.2 hLlen)
        (lt_of_lt_of_le b.2 hLlen) hab
    have hrfn_γ : ∀ l : Fin M, γr (rfn l) = γ0 := fun l =>
      (Finset.mem_filter.mp ((hLmem _).mp (List.getElem_mem _))).2
    have hrfn_cnt : ∀ l : Fin M,
        (Finset.univ.filter fun q : Fin P => q.1 < (rfn l).1 ∧ γr q = γ0).card = l.1 := by
      intro l
      have hset : (Finset.univ.filter fun q : Fin P => q.1 < (rfn l).1 ∧ γr q = γ0) =
          (Finset.univ.filter fun j : Fin M => j.1 < l.1).image rfn := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun ⟨hlt, hγq⟩ => ?_, fun ⟨j, hj, hjq⟩ => ?_⟩
        · have hqL : q ∈ Lsort := (hLmem q).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hγq⟩)
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hqL
          have hidx_lt : idx < l.1 := by
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
            · exact lt_irrefl _ hlt
            · have := List.pairwise_iff_getElem.mp hLpw l.1 idx
                (lt_of_lt_of_le l.2 hLlen) hidx hgt
              exact not_lt.mpr (le_of_lt hlt) this
          exact ⟨⟨idx, lt_trans hidx_lt l.2⟩, hidx_lt, rfl⟩
        · subst hjq; exact ⟨hrfn_mono hj, hrfn_γ j⟩
      rw [hset, Finset.card_image_of_injective _ hrfn_mono.injective]
      have : (Finset.univ.filter fun j : Fin M => j.1 < l.1).card = (Finset.range l.1).card :=
        Finset.card_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun a _ b _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) l.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      simpa using this
    let Istar : Finset (Fin P) := Finset.univ.image rfn
    have hIcard : Istar.card = M := by
      rw [Finset.card_image_of_injective _ hrfn_mono.injective, Finset.card_fin]
    have hIdist : ∀ r ∈ Istar, dist (H.pt (τ r)) (pnet γ0) < 3 * ε / 2 := by
      intro r hr
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨_, hdl, _⟩ := hτ_spec (rfn l)
      rwa [← hrfn_γ l]
    let wstar : CapSub := ⟨(τ, Istar, γ0), hIcard, hIdist⟩
    have hwVY : Sum.inr wstar ∈ VY := by
      let l0 : Fin M := ⟨0, by omega⟩
      refine ⟨-yσ (σr (rfn l0)), hYsym _ (hyσ _), ?_⟩
      change dist (-pnet γ0) (-yσ (σr (rfn l0))) < δ
      rw [dist_neg_neg_pi, _root_.dist_comm, ← hrfn_γ l0]
      linarith [hγσ (σr (rfn l0))]
    let cw : Fin M := φ ⟨Sum.inr wstar, hwVY⟩
    obtain ⟨hxVY, _, hφx⟩ := hτ_spec (rfn cw)
    have hcw_eq : φ ⟨Sum.inl (branchVert τ (rfn cw)), hxVY⟩ = cw := by
      rw [hφx]; ext; dsimp
      rw [hrfn_γ cw, hrfn_cnt cw, min_eq_right (by omega)]
    have hadj_w : G.Adj (Sum.inr wstar) (Sum.inl (branchVert τ (rfn cw))) :=
      ⟨rfn cw, Finset.mem_image_of_mem rfn (Finset.mem_univ cw), rfl⟩
    exact φ.valid (show (G.induce VY).Adj ⟨Sum.inr wstar, hwVY⟩
      ⟨Sum.inl (branchVert τ (rfn cw)), hxVY⟩ from hadj_w) hcw_eq.symm
  have hpath_G : ∀ (X A : Set VG), IsPathUnion G R X → A ⊆ X → A.ncard ≤ R →
      ∃ F : Set VG, A ⊆ F ∧ F ⊆ X ∧
        (∀ (a b : F) (q : (G.induce F).Walk a b), q.IsPath →
          dist (pt b.1) (paritySign q.length (pt a.1)) < δ) ∧
        ∀ cF : (G.induce F).Coloring (Fin 2),
          ∃ cX : (G.induce X).Coloring (Fin 3),
            ∀ (v : VG) (hvF : v ∈ F) (hvX : v ∈ X), (cX ⟨v, hvX⟩).1 = (cF ⟨v, hvF⟩).1 := by
    intro X A ⟨m, hm, pa, pb, pw, hpw_path, hXeq⟩ hAX hAcard
    let cone : TNode → H.V → Set VG := fun σ x =>
      {z : VG | match z with
        | Sum.inl (σ', _) =>
          ∃ hlt : σ.1.1 < σ'.1.1,
            (∀ j : Fin σ.1.1, σ'.2 ⟨j.1, lt_trans j.2 hlt⟩ = σ.2 j) ∧ σ'.2 ⟨σ.1.1, hlt⟩ = x
        | Sum.inr w =>
          (∀ j : Fin σ.1.1, w.1.1 ⟨j.1, lt_trans j.2 σ.1.2⟩ = σ.2 j) ∧ w.1.1 σ.1 = x}
    have hcone_disj : ∀ (σ : TNode) (x1 x2 : H.V) (z : VG),
        z ∈ cone σ x1 → z ∈ cone σ x2 → x1 = x2 := by
      intro σ x1 x2 z h1 h2; cases z with
      | inl u => obtain ⟨_, _, e1⟩ := h1; obtain ⟨_, _, e2⟩ := h2; exact e1.symm.trans e2
      | inr w => exact h1.2.symm.trans h2.2
    classical
    let ancSet : TNode → Finset VG := fun σ =>
      (Finset.univ : Finset (Fin σ.1.1)).image fun j =>
        Sum.inl (⟨⟨j.1, lt_trans j.2 σ.1.2⟩, fun k => σ.2 ⟨k.1, lt_trans k.2 j.2⟩⟩, σ.2 j)
    have hcone_bdry : ∀ (σ : TNode) (x : H.V) (y z : VG),
        G.Adj y z → z ∈ cone σ x → y ∉ cone σ x →
        y ∈ (ancSet σ : Set VG) ∨ y = Sum.inl (σ, x) := by
      intro σ x y z hyz hz hy
      cases z with
      | inl uz =>
        obtain ⟨hlt, hpre, hat⟩ := hz
        cases y with
        | inl uy =>
          rcases uy with ⟨σy, vy⟩; rcases uz with ⟨σz, vz⟩
          have heq : σy = σz := hyz.1; subst heq
          exact absurd ⟨hlt, hpre, hat⟩ hy
        | inr wy =>
          rcases uz with ⟨⟨sr, sf⟩, vz⟩
          obtain ⟨r, _, hbv⟩ := hyz
          have h1 : (branchVert wy.1.1 r).1 = ⟨sr, sf⟩ := congrArg Prod.fst hbv
          have hr1 : r = sr := congrArg Sigma.fst h1
          subst hr1
          have h2 : (fun j : Fin r.1 => wy.1.1 ⟨j.1, lt_trans j.2 r.2⟩) = sf :=
            eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          refine absurd ⟨fun j => ?_, ?_⟩ hy
          · rw [← hpre j]; exact congrFun h2 ⟨j.1, lt_trans j.2 hlt⟩
          · rw [← hat]; exact congrFun h2 ⟨σ.1.1, hlt⟩
      | inr wz =>
        obtain ⟨hpre, hat⟩ := hz
        cases y with
        | inr _ => exact hyz.elim
        | inl uy =>
          obtain ⟨r, _, rfl⟩ := hyz
          rcases lt_trichotomy r.1 σ.1.1 with hlt | heq | hgt
          · left; simp only [ancSet, Finset.coe_image, Set.mem_image, Finset.mem_coe,
              Finset.mem_univ, true_and]
            refine ⟨⟨r.1, hlt⟩, ?_⟩
            have h1 : wz.1.1 r = σ.2 ⟨r.1, hlt⟩ := hpre ⟨r.1, hlt⟩
            have hsig : (⟨⟨r.1, lt_trans hlt σ.1.2⟩,
                fun k : Fin r.1 => σ.2 ⟨k.1, lt_trans k.2 hlt⟩⟩ : TNode) =
                ⟨r, fun k : Fin r.1 => wz.1.1 ⟨k.1, lt_trans k.2 r.2⟩⟩ :=
              Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun k => (hpre ⟨k.1, lt_trans k.2
                hlt⟩).symm))
            exact congrArg Sum.inl (Prod.ext hsig h1.symm)
          · right
            rcases σ with ⟨sr, sf⟩
            have hreq : r = sr := Fin.ext heq
            subst hreq
            have hsig : (⟨r, fun j : Fin r.1 => wz.1.1 ⟨j.1, lt_trans j.2 r.2⟩⟩ : TNode) =
                ⟨r, sf⟩ := Sigma.ext rfl (heq_of_eq (funext fun j => hpre j))
            exact congrArg Sum.inl (Prod.ext hsig hat)
          · exact absurd ⟨hgt, fun j => hpre j, hat⟩ hy
    let Xloc : TNode → Set H.V := fun σ => {x : H.V | Sum.inl (σ, x) ∈ X}
    let Uloc : TNode → Set H.V := fun σ =>
      {x : H.V | x ∈ Xloc σ ∧ (X ∩ cone σ x).Nonempty}
    have hcap_in_U : ∀ (σ : TNode) (x : H.V) (w : CapSub),
        Sum.inl (σ, x) ∈ X → Sum.inr w ∈ X → G.Adj (Sum.inr w) (Sum.inl (σ, x)) →
        x ∈ Uloc σ := by
      rintro σ x w hx hw ⟨r, _, hbv⟩
      refine ⟨hx, Sum.inr w, hw, ?_⟩
      have h1 : (branchVert w.1.1 r).1 = σ := congrArg Prod.fst hbv
      have h2 : w.1.1 r = x := congrArg Prod.snd hbv
      rcases σ with ⟨sr, sf⟩
      have hrs : r = sr := congrArg Sigma.fst h1
      subst hrs
      have hsf : (fun j : Fin r.1 => w.1.1 ⟨j.1, lt_trans j.2 r.2⟩) = sf :=
        eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      exact ⟨fun j => congrFun hsf j, h2⟩
    have hUcard : ∀ σ : TNode, (Uloc σ).ncard ≤ 2 * P * R := by
      intro σ
      let Tag := Fin m × (Bool ⊕ (Bool × (ancSet σ)))
      have hTag_card : Fintype.card Tag ≤ 2 * P * R := by
        have hanc : (ancSet σ).card ≤ σ.1.1 := le_trans Finset.card_image_le (by simp)
        have h1 : Fintype.card Tag = m * (2 + 2 * (ancSet σ).card) := by
          change Fintype.card (Fin m × (Bool ⊕ (Bool × (ancSet σ)))) = _
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
            Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
        have h2 : 2 + 2 * (ancSet σ).card ≤ 2 * P := by have := σ.1.2; omega
        rw [h1]
        calc m * (2 + 2 * (ancSet σ).card) ≤ m * (2 * P) := Nat.mul_le_mul_left m h2
          _ ≤ R * (2 * P) := Nat.mul_le_mul_right _ hm
          _ = 2 * P * R := by ring
      have hex_tag : ∀ x : {u : H.V // u ∈ Uloc σ}, ∃ tag : Tag,
          match tag.2 with
          | Sum.inl false => (pw tag.1).getVert 0 ∈ cone σ x.1
          | Sum.inl true => (pw tag.1).getVert (pw tag.1).length ∈ cone σ x.1
          | Sum.inr (false, u) =>
            ∃ idx : ℕ, idx < (pw tag.1).length ∧
              (pw tag.1).getVert idx = u.1 ∧ (pw tag.1).getVert (idx + 1) ∈ cone σ x.1
          | Sum.inr (true, u) =>
            ∃ idx : ℕ, idx < (pw tag.1).length ∧
              (pw tag.1).getVert idx ∈ cone σ x.1 ∧ (pw tag.1).getVert (idx + 1) = u.1 := by
        rintro ⟨x, _, z, hzX, hzc⟩
        rw [hXeq] at hzX; obtain ⟨i, hzi⟩ := hzX
        let L := (pw i).length
        have hex_a : ∃ a : ℕ, a ≤ L ∧ (pw i).getVert a ∈ cone σ x := by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hzi
          rw [SimpleGraph.Walk.length_support] at hidx
          exact ⟨idx, by omega, by rwa [SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)]⟩
        let a := Nat.find hex_a
        obtain ⟨haL, hac⟩ := Nat.find_spec hex_a
        by_cases ha0 : a = 0
        · exact ⟨(i, Sum.inl false), ha0 ▸ hac⟩
        · have hprev_not : (pw i).getVert (a - 1) ∉ cone σ x := fun hc =>
            Nat.find_min hex_a (show a - 1 < a by omega) ⟨by omega, hc⟩
          have hadj_a : G.Adj ((pw i).getVert (a - 1)) ((pw i).getVert a) := by
            have := (pw i).adj_getVert_succ (show a - 1 < L by omega)
            rwa [show a - 1 + 1 = a by omega] at this
          rcases hcone_bdry σ x _ _ hadj_a hac hprev_not with hanc | hself
          · exact ⟨(i, Sum.inr (false, ⟨_, hanc⟩)), a - 1, show a - 1 < L by omega, rfl,
              by rwa [show a - 1 + 1 = a by omega]⟩
          · by_cases hex_b : ∃ b : ℕ, a < b ∧ b ≤ L ∧ (pw i).getVert b ∉ cone σ x
            · let b := Nat.find hex_b
              obtain ⟨hab, hbL, hbn⟩ := Nat.find_spec hex_b
              have hbm1 : (pw i).getVert (b - 1) ∈ cone σ x := by
                rcases eq_or_lt_of_le (show a ≤ b - 1 by omega) with heq | hlt
                · rwa [← heq]
                · exact by_contra fun hc =>
                    Nat.find_min hex_b (show b - 1 < b by omega) ⟨hlt, by omega, hc⟩
              have hadj_b : G.Adj ((pw i).getVert b) ((pw i).getVert (b - 1)) := by
                have := (pw i).adj_getVert_succ (show b - 1 < L by omega)
                rw [show b - 1 + 1 = b by omega] at this; exact this.symm
              rcases hcone_bdry σ x _ _ hadj_b hbm1 hbn with hanc | hself_b
              · exact ⟨(i, Sum.inr (true, ⟨_, hanc⟩)), b - 1, show b - 1 < L by omega, hbm1,
                  by rw [show b - 1 + 1 = b by omega]⟩
              · have hnd := (hpw_path i).support_nodup
                have he1 := (pw i).getVert_eq_support_getElem (show a - 1 ≤ L by omega)
                have he2 := (pw i).getVert_eq_support_getElem (show b ≤ L by omega)
                have hsame : (pw i).support[a - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
                  =
                    (pw i).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
                  rw [← he1, ← he2, hself, hself_b]
                have := (List.Nodup.getElem_inj_iff hnd).mp hsame; omega
            · have hlast : (pw i).getVert L ∈ cone σ x := by
                rcases eq_or_lt_of_le haL with haeq | hlt
                · rwa [← haeq]
                · exact by_contra fun hc => hex_b ⟨L, hlt, le_rfl, hc⟩
              exact ⟨(i, Sum.inl true), hlast⟩
      choose tagOf htagOf using hex_tag
      have htag_inj : Function.Injective tagOf := by
        intro x1 x2 hteq
        have h1 := htagOf x1; have h2 := htagOf x2
        rw [hteq] at h1
        have hget_inj : ∀ (i : Fin m) (k1 k2 : ℕ), k1 ≤ (pw i).length → k2 ≤ (pw i).length →
            (pw i).getVert k1 = (pw i).getVert k2 → k1 = k2 := by
          intro i k1 k2 hk1 hk2 he
          rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hk1,
            SimpleGraph.Walk.getVert_eq_support_getElem _ hk2] at he
          exact (List.Nodup.getElem_inj_iff (hpw_path i).support_nodup).mp he
        apply Subtype.ext
        rcases h : (tagOf x2).2 with (_ | _) | ⟨(_ | _), u⟩ <;> rw [h] at h1 h2
        · exact hcone_disj σ x1.1 x2.1 _ h1 h2
        · exact hcone_disj σ x1.1 x2.1 _ h1 h2
        · obtain ⟨k1, hk1, hu1, hc1⟩ := h1; obtain ⟨k2, hk2, hu2, hc2⟩ := h2
          have hk : k1 = k2 := hget_inj _ k1 k2 (by omega) (by omega) (hu1.trans hu2.symm)
          subst hk; exact hcone_disj σ x1.1 x2.1 _ hc1 hc2
        · obtain ⟨k1, hk1, hc1, hu1⟩ := h1; obtain ⟨k2, hk2, hc2, hu2⟩ := h2
          have hk : k1 + 1 = k2 + 1 :=
            hget_inj _ (k1 + 1) (k2 + 1) (by omega) (by omega) (hu1.trans hu2.symm)
          have hk' : k1 = k2 := by omega
          subst hk'; exact hcone_disj σ x1.1 x2.1 _ hc1 hc2
      have hcard_le : (Uloc σ).ncard ≤ Fintype.card Tag := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective tagOf htag_inj
      exact le_trans hcard_le hTag_card
    have hXloc_pu : ∀ σ : TNode, IsPathUnion H.G Rstar (Xloc σ) := by
      intro σ
      let inSig : VG → Bool := fun v => match v with
        | Sum.inl u => if u.1 = σ then true else false
        | Sum.inr _ => false
      have hinSig : ∀ u : TNode × H.V, inSig (Sum.inl u) = true ↔ u.1 = σ := fun u => by
        dsimp only [inSig]; split_ifs with h <;> simp [h]
      let runs_i : Fin m → List (List VG) := fun i => listRuns inSig (pw i).support
      have hruns_len : ∀ i : Fin m, (runs_i i).length ≤ 2 * P * R + 1 := by
        intro i
        have hsp3 := (listRuns_spec G inSig (pw i).support (hpw_path i).support_nodup
          (walk_support_chain (pw i))).2.2
        suffices hcnt : ((pw i).support.zip (pw i).support.tail).countP
            (fun ab => inSig ab.1 && !inSig ab.2) ≤ (Uloc σ).ncard by
          exact le_trans hsp3 (Nat.succ_le_succ (le_trans hcnt (hUcard σ)))
        have hcnt_le : ∀ (l : List VG), l.Nodup → l.IsChain G.Adj →
            (∀ z ∈ l, z ∈ X) →
            (l.zip l.tail).countP (fun ab => inSig ab.1 && !inSig ab.2) ≤
              (Finset.univ.filter fun x : H.V => Sum.inl (σ, x) ∈ l ∧ x ∈ Uloc σ).card := by
          intro l; induction l with
          | nil => simp
          | cons a as ihl =>
            intro hnd hch hsub
            cases as with
            | nil => simp
            | cons b bs =>
              have hnd' := (List.nodup_cons.mp hnd).2
              have han := (List.nodup_cons.mp hnd).1
              have hab := (List.isChain_cons_cons.mp hch).1
              have hch' := (List.isChain_cons_cons.mp hch).2
              have hsub' : ∀ z ∈ b :: bs, z ∈ X := fun z hz => hsub z (List.mem_cons_of_mem _ hz)
              have ih_step := ihl hnd' hch' hsub'
              simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons]
              by_cases hc : (inSig a && !inSig b) = true
              · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                cases a with
                | inr _ => simp [inSig] at hc
                | inl ua =>
                  rcases ua with ⟨σa, xa⟩
                  have hσa : σa = σ := (hinSig (σa, xa)).mp hc.1
                  cases b with
                  | inl ub =>
                    have hub : ub.1 = σ := hab.1.symm.trans hσa
                    have : inSig (Sum.inl ub) = true := (hinSig ub).mpr hub
                    rw [this] at hc; cases hc.2
                  | inr wb =>
                    rw [hσa] at hab han hsub ⊢
                    have hxaU : xa ∈ Uloc σ := hcap_in_U σ xa wb
                      (hsub _ List.mem_cons_self)
                      (hsub _ (List.mem_cons_of_mem _ List.mem_cons_self)) hab
                    have hnot_in : xa ∉ Finset.univ.filter
                        (fun x : H.V => Sum.inl (σ, x) ∈ Sum.inr wb :: bs ∧ x ∈ Uloc σ) := by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                      exact fun hm _ => han hm
                    have hsub_fs : insert xa (Finset.univ.filter
                        fun x : H.V => Sum.inl (σ, x) ∈ Sum.inr wb :: bs ∧ x ∈ Uloc σ) ⊆
                      Finset.univ.filter
                        (fun x : H.V => Sum.inl (σ, x) ∈ Sum.inl (σ, xa) :: Sum.inr wb :: bs ∧
                          x ∈ Uloc σ) := by
                      intro x hx
                      rcases Finset.mem_insert.mp hx with rfl | hx'
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_cons_self, hxaU⟩
                      · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hx'
                        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_cons_of_mem _ h1,
                          h2⟩
                    have hcard_ins := Finset.card_le_card hsub_fs
                    rw [Finset.card_insert_of_notMem hnot_in] at hcard_ins
                    have hcond : (inSig (Sum.inl (σ, xa)) && !inSig (Sum.inr wb)) = true := by
                      simp [inSig]
                    rw [if_pos hcond]
                    exact le_trans (Nat.add_le_add_right ih_step 1) (by omega)
              · have hmono : Finset.univ.filter
                    (fun x : H.V => Sum.inl (σ, x) ∈ b :: bs ∧ x ∈ Uloc σ) ⊆
                  Finset.univ.filter
                    (fun x : H.V => Sum.inl (σ, x) ∈ a :: b :: bs ∧ x ∈ Uloc σ) := fun x hx => by
                  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hx
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_cons_of_mem _ h1, h2⟩
                have hcle := Finset.card_le_card hmono
                rw [if_neg hc, add_zero]; exact le_trans ih_step hcle
        have h1 := hcnt_le (pw i).support (hpw_path i).support_nodup (walk_support_chain (pw i))
          (fun z hz => by rw [hXeq]; exact ⟨i, hz⟩)
        have h2 : (Finset.univ.filter fun x : H.V =>
            Sum.inl (σ, x) ∈ (pw i).support ∧ x ∈ Uloc σ).card ≤ (Uloc σ).ncard := by
          rw [Set.ncard_eq_toFinset_card']
          refine Finset.card_le_card fun x hx => ?_
          exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hx).2.2
        exact le_trans h1 h2
      let allRuns : List (List VG) := (List.finRange m).flatMap runs_i
      have hall_len : allRuns.length ≤ Rstar := by
        rw [List.length_flatMap]
        have h1 : ((List.finRange m).map (fun i => (runs_i i).length)).sum ≤
            ((List.finRange m).map (fun _ => 2 * P * R + 1)).sum :=
          List.sum_le_sum fun i _ => hruns_len i
        simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul] at h1
        exact le_trans h1 (Nat.mul_le_mul_right (2 * P * R + 1) hm)
      let projH : VG → H.V := fun v => match v with
        | Sum.inl u => u.2
        | Sum.inr _ => Classical.arbitrary H.V
      have hall_valid : ∀ r ∈ allRuns,
          ∃ (a b : H.V) (q : H.G.Walk a b), q.IsPath ∧ q.support = r.map projH := by
        intro r hr
        obtain ⟨i, _, hri⟩ := List.mem_flatMap.mp hr
        obtain ⟨hrne, hrnd, hrch, hrp⟩ :=
          (listRuns_spec G inSig (pw i).support (hpw_path i).support_nodup
            (walk_support_chain (pw i))).1 r hri
        have hinl : ∀ v ∈ r, v = Sum.inl (σ, projH v) := by
          intro v hv; have hp := hrp v hv
          cases v with
          | inr _ => simp [inSig] at hp
          | inl u => have := (hinSig u).mp hp; rcases u with ⟨s, x⟩; dsimp at this; subst this; rfl
        have hmap_nd : (r.map projH).Nodup := by
          rw [List.nodup_map_iff_inj_on hrnd]
          intro v1 h1 v2 h2 heq
          rw [hinl v1 h1, hinl v2 h2, heq]
        have hmap_ch : (r.map projH).IsChain H.G.Adj := by
          rw [List.isChain_map]
          exact isChain_imp_mem (fun {v1 v2} h1 h2 hadj => by
            rw [hinl v1 h1, hinl v2 h2] at hadj; exact hadj.2) hrch
        exact walk_of_chain_nodup H.G (r.map projH) (by simpa using hrne) hmap_nd hmap_ch
      let k := allRuns.length
      have hsub : ∀ idx : Fin k, ∃ (a b : H.V) (q : H.G.Walk a b),
          q.IsPath ∧ q.support = (allRuns[idx.1]'idx.2).map projH :=
        fun idx => hall_valid _ (List.getElem_mem idx.2)
      choose qa qb qw hqw using hsub
      refine ⟨k, hall_len, qa, qb, qw, fun idx => (hqw idx).1, ?_⟩
      ext x; dsimp only [Xloc]
      constructor
      · intro hx; rw [hXeq] at hx; obtain ⟨i, hxi⟩ := hx
        have hsp := (listRuns_spec G inSig (pw i).support (hpw_path i).support_nodup
          (walk_support_chain (pw i))).2.1 (Sum.inl (σ, x))
        obtain ⟨r, hri, hxr⟩ := hsp.mpr ⟨hxi, by simp [inSig]⟩
        have hr_all : r ∈ allRuns := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hri⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr_all
        refine ⟨⟨idx, hidx⟩, ?_⟩
        rw [(hqw ⟨idx, hidx⟩).2]
        exact List.mem_map.mpr ⟨Sum.inl (σ, x), hxr, rfl⟩
      · rintro ⟨idx, hx⟩
        rw [(hqw idx).2] at hx
        obtain ⟨v, hvr, rfl⟩ := List.mem_map.mp hx
        have hr_all : allRuns[idx.1] ∈ allRuns := List.getElem_mem idx.2
        obtain ⟨i, _, hri⟩ := List.mem_flatMap.mp hr_all
        have hsp := listRuns_spec G inSig (pw i).support (hpw_path i).support_nodup
          (walk_support_chain (pw i))
        obtain ⟨hvi, hvp⟩ := (hsp.2.1 v).mp ⟨allRuns[idx.1], hri, hvr⟩
        cases v with
        | inr _ => simp [inSig] at hvp
        | inl u =>
          rcases u with ⟨s, y⟩
          have hs : s = σ := (hinSig (s, y)).mp hvp
          rw [hs] at hvi; rw [hXeq]; exact ⟨i, hvi⟩
    let Aloc : TNode → Set H.V := fun σ => {x : H.V | Sum.inl (σ, x) ∈ A} ∪ Uloc σ
    have hAloc_sub : ∀ σ, Aloc σ ⊆ Xloc σ := fun σ x hx => by
      rcases hx with h | h
      · exact hAX h
      · exact h.1
    have hAloc_card : ∀ σ, (Aloc σ).ncard ≤ Rstar := fun σ => by
      have h1 : ({x : H.V | Sum.inl (σ, x) ∈ A}).ncard ≤ A.ncard := by
        exact Set.ncard_le_ncard_of_injOn (fun x => Sum.inl (σ, x)) (fun _ h => h)
          (fun _ _ _ _ h => congrArg Prod.snd (Sum.inl.inj h)) (Set.toFinite A)
      have h2 := Set.ncard_union_le {x : H.V | Sum.inl (σ, x) ∈ A} (Uloc σ)
      have h3 := hUcard σ
      have heqr : R + 2 * P * R = (2 * P + 1) * R := by ring
      have hle1 : (Aloc σ).ncard ≤ R + 2 * P * R :=
        le_trans h2 (Nat.add_le_add (le_trans h1 hAcard) h3)
      exact le_trans (heqr ▸ hle1) hR1_le
    choose Floc hAF_loc hFX_loc hdrift_loc hext_loc using
      fun σ : TNode => H.path_core (Xloc σ) (Aloc σ) (hXloc_pu σ) (hAloc_sub σ) (hAloc_card σ)
    let F : Set VG := {v : VG | match v with
      | Sum.inl u => u.2 ∈ Floc u.1
      | Sum.inr w => Sum.inr w ∈ A}
    have hAF : A ⊆ F := by
      rintro (u | w) h
      · exact hAF_loc u.1 (Or.inl h)
      · exact h
    have hFX : F ⊆ X := by
      rintro (u | w) h
      · exact hFX_loc u.1 h
      · exact hAX h
    refine ⟨F, hAF, hFX, ?_, ?_⟩
    · intro a b q hqp
      let isCap : VG → Bool := fun v => match v with | Sum.inl _ => false | Sum.inr _ => true
      have hseg : ∀ l : List F, (hl : l ≠ []) → l.Nodup → l.IsChain (G.induce F).Adj →
          (∀ z : F, z ∈ l → isCap z.1 = false) →
          dist (pt (l.getLast hl).1) (paritySign (l.length - 1) (pt (l.head hl).1)) < ε := by
        intro l hl hnd hch hno
        have hhead_inl : ∃ (σ : TNode) (x0 : H.V), (l.head hl).1 = Sum.inl (σ, x0) := by
          have := hno (l.head hl) (List.head_mem hl)
          cases h : (l.head hl).1 with
          | inr _ => simp [h, isCap] at this
          | inl u => exact ⟨u.1, u.2, rfl⟩
        obtain ⟨σ, x0, hx0⟩ := hhead_inl
        have hall_gen : ∀ (s : List F) (hs : s ≠ []), s.IsChain (G.induce F).Adj →
            (∀ z : F, z ∈ s → isCap z.1 = false) →
            ∀ (σ0 : TNode) (y0 : H.V), (s.head hs).1 = Sum.inl (σ0, y0) →
            ∀ z ∈ s, ∃ (x : H.V), x ∈ Floc σ0 ∧ z.1 = Sum.inl (σ0, x) := by
          intro s; induction s with
          | nil => intro hs; exact absurd rfl hs
          | cons u us ihu =>
            intro _ hsch hsno σ0 y0 hu0
            have hu0' : u.1 = Sum.inl (σ0, y0) := hu0
            have huF : y0 ∈ Floc σ0 := by have h : u.1 ∈ F := u.2; rw [hu0'] at h; exact h
            cases us with
            | nil =>
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hnil
              · exact ⟨y0, huF, hu0'⟩
              · cases hnil
            | cons v vs =>
              have huv : G.Adj u.1 v.1 := (List.isChain_cons_cons.mp hsch).1
              have hvc := hsno v (List.mem_cons_of_mem _ List.mem_cons_self)
              cases hv : v.1 with
              | inr _ => simp [hv, isCap] at hvc
              | inl uv =>
                rcases uv with ⟨sv, yv⟩
                rw [hu0', hv] at huv
                have hsv : sv = σ0 := huv.1.symm
                subst hsv
                have hrec := ihu (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hsch).2
                  (fun z hz => hsno z (List.mem_cons_of_mem _ hz)) sv yv hv
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact ⟨y0, huF, hu0'⟩
                · exact hrec z hz'
        have hall_sig : ∀ z ∈ l, ∃ (x : H.V), x ∈ Floc σ ∧ z.1 = Sum.inl (σ, x) :=
          hall_gen l hl hch hno σ x0 hx0
        choose zfn hzfn_F hzfn_eq using fun (z : {w : F // w ∈ l}) => hall_sig z.1 z.2
        have hx0F : x0 ∈ Floc σ := by
          obtain ⟨y, hyF, hyeq⟩ := hall_sig (l.head hl) (List.head_mem hl)
          have : y = x0 := congrArg Prod.snd (Sum.inl.inj (hyeq.symm.trans hx0))
          rwa [← this]
        let toFσ : F → Floc σ := fun z =>
          if hz : z ∈ l then ⟨zfn ⟨z, hz⟩, hzfn_F ⟨z, hz⟩⟩ else ⟨x0, hx0F⟩
        have htoF_spec : ∀ z (hz : z ∈ l), z.1 = Sum.inl (σ, (toFσ z).1) := fun z hz => by
          simp only [toFσ, dif_pos hz]; exact hzfn_eq ⟨z, hz⟩
        let lH : List (Floc σ) := l.map toFσ
        have hlH_nd : lH.Nodup := by
          rw [List.nodup_map_iff_inj_on hnd]
          intro z1 h1 z2 h2 heq
          apply Subtype.ext
          rw [htoF_spec z1 h1, htoF_spec z2 h2, congrArg Subtype.val heq]
        have hlH_ch : lH.IsChain (H.G.induce (Floc σ)).Adj := by
          rw [List.isChain_map]
          exact isChain_imp_mem (fun {z1 z2} h1 h2 hadj => by
            change G.Adj z1.1 z2.1 at hadj
            rw [htoF_spec z1 h1, htoF_spec z2 h2] at hadj
            exact hadj.2) hch
        have hlH_ne : lH ≠ [] := by simpa [lH] using hl
        obtain ⟨qa, qb, qw, hqwp, hqws⟩ := walk_of_chain_nodup (H.G.induce (Floc σ)) lH
          hlH_ne hlH_nd hlH_ch
        have hdr := hdrift_loc σ qa qb qw hqwp
        have hqa : qa = toFσ (l.head hl) := by
          have := congrArg List.head? hqws
          rw [← SimpleGraph.Walk.cons_tail_support] at this
          simp only [List.head?_cons, lH, List.head?_map, List.head?_eq_some_head hl,
            Option.map_some] at this
          exact Option.some.inj this
        have hqb : qb = toFσ (l.getLast hl) := by
          have := congrArg List.getLast? hqws
          rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil qw),
            SimpleGraph.Walk.getLast_support, List.getLast?_eq_some_getLast hlH_ne] at this
          have h2 : lH.getLast hlH_ne = toFσ (l.getLast hl) := List.getLast_map hlH_ne
          exact (Option.some.inj this).trans h2
        have hqlen : qw.length = l.length - 1 := by
          have := congrArg List.length hqws
          simp [SimpleGraph.Walk.length_support, lH] at this; omega
        have hpta : pt (l.head hl).1 = H.pt qa.1 := by
          rw [htoF_spec _ (List.head_mem hl), hqa]
        have hptb : pt (l.getLast hl).1 = H.pt qb.1 := by
          rw [htoF_spec _ (List.getLast_mem hl), hqb]
        rw [hpta, hptb, ← hqlen]; exact hdr
      let isCapF : F → Bool := fun z => isCap z.1
      have hce : ∀ u v : F, (G.induce F).Adj u v → (isCapF u = true ∨ isCapF v = true) →
          dist (pt v.1) (paritySign 1 (pt u.1)) < 3 * ε / 2 := by
        intro u v huv _
        change G.Adj u.1 v.1 at huv
        rw [paritySign_one]
        cases hu : u.1 with
        | inl uu => cases hv : v.1 with
          | inl uv =>
            rw [hu, hv] at huv
            have := H.antip uu.2 uv.2 huv.2
            change dist (H.pt uv.2) (-H.pt uu.2) < 3 * ε / 2
            rw [← dist_neg_neg_pi (H.pt uv.2) (-H.pt uu.2), neg_neg, _root_.dist_comm]
            linarith
          | inr wv =>
            rw [hu, hv] at huv; obtain ⟨r, hr, rfl⟩ := huv
            change dist (-pnet wv.1.2.2) (-H.pt (wv.1.1 r)) < 3 * ε / 2
            rw [dist_neg_neg_pi, _root_.dist_comm]; exact wv.2.2 r hr
        | inr wu => cases hv : v.1 with
          | inl uv =>
            rw [hu, hv] at huv; obtain ⟨r, hr, rfl⟩ := huv
            change dist (H.pt (wu.1.1 r)) (- -pnet wu.1.2.2) < 3 * ε / 2
            rw [neg_neg]; exact wu.2.2 r hr
          | inr _ => rw [hu, hv] at huv; exact huv.elim
      let k := q.support.countP isCapF
      have hk_le : k ≤ R := by
        have hk1 : k ≤ (Finset.univ.filter fun z : F => z ∈ q.support ∧ isCapF z = true).card := by
          have : k = (q.support.filter isCapF).length := (List.countP_eq_length_filter ..)
          rw [this, ← List.toFinset_card_of_nodup (hqp.support_nodup.filter _)]
          refine Finset.card_le_card fun z hz => ?_
          rw [List.mem_toFinset, List.mem_filter] at hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.1, hz.2⟩
        have hk2 : (Finset.univ.filter fun z : F => z ∈ q.support ∧ isCapF z = true).card ≤
            A.ncard := by
          rw [Set.ncard_eq_toFinset_card' A]
          refine Finset.card_le_card_of_injOn Subtype.val (fun z hz => ?_)
            (fun _ _ _ _ h => Subtype.ext h)
          obtain ⟨_, _, hzc⟩ := Finset.mem_filter.mp hz
          simp only [Finset.mem_coe, Set.mem_toFinset]
          have hzF := z.2
          cases h : z.1 with
          | inl _ => simp [isCapF, isCap, h] at hzc
          | inr w => simpa [F, h] using hzF
        exact le_trans hk1 (le_trans hk2 hAcard)
      have hsne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
      have hdr := chain_drift_split (G.induce F) (fun z : F => pt z.1) isCapF hε0 hseg hce
        k q.support hsne hqp.support_nodup (walk_support_chain q) rfl
      have hhd : q.support.head hsne = a := SimpleGraph.Walk.head_support q
      have hgl : q.support.getLast hsne = b := SimpleGraph.Walk.getLast_support q
      have hln : q.support.length - 1 = q.length := by simp [SimpleGraph.Walk.length_support]
      rw [hhd, hgl, hln] at hdr
      have hkR : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast hk_le
      have hbound : (4 * (k : ℝ) + 1) * ε < δ := by
        have h1 : (4 * (k : ℝ) + 1) * ε ≤ (4 * (R : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε0)
        have h2 : (4 * (R : ℝ) + 1) * ε < δ := by
          dsimp [ε]
          have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 10 * ((R : ℝ) + 1))]
          have : (4 * (R : ℝ) + 1) < 10 * ((R : ℝ) + 1) := by linarith
          rw [mul_comm δ]; exact mul_lt_mul_of_pos_right this hδ0
        exact lt_of_le_of_lt h1 h2
      exact lt_trans hdr hbound
    · intro cF
      let hcF_loc : ∀ σ : TNode, (H.G.induce (Floc σ)).Coloring (Fin 2) := fun σ =>
        SimpleGraph.Coloring.mk (fun x => cF ⟨Sum.inl (σ, x.1), x.2⟩)
          fun {x1 x2} hadj => cF.valid (show G.Adj (Sum.inl (σ, x1.1)) (Sum.inl (σ, x2.1))
            from ⟨rfl, hadj⟩)
      choose cX_loc hcX_ext using fun σ : TNode => hext_loc σ (hcF_loc σ)
      let colVal : ∀ (v : VG), v ∈ X → Fin 3
        | Sum.inl u, hv => cX_loc u.1 ⟨u.2, hv⟩
        | Sum.inr w, _ =>
          if hwA : Sum.inr w ∈ A then ⟨(cF ⟨Sum.inr w, hwA⟩).1,
            by have := (cF ⟨Sum.inr w, hwA⟩).2; omega⟩
          else ⟨2, by omega⟩
      refine ⟨SimpleGraph.Coloring.mk (fun v => colVal v.1 v.2) ?_, ?_⟩
      · rintro ⟨v1, hv1⟩ ⟨v2, hv2⟩ hadj
        change G.Adj v1 v2 at hadj
        cases v1 with
        | inl u1 => cases v2 with
          | inl u2 =>
            rcases u1 with ⟨σ1, x1⟩; rcases u2 with ⟨σ2, x2⟩
            obtain ⟨hσ, hxadj⟩ := hadj; dsimp at hσ hxadj; subst hσ
            exact (cX_loc σ1).valid hxadj
          | inr w2 =>
            have hu1U : u1.2 ∈ Uloc u1.1 := hcap_in_U u1.1 u1.2 w2 hv1 hv2 hadj
            have hu1F : u1.2 ∈ Floc u1.1 := hAF_loc u1.1 (Or.inr hu1U)
            have hext1 : (cX_loc u1.1 ⟨u1.2, hv1⟩).1 = (cF ⟨Sum.inl u1, hu1F⟩).1 := by
              rcases u1 with ⟨σ1, x1⟩
              exact hcX_ext σ1 x1 hu1F hv1
            dsimp only [colVal]
            split_ifs with hwA
            · intro hc
              have hcv := congrArg Fin.val hc; dsimp at hcv; rw [hext1] at hcv
              exact cF.valid (show (G.induce F).Adj ⟨Sum.inl u1, hu1F⟩ ⟨Sum.inr w2, hwA⟩
                from hadj) (Fin.ext hcv)
            · intro hc
              have hcv := congrArg Fin.val hc; dsimp at hcv; rw [hext1] at hcv
              have := (cF ⟨Sum.inl u1, hu1F⟩).2; omega
        | inr w1 => cases v2 with
          | inl u2 =>
            have hu2U : u2.2 ∈ Uloc u2.1 := hcap_in_U u2.1 u2.2 w1 hv2 hv1 hadj
            have hu2F : u2.2 ∈ Floc u2.1 := hAF_loc u2.1 (Or.inr hu2U)
            have hext2 : (cX_loc u2.1 ⟨u2.2, hv2⟩).1 = (cF ⟨Sum.inl u2, hu2F⟩).1 := by
              rcases u2 with ⟨σ2, x2⟩
              exact hcX_ext σ2 x2 hu2F hv2
            dsimp only [colVal]
            split_ifs with hwA
            · intro hc
              have hcv := congrArg Fin.val hc; dsimp at hcv; rw [hext2] at hcv
              exact cF.valid (show (G.induce F).Adj ⟨Sum.inr w1, hwA⟩ ⟨Sum.inl u2, hu2F⟩
                from hadj) (Fin.ext hcv)
            · intro hc
              have hcv := congrArg Fin.val hc; dsimp at hcv; rw [hext2] at hcv
              have := (cF ⟨Sum.inl u2, hu2F⟩).2; omega
          | inr _ => exact hadj.elim
      · intro v hvF hvX
        cases v with
        | inl u => exact hcX_ext u.1 u.2 hvF hvX
        | inr w =>
          have hwA : Sum.inr w ∈ A := hvF
          change (if h : Sum.inr w ∈ A then (⟨(cF ⟨Sum.inr w, h⟩).1, _⟩ : Fin 3) else ⟨2, _⟩).1 = _
          rw [dif_pos hwA]
  exact ⟨{
    V := VG
    instFin := inferInstance
    instDec := Classical.decEq _
    G := G
    pt := pt
    pt_mem := hpt_mem
    col_M := hcol_G
    antip := hantip_G
    local_chrom := hloc_G
    path_core := hpath_G
  }⟩

private theorem sphere_tower_exists (M : ℕ) (hM : 2 ≤ M) :
    ∀ (D R : ℕ), max 1 (categoryDim M) ≤ D → 1 ≤ R → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      Nonempty (SphereTower M D R δ) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
  induction k with
  | zero => intro D R hD _ δ hδ0 _; exact sphere_tower_base D R (le_trans (le_max_left ..) hD) hδ0
  | succ k ih => exact sphere_tower_step (k + 2) (by omega) (ih (by omega))

/- ### Section 4: Unconditional disproof of Erdos Problem 640 and Gyarfas's conjecture -/

private theorem walk_isCycle_to_path_support {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hc : p.IsCycle) :
    ∃ (u : V) (q : G.Walk u v), q.IsPath ∧ {x : V | x ∈ q.support} = {x : V | x ∈ p.support} := by
  cases p with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ u _ hvu q =>
    obtain ⟨hqp, _⟩ := (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hc
    refine ⟨u, q, hqp, ?_⟩
    ext x
    change x ∈ q.support ↔ x ∈ (SimpleGraph.Walk.cons hvu q).support
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun hx => hx ▸ SimpleGraph.Walk.end_mem_support q) id⟩

private theorem colorable_of_components {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : ∀ c : G.ConnectedComponent, (G.induce c.supp).Colorable k) :
    G.Colorable k := by
  have h' : ∀ c : G.ConnectedComponent, ∃ col : (G.induce c.supp).Coloring (Fin k), True :=
    fun c => let ⟨col⟩ := h c; ⟨col, trivial⟩
  choose fc _ using h'
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => fc (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
  intro u v huv
  have hcc : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.eq.mpr ⟨huv.toWalk⟩
  have hval : ∀ (c1 c2 : G.ConnectedComponent) (h12 : c1 = c2) (hv1 : v ∈ c1.supp)
      (hv2 : v ∈ c2.supp), fc c2 ⟨v, hv2⟩ = fc c1 ⟨v, hv1⟩ := by
    rintro c1 _ rfl _ _; rfl
  rw [hval _ _ hcc hcc.symm rfl]
  exact (fc (G.connectedComponentMk u)).valid
    (show (G.induce (G.connectedComponentMk u).supp).Adj ⟨u, rfl⟩ ⟨v, hcc.symm⟩ from huv)

private theorem exists_component_not_colorable {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : ¬ G.Colorable k) :
    ∃ c : G.ConnectedComponent, ¬ (G.induce c.supp).Colorable k := by
  by_contra hall
  exact h (colorable_of_components G k fun c => by_contra fun hc => hall ⟨c, hc⟩)

private theorem connected_induce_component {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected := by
  obtain ⟨v0, hv0⟩ := c.exists_rep
  refine { preconnected := ?_, nonempty := ⟨⟨v0, hv0⟩⟩ }
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hreach : G.Reachable u v :=
    SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨p⟩ := hreach
  have hmem : ∀ x ∈ p.support, x ∈ c.supp := by
    intro x hx
    classical
    have hux : G.Reachable u x := ⟨p.takeUntil x hx⟩
    exact (SimpleGraph.ConnectedComponent.eq.mpr hux).symm.trans hu
  have hlift : ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ c.supp) (hb : b ∈ c.supp),
      (∀ x ∈ w.support, x ∈ c.supp) → (G.induce c.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b w; induction w with
    | @nil u => intro ha _ _; exact SimpleGraph.Reachable.refl (⟨u, ha⟩ : c.supp)
    | @cons x y z hxy r ihr =>
      intro hx hz hm
      have hy : y ∈ c.supp := hm y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r))
      have h1 : (G.induce c.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact ⟨SimpleGraph.Walk.cons h1
        (ihr hy hz fun a ha => hm a (List.mem_cons_of_mem _ ha)).some⟩
  exact hlift p hu hv hmem

private theorem chromaticNumber_eq_of_colorable_not_pred {V : Type*} (G : SimpleGraph V)
    {N : ℕ} (hN : 1 ≤ N) (hcol : G.Colorable N) (hncol : ¬ G.Colorable (N - 1)) :
    G.chromaticNumber = (N : ℕ∞) := by
  apply le_antisymm hcol.chromaticNumber_le
  by_contra hlt
  have hlt' : G.chromaticNumber < (N : ℕ∞) := not_le.mp hlt
  have hle : G.chromaticNumber ≤ ((N - 1 : ℕ) : ℕ∞) := by
    cases h : G.chromaticNumber with
    | top => rw [h] at hlt'; exact absurd hlt' (not_lt_of_ge le_top)
    | coe m =>
      rw [h] at hlt'
      have hm : m < N := by exact_mod_cast hlt'
      exact_mod_cast (show m ≤ N - 1 by omega)
  exact hncol ((SimpleGraph.chromaticNumber_le_iff_colorable (n := N - 1)).mp hle)

private theorem odd_cycle_not_two_colorable {V : Type*} (G : SimpleGraph V) {v : V}
    {p : G.Walk v v} (_hc : p.IsCycle) (hodd : Odd p.length) :
    (3 : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber := by
  by_contra hlt
  have hle : (G.induce {x | x ∈ p.support}).chromaticNumber ≤ (2 : ℕ∞) := by
    cases h : (G.induce {x | x ∈ p.support}).chromaticNumber with
    | top => exact absurd (h ▸ le_top) hlt
    | coe m =>
      have : m < 3 := by rw [h] at hlt; exact_mod_cast not_le.mp hlt
      exact_mod_cast (show m ≤ 2 by omega)
  obtain ⟨col⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 2)).mp hle
  have hpar : ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ p.support) (hb : b ∈ p.support),
      (∀ x ∈ w.support, x ∈ p.support) →
      ((col ⟨a, ha⟩ = col ⟨b, hb⟩) ↔ Even w.length) := by
    intro a b w; induction w with
    | nil => intro ha _ _; simp
    | @cons x y z hxy r ihr =>
      intro hx hz hm
      have hy : y ∈ p.support := hm y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support
        r))
      have hne : col ⟨x, hx⟩ ≠ col ⟨y, hy⟩ :=
        col.valid (show (G.induce {w | w ∈ p.support}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      have hih := ihr hy hz fun u hu => hm u (List.mem_cons_of_mem _ hu)
      have hfin2 : col ⟨x, hx⟩ = col ⟨z, hz⟩ ↔ col ⟨y, hy⟩ ≠ col ⟨z, hz⟩ := by
        have h1 := (col ⟨x, hx⟩).2; have h2 := (col ⟨y, hy⟩).2; have h3 := (col ⟨z, hz⟩).2
        simp only [Fin.ext_iff] at hne ⊢; omega
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, hfin2, ← hih]
  have hv : v ∈ p.support := SimpleGraph.Walk.start_mem_support p
  have hev : Even p.length := (hpar p hv hv fun _ hx => hx).mp rfl
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Every finite simple graph of chromatic number at least `3` has an odd cycle whose vertices
induce a subgraph of chromatic number at least `3` (the positive `k = 3` case of Erdos Problem
640). -/
theorem erdos_640_at_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : (3 : ℕ∞) ≤ G.chromaticNumber) : HasHighChromaticOddCycle G 3 := by
  have hn2 : ¬ G.Colorable 2 := fun hc =>
    not_lt.mpr hG (lt_of_le_of_lt hc.chromaticNumber_le (by norm_num))
  have hex : ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ Odd p.length := by
    by_contra hno
    exact hn2 (colorable_two_of_no_odd_cycle G fun v p hc ho => hno ⟨v, p, hc, ho⟩)
  obtain ⟨v, p, hc, ho⟩ := hex
  exact ⟨v, p, hc, ho, odd_cycle_not_two_colorable G hc ho⟩

/-- Sharpness of the threshold `N = 3` at `k = 3`: the complete graph `K_2` has chromatic number
`2` and no high-chromatic odd cycle. -/
theorem erdos_640_three_threshold_sharp :
    (⊤ : SimpleGraph (Fin 2)).chromaticNumber = 2 ∧
      ¬ HasHighChromaticOddCycle (⊤ : SimpleGraph (Fin 2)) 3 := by
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · exact (SimpleGraph.colorable_of_fintype (⊤ : SimpleGraph (Fin 2))).chromaticNumber_le
    · have hn1 : ¬ (⊤ : SimpleGraph (Fin 2)).Colorable 1 := by
        rintro ⟨c⟩
        exact c.valid (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by simp)
          (Subsingleton.elim (c 0) (c 1))
      by_contra hlt
      have hle : (⊤ : SimpleGraph (Fin 2)).chromaticNumber ≤ (1 : ℕ∞) := by
        cases h : (⊤ : SimpleGraph (Fin 2)).chromaticNumber with
        | top => exact absurd (h ▸ le_top) hlt
        | coe m =>
          have : m < 2 := by rw [h] at hlt; exact_mod_cast not_le.mp hlt
          exact_mod_cast (show m ≤ 1 by omega)
      exact hn1 ((SimpleGraph.chromaticNumber_le_iff_colorable (n := 1)).mp hle)
  · rintro ⟨v, p, hc, _, _⟩
    have h3 : 3 ≤ p.length := hc.three_le_length
    have hnd : p.support.tail.Nodup := hc.support_nodup
    have hcard := hnd.length_le_card
    simp [SimpleGraph.Walk.length_support] at hcard
    omega

private theorem transport_iso_props {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (G.Connected → H.Connected) ∧
    (∀ k, G.Colorable k ↔ H.Colorable k) ∧
    (∀ g, HasOddGirthGt G g → HasOddGirthGt H g) ∧
    (∀ t r, HasBoundedMultiPathChromatic G t r → HasBoundedMultiPathChromatic H t r) := by
  refine ⟨fun hc => ?_, fun k => ?_, fun g hg => ?_,
    fun t r hm => ?_⟩
  · obtain ⟨v0⟩ := hc.nonempty
    refine { preconnected := fun a b => ?_, nonempty := ⟨e v0⟩ }
    obtain ⟨p⟩ := hc.preconnected (e.symm a) (e.symm b)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
  · exact ⟨fun ⟨c⟩ => ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ => ⟨c.comp e.toHom⟩⟩
  · intro v p hc ho
    let q : G.Walk (e.symm v) (e.symm v) := p.map e.symm.toHom
    have hqc : q.IsCycle := hc.map e.symm.injective
    have hql : q.length = p.length := SimpleGraph.Walk.length_map ..
    rw [← hql]; exact hg (e.symm v) q hqc (hql ▸ ho)
  · intro X ⟨m, hmt, a, b, p, hpp, hX⟩
    let X' : Set V := {x : V | e x ∈ X}
    have hpu' : IsPathUnion G t X' := by
      refine ⟨m, hmt, fun i => e.symm (a i), fun i => e.symm (b i),
        fun i => (p i).map e.symm.toHom,
        fun i => (hpp i).map e.symm.injective, ?_⟩
      ext x; dsimp only [X']
      simp only [hX, SimpleGraph.Walk.support_map, List.mem_map]
      refine ⟨fun ⟨i, hxi⟩ => ⟨i, e x, hxi, e.symm_apply_apply x⟩,
        fun ⟨i, y, hy, hyx⟩ => ⟨i, by
          have : e x = y := by rw [← hyx]; exact e.apply_symm_apply y
          rwa [this]⟩⟩
    obtain ⟨c'⟩ := hm X' hpu'
    exact ⟨SimpleGraph.Coloring.mk (fun x => c' ⟨e.symm x.1, by simp [X', x.2]⟩)
      fun {x1 x2} hadj => c'.valid ((e.symm.map_rel_iff).mpr hadj)⟩

/-- Main constructive theorem: for every target chromatic number `N ≥ 3`, every path-union
multiplicity `t ≥ 1`, and every odd-girth threshold `g ≥ 3`, there exists a finite connected
simple graph `G` on `Fin n` with `χ(G) = N`, odd girth strictly greater than `g` (in particular
triangle-free), every union of at most `t` simple paths `3`-colorable, every individual simple
path `3`-colorable, every simple cycle (odd or even) inducing a subgraph of chromatic number at
most `3`, and an odd cycle achieving induced chromatic number `3`. -/
theorem exists_connected_high_chromatic_oddGirth_multiPath_three_colorable
    (N t g : ℕ) (hN : 3 ≤ N) (ht : 1 ≤ t) (hg : 3 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧
      G.chromaticNumber = (N : ℕ∞) ∧
      HasOddGirthGt G g ∧
      G.CliqueFree 3 ∧
      HasBoundedMultiPathChromatic G t 3 ∧
      HasBoundedPathChromatic G 3 ∧
      (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle →
        (G.induce {x | x ∈ p.support}).chromaticNumber ≤ 3) ∧
      HasHighChromaticOddCycle G 3 := by
  let D : ℕ := categoryDim N
  have hD1 : 1 ≤ D := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    have hrec : categoryDim (k + 3) =
        (k + 2) * categoryDim (k + 2) + (k + 2) * (k + 1) / 2 := rfl
    have hpos : 1 ≤ (k + 2) * (k + 1) / 2 := Nat.div_pos (by
      exact le_trans (show 2 ≤ 2 * 1 by omega) (Nat.mul_le_mul (by omega) (by omega))) (by omega)
    omega
  let δ : ℝ := 1 / ((g : ℝ) + 1)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one (by positivity)]
    have : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  obtain ⟨T⟩ := sphere_tower_exists N (by omega) D t (max_le hD1 le_rfl) ht hδ0 hδ1
  let _ : Fintype T.V := T.instFin
  let _ : DecidableEq T.V := T.instDec
  have hT_ncol : ¬ T.G.Colorable (N - 1) := by
    intro hc
    refine T.local_chrom (linfSphere D) Set.Subset.rfl (linfSphere_isCompact D)
      (fun _ hy => linfSphere_neg hy) (not_hasSymmCatLe_sphere D hD1) ?_
    obtain ⟨col⟩ := hc
    exact ⟨SimpleGraph.Coloring.mk (fun v => col v.1) fun hadj => col.valid hadj⟩
  obtain ⟨comp, hcomp_ncol⟩ := exists_component_not_colorable T.G (N - 1) hT_ncol
  let G0 := T.G.induce comp.supp
  have _ : DecidablePred (· ∈ comp.supp) := fun _ => Classical.propDecidable _
  have _ : Fintype comp.supp := Subtype.fintype _
  have hG0_conn : G0.Connected := connected_induce_component T.G comp
  have hG0_col : G0.Colorable N := by
    obtain ⟨col⟩ := T.col_M
    exact ⟨SimpleGraph.Coloring.mk (fun v => col v.1) fun hadj => col.valid hadj⟩
  have hG0_og : HasOddGirthGt G0 g := by
    intro v p hpc hpo
    let q : T.G.Walk v.1 v.1 := p.map (SimpleGraph.Embedding.induce comp.supp).toHom
    have hql : q.length = p.length := SimpleGraph.Walk.length_map ..
    have hgt := odd_walk_length_gt T.G T.pt T.pt_mem hδ0 T.antip v.1 q (hql ▸ hpo)
    rw [hql] at hgt; dsimp [δ] at hgt
    have hgp : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hglt : (g : ℝ) < (p.length : ℝ) := by
      have hgt'' : (2 : ℝ) < (p.length : ℝ) / ((g : ℝ) + 1) := by
        rwa [← mul_div_assoc, mul_one] at hgt
      have := (lt_div_iff₀ hgp).mp hgt''; linarith
    exact_mod_cast hglt
  have hG0_mp : HasBoundedMultiPathChromatic G0 t 3 := by
    intro X ⟨m, hmt, a, b, p, hpp, hX⟩
    let X' : Set T.V := Subtype.val '' X
    have hpu' : IsPathUnion T.G t X' := by
      refine ⟨m, hmt, fun i => (a i).1, fun i => (b i).1,
        fun i => (p i).map (SimpleGraph.Embedding.induce comp.supp).toHom,
        fun i => (hpp i).map Subtype.val_injective, ?_⟩
      ext z; simp only [X', hX, Set.mem_image]
      refine ⟨fun ⟨u, ⟨i, hu⟩, huz⟩ => ⟨i, ?_⟩, fun ⟨i, hz⟩ => ?_⟩
      · change z ∈ ((p i).map (SimpleGraph.Embedding.induce comp.supp).toHom).support
        rw [SimpleGraph.Walk.support_map, List.mem_map]; exact ⟨u, hu, huz⟩
      · change z ∈ ((p i).map (SimpleGraph.Embedding.induce comp.supp).toHom).support at hz
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨u, hu, huz⟩ := hz; exact ⟨u, ⟨i, hu⟩, huz⟩
    obtain ⟨F, _, _, hdrift, hext⟩ :=
      T.path_core X' ∅ hpu' (Set.empty_subset _) (by simp)
    obtain ⟨cF⟩ := bipartite_of_low_path_drift T.G T.pt T.pt_mem hδ1 T.antip F hdrift
    obtain ⟨cX, _⟩ := hext cF
    exact ⟨SimpleGraph.Coloring.mk
      (fun u => cX ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩) fun hadj => cX.valid hadj⟩
  let n : ℕ := Fintype.card comp.supp
  let ev : comp.supp ≃ Fin n := Fintype.equivFin comp.supp
  let G : SimpleGraph (Fin n) := G0.map ev.toEmbedding
  have hiso : G0 ≃g G := SimpleGraph.Iso.map ev G0
  obtain ⟨ht_conn, ht_col, ht_og, ht_mp⟩ := transport_iso_props hiso
  have hG_conn : G.Connected := ht_conn hG0_conn
  have hG_col : G.Colorable N := (ht_col N).mp hG0_col
  have hG_ncol : ¬ G.Colorable (N - 1) := mt (ht_col (N - 1)).mpr hcomp_ncol
  have hG_chr : G.chromaticNumber = (N : ℕ∞) :=
    chromaticNumber_eq_of_colorable_not_pred G (by omega) hG_col hG_ncol
  have hG_og : HasOddGirthGt G g := ht_og g hG0_og
  have hG_cf3 : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.2
    have hadj_xy : G.Adj x y := hs.1 (by simp) (by simp) hxy
    have hadj_yz : G.Adj y z := hs.1 (by simp) (by simp) hyz
    have hadj_zx : G.Adj z x := hs.1 (by simp) (by simp) hxz.symm
    let p : G.Walk x x := SimpleGraph.Walk.cons hadj_xy
      (SimpleGraph.Walk.cons hadj_yz (SimpleGraph.Walk.cons hadj_zx SimpleGraph.Walk.nil))
    have hpc : p.IsCycle := by
      refine (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr ⟨?_, ?_⟩
      · refine SimpleGraph.Walk.IsPath.mk' ?_
        simp [List.nodup_cons, hyz, hxz.symm, hxy.symm]
      · intro hmem
        rcases List.mem_cons.mp hmem with h1 | h1
        · rcases Sym2.eq_iff.mp h1 with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact hxy e1
          · exact hxz e1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · rcases Sym2.eq_iff.mp h2 with ⟨e1, _⟩ | ⟨_, e2⟩
            · exact hxz e1
            · exact hyz e2
          · cases h2
    have hlt := hG_og x p hpc ⟨1, rfl⟩
    change g < 3 at hlt; omega
  have hG_mp : HasBoundedMultiPathChromatic G t 3 := ht_mp t 3 hG0_mp
  have hG_bp : HasBoundedPathChromatic G 3 := by
    intro u v p hp
    exact hG_mp {x | x ∈ p.support}
      ⟨1, ht, fun _ => u, fun _ => v, fun _ => p, fun _ => hp, by ext x; simp⟩
  have hG_cyc : ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle →
      (G.induce {x | x ∈ p.support}).chromaticNumber ≤ 3 := by
    intro v p hpc
    obtain ⟨u, q, hqp, hsup⟩ := walk_isCycle_to_path_support hpc
    rw [← hsup]
    exact (hG_bp u v q hqp).chromaticNumber_le
  have hG_odd3 : HasHighChromaticOddCycle G 3 :=
    erdos_640_at_three n G (by rw [hG_chr]; exact_mod_cast hN)
  exact ⟨n, G, hG_conn, hG_chr, hG_og, hG_cf3, hG_mp, hG_bp, hG_cyc, hG_odd3⟩

/-- Disproof of Gyarfas's 1997 Path-Colour Conjecture (Conjecture 2; Gyarfas 2023, Question 1.6;
Cameron-Clow 2025, Conjecture 1.1), even for connected finite graphs of odd girth strictly
greater than any prescribed `g ≥ 3`: no constant `N` bounds the chromatic number of graphs in
which every simple path induces a `3`-colorable subgraph. -/
theorem not_gyarfas_path_colour_conjecture (g : ℕ) (hg : 3 ≤ g) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      G.Connected → HasOddGirthGt G g → HasBoundedPathChromatic G 3 →
        G.chromaticNumber ≤ (N : ℕ∞) := by
  rintro ⟨N, hN⟩
  let M : ℕ := max 3 (N + 1)
  obtain ⟨n, G, hconn, hchr, hog, _, _, hbp, _, _⟩ :=
    exists_connected_high_chromatic_oddGirth_multiPath_three_colorable M 1 g (le_max_left ..)
      le_rfl hg
  have hle := hN n G hconn hog hbp
  rw [hchr] at hle
  have : M ≤ N := by exact_mod_cast hle
  omega

/-- Affirmative resolution of Cameron-Clow Conjecture 7.6 (2025) in strong fixed-`r(G) = 3` and
arbitrary-odd-girth form: for every real constant `c` and every `g ≥ 3`, there exists a finite
connected simple graph `G` with odd girth `> g`, every simple path `3`-colorable, and
`χ(G) > 3 * c`. -/
theorem cameron_clow_unbounded_ratio (c : ℝ) (g : ℕ) (hg : 3 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ HasOddGirthGt G g ∧ HasBoundedPathChromatic G 3 ∧
        3 * c < (G.chromaticNumber.toNat : ℝ) := by
  let N : ℕ := max 3 (⌈3 * c⌉₊ + 1)
  obtain ⟨n, G, hconn, hchr, hog, _, _, hbp, _, _⟩ :=
    exists_connected_high_chromatic_oddGirth_multiPath_three_colorable N 1 g (le_max_left ..)
      le_rfl hg
  refine ⟨n, G, hconn, hog, hbp, ?_⟩
  rw [hchr, ENat.toNat_natCast]
  have h1 : 3 * c ≤ (⌈3 * c⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈3 * c⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (le_max_right 3 (⌈3 * c⌉₊ + 1))
  linarith

/-- Erdos Problem 640 fails for every integer `k ≥ 4`: for any `N : ℕ`, there exists a finite
simple graph `G` on `Fin n` with `χ(G) ≥ N` and no odd cycle whose vertices induce a subgraph of
chromatic number at least `k`. -/
theorem erdos_640_false_of_four_le (k : ℕ) (hk : 4 ≤ k) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → HasHighChromaticOddCycle G k := by
  rintro ⟨N, hN⟩
  let M : ℕ := max 3 N
  obtain ⟨n, G, _, hchr, _, _, _, _, hcyc, _⟩ :=
    exists_connected_high_chromatic_oddGirth_multiPath_three_colorable M 1 3 (le_max_left ..)
      le_rfl le_rfl
  have hge : (N : ℕ∞) ≤ G.chromaticNumber := by
    rw [hchr]; exact_mod_cast (le_max_right 3 N)
  obtain ⟨v, p, hpc, _, hkle⟩ := hN n G hge
  have hle3 : (k : ℕ∞) ≤ (3 : ℕ∞) := le_trans hkle (hcyc v p hpc)
  have : k ≤ 3 := by exact_mod_cast hle3
  omega

/-- Unconditional disproof of `Erdos640.erdos_640` (Erdos Problem 640, posed by Paul Erdos and
Andras Hajnal in 1997). -/
theorem not_erdos_640 :
    ¬ (∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → HasHighChromaticOddCycle G k) := by
  intro h
  exact erdos_640_false_of_four_le 4 le_rfl (h 4 (by omega))

/-- Complete dichotomy for Erdos Problem 640 across all integers `k ≥ 3`: a chromatic threshold
`N` forcing an odd cycle of induced chromatic number at least `k` exists if and only if `k = 3`. -/
theorem erdos_640_iff_eq_three (k : ℕ) (hk : 3 ≤ k) :
    (∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → HasHighChromaticOddCycle G k) ↔ k = 3 := by
  refine ⟨fun h => ?_, fun h => h ▸ ⟨3, erdos_640_at_three⟩⟩
  by_contra hne
  exact erdos_640_false_of_four_le k (by omega) h

/- ### Section 5: Pointwise path reduction, finite-order logarithmic bound, and positive regimes -/

private theorem colorable_add_of_union {V : Type*} (G : SimpleGraph V) (S T : Set V) (a b : ℕ)
    (hcov : ∀ v : V, v ∈ S ∨ v ∈ T)
    (hS : (G.induce S).Colorable a) (hT : (G.induce T).Colorable b) :
    G.Colorable (a + b) := by
  classical
  obtain ⟨cS⟩ := hS; obtain ⟨cT⟩ := hT
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v ∈ S then Fin.castAdd b (cS ⟨v, hv⟩)
      else Fin.natAdd a (cT ⟨v, (hcov v).resolve_left hv⟩)) ?_⟩
  intro u v huv
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [dif_pos hu, dif_pos hv]
    exact fun hc => cS.valid (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      (Fin.ext (by simpa using congrArg Fin.val hc))
  · simp only [dif_pos hu, dif_neg hv]
    intro hc; have := congrArg Fin.val hc; simp at this; omega
  · simp only [dif_neg hu, dif_pos hv]
    intro hc; have := congrArg Fin.val hc; simp at this; omega
  · simp only [dif_neg hu, dif_neg hv]
    exact fun hc => cT.valid (show (G.induce T).Adj ⟨u, (hcov u).resolve_left hu⟩
      ⟨v, (hcov v).resolve_left hv⟩ from huv) (Fin.ext (by simpa using congrArg Fin.val hc))

private theorem colorable_of_disjoint_blocks {V ι : Type*} (G : SimpleGraph V) (B : ι → Set V)
    (k : ℕ) (hcov : ∀ v : V, ∃ i : ι, v ∈ B i)
    (hno_cross : ∀ u v i j, G.Adj u v → u ∈ B i → v ∈ B j → i = j)
    (hcol : ∀ i : ι, (G.induce (B i)).Colorable k) :
    G.Colorable k := by
  choose idx hidx using hcov
  have hcol' : ∀ b : ι, ∃ col : (G.induce (B b)).Coloring (Fin k), True :=
    fun b => let ⟨col⟩ := hcol b; ⟨col, trivial⟩
  choose cb _ using hcol'
  refine ⟨SimpleGraph.Coloring.mk (fun v => cb (idx v) ⟨v, hidx v⟩) ?_⟩
  intro u v huv
  have heq : idx u = idx v := hno_cross u v (idx u) (idx v) huv (hidx u) (hidx v)
  have hval : ∀ (i1 i2 : ι), i1 = i2 → ∀ (h1 : v ∈ B i1) (h2 : v ∈ B i2),
      cb i2 ⟨v, h2⟩ = cb i1 ⟨v, h1⟩ := by
    rintro i1 _ rfl _ _; rfl
  rw [hval _ _ heq (heq.symm ▸ hidx v) (hidx v)]
  exact (cb (idx u)).valid
    (show (G.induce (B (idx u))).Adj ⟨u, hidx u⟩ ⟨v, heq.symm ▸ hidx v⟩ from huv)

private theorem dist_adj_le_succ {V : Type*} {G : SimpleGraph V} (r : V) {u v : V}
    (hru : G.Reachable r u) (huv : G.Adj u v) : G.dist r v ≤ G.dist r u + 1 := by
  obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (p.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil))
  simpa [hp] using this

/-- Pointwise parity-lossless reduction from high-chromatic odd cycles to high-chromatic paths:
for any `k ≥ 3` and `m ≥ 3`, if a finite simple graph `G` has `χ(G) ≥ 2 * m + 1` and every
induced subgraph of `G` with chromatic number at least `m` admits a simple path of induced
chromatic number at least `k`, then `G` has an odd cycle of induced chromatic number at least
`k`. -/
theorem highChromaticOddCycle_of_hereditary_path_threshold {n : ℕ} (G : SimpleGraph (Fin n))
    (k m : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m)
    (hpath : ∀ S : Set (Fin n), (m : ℕ∞) ≤ (G.induce S).chromaticNumber →
      ∃ (a b : S) (p : (G.induce S).Walk a b), p.IsPath ∧
        (k : ℕ∞) ≤ ((G.induce S).induce {x | x ∈ p.support}).chromaticNumber)
    (hG : ((2 * m + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    HasHighChromaticOddCycle G k := by
  have hncol : ¬ G.Colorable (2 * m) := fun hc =>
    not_lt.mpr hG (lt_of_le_of_lt hc.chromaticNumber_le
      (by exact_mod_cast Nat.lt_succ_self (2 * m)))
  obtain ⟨comp, hcomp_nc⟩ := exists_component_not_colorable G (2 * m) hncol
  let H := G.induce comp.supp
  obtain ⟨v0_raw, hv0_raw⟩ := comp.exists_rep
  let v0 : comp.supp := ⟨v0_raw, hv0_raw⟩
  have hH_conn : H.Connected := connected_induce_component G comp
  let layer : ℕ → Set comp.supp := fun d => {u | H.dist v0 u = d}
  have hlayer_adj : ∀ (u w : comp.supp), H.Adj u w →
      H.dist v0 u ≤ H.dist v0 w + 1 ∧ H.dist v0 w ≤ H.dist v0 u + 1 := fun u w huw =>
    ⟨dist_adj_le_succ v0 (hH_conn.preconnected v0 w) huw.symm,
      dist_adj_le_succ v0 (hH_conn.preconnected v0 u) huw⟩
  have hex_layer : ∃ d : ℕ, ¬ (H.induce (layer d)).Colorable m := by
    by_contra hall
    have hall' : ∀ d : ℕ, (H.induce (layer d)).Colorable m :=
      fun d => by_contra fun hc => hall ⟨d, hc⟩
    let Sev : Set comp.supp := {u | Even (H.dist v0 u)}
    let Sod : Set comp.supp := {u | ¬ Even (H.dist v0 u)}
    have hev_col : (H.induce Sev).Colorable m := by
      refine colorable_of_disjoint_blocks (H.induce Sev)
        (fun d : ℕ => {u : Sev | H.dist v0 u.1 = 2 * d}) m
        (fun u => let ⟨d, hd⟩ := u.2; ⟨d, by dsimp; omega⟩)
        (fun u w i j huw hi hj => ?_)
        (fun d => ?_)
      · have ⟨h1, h2⟩ := hlayer_adj u.1 w.1 huw
        dsimp at hi hj; omega
      · obtain ⟨cd⟩ := hall' (2 * d)
        exact ⟨SimpleGraph.Coloring.mk (fun u => cd ⟨u.1.1, u.2⟩) fun hadj => cd.valid hadj⟩
    have hod_col : (H.induce Sod).Colorable m := by
      refine colorable_of_disjoint_blocks (H.induce Sod)
        (fun d : ℕ => {u : Sod | H.dist v0 u.1 = 2 * d + 1}) m
        (fun u => let ⟨d, hd⟩ := Nat.not_even_iff_odd.mp u.2; ⟨d, hd⟩)
        (fun u w i j huw hi hj => ?_)
        (fun d => ?_)
      · have ⟨h1, h2⟩ := hlayer_adj u.1 w.1 huw
        dsimp at hi hj; omega
      · obtain ⟨cd⟩ := hall' (2 * d + 1)
        exact ⟨SimpleGraph.Coloring.mk (fun u => cd ⟨u.1.1, u.2⟩) fun hadj => cd.valid hadj⟩
    have h2m : H.Colorable (m + m) :=
      colorable_add_of_union H Sev Sod m m (fun u => em (Even (H.dist v0 u))) hev_col hod_col
    exact hcomp_nc (by rwa [show 2 * m = m + m by omega])
  obtain ⟨d, hd_nc⟩ := hex_layer
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    refine hd_nc ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, by omega⟩) ?_⟩
    intro u w huw
    have hu0 : H.dist v0 u.1 = 0 := u.2
    have hw0 : H.dist v0 w.1 = 0 := w.2
    have hu : u.1 = v0 := ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hu0).resolve_right
      fun hnr => hnr (hH_conn.preconnected v0 u.1)).symm
    have hw : w.1 = v0 := ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hw0).resolve_right
      fun hnr => hnr (hH_conn.preconnected v0 w.1)).symm
    have huw' : H.Adj u.1 w.1 := huw
    rw [hu, hw] at huw'
    exact fun _ => H.loopless.irrefl v0 huw'
  let Ld : Set (Fin n) := {x : Fin n | ∃ hx : x ∈ comp.supp, H.dist v0 ⟨x, hx⟩ = d}
  have _ : DecidablePred (· ∈ Ld) := fun _ => Classical.propDecidable _
  let Lfin : Finset (Fin n) := Finset.univ.filter (· ∈ Ld)
  have hex_maxI : ∃ I : Finset (Fin n), I ⊆ Lfin ∧
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      ∀ z ∈ Lfin, z ∉ I → ∃ y ∈ I, G.Adj z y := by
    let indep : Finset (Fin n) → Prop := fun I => I ⊆ Lfin ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
    have _ : DecidablePred indep := fun _ => Classical.propDecidable _
    let fam : Finset (Finset (Fin n)) := Lfin.powerset.filter indep
    have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
      Finset.empty_subset _, by simp⟩⟩
    obtain ⟨I, hIfam, hmax⟩ := fam.exists_max_image Finset.card hne
    obtain ⟨_, hIsub, hIind⟩ := Finset.mem_filter.mp hIfam
    refine ⟨I, hIsub, hIind, fun z hz hzn => ?_⟩
    by_contra hno
    have hins : insert z I ∈ fam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hz,
        hIsub⟩),
        Finset.insert_subset_iff.mpr ⟨hz, hIsub⟩, fun x hx y hy hxy => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact hno ⟨y, hy', hxy⟩
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hno ⟨x, hx', hxy.symm⟩
        · exact hIind x hx' y hy' hxy
    have hle := hmax (insert z I) hins
    rw [Finset.card_insert_of_notMem hzn] at hle; omega
  obtain ⟨I, hIsub, hIind, hImax⟩ := hex_maxI
  let S : Set (Fin n) := {x ∈ Ld | x ∉ I}
  have hS_chr : (m : ℕ∞) ≤ (G.induce S).chromaticNumber := by
    by_contra hlt
    have hle : (G.induce S).chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := by
      cases h : (G.induce S).chromaticNumber with
      | top => exact absurd (h ▸ le_top) hlt
      | coe c =>
        have : c < m := by rw [h] at hlt; exact_mod_cast not_le.mp hlt
        exact_mod_cast (show c ≤ m - 1 by omega)
    have hScol : (G.induce S).Colorable (m - 1) :=
      (SimpleGraph.chromaticNumber_le_iff_colorable (n := m - 1)).mp hle
    have hIcol : (G.induce (I : Set (Fin n))).Colorable 1 :=
      ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {a b} hab => absurd hab (hIind a.1 a.2 b.1 b.2)⟩
    have hLdcol : (G.induce Ld).Colorable (m - 1 + 1) := by
      refine colorable_add_of_union (G.induce Ld) {u : Ld | u.1 ∉ I} {u : Ld | u.1 ∈ I} (m - 1) 1
        (fun u => (em (u.1 ∈ I)).symm) ?_ ?_
      · obtain ⟨cS⟩ := hScol
        exact ⟨SimpleGraph.Coloring.mk (fun u => cS ⟨u.1.1, u.1.2, u.2⟩) fun hadj => cS.valid hadj⟩
      · obtain ⟨cI⟩ := hIcol
        exact ⟨SimpleGraph.Coloring.mk (fun u => cI ⟨u.1.1, u.2⟩) fun hadj => cI.valid hadj⟩
    rw [show m - 1 + 1 = m by omega] at hLdcol
    obtain ⟨cL⟩ := hLdcol
    exact hd_nc ⟨SimpleGraph.Coloring.mk (fun u => cL ⟨u.1.1, u.1.2, u.2⟩)
      fun hadj => cL.valid hadj⟩
  obtain ⟨a, b, p, hpp, hpchr⟩ := hpath S hS_chr
  have hp_len2 : 2 ≤ p.length := by
    by_contra hlt
    classical
    have hcard : Fintype.card {x : S | x ∈ p.support} ≤ 2 := by
      have h1 : Fintype.card {x : S | x ∈ p.support} = p.support.toFinset.card := by
        convert Fintype.card_coe p.support.toFinset using 1
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
      rw [h1, List.toFinset_card_of_nodup hpp.support_nodup, SimpleGraph.Walk.length_support]
      omega
    have hcol2 : ((G.induce S).induce {x | x ∈ p.support}).Colorable 2 :=
      SimpleGraph.Colorable.mono hcard
        (((G.induce S).induce {x | x ∈ p.support}).colorable_of_fintype)
    have := le_trans hpchr hcol2.chromaticNumber_le
    have : k ≤ 2 := by exact_mod_cast this
    omega
  have hex_odd_path : ∃ (u w : comp.supp) (q : H.Walk u w),
      q.IsPath ∧ Odd q.length ∧ (∀ z ∈ q.support, H.dist v0 z = d) ∧
      (∀ x ∈ p.support, x.1 ∈ q.support.map Subtype.val) := by
    let toC : S → comp.supp := fun x => ⟨x.1, x.2.1.1⟩
    have htoC_inj : Function.Injective toC := fun x1 x2 h =>
      Subtype.ext (congrArg (fun z : comp.supp => z.1) h)
    let q0 : H.Walk (toC a) (toC b) := p.map
      { toFun := toC, map_rel' := fun h => h }
    have hq0p : q0.IsPath := hpp.map htoC_inj
    have hq0l : q0.length = p.length := SimpleGraph.Walk.length_map ..
    have hq0d : ∀ z ∈ q0.support, H.dist v0 z = d := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨x, _, rfl⟩ := hz; exact x.2.1.2
    have hq0m : ∀ x ∈ p.support, x.1 ∈ q0.support.map Subtype.val := by
      intro x hx; rw [SimpleGraph.Walk.support_map, List.map_map]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    rcases Nat.even_or_odd p.length with hev | hod
    · have hbL : b.1 ∈ Lfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2.1⟩
      obtain ⟨y, hyI, hby⟩ := hImax b.1 hbL b.2.2
      have hyLd : y ∈ Ld := (Finset.mem_filter.mp (hIsub hyI)).2
      let yc : comp.supp := ⟨y, hyLd.1⟩
      have hyc_not : yc ∉ q0.support := by
        rw [SimpleGraph.Walk.support_map, List.mem_map]
        rintro ⟨x, _, hxy⟩
        have : x.1 = y := congrArg Subtype.val hxy
        exact x.2.2 (this ▸ hyI)
      let q1 : H.Walk (toC a) yc :=
        q0.append (SimpleGraph.Walk.cons (show H.Adj (toC b) yc from hby) SimpleGraph.Walk.nil)
      have hq1_sup : q1.support = q0.support ++ [yc] := by
        simp [q1, SimpleGraph.Walk.support_append]
      have hq1p : q1.IsPath := SimpleGraph.Walk.IsPath.mk' (by
        rw [hq1_sup, List.nodup_append]
        exact ⟨hq0p.support_nodup, List.nodup_singleton yc,
          fun z hz u hu hzu => hyc_not (by
            rw [List.mem_singleton.mp hu] at hzu; rwa [hzu] at hz)⟩)
      refine ⟨toC a, yc, q1, hq1p, ?_, ?_, ?_⟩
      · simp only [q1, SimpleGraph.Walk.length_append, hq0l, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        exact hev.add_one
      · intro z hz; rw [hq1_sup, List.mem_append, List.mem_singleton] at hz
        rcases hz with h | rfl
        · exact hq0d z h
        · exact hyLd.2
      · intro x hx; rw [hq1_sup, List.map_append]
        exact List.mem_append_left _ (hq0m x hx)
    · exact ⟨toC a, toC b, q0, hq0p, hq0l ▸ hod, hq0d, hq0m⟩
  obtain ⟨u, w, q, hqp, hqo, hqd, hqm⟩ := hex_odd_path
  have huw : u ≠ w := by
    rintro rfl
    cases q with
    | nil => simp [Nat.not_odd_zero] at hqo
    | cons _ r =>
      exact (List.nodup_cons.mp hqp.support_nodup).1 (SimpleGraph.Walk.end_mem_support r)
  have hgeod : ∀ z : comp.supp, H.dist v0 z = d →
      ∃ g : Fin (d + 1) → comp.supp, g 0 = v0 ∧ g (Fin.last d) = z ∧
        (∀ s : Fin (d + 1), H.dist v0 (g s) = s.1) ∧
        (∀ s : Fin d, H.Adj (g s.castSucc) (g s.succ)) := by
    intro z hzd
    obtain ⟨gw, hgw⟩ := (hH_conn.preconnected v0 z).exists_walk_length_eq_dist
    rw [hzd] at hgw
    refine ⟨fun s => gw.getVert s.1, SimpleGraph.Walk.getVert_zero gw,
      by change gw.getVert d = z; rw [← hgw, SimpleGraph.Walk.getVert_length],
      fun s => ?_, fun s => gw.adj_getVert_succ (by rw [hgw]; exact s.2)⟩
    have hsle : s.1 ≤ gw.length := by rw [hgw]; have := s.2; omega
    obtain ⟨hd1, hd2⟩ := walk_getVert_dist_le gw s.1 hsle
    rw [hgw] at hd2
    have htri : H.dist v0 z ≤ H.dist v0 (gw.getVert s.1) + H.dist (gw.getVert s.1) z := by
      obtain ⟨p1, hp1⟩ := (hH_conn.preconnected v0 (gw.getVert s.1)).exists_walk_length_eq_dist
      obtain ⟨p2, hp2⟩ := (hH_conn.preconnected (gw.getVert s.1) z).exists_walk_length_eq_dist
      simpa [hp1, hp2] using SimpleGraph.dist_le (p1.append p2)
    rw [hzd] at htri
    have hs2 : s.1 ≤ d := by have := s.2; omega
    have hge1 : s.1 ≤ H.dist v0 (gw.getVert s.1) :=
      @Nat.le_of_add_le_add_right s.1 (d - s.1) (H.dist v0 (gw.getVert s.1)) (calc
        s.1 + (d - s.1) = d := Nat.add_sub_of_le hs2
        _ ≤ H.dist v0 (gw.getVert s.1) + H.dist (gw.getVert s.1) z := htri
        _ ≤ H.dist v0 (gw.getVert s.1) + (d - s.1) := Nat.add_le_add_left hd2 _)
    exact le_antisymm hd1 hge1
  obtain ⟨gu, hgu0, hgul, hgud, hgua⟩ := hgeod u (hqd u (SimpleGraph.Walk.start_mem_support q))
  obtain ⟨gw, hgw0, hgwl, hgwd, hgwa⟩ := hgeod w (hqd w (SimpleGraph.Walk.end_mem_support q))
  let Smeet : Finset (Fin d) := Finset.univ.filter fun s => gu s.castSucc = gw s.castSucc
  have hSm_ne : Smeet.Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change gu 0 = gw 0; rw [hgu0, hgw0]⟩⟩
  let rstar : Fin d := Smeet.max' hSm_ne
  have hr_eq : gu rstar.castSucc = gw rstar.castSucc := (Finset.mem_filter.mp (Smeet.max'_mem
    hSm_ne)).2
  have hr_disj : ∀ s : Fin d, rstar.1 < s.1 → gu s.castSucc ≠ gw s.castSucc := fun s hs hc =>
    not_lt.mpr (Smeet.le_max' s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hc⟩)) hs
  have hkr : d - rstar.1 ≤ d := Nat.sub_le d rstar.1
  have hsub_r : (⟨d - (d - rstar.1), Nat.lt_succ_of_le (Nat.sub_le d (d - rstar.1))⟩ :
      Fin (d + 1)) = rstar.castSucc := Fin.ext (by have := rstar.2; dsimp; omega)
  let wu : H.Walk (gu rstar.castSucc) u :=
    (chainUpWalk (G := H) gu hgua (d - rstar.1) hkr).copy (congrArg gu hsub_r) hgul
  let ww : H.Walk (gu rstar.castSucc) w :=
    (chainUpWalk (G := H) gw hgwa (d - rstar.1) hkr).copy
      ((congrArg gw hsub_r).trans hr_eq.symm) hgwl
  obtain ⟨hwu_l, hwu_nd', hwu_m'⟩ := chainUpWalk_spec (G := H) v0 gu hgua hgud (d - rstar.1) hkr
  obtain ⟨hww_l, hww_nd', hww_m'⟩ := chainUpWalk_spec (G := H) v0 gw hgwa hgwd (d - rstar.1) hkr
  have hwu_nd : wu.support.Nodup := by simpa [wu] using hwu_nd'
  have hww_nd : ww.support.Nodup := by simpa [ww] using hww_nd'
  have hwu_m : ∀ z ∈ wu.support,
      ∃ (s : ℕ) (hs : s ≤ d), rstar.1 ≤ s ∧ z = gu ⟨s, Nat.lt_succ_of_le hs⟩ := fun z hz => by
    obtain ⟨s, hs, hle, hzf⟩ := hwu_m' z (by simpa [wu] using hz)
    exact ⟨s, hs, by have := rstar.2; omega, hzf⟩
  have hww_m : ∀ z ∈ ww.support,
      ∃ (s : ℕ) (hs : s ≤ d), rstar.1 ≤ s ∧ z = gw ⟨s, Nat.lt_succ_of_le hs⟩ := fun z hz => by
    obtain ⟨s, hs, hle, hzf⟩ := hww_m' z (by simpa [ww] using hz)
    exact ⟨s, hs, by have := rstar.2; omega, hzf⟩
  let cycH : H.Walk (gu rstar.castSucc) (gu rstar.castSucc) := wu.append (q.append ww.reverse)
  have hcyc_len : cycH.length = q.length + 2 * (d - rstar.1) := by
    simp only [cycH, wu, ww, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_copy, hwu_l, hww_l]; omega
  have hcyc_odd : Odd cycH.length := by
    rw [hcyc_len]; rcases hqo with ⟨c, hc⟩; exact ⟨c + (d - rstar.1), by omega⟩
  have hcyc_tail_nd : cycH.support.tail.Nodup := by
    have hsup : cycH.support.tail =
        wu.support.tail ++ q.support.tail ++ ww.reverse.support.tail := by
      simp [cycH, SimpleGraph.Walk.support_append, List.append_assoc]
    rw [hsup]
    have hwu_t : wu.support.tail.Nodup := hwu_nd.tail
    have hq_t : q.support.tail.Nodup := hqp.support_nodup.tail
    have hww_t : ww.reverse.support.tail.Nodup := by
      rw [SimpleGraph.Walk.support_reverse]; exact (List.nodup_reverse.mpr hww_nd).tail
    have hmem_wu_t : ∀ z ∈ wu.support.tail,
        ∃ (s : ℕ) (hs : s ≤ d), rstar.1 < s ∧ z = gu ⟨s, by omega⟩ := by
      intro z hz
      have hcons : wu.support = gu rstar.castSucc :: wu.support.tail :=
        (SimpleGraph.Walk.cons_tail_support wu).symm
      have hzin : z ∈ wu.support := List.mem_of_mem_tail hz
      obtain ⟨s, hs, hle, hzf⟩ := hwu_m z hzin
      refine ⟨s, hs, ?_, hzf⟩
      by_contra heq
      have hs_eq : s = rstar.1 := by omega
      have hzeq : z = gu rstar.castSucc := hzf.trans (congrArg gu (Fin.ext hs_eq))
      rw [hzeq] at hz
      have hnd' : (gu rstar.castSucc :: wu.support.tail).Nodup := hcons ▸ hwu_nd
      exact (List.nodup_cons.mp hnd').1 hz
    have hmem_ww_t : ∀ z ∈ ww.reverse.support.tail,
        ∃ (s : ℕ) (hs : s < d), rstar.1 ≤ s ∧ z = gw ⟨s, by omega⟩ := by
      intro z hz
      have hcons : ww.reverse.support = w :: ww.reverse.support.tail :=
        (SimpleGraph.Walk.cons_tail_support ww.reverse).symm
      have hzin : z ∈ ww.support := by
        have h1 : z ∈ ww.reverse.support := List.mem_of_mem_tail hz
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨s, hs, hle, hzf⟩ := hww_m z hzin
      refine ⟨s, ?_, hle, hzf⟩
      by_contra hge
      have hsd : s = d := by omega
      have hzeq : z = w := hzf.trans ((congrArg gw (Fin.ext hsd)).trans hgwl)
      rw [hzeq] at hz
      have hnd' : (w :: ww.reverse.support.tail).Nodup := by
        rw [← hcons, SimpleGraph.Walk.support_reverse]; exact List.nodup_reverse.mpr hww_nd
      exact (List.nodup_cons.mp hnd').1 hz
    have hd12 : ∀ z ∈ wu.support.tail, z ∉ q.support.tail := by
      intro z hz hzq
      obtain ⟨s, hs, _, hzf⟩ := hmem_wu_t z hz
      have hdz : H.dist v0 z = d := hqd z (List.mem_of_mem_tail hzq)
      rw [hzf, hgud] at hdz; dsimp at hdz
      have hzeq : z = u := hzf.trans ((congrArg gu (Fin.ext hdz)).trans hgul)
      rw [hzeq] at hzq
      have hnd' := hqp.support_nodup; rw [← SimpleGraph.Walk.cons_tail_support q] at hnd'
      exact (List.nodup_cons.mp hnd').1 hzq
    have hd23 : ∀ z ∈ q.support.tail, z ∉ ww.reverse.support.tail := by
      intro z hzq hzw
      obtain ⟨s, hs, _, hzf⟩ := hmem_ww_t z hzw
      have hdz : H.dist v0 z = d := hqd z (List.mem_of_mem_tail hzq)
      rw [hzf, hgwd] at hdz; dsimp at hdz; omega
    have hd13 : ∀ z ∈ wu.support.tail, z ∉ ww.reverse.support.tail := by
      intro z hzu hzw
      obtain ⟨s1, hs1, hgt1, hf1⟩ := hmem_wu_t z hzu
      obtain ⟨s2, hs2, _, hf2⟩ := hmem_ww_t z hzw
      have hs12 : s1 = s2 := by
        have e1 := hgud ⟨s1, by omega⟩; have e2 := hgwd ⟨s2, by omega⟩
        rw [← hf1] at e1; rw [← hf2] at e2; dsimp at e1 e2; omega
      subst hs12
      exact hr_disj ⟨s1, hs2⟩ hgt1 (hf1.symm.trans hf2)
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hwu_t, hq_t, fun a ha b hb h => hd12 a ha (h ▸ hb)⟩,
      hww_t, fun a ha b hb h => ?_⟩
    rcases List.mem_append.mp ha with h1 | h2
    · exact hd13 a h1 (h ▸ hb)
    · exact hd23 a h2 (h ▸ hb)
  have hcyc_isCyc : cycH.IsCycle := by
    have hlen3 : 3 ≤ cycH.length := by
      have hq1 : 1 ≤ q.length := by rcases hqo with ⟨c, hc⟩; omega
      rw [hcyc_len]; have := rstar.2; omega
    cases h : cycH with
    | nil => rw [h] at hlen3; simp at hlen3
    | @cons _ y _ hxy rest =>
      have hnd_r : rest.support.Nodup := by
        rw [h, SimpleGraph.Walk.support_cons, List.tail_cons] at hcyc_tail_nd
        exact hcyc_tail_nd
      refine (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr ⟨SimpleGraph.Walk.IsPath.mk' hnd_r, fun he
        => ?_⟩
      cases rest with
      | nil => rw [h] at hlen3; simp at hlen3
      | @cons _ z _ hyz r2 =>
        rcases List.mem_cons.mp he with h1 | h1
        · rcases Sym2.eq_iff.mp h1 with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact H.loopless.irrefl _ (e1 ▸ hxy)
          · cases r2 with
            | nil => rw [h] at hlen3; simp at hlen3
            | cons _ r3 =>
              have hmem : ∀ u0 : comp.supp, u0 = gu rstar.castSucc → u0 ∈ r3.support := by
                rintro _ rfl; exact SimpleGraph.Walk.end_mem_support r3
              have hend : z ∈ r3.support := hmem z e1.symm
              rw [SimpleGraph.Walk.support_cons] at hnd_r
              exact (List.nodup_cons.mp (List.nodup_cons.mp hnd_r).2).1 hend
        · have hy_mem : y ∈ r2.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges r2 h1
          exact (List.nodup_cons.mp hnd_r).1 hy_mem
  let cycG : G.Walk (gu rstar.castSucc).1 (gu rstar.castSucc).1 :=
    cycH.map (SimpleGraph.Embedding.induce comp.supp).toHom
  refine ⟨(gu rstar.castSucc).1, cycG, hcyc_isCyc.map Subtype.val_injective,
    by change Odd (cycH.map (SimpleGraph.Embedding.induce comp.supp).toHom).length
       rwa [SimpleGraph.Walk.length_map], ?_⟩
  refine le_trans hpchr ?_
  have hsub_sup : ∀ x : {z : S | z ∈ p.support}, x.1.1 ∈ cycG.support := by
    intro x
    have h1 := hqm x.1 x.2
    change x.1.1 ∈ (cycH.map (SimpleGraph.Embedding.induce comp.supp).toHom).support
    rw [SimpleGraph.Walk.support_map]
    obtain ⟨zc, hzc, hzx⟩ := List.mem_map.mp h1
    refine List.mem_map.mpr ⟨zc, ?_, hzx⟩
    have hsub1 : zc ∈ (q.append ww.reverse).support :=
      SimpleGraph.Walk.support_append q ww.reverse ▸ List.mem_append_left _ hzc
    rw [SimpleGraph.Walk.support_append wu (q.append ww.reverse)]
    rcases List.mem_cons.mp ((SimpleGraph.Walk.cons_tail_support (q.append ww.reverse)).symm ▸
        hsub1) with rfl | ht
    · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support wu)
    · exact List.mem_append_right _ ht
  let emb : (G.induce S).induce {z | z ∈ p.support} →g G.induce {z | z ∈ cycG.support} :=
    { toFun := fun x => ⟨x.1.1, hsub_sup x⟩, map_rel' := fun h => h }
  exact chrom_le_of_hom emb

/- #### Finite-order depth-first heavy-path upper bound (Proposition 5.2) -/

private theorem walk_exit_bridge {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (hdisj : ∀ x, x ∈ A → x ∈ B → False) :
    ∀ (len : ℕ) {u v : V} (p : G.Walk u v), p.length = len →
      u ∈ A → (hv : v ∈ B) → (∀ z ∈ p.support, z ∈ A ∨ z ∈ B) →
      ∃ (a w : V) (hw : w ∈ B), a ∈ A ∧ G.Adj a w ∧ (G.induce B).Reachable ⟨w, hw⟩ ⟨v, hv⟩ := by
  intro len; induction len using Nat.strong_induction_on with
  | h len ih =>
    intro u v p hlen hu hv hmem
    cases p with
    | nil => exact absurd hv (hdisj u hu)
    | @cons _ y _ huy rest =>
      have hmem' : ∀ z ∈ rest.support, z ∈ A ∨ z ∈ B :=
        fun z hz => hmem z (List.mem_cons_of_mem _ hz)
      have hrlen : rest.length < len := by
        simp only [SimpleGraph.Walk.length_cons] at hlen; omega
      by_cases hex : ∃ z ∈ rest.support, z ∈ A
      · classical
        obtain ⟨z, hz, hzA⟩ := hex
        let r2 := rest.dropUntil z hz
        have hr2_len : r2.length ≤ rest.length := by
          have hts := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec rest hz)
          rw [SimpleGraph.Walk.length_append] at hts
          change (rest.dropUntil z hz).length ≤ rest.length; omega
        exact ih r2.length (by omega) r2 rfl hzA hv
          (fun t ht => hmem' t (SimpleGraph.Walk.support_dropUntil_subset_support rest hz ht))
      · have hallB : ∀ z ∈ rest.support, z ∈ B := fun z hz =>
          (hmem' z hz).resolve_left fun hA => hex ⟨z, hz, hA⟩
        have hyB : y ∈ B := hallB y (SimpleGraph.Walk.start_mem_support rest)
        have hstay : ∀ {p1 p2 : V} (rw : G.Walk p1 p2) (h1 : p1 ∈ B) (h2 : p2 ∈ B),
            (∀ z ∈ rw.support, z ∈ B) → (G.induce B).Reachable ⟨p1, h1⟩ ⟨p2, h2⟩ := by
          intro p1 p2 rw; induction rw with
          | @nil p1 => intro h1 _ _; exact SimpleGraph.Reachable.refl (⟨p1, h1⟩ : B)
          | @cons x1 x2 x3 hx12 r3 ihr3 =>
            intro h1 h3 hall
            have h2 : x2 ∈ B := hall x2 (List.mem_cons_of_mem _
              (SimpleGraph.Walk.start_mem_support r3))
            exact (SimpleGraph.Adj.reachable (show (G.induce B).Adj ⟨x1, h1⟩ ⟨x2, h2⟩
              from hx12)).trans (ihr3 h2 h3 fun z hz => hall z (List.mem_cons_of_mem _ hz))
        exact ⟨u, y, hyB, hu, huy, hstay rest hyB hv hallB⟩

/-- Finite-order depth-first heavy-path upper bound (sharpening Randerath-Schiermeyer 2002 from
base `8/7` to base `2`): every finite simple graph `G` on `n ≥ 1` vertices in which every simple
path induces an `r`-colorable subgraph satisfies `χ(G) ≤ r * (⌊log_2 n⌋ + 1)`. -/
theorem chromaticNumber_le_mul_log_of_boundedPathChromatic {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (r : ℕ) (hr : HasBoundedPathChromatic G r) :
    G.chromaticNumber ≤ ((r * (Nat.log 2 n + 1) : ℕ) : ℕ∞) := by
  classical
  suffices hgen : ∀ (k : ℕ) (S : Finset (Fin n)), 1 ≤ k → S.card = k →
      (G.induce (S : Set (Fin n))).Colorable (r * (Nat.log 2 k + 1)) by
    obtain ⟨c⟩ := hgen n Finset.univ hn (by simp)
    exact SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) fun hadj => c.valid hadj⟩
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hk hScard
    let GS := G.induce (S : Set (Fin n))
    refine colorable_of_components GS (r * (Nat.log 2 k + 1)) fun comp => ?_
    let U : Finset (Fin n) := S.filter fun v => ∃ hv : v ∈ S, GS.connectedComponentMk ⟨v, hv⟩ = comp
    obtain ⟨⟨r0, hr0S⟩, hr0c⟩ := comp.exists_rep
    have hr0U : r0 ∈ U := Finset.mem_filter.mpr ⟨hr0S, hr0S, hr0c⟩
    have hUle : U.card ≤ k := hScard ▸ Finset.card_le_card (Finset.filter_subset _ S)
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨r0, hr0U⟩
    have hheavy : ∀ (m : ℕ) (W : Finset (Fin n)) (u : Fin n),
        W ⊆ U → (∀ (x : Fin n) (hx : x ∈ W) (y : Fin n) (hy : y ∈ W),
          (G.induce (W : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩) →
        u ∈ W → U.card / 2 < W.card → W.card = m →
        ∃ (path : List (Fin n)) (rest : Finset (Fin n)),
          path ≠ [] ∧ path.head? = some u ∧ path.Nodup ∧ path.IsChain G.Adj ∧
          (∀ x ∈ path, x ∈ W) ∧ rest = W \ path.toFinset ∧
          ∀ c : (G.induce (rest : Set (Fin n))).ConnectedComponent,
            (rest.filter fun v => ∃ hv : v ∈ rest,
              (G.induce (rest : Set (Fin n))).connectedComponentMk ⟨v, hv⟩ = c).card ≤
              U.card / 2 := by
      intro m; induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro W u hWU hWreach huW hWbig hWm
        let W' := W.erase u
        let GW' := G.induce (W' : Set (Fin n))
        let cblock : GW'.ConnectedComponent → Finset (Fin n) := fun c =>
          W'.filter fun v => ∃ hv : v ∈ W', GW'.connectedComponentMk ⟨v, hv⟩ = c
        by_cases hex : ∃ c : GW'.ConnectedComponent, U.card / 2 < (cblock c).card
        · obtain ⟨c0, hc0⟩ := hex
          have hconnW : ∀ x ∈ cblock c0, ∃ w ∈ cblock c0, G.Adj u w := by
            intro x hx
            obtain ⟨hxW', _, hxc0⟩ := Finset.mem_filter.mp hx
            have hxW : x ∈ W := Finset.mem_of_mem_erase hxW'
            obtain ⟨pw⟩ := hWreach u huW x hxW
            let pwG : G.Walk u x := pw.map (SimpleGraph.Embedding.induce (W : Set (Fin n))).toHom
            obtain ⟨a, w, hwW', hau, haw, hwr⟩ := walk_exit_bridge G {u} (W' : Set (Fin n))
              (fun z h1 h2 => Finset.ne_of_mem_erase h2 h1) pwG.length pwG rfl rfl hxW'
              (fun z hz => by
                have hz' : z ∈ (pw.map (SimpleGraph.Embedding.induce
                  (W : Set (Fin n))).toHom).support := hz
                rw [SimpleGraph.Walk.support_map, List.mem_map] at hz'
                replace hz := hz'
                obtain ⟨zw, _, rfl⟩ := hz
                by_cases hzu : zw.1 = u
                · exact Or.inl hzu
                · exact Or.inr (Finset.mem_erase.mpr ⟨hzu, zw.2⟩))
            have haeq : a = u := hau; subst haeq
            exact ⟨w, Finset.mem_filter.mpr ⟨hwW', hwW', (SimpleGraph.ConnectedComponent.eq.mpr
              hwr).trans hxc0⟩, haw⟩
          obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (show 0 < (cblock c0).card by omega)
          obtain ⟨w, hw, huw⟩ := hconnW z0 hz0
          have hlt : (cblock c0).card < m := by
            rw [← hWm]
            exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ W'))
              (Finset.card_erase_lt_of_mem huW)
          obtain ⟨p, rest0, hpne, hphd, hpnd, hpch, hpsub, hrest0, hsmall0⟩ :=
            ihm (cblock c0).card hlt (cblock c0) w
              (Finset.Subset.trans (Finset.filter_subset _ W')
                (Finset.Subset.trans (Finset.erase_subset u W) hWU))
              (fun x hx y hy => by
                obtain ⟨_, hx', hxc⟩ := Finset.mem_filter.mp hx
                obtain ⟨_, hy', hyc⟩ := Finset.mem_filter.mp hy
                obtain ⟨qw⟩ := SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
                have hlift : ∀ {a b : {z // z ∈ (W' : Set (Fin n))}} (rw : GW'.Walk a b)
                    (ha : a.1 ∈ cblock c0) (hb : b.1 ∈ cblock c0),
                    (G.induce (cblock c0 : Set (Fin n))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
                  intro a b rw; induction rw with
                  | @nil u0 =>
                    intro ha _
                    exact SimpleGraph.Reachable.refl (⟨u0.1, ha⟩ : (cblock c0 : Set (Fin n)))
                  | @cons p1 p2 p3 hp12 r2 ihr2 =>
                    intro h1 h3
                    have h2 : p2.1 ∈ cblock c0 := Finset.mem_filter.mpr ⟨p2.2, p2.2,
                      (SimpleGraph.ConnectedComponent.eq.mpr ⟨hp12.toWalk⟩).symm.trans
                        (Finset.mem_filter.mp h1).2.2⟩
                    exact (SimpleGraph.Adj.reachable (show (G.induce (cblock c0 : Set (Fin n))).Adj
                      ⟨p1.1, h1⟩ ⟨p2.1, h2⟩ from hp12)).trans (ihr2 h2 h3)
                exact hlift qw hx hy)
              hw hc0 rfl
          let path := u :: p
          let rest := W \ path.toFinset
          have hu_np : u ∉ p := fun hc =>
            Finset.ne_of_mem_erase (Finset.mem_filter.mp (hpsub u hc)).1 rfl
          have hpch' : path.IsChain G.Adj := by
            cases p with
            | nil => exact absurd rfl hpne
            | cons a as =>
              rw [List.head?_cons, Option.some.injEq] at hphd; subst hphd
              exact List.isChain_cons_cons.mpr ⟨huw, hpch⟩
          refine ⟨path, rest, List.cons_ne_nil _ _, rfl, List.nodup_cons.mpr ⟨hu_np, hpnd⟩,
            hpch', fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h
              · exact huW
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hpsub x h)).1,
            rfl, fun cr => ?_⟩
          obtain ⟨⟨v, hvr⟩, hvr_eq⟩ := cr.exists_rep
          have hvW' : v ∈ W' := by
            obtain ⟨hvW, hvnp⟩ := Finset.mem_sdiff.mp hvr
            exact Finset.mem_erase.mpr ⟨fun hc => hvnp (by simp [path, hc]), hvW⟩
          by_cases hvc0 : GW'.connectedComponentMk ⟨v, hvW'⟩ = c0
          · have hvr0 : v ∈ rest0 := by
              rw [hrest0]; refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvW', hvW', hvc0⟩,
                ?_⟩
              intro hvp; exact (Finset.mem_sdiff.mp hvr).2 (by simp [path, List.mem_toFinset.mp
                hvp])
            let cr0 := (G.induce (rest0 : Set (Fin n))).connectedComponentMk ⟨v, hvr0⟩
            refine le_trans (Finset.card_le_card ?_) (hsmall0 cr0)
            intro y hy
            obtain ⟨hyr, hyr', hyc⟩ := Finset.mem_filter.mp hy
            obtain ⟨pw⟩ := SimpleGraph.ConnectedComponent.exact (hvr_eq.trans hyc.symm)
            have hyr0 : y ∈ rest0 := by
              have hyW' : y ∈ W' := by
                obtain ⟨hyW, hynp⟩ := Finset.mem_sdiff.mp hyr
                exact Finset.mem_erase.mpr ⟨fun hc => hynp (by simp [path, hc]), hyW⟩
              have hpw' : GW'.Reachable ⟨v, hvW'⟩ ⟨y, hyW'⟩ := by
                obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hvr_eq.trans hyc.symm)
                let homW : G.induce (rest : Set (Fin n)) →g G.induce (W' : Set (Fin n)) :=
                  ⟨fun z => ⟨z.1, by
                    obtain ⟨hzW, hznp⟩ := Finset.mem_sdiff.mp z.2
                    exact Finset.mem_erase.mpr ⟨fun hc => hznp (by simp [path, hc]), hzW⟩⟩,
                    fun h => h⟩
                exact ⟨q.map homW⟩
              have hyc0 : GW'.connectedComponentMk ⟨y, hyW'⟩ = c0 :=
                (SimpleGraph.ConnectedComponent.eq.mpr hpw').symm.trans hvc0
              rw [hrest0]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyW', hyW', hyc0⟩,
                fun hyp => (Finset.mem_sdiff.mp hyr).2 (by simp [path, List.mem_toFinset.mp hyp])⟩
            refine Finset.mem_filter.mpr ⟨hyr0, hyr0, ?_⟩
            symm; apply SimpleGraph.ConnectedComponent.eq.mpr
            have hstay : ∀ {a b : {z // z ∈ (rest : Set (Fin n))}}
                (qw : (G.induce (rest : Set (Fin n))).Walk a b) (ha0 : a.1 ∈ rest0),
                b.1 ∈ rest0 ∧
                  ∃ hb0 : b.1 ∈ rest0,
                    (G.induce (rest0 : Set (Fin n))).Reachable ⟨a.1, ha0⟩ ⟨b.1, hb0⟩ := by
              intro a b qw; induction qw with
              | nil => intro ha0; exact ⟨ha0, ha0, SimpleGraph.Reachable.refl _⟩
              | @cons x z t hxz r2 ihr =>
                intro hx0
                have hxW' : x.1 ∈ W' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hrest0 ▸
                  hx0)).1).1
                have hxc0 : GW'.connectedComponentMk ⟨x.1, hxW'⟩ = c0 := by
                  obtain ⟨_, hxW2, hc2⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp (hrest0 ▸
                    hx0)).1
                  exact hc2
                have hzW' : z.1 ∈ W' := by
                  obtain ⟨hzW, hznp⟩ := Finset.mem_sdiff.mp z.2
                  exact Finset.mem_erase.mpr ⟨fun hc => hznp (by simp [path, hc]), hzW⟩
                have hzc0 : GW'.connectedComponentMk ⟨z.1, hzW'⟩ = c0 :=
                  (SimpleGraph.ConnectedComponent.eq.mpr ⟨(show GW'.Adj ⟨x.1, hxW'⟩ ⟨z.1, hzW'⟩
                    from hxz).toWalk⟩).symm.trans hxc0
                have hz0' : z.1 ∈ rest0 := by
                  rw [hrest0]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hzW', hzW', hzc0⟩,
                    fun hzp => (Finset.mem_sdiff.mp z.2).2 (by simp [path, List.mem_toFinset.mp
                      hzp])⟩
                obtain ⟨ht0, _, hzt⟩ := ihr hz0'
                exact ⟨ht0, ht0, (SimpleGraph.Adj.reachable
                  (show (G.induce (rest0 : Set (Fin n))).Adj ⟨x.1, hx0⟩ ⟨z.1, hz0'⟩
                    from hxz)).trans hzt⟩
            obtain ⟨_, hb0, hreach0⟩ := hstay pw hvr0
            exact hreach0
          · let cv := GW'.connectedComponentMk ⟨v, hvW'⟩
            have hcv_le : (cblock cv).card ≤ U.card / 2 := not_lt.mp fun hc =>
              by
                obtain ⟨d1, hd1⟩ := Finset.card_pos.mp (show 0 < (cblock c0).card by omega)
                have hdisj : Disjoint (cblock c0) (cblock cv) := by
                  refine Finset.disjoint_left.mpr fun z h1 h2 => hvc0 ?_
                  obtain ⟨_, _, e1⟩ := Finset.mem_filter.mp h1
                  obtain ⟨_, _, e2⟩ := Finset.mem_filter.mp h2
                  exact e2.symm.trans e1
                have hun : (cblock c0 ∪ cblock cv) ⊆ U := Finset.union_subset
                  (Finset.Subset.trans (Finset.filter_subset _ W')
                    (Finset.Subset.trans (Finset.erase_subset u W) hWU))
                  (Finset.Subset.trans (Finset.filter_subset _ W')
                    (Finset.Subset.trans (Finset.erase_subset u W) hWU))
                have hcu := Finset.card_le_card hun
                rw [Finset.card_union_of_disjoint hdisj] at hcu
                omega
            refine le_trans (Finset.card_le_card ?_) hcv_le
            intro y hy
            obtain ⟨hyr, _, hyc⟩ := Finset.mem_filter.mp hy
            have hyW' : y ∈ W' := by
              obtain ⟨hyW, hynp⟩ := Finset.mem_sdiff.mp hyr
              exact Finset.mem_erase.mpr
                ⟨fun hc => hynp (List.mem_toFinset.mpr (by simp [path, hc])), hyW⟩
            obtain ⟨pw⟩ := SimpleGraph.ConnectedComponent.exact (hvr_eq.trans hyc.symm)
            have htoW' : ∀ z : (rest : Set (Fin n)), z.1 ∈ W' := fun z => by
              obtain ⟨hzW, hznp⟩ := Finset.mem_sdiff.mp z.2
              exact Finset.mem_erase.mpr
                ⟨fun hc => hznp (List.mem_toFinset.mpr (by simp [path, hc])), hzW⟩
            let homW' : G.induce (rest : Set (Fin n)) →g GW' :=
              { toFun := fun z => ⟨z.1, htoW' z⟩, map_rel' := fun h => h }
            have hreach' : GW'.Reachable ⟨v, hvW'⟩ ⟨y, hyW'⟩ := ⟨pw.map homW'⟩
            exact Finset.mem_filter.mpr ⟨hyW', hyW', (SimpleGraph.ConnectedComponent.eq.mpr
              hreach').symm⟩
        · refine ⟨[u], W', List.cons_ne_nil _ _, rfl, List.nodup_singleton u,
            List.isChain_singleton u, by simp [huW], by ext z; simp [W', and_comm],
            fun c => not_lt.mp fun hc => hex ⟨c, hc⟩⟩
    obtain ⟨path, rest, hpne, _, hpnd, hpch, hpsub, hrest, hsmall⟩ :=
      hheavy U.card U r0 Finset.Subset.rfl (fun x hx y hy => by
        obtain ⟨_, hxS, hxc⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, hyS, hyc⟩ := Finset.mem_filter.mp hy
        obtain ⟨qw⟩ := SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
        have hlift : ∀ {a b : {z // z ∈ (S : Set (Fin n))}} (rw : GS.Walk a b)
            (ha : a.1 ∈ U) (hb : b.1 ∈ U),
            (G.induce (U : Set (Fin n))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b rw; induction rw with
          | @nil u0 =>
            intro ha _; exact SimpleGraph.Reachable.refl (⟨u0.1, ha⟩ : (U : Set (Fin n)))
          | @cons p1 p2 p3 hp12 r2 ihr2 =>
            intro h1 h3
            have h2 : p2.1 ∈ U := Finset.mem_filter.mpr ⟨p2.2, p2.2,
              (SimpleGraph.ConnectedComponent.eq.mpr ⟨hp12.toWalk⟩).symm.trans
                (Finset.mem_filter.mp h1).2.2⟩
            exact (SimpleGraph.Adj.reachable (show (G.induce (U : Set (Fin n))).Adj
              ⟨p1.1, h1⟩ ⟨p2.1, h2⟩ from hp12)).trans (ihr2 h2 h3)
        exact hlift qw hx hy) hr0U (Nat.div_lt_self hUpos (by omega)) rfl
    obtain ⟨pa, pb, pw, hpw_p, hpw_s⟩ := walk_of_chain_nodup G path hpne hpnd hpch
    have hp_col : (G.induce {x | x ∈ path}).Colorable r := by
      rw [← hpw_s]; exact hr pa pb pw hpw_p
    by_cases hk1 : k = 1
    · have hrest_e : rest = ∅ := by
        apply Finset.card_eq_zero.mp
        by_contra hne
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        let cz := (G.induce (rest : Set (Fin n))).connectedComponentMk ⟨z, hz⟩
        have h1 : 1 ≤ (rest.filter fun v => ∃ hv : v ∈ rest,
            (G.induce (rest : Set (Fin n))).connectedComponentMk ⟨v, hv⟩ = cz).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hz, rfl⟩⟩
        have h2 := hsmall cz
        omega
      obtain ⟨cp⟩ := hp_col
      refine SimpleGraph.Colorable.mono (show r ≤ r * (Nat.log 2 k + 1) by simp [hk1]) ?_
      refine ⟨SimpleGraph.Coloring.mk (fun v => cp ⟨v.1.1, ?_⟩) fun hadj => cp.valid hadj⟩
      have hvU : v.1.1 ∈ U := Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2⟩
      by_contra hvnp
      have : v.1.1 ∈ rest := by rw [hrest]; exact Finset.mem_sdiff.mpr ⟨hvU, by simpa using hvnp⟩
      simp [hrest_e] at this
    · have hk2 : 2 ≤ k := by omega
      have hlog : Nat.log 2 k = Nat.log 2 (k / 2) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by omega) hk2]
      have hrest_col : (G.induce (rest : Set (Fin n))).Colorable (r * (Nat.log 2 (k / 2) + 1)) := by
        refine colorable_of_components (G.induce (rest : Set (Fin n))) _ fun cr => ?_
        let Br : Finset (Fin n) := rest.filter fun v => ∃ hv : v ∈ rest,
          (G.induce (rest : Set (Fin n))).connectedComponentMk ⟨v, hv⟩ = cr
        obtain ⟨⟨z, hzr⟩, hzc⟩ := cr.exists_rep
        have hBr_pos : 1 ≤ Br.card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzr, hzr, hzc⟩⟩
        have hBr_le : Br.card ≤ k / 2 :=
          le_trans (hsmall cr) (Nat.div_le_div_right hUle)
        have hBr_lt : Br.card < k := lt_of_le_of_lt hBr_le (Nat.div_lt_self (by omega) (by omega))
        have hmono : r * (Nat.log 2 Br.card + 1) ≤ r * (Nat.log 2 (k / 2) + 1) :=
          Nat.mul_le_mul_left r (Nat.add_le_add_right (Nat.log_mono_right hBr_le) 1)
        obtain ⟨cB⟩ := SimpleGraph.Colorable.mono hmono (ih Br.card hBr_lt Br hBr_pos rfl)
        exact ⟨SimpleGraph.Coloring.mk
          (fun v => cB ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2⟩⟩)
          fun hadj => cB.valid hadj⟩
      have hU_col : (G.induce (U : Set (Fin n))).Colorable
          (r + r * (Nat.log 2 (k / 2) + 1)) := by
        refine colorable_add_of_union (G.induce (U : Set (Fin n)))
          {v : U | v.1 ∈ path} {v : U | v.1 ∈ rest} r (r * (Nat.log 2 (k / 2) + 1))
          (fun v => by
            by_cases h : v.1 ∈ path
            · exact Or.inl h
            · exact Or.inr (by rw [hrest]; exact Finset.mem_sdiff.mpr ⟨v.2, by simpa using h⟩))
          (let ⟨cp⟩ := hp_col; ⟨SimpleGraph.Coloring.mk (fun v => cp ⟨v.1.1, v.2⟩)
            fun hadj => cp.valid hadj⟩)
          (let ⟨cr⟩ := hrest_col; ⟨SimpleGraph.Coloring.mk (fun v => cr ⟨v.1.1, v.2⟩)
            fun hadj => cr.valid hadj⟩)
      have harith : r + r * (Nat.log 2 (k / 2) + 1) = r * (Nat.log 2 k + 1) := by
        rw [hlog]; ring
      rw [harith] at hU_col
      obtain ⟨cU⟩ := hU_col
      exact ⟨SimpleGraph.Coloring.mk
        (fun v => cU ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2⟩⟩)
        fun hadj => cU.valid hadj⟩

/-- Universal finite-order upper bound for Erdos Problem 640 (combining the pointwise path
reduction with the depth-first heavy-path bound): for every `n ≥ 1`, every `k ≥ 3`, and every
graph `G : SimpleGraph (Fin n)` with no odd cycle of induced chromatic number at least `k`,
`χ(G) ≤ 2 * (k - 1) * (⌊log_2 n⌋ + 1) + 2`. Consequently every witness for `¬ erdos_640` with
`χ(G) = N` has order exponentially large in `N`. -/
theorem chromaticNumber_le_of_not_hasHighChromaticOddCycle {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (k : ℕ) (hk : 3 ≤ k) (hno : ¬ HasHighChromaticOddCycle G k) :
    G.chromaticNumber ≤ ((2 * (k - 1) * (Nat.log 2 n + 1) + 2 : ℕ) : ℕ∞) := by
  have _ : 0 < n := hn
  let m : ℕ := (k - 1) * (Nat.log 2 n + 1) + 1
  have hm3 : 3 ≤ m := by
    have : 2 ≤ (k - 1) * (Nat.log 2 n + 1) :=
      le_trans (show 2 ≤ k - 1 by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  by_contra hgt
  have hge : ((2 * m + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
    have hlt : ((2 * (k - 1) * (Nat.log 2 n + 1) + 2 : ℕ) : ℕ∞) < G.chromaticNumber :=
      not_le.mp hgt
    have heq : 2 * m = 2 * (k - 1) * (Nat.log 2 n + 1) + 2 := by dsimp [m]; ring
    rw [← heq] at hlt
    cases h : G.chromaticNumber with
    | top => exact le_top
    | coe c =>
      rw [h] at hlt
      have : 2 * m < c := by exact_mod_cast hlt
      exact_mod_cast (show 2 * m + 1 ≤ c by omega)
  refine hno (highChromaticOddCycle_of_hereditary_path_threshold G k m hk hm3 ?_ hge)
  intro S hSchr
  classical
  let s : ℕ := Fintype.card S
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hse : IsEmpty S := Fintype.card_eq_zero_iff.mp (by omega)
    have h0 : (G.induce S).Colorable 0 :=
      ⟨SimpleGraph.Coloring.mk (fun v => (hse.false v).elim) fun {v} => (hse.false v).elim⟩
    have := le_trans hSchr h0.chromaticNumber_le
    have : m ≤ 0 := by exact_mod_cast this
    omega
  have hs_le : s ≤ n := by simpa [s] using Fintype.card_subtype_le (· ∈ S)
  let es : S ≃ Fin s := Fintype.equivFin S
  let GS : SimpleGraph (Fin s) := (G.induce S).map es.toEmbedding
  have hiso : G.induce S ≃g GS := SimpleGraph.Iso.map es (G.induce S)
  by_contra hno_p
  have hbp : HasBoundedPathChromatic GS (k - 1) := by
    intro u v p hpp
    let q : (G.induce S).Walk (hiso.symm u) (hiso.symm v) := p.map hiso.symm.toHom
    have hqp : q.IsPath := hpp.map hiso.symm.injective
    have hlt_k : ¬ (k : ℕ∞) ≤ ((G.induce S).induce {x | x ∈ q.support}).chromaticNumber :=
      fun hc => hno_p ⟨hiso.symm u, hiso.symm v, q, hqp, hc⟩
    have hle_k1 : ((G.induce S).induce {x | x ∈ q.support}).chromaticNumber ≤
        ((k - 1 : ℕ) : ℕ∞) := by
      cases h : ((G.induce S).induce {x | x ∈ q.support}).chromaticNumber with
      | top => exact absurd (h ▸ le_top) hlt_k
      | coe c =>
        have : c < k := by rw [h] at hlt_k; exact_mod_cast not_le.mp hlt_k
        exact_mod_cast (show c ≤ k - 1 by omega)
    obtain ⟨cq⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := k - 1)).mp hle_k1
    have hmem_q : ∀ x : {z : Fin s | z ∈ p.support}, hiso.symm x.1 ∈ q.support := fun x => by
      change hiso.symm x.1 ∈ (p.map hiso.symm.toHom).support
      rw [SimpleGraph.Walk.support_map]; exact List.mem_map.mpr ⟨x.1, x.2, rfl⟩
    exact ⟨SimpleGraph.Coloring.mk (fun x => cq ⟨hiso.symm x.1, hmem_q x⟩) fun {x1 x2} hadj =>
      cq.valid (show ((G.induce S).induce {z | z ∈ q.support}).Adj
        ⟨hiso.symm x1.1, hmem_q x1⟩ ⟨hiso.symm x2.1, hmem_q x2⟩ from
        (hiso.symm.map_rel_iff).mpr hadj)⟩
  have hGS_le := chromaticNumber_le_mul_log_of_boundedPathChromatic hs_pos GS (k - 1) hbp
  have hlog_le : (k - 1) * (Nat.log 2 s + 1) ≤ (k - 1) * (Nat.log 2 n + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hs_le) 1)
  have hS_eq : (G.induce S).chromaticNumber = GS.chromaticNumber :=
    le_antisymm (chrom_le_of_hom hiso.toHom)
      (chrom_le_of_hom hiso.symm.toHom)
  have hcomb : (m : ℕ∞) ≤ (((k - 1) * (Nat.log 2 n + 1) : ℕ) : ℕ∞) :=
    le_trans hSchr (hS_eq ▸ le_trans hGS_le (by exact_mod_cast hlog_le))
  have : m ≤ (k - 1) * (Nat.log 2 n + 1) := by exact_mod_cast hcomb
  omega

/- #### Hereditary positive regimes: bounded independence number and induced-`P_l`-free graphs -/

/-- Bounded-independence positive regime (via undirected Gallai-Milgram path partition): if
`G : SimpleGraph (Fin n)` has independence number at most `a` (`a ≥ 1`, expressed as
`Gᶜ.CliqueFree (a + 1)`) and every `t`-path union (`t ≥ 1`) induces an `r`-colorable subgraph,
then `χ(G) ≤ ⌈a / t⌉ * r`. -/
theorem chromaticNumber_le_of_indep_and_multiPathChromatic {n : ℕ} (G : SimpleGraph (Fin n))
    (a t r : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hind : Gᶜ.CliqueFree (a + 1)) (hmp : HasBoundedMultiPathChromatic G t r) :
    G.chromaticNumber ≤ ((((a + t - 1) / t) * r : ℕ) : ℕ∞) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : G.Colorable 0 := ⟨SimpleGraph.Coloring.mk Fin.elim0 fun {v} => v.elim0⟩
    exact le_trans (SimpleGraph.Colorable.chromaticNumber_le h0) bot_le
  have hex_part : ∃ P : List (List (Fin n)),
      (∀ l ∈ P, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj) ∧
      (P.flatten).Nodup ∧ ∀ v : Fin n, v ∈ P.flatten := by
    let P0 : List (List (Fin n)) := (List.finRange n).map fun v => [v]
    have hflat : P0.flatten = List.finRange n := by
      clear hind hmp hn0
      have : ∀ L : List (Fin n), (L.map fun v => [v]).flatten = L := by
        intro L; induction L with | nil => rfl | cons x xs ih => simp [ih]
      exact this _
    exact ⟨P0, fun l hl => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
        exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩,
      hflat ▸ List.nodup_finRange n, fun v => hflat ▸ List.mem_finRange v⟩
  let validPart : List (List (Fin n)) → Prop := fun P =>
    (∀ l ∈ P, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj) ∧ P.flatten.Nodup ∧
      ∀ v : Fin n, v ∈ P.flatten
  have hex_k : ∃ k : ℕ, ∃ P : List (List (Fin n)), validPart P ∧ P.length = k :=
    let ⟨P, hP⟩ := hex_part; ⟨P.length, P, hP, rfl⟩
  classical
  let q := Nat.find hex_k
  obtain ⟨P, ⟨hPval, hPnd, hPcov⟩, hPlen⟩ := Nat.find_spec hex_k
  have hq_le : q ≤ a := by
    by_contra hgt
    have hqa : a + 1 ≤ P.length := by omega
    let headFn : Fin (a + 1) → Fin n := fun i =>
      (P[i.1]'(lt_of_lt_of_le i.2 hqa)).head (hPval _ (List.getElem_mem _)).1
    have hpw_disj : P.Pairwise List.Disjoint := by
      have hgen : ∀ Q : List (List (Fin n)), Q.flatten.Nodup → Q.Pairwise List.Disjoint := by
        intro Q; induction Q with
        | nil => intro _; exact List.Pairwise.nil
        | cons l ls ih =>
          intro hQ
          rw [List.flatten_cons, List.nodup_append] at hQ
          exact List.Pairwise.cons
            (fun l' hl' x hxl hxl' => hQ.2.2 x hxl x (List.mem_flatten.mpr ⟨l', hl', hxl'⟩) rfl)
            (ih hQ.2.1)
      exact hgen P hPnd
    have hhead_inj : Function.Injective headFn := by
      intro i j hij
      by_contra hne
      have hdisj : List.Disjoint (P[i.1]'(lt_of_lt_of_le i.2 hqa))
          (P[j.1]'(lt_of_lt_of_le j.2 hqa)) := by
        rcases lt_or_gt_of_ne (fun hc => hne (Fin.ext hc)) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hpw_disj i.1 j.1 _ _ hlt
        · exact (List.pairwise_iff_getElem.mp hpw_disj j.1 i.1 _ _ hgt).symm
      have h1 : headFn i ∈ P[i.1]'(lt_of_lt_of_le i.2 hqa) := List.head_mem _
      have h2 : headFn i ∈ P[j.1]'(lt_of_lt_of_le j.2 hqa) := by rw [hij]; exact List.head_mem _
      exact hdisj h1 h2
    have hno_adj : ∀ i j : Fin (a + 1), i ≠ j → ¬ G.Adj (headFn i) (headFn j) := by
      intro i j hij hadj
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm hadj.symm (by
          have : i.1 ≠ j.1 := fun hc => hij (Fin.ext hc); omega)
      let li := P[i.1]'(lt_of_lt_of_le i.2 hqa)
      let lj := P[j.1]'(lt_of_lt_of_le j.2 hqa)
      have hli := hPval li (List.getElem_mem _)
      have hlj := hPval lj (List.getElem_mem _)
      let merged : List (Fin n) := li.reverse ++ lj
      have hm_ne : merged ≠ [] := List.append_ne_nil_of_right_ne_nil _ hlj.1
      have hm_nd : merged.Nodup := List.nodup_append.mpr ⟨List.nodup_reverse.mpr hli.2.1, hlj.2.1,
        fun x hx y hy hxy => List.pairwise_iff_getElem.mp hpw_disj i.1 j.1 _ _ hlt
          (List.mem_reverse.mp hx) (hxy ▸ hy)⟩
      have hm_ch : merged.IsChain G.Adj := by
        have hrev_ch : li.reverse.IsChain G.Adj :=
          List.isChain_reverse.mpr (hli.2.2.imp fun _ _ h => h.symm)
        refine List.isChain_append.mpr ⟨hrev_ch, hlj.2.2, fun x hx y hy => ?_⟩
        have hxeq : x = headFn i := by
          rw [List.getLast?_reverse, List.head?_eq_some_head hli.1] at hx
          exact (Option.some.inj hx).symm
        have hyeq : y = headFn j := by
          rw [List.head?_eq_some_head hlj.1] at hy
          exact (Option.some.inj hy).symm
        rwa [hxeq, hyeq]
      let idxs : List (Fin P.length) :=
        (List.finRange P.length).filter fun k =>
          if k.1 ≠ i.1 ∧ k.1 ≠ j.1 then true else false
      let P' : List (List (Fin n)) := merged :: idxs.map fun k => P[k.1]'k.2
      have hidxs_mem : ∀ k : Fin P.length, k ∈ idxs ↔ k.1 ≠ i.1 ∧ k.1 ≠ j.1 := fun k => by
        simp only [idxs, List.mem_filter, List.mem_finRange, true_and]
        split_ifs with h <;> simp [h]
      have hidxs_len : idxs.length = P.length - 2 := by
        let fi : Fin P.length := ⟨i.1, lt_of_lt_of_le i.2 hqa⟩
        let fj : Fin P.length := ⟨j.1, lt_of_lt_of_le j.2 hqa⟩
        have hsub1 : idxs.toFinset = (Finset.univ.erase fi).erase fj := by
          ext k
          simp only [List.mem_toFinset, hidxs_mem, Finset.mem_erase, Finset.mem_univ, and_true,
            ne_eq, Fin.ext_iff, fi, fj]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
        have hnd_i : idxs.Nodup := (List.nodup_finRange P.length).filter _
        rw [← List.toFinset_card_of_nodup hnd_i, hsub1,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun hc => by
            have := congrArg Fin.val hc; dsimp [fi, fj] at this; omega, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      have hP'_len : P'.length < q := by
        simp only [P', List.length_cons, List.length_map, hidxs_len]; omega
      have hP'_val : validPart P' := by
        refine ⟨?_, ?_, ?_⟩
        · intro l hl; rcases List.mem_cons.mp hl with rfl | hl'
          · exact ⟨hm_ne, hm_nd, hm_ch⟩
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl'
            exact hPval _ (List.getElem_mem k.2)
        · have hrest_nd : (idxs.map fun k => P[k.1]'k.2).flatten.Nodup := by
            have hnd_i : idxs.Nodup := (List.nodup_finRange P.length).filter _
            refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
            · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
              exact (hPval _ (List.getElem_mem k.2)).2.1
            · rw [List.pairwise_map]
              refine List.Pairwise.imp (fun {k1 k2} hne => ?_) hnd_i
              rcases lt_or_gt_of_ne (fun hc => hne (Fin.ext hc)) with h1 | h2
              · exact List.pairwise_iff_getElem.mp hpw_disj k1.1 k2.1 k1.2 k2.2 h1
              · exact (List.pairwise_iff_getElem.mp hpw_disj k2.1 k1.1 k2.2 k1.2 h2).symm
          rw [List.flatten_cons, List.nodup_append]
          refine ⟨hm_nd, hrest_nd, fun x hx y hy hxy => ?_⟩
          obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
          obtain ⟨hki, hkj⟩ := (hidxs_mem k).mp hk
          have hdisj_k : ∀ (s : ℕ) (hs : s < P.length), k.1 ≠ s →
              List.Disjoint (P[s]'hs) (P[k.1]'k.2) := fun s hs hne => by
            rcases lt_or_gt_of_ne hne.symm with h1 | h2
            · exact List.pairwise_iff_getElem.mp hpw_disj s k.1 hs k.2 h1
            · exact (List.pairwise_iff_getElem.mp hpw_disj k.1 s k.2 hs h2).symm
          rcases List.mem_append.mp hx with hxi | hxj
          · exact hdisj_k i.1 _ hki (List.mem_reverse.mp hxi) (hxy ▸ hyl)
          · exact hdisj_k j.1 _ hkj hxj (hxy ▸ hyl)
        · intro v
          obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp (hPcov v)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
          rw [List.flatten_cons, List.mem_append]
          by_cases hki : k = i.1
          · subst hki; exact Or.inl (List.mem_append_left _ (List.mem_reverse.mpr hvl))
          · by_cases hkj : k = j.1
            · subst hkj; exact Or.inl (List.mem_append_right _ hvl)
            · right; refine List.mem_flatten.mpr ⟨P[k]'hk, List.mem_map.mpr ⟨⟨k, hk⟩, ?_, rfl⟩, hvl⟩
              exact (hidxs_mem ⟨k, hk⟩).mpr ⟨hki, hkj⟩
      exact Nat.find_min hex_k hP'_len ⟨P', hP'_val, rfl⟩
    let s : Finset (Fin n) := Finset.univ.image headFn
    have hscard : s.card = a + 1 := by
      rw [Finset.card_image_of_injective _ hhead_inj, Finset.card_fin]
    refine hind s ⟨fun x hx y hy hxy => ?_, hscard⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun hc => hxy (congrArg headFn hc)
    exact ⟨hxy, hno_adj i j hij⟩
  let B : ℕ := (a + t - 1) / t
  have hq_le_Bt : q ≤ B * t := by
    have : a ≤ B * t := by
      have hdiv := Nat.div_add_mod (a + t - 1) t
      have hmod : (a + t - 1) % t < t := Nat.mod_lt _ ht
      change t * B + (a + t - 1) % t = a + t - 1 at hdiv
      have : t * B = B * t := mul_comm t B
      omega
    omega
  have hgroup : ∀ (b : ℕ) (L : List (List (Fin n))),
      (∀ l ∈ L, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj) → L.length ≤ b * t →
      (G.induce {v : Fin n | v ∈ L.flatten}).Colorable (b * r) := by
    intro b; induction b with
    | zero =>
      intro L _ hlen
      simp only [zero_mul, nonpos_iff_eq_zero, List.length_eq_zero_iff] at hlen
      subst hlen
      exact ⟨SimpleGraph.Coloring.mk (fun v => (List.not_mem_nil v.2).elim)
        fun {v} => (List.not_mem_nil v.2).elim⟩
    | succ b ihb =>
      intro L hLv hlen
      let L1 := L.take t
      let L2 := L.drop t
      have hL1_pu : IsPathUnion G t {v : Fin n | v ∈ L1.flatten} := by
        have h1len : L1.length ≤ t := List.length_take_le t L
        have hw : ∀ i : Fin L1.length, ∃ (u w : Fin n) (p : G.Walk u w),
            p.IsPath ∧ p.support = L1[i.1]'i.2 := fun i => by
          have hmem : L1[i.1] ∈ L := List.mem_of_mem_take (List.getElem_mem i.2)
          obtain ⟨hne, hnd, hch⟩ := hLv _ hmem
          exact walk_of_chain_nodup G L1[i.1] hne hnd hch
        choose ua ub up hup using hw
        refine ⟨L1.length, h1len, ua, ub, up, fun i => (hup i).1, ?_⟩
        ext v
        change v ∈ L1.flatten ↔ ∃ i : Fin L1.length, v ∈ (up i).support
        rw [List.mem_flatten]
        refine ⟨fun ⟨l, hl, hvl⟩ => ?_, fun ⟨i, hvi⟩ => ?_⟩
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
          exact ⟨⟨idx, hidx⟩, by rwa [(hup ⟨idx, hidx⟩).2]⟩
        · rw [(hup i).2] at hvi
          exact ⟨L1[i.1], List.getElem_mem i.2, hvi⟩
      have h1col : (G.induce {v : Fin n | v ∈ L1.flatten}).Colorable r := hmp _ hL1_pu
      have h2len : L2.length ≤ b * t := by
        simp only [L2, List.length_drop]; rw [Nat.succ_mul] at hlen; omega
      have h2col : (G.induce {v : Fin n | v ∈ L2.flatten}).Colorable (b * r) :=
        ihb L2 (fun l hl => hLv l (List.mem_of_mem_drop hl)) h2len
      have hsum : (G.induce {v : Fin n | v ∈ L.flatten}).Colorable (r + b * r) := by
        refine colorable_add_of_union (G.induce {v : Fin n | v ∈ L.flatten})
          {u | u.1 ∈ L1.flatten} {u | u.1 ∈ L2.flatten} r (b * r)
          (fun u => by
            have hu : u.1 ∈ (L1 ++ L2).flatten := by
              dsimp only [L1, L2]; rw [List.take_append_drop]; exact u.2
            rw [List.flatten_append, List.mem_append] at hu
            exact hu)
          (let ⟨c1⟩ := h1col; ⟨SimpleGraph.Coloring.mk (fun u => c1 ⟨u.1.1, u.2⟩)
            fun hadj => c1.valid hadj⟩)
          (let ⟨c2⟩ := h2col; ⟨SimpleGraph.Coloring.mk (fun u => c2 ⟨u.1.1, u.2⟩)
            fun hadj => c2.valid hadj⟩)
      rwa [show r + b * r = (b + 1) * r by ring] at hsum
  obtain ⟨cfull⟩ := hgroup B P hPval (hPlen ▸ hq_le_Bt)
  exact SimpleGraph.Colorable.chromaticNumber_le
    ⟨SimpleGraph.Coloring.mk (fun v => cfull ⟨v, hPcov v⟩) fun hadj => cfull.valid hadj⟩

/-- Gyarfas induced-`P_l`-free positive counterpart: for every `l ≥ 2` and `w ≥ 1`, every finite
induced-`P_l`-free simple graph `G` with clique number at most `w` (`G.CliqueFree (w + 1)`)
satisfies `χ(G) ≤ (l - 1) ^ (w - 1)`; in particular, every triangle-free witness `G` with
`χ(G) = N` contains an induced path on `N` vertices. -/
theorem chromaticNumber_le_of_inducedPathFree {n : ℕ} (G : SimpleGraph (Fin n))
    (l w : ℕ) (hl : 2 ≤ l) (hw : 1 ≤ w)
    (hpf : IsInducedPathFree G l) (hcf : G.CliqueFree (w + 1)) :
    G.chromaticNumber ≤ (((l - 1) ^ (w - 1) : ℕ) : ℕ∞) := by
  let gbound : ℕ → ℕ := Nat.rec 1 (fun _ prev => (l - 2) * prev + 1)
  have hgb_le : ∀ k : ℕ, gbound k ≤ (l - 1) ^ k := by
    intro k; induction k with
    | zero => simp [gbound]
    | succ k ih =>
      calc gbound (k + 1) = (l - 2) * gbound k + 1 := rfl
        _ ≤ (l - 2) * (l - 1) ^ k + (l - 1) ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow k (l - 1) (by omega))
        _ = (l - 1) ^ (k + 1) := by
          rw [pow_succ, show (l - 1) ^ k * (l - 1) = ((l - 2) + 1) * (l - 1) ^ k by
            rw [show l - 2 + 1 = l - 1 by omega, mul_comm], add_mul, one_mul]
  suffices hmain : ∀ (k : ℕ) (S : Finset (Fin n)),
      (G.induce (S : Set (Fin n))).CliqueFree (k + 2) →
      (G.induce (S : Set (Fin n))).Colorable (gbound k) by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    have hS : (G.induce (Finset.univ : Finset (Fin n))).Colorable (gbound k) := by
      refine hmain k Finset.univ fun t ht => hcf (t.image Subtype.val) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact ht.1 ha hb (fun hc => hxy (congrArg Subtype.val hc))
      · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact ht.2
    obtain ⟨cS⟩ := SimpleGraph.Colorable.mono (hgb_le k) hS
    exact SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Coloring.mk (fun v => cS ⟨v, Finset.mem_univ v⟩) fun hadj => cS.valid hadj⟩
  intro k; induction k with
  | zero =>
    intro S hcf2
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (⟨0, by omega⟩ : Fin 1)) fun {u v} huv _ => ?_⟩
    have hne : u ≠ v := fun hc => (G.induce (S : Set (Fin n))).loopless.irrefl u (hc ▸ huv)
    refine hcf2 {u, v} ⟨fun x hx y hy hxy => ?_, Finset.card_pair hne⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · exact huv.symm
    · exact absurd rfl hxy
  | succ k ihk =>
    classical
    intro S hcfS
    by_contra hnc
    obtain ⟨comp, hcomp_nc⟩ := exists_component_not_colorable (G.induce (S : Set (Fin n)))
      (gbound (k + 1)) hnc
    let C0 : Finset (Fin n) := S.filter fun v =>
      ∃ hv : v ∈ S, (G.induce (S : Set (Fin n))).connectedComponentMk ⟨v, hv⟩ = comp
    obtain ⟨⟨v0, hv0S⟩, hv0c⟩ := comp.exists_rep
    have hv0C : v0 ∈ C0 := Finset.mem_filter.mpr ⟨hv0S, hv0S, hv0c⟩
    have hC0_nc : ¬ (G.induce (C0 : Set (Fin n))).Colorable ((l - 2) * gbound k + 1) := fun ⟨c⟩ =>
      hcomp_nc ⟨SimpleGraph.Coloring.mk
        (fun u => c ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.1.2, u.2⟩⟩)
        fun {a b} hadj => c.valid (show G.Adj a.1.1 b.1.1 from hadj)⟩
    have hC1_ex : ∃ C1 : Finset (Fin n), C1 ⊆ C0.erase v0 ∧
        (G.induce (C1 : Set (Fin n))).Connected ∧
        (∃ u ∈ C1, G.Adj v0 u) ∧
        ¬ (G.induce (C1 : Set (Fin n))).Colorable ((l - 2) * gbound k) := by
      let R1 := C0.erase v0
      have hR1_nc : ¬ (G.induce (R1 : Set (Fin n))).Colorable ((l - 2) * gbound k) := by
        intro hcol
        refine hC0_nc ?_
        have h1 : (G.induce (C0 : Set (Fin n))).Colorable ((l - 2) * gbound k + 1) :=
          colorable_add_of_union (G.induce (C0 : Set (Fin n)))
            {u | u.1 ∈ R1} {u | u.1 = v0} ((l - 2) * gbound k) 1
            (fun u => by
              by_cases h : u.1 = v0
              · exact Or.inr h
              · exact Or.inl (Finset.mem_erase.mpr ⟨h, u.2⟩))
            (let ⟨c⟩ := hcol; ⟨SimpleGraph.Coloring.mk (fun u => c ⟨u.1.1, u.2⟩)
              fun hadj => c.valid hadj⟩)
            ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) fun {a b} hab _ => by
              have ha : a.1.1 = v0 := a.2
              have hb : b.1.1 = v0 := b.2
              have hab' : G.Adj a.1.1 b.1.1 := hab
              rw [ha, hb] at hab'
              exact G.loopless.irrefl v0 hab'⟩
        exact h1
      obtain ⟨c1, hc1_nc⟩ := exists_component_not_colorable (G.induce (R1 : Set (Fin n)))
        ((l - 2) * gbound k) hR1_nc
      let C1 : Finset (Fin n) := R1.filter fun v =>
        ∃ hv : v ∈ R1, (G.induce (R1 : Set (Fin n))).connectedComponentMk ⟨v, hv⟩ = c1
      have hC1_conn : (G.induce (C1 : Set (Fin n))).Connected := by
        have hconn := connected_induce_component (G.induce (R1 : Set (Fin n))) c1
        obtain ⟨u0⟩ := hconn.nonempty
        have hneC1 : Nonempty (C1 : Set (Fin n)) :=
          ⟨⟨u0.1.1, Finset.mem_filter.mpr ⟨u0.1.2, u0.1.2, u0.2⟩⟩⟩
        refine @SimpleGraph.Connected.mk _ _ ?_ hneC1
        intro a b
        obtain ⟨_, haR, hac⟩ := Finset.mem_filter.mp a.2
        obtain ⟨_, hbR, hbc⟩ := Finset.mem_filter.mp b.2
        obtain ⟨pw⟩ := hconn.preconnected ⟨⟨a.1, haR⟩, hac⟩ ⟨⟨b.1, hbR⟩, hbc⟩
        let homC : (G.induce (R1 : Set (Fin n))).induce c1.supp →g
            G.induce (C1 : Set (Fin n)) :=
          ⟨fun z => ⟨z.1.1, Finset.mem_filter.mpr ⟨z.1.2, z.1.2, z.2⟩⟩, fun h => h⟩
        exact ⟨pw.map homC⟩
      have hC1_adj : ∃ u ∈ C1, G.Adj v0 u := by
        obtain ⟨⟨z, hzC1⟩⟩ := hC1_conn.nonempty
        obtain ⟨hzR1, _, hzc1⟩ := Finset.mem_filter.mp hzC1
        have hzC0 : z ∈ C0 := Finset.mem_of_mem_erase hzR1
        obtain ⟨hzS, _, hzc0⟩ := Finset.mem_filter.mp hzC0
        obtain ⟨pw⟩ := SimpleGraph.ConnectedComponent.exact (hv0c.trans hzc0.symm)
        have hlast_step : ∀ {x : {v // v ∈ (S : Set (Fin n))}}
            (qw : (G.induce (S : Set (Fin n))).Walk ⟨v0, hv0S⟩ x),
            x.1 ∈ C0 → ∀ hxR : x.1 ∈ R1,
              ∃ (u : Fin n) (huR : u ∈ R1), G.Adj v0 u ∧
                (G.induce (R1 : Set (Fin n))).Reachable ⟨u, huR⟩ ⟨x.1, hxR⟩ := by
          intro x qw
          suffices ∀ {y x : {v // v ∈ (S : Set (Fin n))}}
              (qw : (G.induce (S : Set (Fin n))).Walk y x),
              (∀ w ∈ qw.support, w.1 ∈ C0) → y.1 = v0 → ∀ hxR : x.1 ∈ R1,
                ∃ (u : Fin n) (huR : u ∈ R1), G.Adj v0 u ∧
                  (G.induce (R1 : Set (Fin n))).Reachable ⟨u, huR⟩ ⟨x.1, hxR⟩ by
            intro _ hxR
            refine this qw (fun w hw => Finset.mem_filter.mpr ⟨w.2, w.2, ?_⟩) rfl hxR
            exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨qw.takeUntil w hw⟩).symm.trans hv0c
          intro y x qw
          induction hql : qw.length using Nat.strong_induction_on generalizing y qw with
          | h m ihm =>
          cases qw with
          | nil => intro _ hy hxR; exact absurd hy (Finset.ne_of_mem_erase hxR)
          | @cons a b c hab rest =>
            intro hmem ha hxR
            have hml : rest.length < m := by
              simp only [SimpleGraph.Walk.length_cons] at hql; omega
            have hmem' : ∀ w ∈ rest.support, w.1 ∈ C0 :=
              fun w hw => hmem w (List.mem_cons_of_mem _ hw)
            by_cases hb : b.1 = v0
            · exact ihm rest.length hml rest rfl hmem' hb hxR
            · by_cases hvisit : ∃ w ∈ rest.support, w.1 = v0
              · obtain ⟨w, hw, hwv⟩ := hvisit
                have hdl : (rest.dropUntil w hw).length ≤ rest.length := by
                  have hts := congrArg SimpleGraph.Walk.length (rest.take_spec hw)
                  rw [SimpleGraph.Walk.length_append] at hts; omega
                exact ihm _ (lt_of_le_of_lt hdl hml) (rest.dropUntil w hw) rfl
                  (fun z hz => hmem' z
                    (SimpleGraph.Walk.support_dropUntil_subset_support rest hw hz))
                  hwv hxR
              · have hbR : b.1 ∈ R1 := Finset.mem_erase.mpr
                  ⟨hb, hmem b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))⟩
                have hstay : ∀ {p q : {v // v ∈ (S : Set (Fin n))}}
                    (rw : (G.induce (S : Set (Fin n))).Walk p q)
                    (hp : p.1 ∈ R1) (hq : q.1 ∈ R1),
                    (∀ z ∈ rw.support, z.1 ∈ R1) →
                    (G.induce (R1 : Set (Fin n))).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
                  intro p q rw; induction rw with
                  | @nil u0 =>
                    intro hp _ _
                    exact SimpleGraph.Reachable.refl (⟨u0.1, hp⟩ : (R1 : Set (Fin n)))
                  | @cons p1 p2 p3 hp12 r2 ihr2 =>
                    intro hp1 hp3 hall
                    have hp2 : p2.1 ∈ R1 := hall p2 (List.mem_cons_of_mem _
                      (SimpleGraph.Walk.start_mem_support r2))
                    exact (SimpleGraph.Adj.reachable
                      (show (G.induce (R1 : Set (Fin n))).Adj ⟨p1.1, hp1⟩ ⟨p2.1, hp2⟩
                        from hp12)).trans (ihr2 hp2 hp3 fun z hz => hall z (List.mem_cons_of_mem _
                          hz))
                refine ⟨b.1, hbR, ha ▸ hab, hstay rest hbR hxR fun z hz =>
                  Finset.mem_erase.mpr ⟨fun hc => hvisit ⟨z, hz, hc⟩, hmem' z hz⟩⟩
        obtain ⟨u, huR1, hv0u, hreach⟩ := hlast_step pw hzC0 hzR1
        refine ⟨u, Finset.mem_filter.mpr ⟨huR1, huR1, ?_⟩, hv0u⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hzc1
      refine ⟨C1, Finset.Subset.trans (Finset.filter_subset _ R1) Finset.Subset.rfl,
        hC1_conn, hC1_adj, fun ⟨c⟩ => hc1_nc ⟨SimpleGraph.Coloring.mk
          (fun u => c ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.1.2, u.2⟩⟩)
          fun hadj => c.valid hadj⟩⟩
    obtain ⟨C1, hC1_sub, hC1_conn, hC1_adj, hC1_nc⟩ := hC1_ex
    have hchain : ∀ (t : ℕ) (ht : t ≤ l - 2),
        ∀ (pref : Fin (t + 1) → Fin n) (C : Finset (Fin n)),
          C ⊆ S → (∀ i : Fin (t + 1), pref i ∈ S ∧ pref i ∉ C) →
          Function.Injective pref →
          (∀ i j : Fin (t + 1), G.Adj (pref i) (pref j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) →
          (∀ (i : Fin (t + 1)) (u : Fin n), u ∈ C → i.1 < t → ¬ G.Adj (pref i) u) →
          (G.induce (C : Set (Fin n))).Connected →
          (∃ u ∈ C, G.Adj (pref (Fin.last t)) u) →
          ¬ (G.induce (C : Set (Fin n))).Colorable ((l - 2 - t) * gbound k) →
          False := by
      intro t ht
      obtain ⟨rem, hrem⟩ : ∃ rem, rem = l - 2 - t := ⟨l - 2 - t, rfl⟩
      induction rem generalizing t with
      | zero =>
        intro pref C _ hpref_out hpref_inj hpref_adj hpref_no _ ⟨u, huC, hadj_u⟩ _
        have htl : t + 2 = l := by omega
        let f : Fin (t + 2) → Fin n := Fin.snoc pref u
        have hf_inj : Function.Injective f := by
          intro i j
          refine Fin.lastCases ?_ (fun a => ?_) i
          · refine Fin.lastCases (fun _ => rfl) (fun b hij => ?_) j
            have heq : u = pref b := by simpa only [f, Fin.snoc_last, Fin.snoc_castSucc] using hij
            exact absurd (heq ▸ huC) (hpref_out b).2
          · refine Fin.lastCases (fun hij => ?_) (fun b hij => ?_) j
            · have heq : pref a = u := by simpa only [f, Fin.snoc_castSucc, Fin.snoc_last] using hij
              exact absurd (heq.symm ▸ huC) (hpref_out a).2
            · have heq : pref a = pref b := by simpa only [f, Fin.snoc_castSucc] using hij
              exact congrArg Fin.castSucc (hpref_inj heq)
        have hf_adj : ∀ i j : Fin (t + 2),
            G.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
          intro i j
          refine Fin.lastCases ?_ (fun a => ?_) i
          · refine Fin.lastCases ?_ (fun b => ?_) j
            · simp [f, Fin.last]
            · simp only [f, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
              by_cases hbt : b.1 = t
              · have hbl : b = Fin.last t := Fin.ext hbt
                rw [hbl, Fin.val_last]; exact ⟨fun _ => Or.inr rfl, fun _ => hadj_u.symm⟩
              · have hblt : b.1 < t := by omega
                exact ⟨fun hc => absurd hc.symm (hpref_no b u huC hblt), fun hc => by omega⟩
          · refine Fin.lastCases ?_ (fun b => ?_) j
            · simp only [f, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
              by_cases hat : a.1 = t
              · have hal : a = Fin.last t := Fin.ext hat
                rw [hal, Fin.val_last]; exact ⟨fun _ => Or.inl rfl, fun _ => hadj_u⟩
              · have halt : a.1 < t := by omega
                exact ⟨fun hc => absurd hc (hpref_no a u huC halt), fun hc => by omega⟩
            · simpa [f] using hpref_adj a b
        refine hpf ⟨f ∘ Fin.cast htl.symm, hf_inj.comp (Fin.cast_injective _), fun i j => ?_⟩
        simpa using hf_adj (Fin.cast htl.symm i) (Fin.cast htl.symm j)
      | succ rem ihr =>
        intro pref C hCS hpref_out hpref_inj hpref_adj hpref_no hCconn hCex hCnc
        let vt := pref (Fin.last t)
        have hvtS : vt ∈ S := (hpref_out (Fin.last t)).1
        let Nvt : Finset (Fin n) := C.filter fun u => G.Adj vt u
        have hNvt_cf : (G.induce (Nvt : Set (Fin n))).CliqueFree (k + 2) := by
          intro cl hcl
          let vtS : {x // x ∈ (S : Set (Fin n))} := ⟨vt, hvtS⟩
          let toS : {x // x ∈ (Nvt : Set (Fin n))} → {x // x ∈ (S : Set (Fin n))} :=
            fun u => ⟨u.1, hCS (Finset.mem_filter.mp u.2).1⟩
          have htoS_inj : Function.Injective toS := fun a b h =>
            Subtype.ext (congrArg (fun z : {x // x ∈ (S : Set (Fin n))} => z.1) h)
          let clS : Finset {x // x ∈ (S : Set (Fin n))} := insert vtS (cl.image toS)
          have hnot : vtS ∉ cl.image toS := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro u _ hc
            have huv : u.1 = vt := congrArg (fun z : {x // x ∈ (S : Set (Fin n))} => z.1) hc
            exact G.loopless.irrefl vt (huv ▸ (Finset.mem_filter.mp u.2).2)
          refine hcfS clS ⟨fun x hx y hy hxy => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hx'
            · rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact absurd rfl hxy
              · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
                exact (Finset.mem_filter.mp b.2).2
            · rcases Finset.mem_insert.mp hy with rfl | hy'
              · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
                exact (Finset.mem_filter.mp a.2).2.symm
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
                exact hcl.1 ha hb (fun hc => hxy (congrArg toS hc))
          · rw [Finset.card_insert_of_notMem hnot,
              Finset.card_image_of_injective cl htoS_inj, hcl.2]
        have hNvt_col : (G.induce (Nvt : Set (Fin n))).Colorable (gbound k) := ihk Nvt hNvt_cf
        let C' : Finset (Fin n) := C \ Nvt
        have hC'_nc : ¬ (G.induce (C' : Set (Fin n))).Colorable (rem * gbound k) := by
          intro hc'
          refine hCnc ?_
          have hsum : (G.induce (C : Set (Fin n))).Colorable (gbound k + rem * gbound k) :=
            colorable_add_of_union (G.induce (C : Set (Fin n)))
              {u | u.1 ∈ Nvt} {u | u.1 ∈ C'} (gbound k) (rem * gbound k)
              (fun u => by
                by_cases h : u.1 ∈ Nvt
                · exact Or.inl h
                · exact Or.inr (Finset.mem_sdiff.mpr ⟨u.2, h⟩))
              (let ⟨c1⟩ := hNvt_col; ⟨SimpleGraph.Coloring.mk (fun u => c1 ⟨u.1.1, u.2⟩)
                fun hadj => c1.valid hadj⟩)
              (let ⟨c2⟩ := hc'; ⟨SimpleGraph.Coloring.mk (fun u => c2 ⟨u.1.1, u.2⟩)
                fun hadj => c2.valid hadj⟩)
          have heq : gbound k + rem * gbound k = (l - 2 - t) * gbound k := by
            rw [← hrem, Nat.succ_mul, add_comm]
          rwa [heq] at hsum
        obtain ⟨cnext, hcn_nc⟩ := exists_component_not_colorable (G.induce (C' : Set (Fin n)))
          (rem * gbound k) hC'_nc
        let Cnext : Finset (Fin n) := C'.filter fun u =>
          ∃ hu : u ∈ C', (G.induce (C' : Set (Fin n))).connectedComponentMk ⟨u, hu⟩ = cnext
        have hCn_conn : (G.induce (Cnext : Set (Fin n))).Connected := by
          have hc := connected_induce_component (G.induce (C' : Set (Fin n))) cnext
          obtain ⟨u0⟩ := hc.nonempty
          refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_)
            ⟨⟨u0.1.1, Finset.mem_filter.mpr ⟨u0.1.2, u0.1.2, u0.2⟩⟩⟩
          obtain ⟨_, ha', hac⟩ := Finset.mem_filter.mp a.2
          obtain ⟨_, hb', hbc⟩ := Finset.mem_filter.mp b.2
          obtain ⟨pw⟩ := hc.preconnected ⟨⟨a.1, ha'⟩, hac⟩ ⟨⟨b.1, hb'⟩, hbc⟩
          let homCn : (G.induce (C' : Set (Fin n))).induce cnext.supp →g
              G.induce (Cnext : Set (Fin n)) :=
            { toFun := fun z => ⟨z.1.1, Finset.mem_filter.mpr ⟨z.1.2, z.1.2, z.2⟩⟩
              map_rel' := fun h => h }
          exact ⟨pw.map homCn⟩
        have hex_bridge : ∃ vnext ∈ Nvt, ∃ u ∈ Cnext, G.Adj vnext u := by
          obtain ⟨⟨z, hzCn⟩⟩ := hCn_conn.nonempty
          obtain ⟨hzC', _, hzc⟩ := Finset.mem_filter.mp hzCn
          have hzC : z ∈ C := (Finset.mem_sdiff.mp hzC').1
          obtain ⟨w0, hw0C, hvw0⟩ := hCex
          have hw0N : w0 ∈ Nvt := Finset.mem_filter.mpr ⟨hw0C, hvw0⟩
          obtain ⟨pw⟩ := hCconn.preconnected ⟨w0, hw0C⟩ ⟨z, hzC⟩
          let pwG : G.Walk w0 z := pw.map (SimpleGraph.Embedding.induce (C : Set (Fin n))).toHom
          obtain ⟨vn, u, huC', hvnN, hvnu, hreach⟩ := walk_exit_bridge G
            (Nvt : Set (Fin n)) (C' : Set (Fin n))
            (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 h1) pwG.length pwG rfl hw0N hzC'
            (fun x hx => by
              change x ∈ (pw.map (SimpleGraph.Embedding.induce
                (C : Set (Fin n))).toHom).support at hx
              rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
              obtain ⟨xc, _, rfl⟩ := hx
              by_cases hxN : xc.1 ∈ Nvt
              · exact Or.inl hxN
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨xc.2, hxN⟩))
          exact ⟨vn, hvnN, u, Finset.mem_filter.mpr ⟨huC', huC',
            (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hzc⟩, hvnu⟩
        obtain ⟨vnext, hvnN, u_br, hubr, hvnu⟩ := hex_bridge
        obtain ⟨hvnC, hvt_vn⟩ := Finset.mem_filter.mp hvnN
        have hCn_sub_C : Cnext ⊆ C :=
          Finset.Subset.trans (Finset.filter_subset _ C') Finset.sdiff_subset
        let pref' : Fin (t + 2) → Fin n := Fin.snoc pref vnext
        refine ihr (t + 1) (by omega) (by omega) pref' Cnext (Finset.Subset.trans hCn_sub_C hCS)
          ?_ ?_ ?_ ?_ hCn_conn ⟨u_br, hubr, by simpa [pref'] using hvnu⟩
          (fun ⟨c⟩ => by
            rw [show l - 2 - (t + 1) = rem by omega] at c
            exact hcn_nc ⟨SimpleGraph.Coloring.mk
              (fun u => c ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.1.2, u.2⟩⟩)
              fun hadj => c.valid hadj⟩)
        · intro i; refine Fin.lastCases ?_ (fun a => ?_) i
          · simp only [pref', Fin.snoc_last]
            exact ⟨hCS hvnC, fun hc => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 hvnN⟩
          · simp only [pref', Fin.snoc_castSucc]
            exact ⟨(hpref_out a).1, fun hc => (hpref_out a).2 (hCn_sub_C hc)⟩
        · intro i j
          refine Fin.lastCases ?_ (fun a => ?_) i
          · refine Fin.lastCases (fun _ => rfl) (fun b hij => ?_) j
            have heq : vnext = pref b := by
              simpa only [pref', Fin.snoc_last, Fin.snoc_castSucc] using hij
            exact absurd (heq ▸ hvnC) (hpref_out b).2
          · refine Fin.lastCases (fun hij => ?_) (fun b hij => ?_) j
            · have heq : pref a = vnext := by
                simpa only [pref', Fin.snoc_castSucc, Fin.snoc_last] using hij
              exact absurd (heq.symm ▸ hvnC) (hpref_out a).2
            · have heq : pref a = pref b := by simpa only [pref', Fin.snoc_castSucc] using hij
              exact congrArg Fin.castSucc (hpref_inj heq)
        · intro i j
          refine Fin.lastCases ?_ (fun a => ?_) i
          · refine Fin.lastCases (by simp [pref', Fin.last]) (fun b => ?_) j
            simp only [pref', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            by_cases hbt : b.1 = t
            · have hbl : b = Fin.last t := Fin.ext hbt
              rw [hbl, Fin.val_last]; exact ⟨fun _ => Or.inr rfl, fun _ => hvt_vn.symm⟩
            · exact ⟨fun hc => absurd hc.symm (hpref_no b vnext hvnC (by omega)),
                fun hc => by omega⟩
          · refine Fin.lastCases ?_ (fun b => ?_) j
            · simp only [pref', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
              by_cases hat : a.1 = t
              · have hal : a = Fin.last t := Fin.ext hat
                rw [hal, Fin.val_last]; exact ⟨fun _ => Or.inl rfl, fun _ => hvt_vn⟩
              · exact ⟨fun hc => absurd hc (hpref_no a vnext hvnC (by omega)),
                fun hc => by omega⟩
            · simpa [pref'] using hpref_adj a b
        · intro i u hu hi
          revert hi
          refine Fin.lastCases (fun hi' => by rw [Fin.val_last] at hi'; omega)
            (fun a hi' => ?_) i
          simp only [pref', Fin.snoc_castSucc]
          by_cases hat : a.1 = t
          · have hal : a = Fin.last t := Fin.ext hat; subst hal
            intro hc
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
              (Finset.mem_filter.mpr ⟨hCn_sub_C hu, hc⟩)
          · exact hpref_no a u (hCn_sub_C hu) (by rw [Fin.val_castSucc] at hi'; omega)
    have hC1_S : C1 ⊆ S := Finset.Subset.trans hC1_sub
      (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ S))
    exact hchain 0 (Nat.zero_le _) (fun _ => v0) C1 hC1_S
      (fun _ => ⟨hv0S, fun hc => Finset.ne_of_mem_erase (hC1_sub hc) rfl⟩)
      (fun i j _ => Fin.ext (by have := i.2; have := j.2; omega))
      (fun i j => by
        have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
        subst hij
        exact ⟨fun hc => (G.loopless.irrefl v0 hc).elim, fun hc => by omega⟩)
      (fun i _ _ hi => by omega) hC1_conn hC1_adj (by simpa using hC1_nc)

/-- Affirmative resolution of Erdos Problem 640 on the class of induced-`P_l`-free graphs: for
every `l ≥ 2` and `k ≥ 3`, every finite induced-`P_l`-free graph `G` with no odd cycle of induced
chromatic number at least `k` satisfies `χ(G) ≤ (l - 1) ^ (2 * (k / 2) - 1)`. -/
theorem chromaticNumber_le_of_inducedPathFree_and_not_oddCycle {n : ℕ} (G : SimpleGraph (Fin n))
    (l k : ℕ) (hl : 2 ≤ l) (hk : 3 ≤ k)
    (hpf : IsInducedPathFree G l) (hno : ¬ HasHighChromaticOddCycle G k) :
    G.chromaticNumber ≤ (((l - 1) ^ (2 * (k / 2) - 1) : ℕ) : ℕ∞) := by
  let w : ℕ := 2 * (k / 2)
  have hw1 : 1 ≤ w := by omega
  have hodd_w1 : Odd (w + 1) := ⟨k / 2, rfl⟩
  have hwk : k ≤ w + 1 := by omega
  refine chromaticNumber_le_of_inducedPathFree G l w hl hw1 hpf fun s hs => ?_
  have hcard : s.card = w + 1 := hs.2
  have hw3 : 3 ≤ w + 1 := by omega
  let es : Fin (w + 1) ≃ {x // x ∈ s} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let f : Fin (w + 1) → Fin n := fun i => (es i).1
  have hf_inj : Function.Injective f := fun i j h => es.injective (Subtype.ext h)
  have hf_adj : ∀ i j : Fin (w + 1), i ≠ j → G.Adj (f i) (f j) := fun i j hij =>
    hs.1 (es i).2 (es j).2 (fun hc => hij (hf_inj hc))
  let chain : List (Fin n) := (List.finRange (w + 1)).map f
  have hch_ne : chain ≠ [] := by simp [chain]
  have hch_nd : chain.Nodup := (List.nodup_finRange (w + 1)).map hf_inj
  have hch_adj : chain.IsChain G.Adj := by
    rw [List.isChain_map]
    have hfr : (List.finRange (w + 1)).Pairwise (· ≠ ·) := List.nodup_finRange (w + 1)
    exact List.Pairwise.isChain (hfr.imp fun hne => hf_adj _ _ hne)
  obtain ⟨u, v, q, hqp, hqs⟩ := walk_of_chain_nodup G chain hch_ne hch_nd hch_adj
  have hu : u = f 0 := by
    have := congrArg List.head? hqs
    rw [← SimpleGraph.Walk.cons_tail_support] at this
    simp only [List.head?_cons, chain, List.finRange_succ, List.map_cons, Option.some.injEq] at this
    exact this
  have hv : v = f (Fin.last w) := by
    have := congrArg List.getLast? hqs
    rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil q),
      SimpleGraph.Walk.getLast_support, List.getLast?_eq_some_getLast hch_ne] at this
    have hgl : chain.getLast hch_ne = f (Fin.last w) := by
      have hne' : List.finRange (w + 1) ≠ [] := by simp
      rw [List.getLast_map hch_ne]
      congr 1
      have hlen : (List.finRange (w + 1)).length = w + 1 := List.length_finRange
      rw [List.getLast_eq_getElem hne']
      simp [hlen, Fin.last]
    exact (Option.some.inj this).trans hgl
  have hvu : G.Adj v u := by
    rw [hv, hu]; exact hf_adj (Fin.last w) 0 (fun hc => by
      have hcv := congrArg Fin.val hc; simp only [Fin.val_last, Fin.val_zero] at hcv; omega)
  let cyc : G.Walk v v := SimpleGraph.Walk.cons hvu q
  have hql : q.length = w := by
    have hlen_c := congrArg List.length hqs
    simp only [SimpleGraph.Walk.length_support, chain, List.length_map,
      List.length_finRange] at hlen_c
    omega
  have hcyc_c : cyc.IsCycle := by
    refine (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr ⟨hqp, fun he => ?_⟩
    cases q with
    | nil => rw [SimpleGraph.Walk.length_nil] at hql; omega
    | @cons _ y _ huy r2 =>
      rcases List.mem_cons.mp he with h1 | h1
      · rcases Sym2.eq_iff.mp h1 with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact G.loopless.irrefl v (e1 ▸ hvu)
        · cases r2 with
          | nil =>
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hql; omega
          | cons _ r3 =>
            have hnd := hqp.support_nodup
            have hend : y ∈ r3.support := e1 ▸ SimpleGraph.Walk.end_mem_support r3
            rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hend
      · have hy_mem : u ∈ r2.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges r2 h1
        exact (List.nodup_cons.mp hqp.support_nodup).1 hy_mem
  refine hno ⟨v, cyc, hcyc_c, by simpa [cyc, hql] using hodd_w1, ?_⟩
  have hclique_not_col : ¬ (G.induce {x | x ∈ cyc.support}).Colorable w := by
    rintro ⟨col⟩
    have hmem : ∀ i : Fin (w + 1), f i ∈ cyc.support := fun i =>
      List.mem_cons_of_mem v (by rw [hqs]; exact List.mem_map_of_mem (List.mem_finRange i))
    let g : Fin (w + 1) → Fin w := fun i => col ⟨f i, hmem i⟩
    have hg_inj : Function.Injective g := fun i j hij => by
      by_contra hne
      exact @SimpleGraph.Coloring.valid _ _ _ col ⟨f i, hmem i⟩ ⟨f j, hmem j⟩ (hf_adj i j hne) hij
    have hcl := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcl; omega
  have hgt_w : ((w + 1 : ℕ) : ℕ∞) ≤ (G.induce {x | x ∈ cyc.support}).chromaticNumber := by
    by_contra hlt
    have hle : (G.induce {x | x ∈ cyc.support}).chromaticNumber ≤ (w : ℕ∞) := by
      cases h : (G.induce {x | x ∈ cyc.support}).chromaticNumber with
      | top => exact absurd (h ▸ le_top) hlt
      | coe c =>
        have : c < w + 1 := by rw [h] at hlt; exact_mod_cast not_le.mp hlt
        exact_mod_cast (show c ≤ w by omega)
    exact hclique_not_col ((SimpleGraph.chromaticNumber_le_iff_colorable (n := w)).mp hle)
  exact le_trans (by exact_mod_cast hwk) hgt_w

end Erdos640

/-- Unconditional disproof of `Erdos640.erdos_640` (Erdos Problem 640). -/
theorem OMA.disproof : ¬ (type_of% @Erdos640.erdos_640) := Erdos640.not_erdos_640
