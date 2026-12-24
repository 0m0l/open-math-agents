import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-
The Steenrod square of degree four is surjective from degree 7 to degree 11 on the mod-two
cohomology of RP^11.

* Cup: the parity-split cup-i products satisfy their coboundary identity on every simplicial set.
* Sq: the natural square of degree four on simplicial cohomology in degree 7. On the bar model of
  the group of order two its value on the alternating simplex of dimension 11 is a sum over the
  eight-element subsets of twelve labels, which the kernel evaluates to one.
* Cls: a simplicial classifying map of RP^11 is nonzero on top cohomology.
* Rp: the top cohomology of RP^11 is at most one-dimensional.
-/
-- Credit: @bigdegenenergy

section PartA


-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Cup

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial BigOperators
open Opposite

noncomputable section

abbrev F := ModuleCat.of (ZMod 2) (ZMod 2)
abbrev K (X : SSet.{0}) := X.chainComplex (op F)
abbrev C (X : SSet.{0}) := (K X).unop

def removeParity {m : ℕ} (s : Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  s.filter fun v => (v.val + (s.sort (· ≤ ·)).idxOf v) % 2 = p

def face {d m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = d + 1) :
    ⦋d⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom (s.orderEmbOfFin h).toOrderHom

def faceValue {X : SSet.{0}} {d m : ℕ} (c : X _⦋d⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) : ZMod 2 :=
  if h : s.card = d + 1 then c (X.map (face s h).op x) else 0

def cupValue {X : SSet.{0}} {r s m : ℕ} (a : X _⦋r⦌ → ZMod 2)
    (b : X _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) : ZMod 2 :=
  if m ≤ r + s then
    ∑ u ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (m + m - (r + s)),
      faceValue a (Finset.univ \ removeParity u 0) x *
        faceValue b (Finset.univ \ removeParity u 1) x
  else 0

def eval {X : SSet.{0}} {d : ℕ} (c : C X |>.X d) (x : X _⦋d⦌) : ZMod 2 :=
  (X.ιChainComplex (R := op F) x).unop c

def ofValues {X : SSet.{0}} {d : ℕ} (v : X _⦋d⦌ → ZMod 2) : C X |>.X d :=
  ((X.isColimitChainComplexXCofan (op F) d).desc
    (Cofan.mk (op F) fun x => (ModuleCat.ofHom
      (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x))).op)).unop (1 : ZMod 2)

def cup {X : SSet.{0}} {r s : ℕ} (m : ℕ)
    (a : (C X).X r) (b : (C X).X s) : (C X).X m :=
  ofValues (cupValue (eval a) (eval b))

abbrev delta {X : SSet.{0}} {d : ℕ} (a : (C X).X d) : (C X).X (d + 1) :=
  (C X).d d (d + 1) a

lemma eval_ofValues {X : SSet.{0}} {d : ℕ} (v : X _⦋d⦌ → ZMod 2)
    (x : X _⦋d⦌) : eval (ofValues v) x = v x := by
  let t := X.isColimitChainComplexXCofan (op F) d
  let s := Cofan.mk (op F) fun x => (ModuleCat.ofHom
    (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x))).op
  have h := t.fac s ⟨x⟩
  change X.ιChainComplex (R := op F) x ≫ t.desc s = _ at h
  have e := ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) (1 : ZMod 2)
  change eval (ofValues v) x =
    LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x) 1 at e
  exact e.trans (LinearMap.toSpanSingleton_apply_one _ _ _)

lemma cochain_ext {X : SSet.{0}} {d : ℕ} {c c' : C X |>.X d}
    (h : ∀ x, eval c x = eval c' x) : c = c' := by
  let k (y : C X |>.X d) : F ⟶ (C X).X d :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ y)
  have h₁ : (k c).op = (k c').op := by
    apply SSet.chainComplex_hom_ext
    intro x
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ((k c) ≫ (X.ιChainComplex x).unop).hom r =
      ((k c') ≫ (X.ιChainComplex x).unop).hom r
    let l : (C X).X d ⟶ F := (X.ιChainComplex (R := op F) x).unop
    change l.hom (r • c) = l.hom (r • c')
    rw [map_smul, map_smul]
    exact congrArg (r • ·) (h x)
  have e := congrArg (fun f : op ((C X).X d) ⟶ op F => f.unop.hom (1 : ZMod 2)) h₁
  change (1 : ZMod 2) • c = (1 : ZMod 2) • c' at e
  simpa only [one_smul] using e

lemma eval_add {X : SSet.{0}} {d : ℕ} (a b : (C X).X d) (x : X _⦋d⦌) :
    eval (a + b) x = eval a x + eval b x :=
  map_add ((X.ιChainComplex (R := op F) x).unop.hom) a b

lemma neg_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x := by
  have h : x + x = 0 := by
    have e : (1 + 1 : ZMod 2) = 0 := by decide
    rw [← one_smul (ZMod 2) x, ← add_smul, e, zero_smul]
  exact neg_eq_of_add_eq_zero_left h

lemma add_self_zmod2 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma signedF2 {M N : (ModuleCat (ZMod 2))ᵒᵖ} (a : M ⟶ N) (j : ℕ) :
    (-1 : ℤ) ^ j • a = a := by
  have hneg : -a = a := by
    apply Quiver.Hom.unop_inj
    rw [unop_neg]
    apply ModuleCat.hom_ext
    ext x
    exact neg_self (a.unop x)
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, ih, neg_one_zsmul, hneg]

lemma eval_delta {X : SSet.{0}} {d : ℕ} (a : (C X).X d) (x : X _⦋d + 1⦌) :
    eval (delta a) x = ∑ i : Fin (d + 2), eval a (X.δ i x) := by
  have hd : X.ιChainComplex (R := op F) x ≫ (K X).d (d + 1) d =
      ∑ i : Fin (d + 2), X.ιChainComplex (R := op F) (X.δ i x) := by
    rw [SSet.ιChainComplex_d]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact signedF2 _ i.val
  have he := congrArg Quiver.Hom.unop hd
  rw [unop_comp, unop_sum] at he
  have hap := ConcreteCategory.congr_hom he a
  have hsum : ∀ (s : Finset (Fin (d + 2))) (g : Fin (d + 2) → (((K X).X d).unop ⟶ F)),
      (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  exact hap.trans (hsum Finset.univ _)

lemma face_comp_δ {r m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = r + 1)
    (i : Fin (m + 2)) :
    face s h ≫ SimplexCategory.δ i =
      face (s.map (Fin.succAboveOrderEmb i).toEmbedding) (by simp [h]) := by
  ext k
  have heq : (s.orderEmbOfFin h).trans (Fin.succAboveOrderEmb i) =
      (s.map (Fin.succAboveOrderEmb i).toEmbedding).orderEmbOfFin (by simp [h]) := by
    apply Finset.orderEmbOfFin_unique'
    intro x
    exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem s h x)
  exact congrArg (fun e : Fin (r + 1) ↪o Fin (m + 2) => (e k : ℕ)) heq

lemma δ_comp_face {r m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = r + 2)
    (j : Fin (r + 2)) :
    SimplexCategory.δ j ≫ face s h =
      face (s.erase (s.orderEmbOfFin h j))
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h j), h]; rfl) := by
  ext k
  have hmem : ∀ x : Fin (r + 1),
      (Fin.succAboveOrderEmb j).trans (s.orderEmbOfFin h) x ∈
        s.erase (s.orderEmbOfFin h j) := by
    intro x
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem s h _⟩
    intro heq
    exact Fin.succAbove_ne j x ((s.orderEmbOfFin h).injective heq)
  have heq : (Fin.succAboveOrderEmb j).trans (s.orderEmbOfFin h) =
      (s.erase (s.orderEmbOfFin h j)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h j), h]; rfl) :=
    Finset.orderEmbOfFin_unique' _ hmem
  exact congrArg (fun e : Fin (r + 1) ↪o Fin (m + 1) => (e k : ℕ)) heq

lemma faceValue_δ {X : SSet.{0}} {r m : ℕ} (c : X _⦋r⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (i : Fin (m + 2)) (x : X _⦋m + 1⦌) :
    faceValue c s (X.δ i x) =
      faceValue c (s.map (Fin.succAboveOrderEmb i).toEmbedding) x := by
  unfold faceValue
  have hcard : (s.map (Fin.succAboveOrderEmb i).toEmbedding).card = s.card := Finset.card_map _
  by_cases h : s.card = r + 1
  · have h' : (s.map (Fin.succAboveOrderEmb i).toEmbedding).card = r + 1 := hcard.trans h
    rw [dif_pos h, dif_pos h', SimplicialObject.δ_def]
    change c (X.map (face s h).op (X.map (SimplexCategory.δ i).op x)) = _
    rw [← Functor.map_comp_apply, ← op_comp, face_comp_δ]
  · have h' : (s.map (Fin.succAboveOrderEmb i).toEmbedding).card ≠ r + 1 := by
      rw [hcard]; exact h
    rw [dif_neg h, dif_neg h']

lemma faceValue_delta {X : SSet.{0}} {r m : ℕ} (c : (C X).X r)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) :
    faceValue (eval (delta c)) s x = ∑ v ∈ s, faceValue (eval c) (s.erase v) x := by
  by_cases h : s.card = r + 2
  · have h' : faceValue (eval (delta c)) s x =
        ∑ j : Fin (r + 2), faceValue (eval c) (s.erase (s.orderEmbOfFin h j)) x := by
      unfold faceValue
      rw [dif_pos h, eval_delta]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (s.erase (s.orderEmbOfFin h j)).card = r + 1 := by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h j), h]
        omega
      rw [dif_pos hj, SimplicialObject.δ_def]
      change eval c (X.map (SimplexCategory.δ j).op (X.map (face s h).op x)) = _
      rw [← Functor.map_comp_apply, ← op_comp, δ_comp_face]
    rw [h']
    refine Finset.sum_bij (fun j _ => s.orderEmbOfFin h j)
      (fun j _ => Finset.orderEmbOfFin_mem s h j)
      (fun j₁ _ j₂ _ he => (s.orderEmbOfFin h).injective he) ?_ (fun _ _ => rfl)
    intro v hv
    let iso := s.orderIsoOfFin h
    refine ⟨iso.symm ⟨v, hv⟩, Finset.mem_univ _, ?_⟩
    change ↑(iso (iso.symm ⟨v, hv⟩)) = v
    simp
  · unfold faceValue
    rw [dif_neg h]
    symm
    refine Finset.sum_eq_zero fun v hv => ?_
    have hne : (s.erase v).card ≠ r + 1 := by
      rw [Finset.card_erase_of_mem hv]
      have hpos : 0 < s.card := Finset.card_pos.2 ⟨v, hv⟩
      omega
    rw [dif_neg hne]

lemma idxOf_sort_eq_card_filter {n : ℕ} (u : Finset (Fin n)) {v : Fin n} (hv : v ∈ u) :
    (u.sort (· ≤ ·)).idxOf v = (u.filter (· < v)).card := by
  let iso := u.orderIsoOfFin rfl
  let k : Fin u.card := iso.symm ⟨v, hv⟩
  have hk : (k : ℕ) = (u.sort (· ≤ ·)).idxOf v :=
    Finset.orderIsoOfFin_symm_apply u rfl ⟨v, hv⟩
  rw [← hk]
  have hcard : (Finset.univ.filter (· < k)).card = (k : ℕ) := by
    have heq : Finset.univ.filter (· < k) = Finset.Iio k := by
      ext j; simp [Finset.mem_Iio]
    rw [heq, Fin.card_Iio]
  rw [← hcard]
  refine Finset.card_bij (fun i _ => (iso i).val) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨(iso i).property, ?_⟩
    have hlt : iso i < iso k := iso.strictMono hi.2
    have hlt' : (iso i).val < (iso k).val := hlt
    simpa [iso, k] using hlt'
  · intro i₁ _ i₂ _ he
    exact iso.injective (Subtype.ext he)
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨iso.symm ⟨w, hw.1⟩, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← iso.strictMono.lt_iff_lt]
    simpa [iso, k] using hw.2

lemma val_eq_card_filter_lt {n : ℕ} (v : Fin n) :
    v.val = ((Finset.univ : Finset (Fin n)).filter (· < v)).card := by
  have heq : (Finset.univ : Finset (Fin n)).filter (· < v) = Finset.Iio v := by
    ext j; simp [Finset.mem_Iio]
  rw [heq, Fin.card_Iio]

lemma val_eq_card_filter_sum {n : ℕ} (u : Finset (Fin n)) (v : Fin n) :
    v.val = (u.filter (· < v)).card + ((Finset.univ \ u).filter (· < v)).card := by
  have hsplit : (Finset.univ : Finset (Fin n)).filter (· < v) =
      u.filter (· < v) ∪ (Finset.univ \ u).filter (· < v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (u.filter (· < v)) ((Finset.univ \ u).filter (· < v)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hw1 hw2
    exact hw2.1.2 hw1.1
  rw [val_eq_card_filter_lt v, hsplit, Finset.card_union_of_disjoint hdisj]

lemma removeParity_eq_filter {n : ℕ} (u : Finset (Fin n)) (p : ℕ) :
    removeParity u p =
      u.filter fun v => ((Finset.univ \ u).filter (· < v)).card % 2 = p := by
  ext v
  simp only [removeParity, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hmod⟩
    refine ⟨hv, ?_⟩
    rw [← hmod, idxOf_sort_eq_card_filter u hv, val_eq_card_filter_sum u v]
    omega
  · rintro ⟨hv, hmod⟩
    refine ⟨hv, ?_⟩
    rw [← hmod, idxOf_sort_eq_card_filter u hv, val_eq_card_filter_sum u v]
    omega

def oddPart {n : ℕ} (W : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∈ W ∨ (W.filter (· < v)).card % 2 = 1

def evenPart {n : ℕ} (W : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∈ W ∨ (W.filter (· < v)).card % 2 = 0

lemma sdiff_removeParity_zero {n : ℕ} (W : Finset (Fin n)) :
    Finset.univ \ removeParity (Finset.univ \ W) 0 = oddPart W := by
  rw [removeParity_eq_filter]
  have hWW : Finset.univ \ (Finset.univ \ W) = W := by ext v; simp
  rw [hWW]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, oddPart]
  by_cases hv : v ∈ W
  · simp [hv]
  · simp [hv]

lemma sdiff_removeParity_one {n : ℕ} (W : Finset (Fin n)) :
    Finset.univ \ removeParity (Finset.univ \ W) 1 = evenPart W := by
  rw [removeParity_eq_filter]
  have hWW : Finset.univ \ (Finset.univ \ W) = W := by ext v; simp
  rw [hWW]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, evenPart]
  by_cases hv : v ∈ W
  · simp [hv]
  · simp [hv]

lemma oddPart_union_evenPart {n : ℕ} (W : Finset (Fin n)) :
    oddPart W ∪ evenPart W = Finset.univ := by
  ext v
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, oddPart, evenPart, Finset.mem_filter,
    true_and]
  rcases Nat.mod_two_eq_zero_or_one (W.filter (· < v)).card with h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inr h)

lemma oddPart_inter_evenPart {n : ℕ} (W : Finset (Fin n)) :
    oddPart W ∩ evenPart W = W := by
  ext v
  simp only [Finset.mem_inter, oddPart, evenPart, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v ∈ W
  · simp [hv]
  · simp [hv]

lemma card_oddPart_add_evenPart {n : ℕ} (W : Finset (Fin n)) :
    (oddPart W).card + (evenPart W).card = n + W.card := by
  rw [← Finset.card_union_add_card_inter, oddPart_union_evenPart, oddPart_inter_evenPart,
    Finset.card_univ, Fintype.card_fin]

lemma cupValue_eq_sum_W {X : SSet.{0}} {r s m : ℕ} (hr : r ≤ m) (hs : s ≤ m)
    (a : X _⦋r⦌ → ZMod 2) (b : X _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) :
    cupValue a b x =
      ∑ W : Finset (Fin (m + 1)),
        faceValue a (oddPart W) x * faceValue b (evenPart W) x := by
  unfold cupValue
  by_cases hm : m ≤ r + s
  · rw [if_pos hm]
    have hbij :
        ∑ u ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (m + m - (r + s)),
          faceValue a (Finset.univ \ removeParity u 0) x *
            faceValue b (Finset.univ \ removeParity u 1) x =
        ∑ W ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
            (fun W => (Finset.univ \ W).card = m + m - (r + s)),
          faceValue a (oddPart W) x * faceValue b (evenPart W) x := by
      refine Finset.sum_bij (fun u _ => Finset.univ \ u) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_powersetCard] at hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : Finset.univ \ (Finset.univ \ u) = u := by ext v; simp
        rw [h1, hu.2]
      · intro u₁ _ u₂ _ he
        ext v
        have hv := iff_of_eq (congrArg (fun t => v ∈ t) he)
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not] at hv
        exact hv
      · intro W hW
        rw [Finset.mem_filter] at hW
        refine ⟨Finset.univ \ W, ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, hW.2⟩
        · ext v; simp
      · intro u _
        have h1 : u = Finset.univ \ (Finset.univ \ u) := by ext v; simp
        conv_lhs => rw [h1, sdiff_removeParity_zero, sdiff_removeParity_one]
    rw [hbij]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun W : Finset (Fin (m + 1)) => (Finset.univ \ W).card = m + m - (r + s))]
    have hzero :
        ∑ W ∈ Finset.univ.filter
            (fun W : Finset (Fin (m + 1)) => ¬ (Finset.univ \ W).card = m + m - (r + s)),
          faceValue a (oddPart W) x * faceValue b (evenPart W) x = 0 := by
      refine Finset.sum_eq_zero fun W hW => ?_
      rw [Finset.mem_filter] at hW
      by_cases h1 : (oddPart W).card = r + 1
      · by_cases h2 : (evenPart W).card = s + 1
        · exfalso
          apply hW.2
          have hcard := card_oddPart_add_evenPart W
          rw [h1, h2] at hcard
          have hsdiff : (Finset.univ \ W).card = m + 1 - W.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        · unfold faceValue
          rw [dif_neg h2, mul_zero]
      · unfold faceValue
        rw [dif_neg h1, zero_mul]
    rw [hzero, add_zero]
  · rw [if_neg hm]
    symm
    refine Finset.sum_eq_zero fun W _ => ?_
    by_cases h1 : (oddPart W).card = r + 1
    · by_cases h2 : (evenPart W).card = s + 1
      · exfalso
        have hcard := card_oddPart_add_evenPart W
        rw [h1, h2] at hcard
        by_cases hW : W = ∅
        · subst hW
          have he : oddPart (∅ : Finset (Fin (m + 1))) = ∅ := by ext v; simp [oddPart]
          rw [he, Finset.card_empty] at h1
          omega
        · have hpos : 0 < W.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hW)
          omega
      · unfold faceValue
        rw [dif_neg h2, mul_zero]
    · unfold faceValue
      rw [dif_neg h1, zero_mul]

lemma card_map_filter_lt {m : ℕ} (i : Fin (m + 2)) (W : Finset (Fin (m + 1))) (v : Fin (m + 1)) :
    ((W.map (Fin.succAboveOrderEmb i).toEmbedding).filter (· < Fin.succAboveOrderEmb i v)).card =
      (W.filter (· < v)).card := by
  have heq :
      (W.map (Fin.succAboveOrderEmb i).toEmbedding).filter (· < Fin.succAboveOrderEmb i v) =
        (W.filter (· < v)).map (Fin.succAboveOrderEmb i).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
      exact ⟨w, ⟨hw, (Fin.succAboveOrderEmb i).strictMono.lt_iff_lt.1 hlt⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (Fin.succAboveOrderEmb i).strictMono hlt⟩
  rw [heq, Finset.card_map]

lemma oddPart_map_succAbove {m : ℕ} (i : Fin (m + 2)) (W : Finset (Fin (m + 1))) :
    (oddPart W).map (Fin.succAboveOrderEmb i).toEmbedding =
      (oddPart (W.map (Fin.succAboveOrderEmb i).toEmbedding)).erase i := by
  let σ := Fin.succAboveOrderEmb i
  ext y
  rw [Finset.mem_erase]
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, oddPart, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Fin.succAbove_ne i v, ?_⟩
    rcases hv with hv | hmod
    · left; exact ⟨v, hv, rfl⟩
    · right; rw [card_map_filter_lt i W v]; exact hmod
  · rintro ⟨hyi, hy⟩
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hyi
    refine ⟨v, ?_, rfl⟩
    rcases hy with ⟨w, hw, heq⟩ | hmod
    · left; rw [σ.injective heq] at hw; exact hw
    · right; erw [card_map_filter_lt i W v] at hmod; exact hmod

lemma evenPart_map_succAbove {m : ℕ} (i : Fin (m + 2)) (W : Finset (Fin (m + 1))) :
    (evenPart W).map (Fin.succAboveOrderEmb i).toEmbedding =
      (evenPart (W.map (Fin.succAboveOrderEmb i).toEmbedding)).erase i := by
  let σ := Fin.succAboveOrderEmb i
  ext y
  rw [Finset.mem_erase]
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, evenPart, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Fin.succAbove_ne i v, ?_⟩
    rcases hv with hv | hmod
    · left; exact ⟨v, hv, rfl⟩
    · right; rw [card_map_filter_lt i W v]; exact hmod
  · rintro ⟨hyi, hy⟩
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hyi
    refine ⟨v, ?_, rfl⟩
    rcases hy with ⟨w, hw, heq⟩ | hmod
    · left; rw [σ.injective heq] at hw; exact hw
    · right; erw [card_map_filter_lt i W v] at hmod; exact hmod

lemma sum_map_succAbove {m : ℕ} (i : Fin (m + 2)) (f : Finset (Fin (m + 2)) → ZMod 2) :
    ∑ W : Finset (Fin (m + 1)), f (W.map (Fin.succAboveOrderEmb i).toEmbedding) =
      ∑ W : Finset (Fin (m + 2)), if i ∉ W then f W else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun W _ => W.map (Fin.succAboveOrderEmb i).toEmbedding) ?_ ?_ ?_ ?_
  · intro W _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, not_exists, not_and]
    intro v _ he
    exact Fin.succAbove_ne i v he
  · intro W₁ _ W₂ _ he
    exact Finset.map_injective _ he
  · intro W' hW'
    rw [Finset.mem_filter] at hW'
    refine ⟨Finset.univ.filter (fun v => Fin.succAboveOrderEmb i v ∈ W'), Finset.mem_univ _, ?_⟩
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hy
      have hyi : y ≠ i := fun h => hW'.2 (h ▸ hy)
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hyi
      exact ⟨v, hy, rfl⟩
  · intro _ _; rfl

lemma bool_split_count {α : Type*} [LinearOrder α] [DecidableEq α] :
    ∀ (n : ℕ) (U : Finset α), U.card = n → U.Nonempty → ∀ (f : α → Bool),
      (∑ j ∈ U, if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
        then (1 : ZMod 2) else 0) =
      (if ∀ v ∈ U, f v = true then (1 : ZMod 2) else 0) +
      (if ∀ v ∈ U, f v = false then (1 : ZMod 2) else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hcard hU f
    let M := U.max' hU
    let U' := U.erase M
    have hMmem : M ∈ U := Finset.max'_mem U hU
    have hUeq : U = insert M U' := (Finset.insert_erase hMmem).symm
    have hMnot : M ∉ U' := Finset.notMem_erase M U
    by_cases hU' : U'.Nonempty
    · have hcard' : U'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hMmem
      have hind := ih U'.card hcard' U' rfl hU' f
      have hM_cond :
          (∀ v ∈ U', (v < M → f v = true) ∧ (M < v → f v = false)) ↔
            ∀ v ∈ U', f v = true := by
        refine ⟨fun h v hv => (h v hv).1 ?_, fun h v hv => ⟨fun _ => h v hv, fun hlt => ?_⟩⟩
        · exact lt_of_le_of_ne (Finset.le_max' U v (Finset.mem_of_mem_erase hv))
            (Finset.ne_of_mem_erase hv)
        · exact absurd hlt (not_lt.2 (Finset.le_max' U v (Finset.mem_of_mem_erase hv)))
      have hj_cond : ∀ j ∈ U',
          (∀ v ∈ (insert M U').erase j, (v < j → f v = true) ∧ (j < v → f v = false)) ↔
            (∀ v ∈ U'.erase j, (v < j → f v = true) ∧ (j < v → f v = false)) ∧ f M = false := by
        intro j hj
        have hjlt : j < M :=
          lt_of_le_of_ne (Finset.le_max' U j (Finset.mem_of_mem_erase hj))
            (Finset.ne_of_mem_erase hj)
        have hjM : j ≠ M := Finset.ne_of_mem_erase hj
        have herase : (insert M U').erase j = insert M (U'.erase j) := by
          ext v
          by_cases hvM : v = M
          · subst hvM; simp [hjM.symm]
          · simp [Finset.mem_erase, Finset.mem_insert, hvM]
        rw [herase]
        constructor
        · intro h
          refine ⟨fun v hv => h v (Finset.mem_insert_of_mem hv),
            (h M (Finset.mem_insert_self _ _)).2 hjlt⟩
        · rintro ⟨h1, h2⟩ v hv
          rcases Finset.mem_insert.1 hv with rfl | hv'
          · exact ⟨fun hlt => absurd hjlt (lt_asymm hlt), fun _ => h2⟩
          · exact h1 v hv'
      conv_lhs => rw [hUeq, Finset.sum_insert hMnot, Finset.erase_insert hMnot]
      rw [if_congr hM_cond rfl rfl]
      have hsum' :
          ∑ j ∈ U', (if ∀ v ∈ (insert M U').erase j, (v < j → f v = true) ∧ (j < v → f v = false)
            then (1 : ZMod 2) else 0) =
          ∑ j ∈ U', (if (∀ v ∈ U'.erase j, (v < j → f v = true) ∧ (j < v → f v = false)) ∧
            f M = false then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun j hj => if_congr (hj_cond j hj) rfl rfl
      rw [hsum']
      cases hMval : f M
      · have htrue : ¬ ∀ v ∈ U, f v = true := fun h => by
          have := h M hMmem; rw [hMval] at this; exact Bool.false_ne_true this
        have hfalse : (∀ v ∈ U, f v = false) ↔ ∀ v ∈ U', f v = false := by
          conv_lhs => rw [hUeq]
          simp [hMval]
        simp only [and_true]
        rw [hind, if_neg htrue, if_congr hfalse rfl rfl, zero_add]
        rw [← add_assoc, add_self_zmod2, zero_add]
      · have hfalse : ¬ ∀ v ∈ U, f v = false := fun h => by
          have := h M hMmem; rw [hMval] at this; exact Bool.false_ne_true this.symm
        have htrue : (∀ v ∈ U, f v = true) ↔ ∀ v ∈ U', f v = true := by
          conv_lhs => rw [hUeq]
          simp [hMval]
        simp only [Bool.true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero,
          add_zero]
        rw [if_neg hfalse, if_congr htrue rfl rfl, add_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hU'
      have hU_sing : U = {M} := by rw [hUeq, hU']; rfl
      rw [hU_sing]
      simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.notMem_empty,
        false_implies, implies_true, ↓reduceIte, Finset.mem_singleton, forall_eq]
      cases f M <;> decide

lemma insert_filter_lt_card {N : ℕ} (W₀ : Finset (Fin N)) (j v : Fin N) (hj : j ∉ W₀) :
    ((insert j W₀).filter (· < v)).card =
      (W₀.filter (· < v)).card + if j < v then 1 else 0 := by
  by_cases hjv : j < v
  · have hfilter : (insert j W₀).filter (· < v) = insert j (W₀.filter (· < v)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hwj : w = j <;> simp [hwj, hjv]
    have hjnot : j ∉ W₀.filter (· < v) := fun h => hj (Finset.mem_filter.1 h).1
    rw [hfilter, Finset.card_insert_of_notMem hjnot, if_pos hjv]
  · have hfilter : (insert j W₀).filter (· < v) = W₀.filter (· < v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hw, hwv⟩
        · exact absurd hwv hjv
        · exact ⟨hw, hwv⟩
      · rintro ⟨hw, hwv⟩
        exact ⟨Or.inr hw, hwv⟩
    rw [hfilter, if_neg hjv, add_zero]

lemma universal_cup_count {N : ℕ} (S T : Finset (Fin N)) :
    (∑ W : Finset (Fin N), ∑ j ∈ W,
      if (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0) +
    (∑ W : Finset (Fin N), ∑ j ∈ W,
      if oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0) +
    (∑ W : Finset (Fin N),
      if oddPart W = S ∧ evenPart W = T then (1 : ZMod 2) else 0) +
    (∑ W : Finset (Fin N),
      if evenPart W = S ∧ oddPart W = T then (1 : ZMod 2) else 0) = 0 := by
  by_cases hST : S ∪ T = Finset.univ
  · let W₀ := S ∩ T
    let U := Finset.univ \ W₀
    by_cases hU : U.Nonempty
    · let f : Fin N → Bool := fun v => decide (v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1)
      have hT1 :
          (∑ W : Finset (Fin N), ∑ j ∈ W,
            if (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0) =
          ∑ j ∈ T \ S,
            if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
            then (1 : ZMod 2) else 0 := by
        have hswap :
            (∑ W : Finset (Fin N), ∑ j ∈ W,
              if (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0) =
            ∑ j : Fin N, ∑ W : Finset (Fin N),
              if j ∈ W ∧ (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0 := by
          trans ∑ W : Finset (Fin N), ∑ j : Fin N,
              if j ∈ W ∧ (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0
          · refine Finset.sum_congr rfl fun W _ => ?_
            have hf : Finset.univ.filter (· ∈ W) = W := by ext j; simp
            have hs :
                (∑ j : Fin N, if j ∈ W ∧ (oddPart W).erase j = S ∧ evenPart W = T
                  then (1 : ZMod 2) else 0) =
                ∑ j : Fin N, if j ∈ W then
                  (if (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j ∈ W <;> simp [hj]
            conv_rhs => rw [hs, ← Finset.sum_filter, hf]
          · exact Finset.sum_comm
        rw [hswap]
        have hinner : ∀ j : Fin N,
            (∑ W : Finset (Fin N),
              if j ∈ W ∧ (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0) =
            if j ∈ T \ S then
              (if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
                then (1 : ZMod 2) else 0)
            else 0 := by
          intro j
          by_cases hj : j ∈ T \ S
          · rw [if_pos hj]
            have hjT : j ∈ T := (Finset.mem_sdiff.1 hj).1
            have hjS : j ∉ S := (Finset.mem_sdiff.1 hj).2
            have hjW₀ : j ∉ W₀ := fun h => hjS (Finset.mem_inter.1 h).1
            have hcond : ∀ W : Finset (Fin N),
                (j ∈ W ∧ (oddPart W).erase j = S ∧ evenPart W = T) ↔
                (W = insert j W₀ ∧ ∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false)) := by
              intro W
              constructor
              · rintro ⟨hjW, h1, h2⟩
                have hW_eq : W = insert j W₀ := by
                  have hinter : W.erase j = W₀ := by
                    dsimp only [W₀]
                    rw [← oddPart_inter_evenPart W]
                    ext x
                    simp only [Finset.mem_erase]
                    rw [← h1, ← h2]
                    simp only [Finset.mem_erase, Finset.mem_inter]
                    tauto
                  rw [← hinter, Finset.insert_erase hjW]
                refine ⟨hW_eq, fun v hv => ?_⟩
                rw [Finset.mem_erase] at hv
                have hvW₀ : v ∉ W₀ := (Finset.mem_sdiff.1 hv.2).2
                have hvW : v ∉ W := by rw [hW_eq]; simp [hv.1, hvW₀]
                have hvS_odd : v ∈ S ↔ (W.filter (· < v)).card % 2 = 1 := by
                  rw [← h1, Finset.mem_erase]
                  simp only [oddPart, Finset.mem_filter, Finset.mem_univ, true_and]
                  tauto
                have hcard := insert_filter_lt_card W₀ j v hjW₀
                rw [← hW_eq] at hcard
                constructor
                · intro hvj
                  rw [if_neg (not_lt.2 (le_of_lt hvj)), add_zero] at hcard
                  dsimp only [f]
                  rw [← hcard]
                  exact decide_eq_true hvS_odd
                · intro hjv
                  rw [if_pos hjv] at hcard
                  have hvS_even : v ∈ S ↔ (W₀.filter (· < v)).card % 2 ≠ 1 := by
                    rw [hvS_odd, hcard]
                    omega
                  dsimp only [f]
                  exact decide_eq_false (by tauto)
              · rintro ⟨rfl, h⟩
                refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
                · ext v
                  by_cases hvj : v = j
                  · subst hvj; simp [hjS]
                  · by_cases hvW₀ : v ∈ W₀
                    · have hvS : v ∈ S := (Finset.mem_inter.1 hvW₀).1
                      simp [hvj, hvS, oddPart, hvW₀]
                    · have hvU : v ∈ U.erase j := Finset.mem_erase.2 ⟨hvj, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩⟩
                      have hvW : v ∉ insert j W₀ := by simp [hvj, hvW₀]
                      have hcard := insert_filter_lt_card W₀ j v hjW₀
                      rcases lt_trichotomy v j with hvlt | rfl | hjlt
                      · have hfv := (h v hvU).1 hvlt
                        have hiff : v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1 := of_decide_eq_true hfv
                        rw [if_neg (not_lt.2 (le_of_lt hvlt)), add_zero] at hcard
                        simp only [Finset.mem_erase, hvj, ne_eq, not_false_eq_true, true_and,
                          oddPart, Finset.mem_filter, Finset.mem_univ, hvW, false_or, hcard, hiff]
                      · exact absurd rfl hvj
                      · have hfv := (h v hvU).2 hjlt
                        have hiff : ¬ (v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1) := of_decide_eq_false hfv
                        rw [if_pos hjlt] at hcard
                        simp only [Finset.mem_erase, hvj, ne_eq, not_false_eq_true, true_and,
                          oddPart, Finset.mem_filter, Finset.mem_univ, hvW, false_or, hcard]
                        by_cases hvS : v ∈ S
                        · simp [hvS] at hiff ⊢; omega
                        · simp [hvS] at hiff ⊢; omega
                · ext v
                  by_cases hvj : v = j
                  · subst hvj; simp [hjT, evenPart]
                  · by_cases hvW₀ : v ∈ W₀
                    · have hvT : v ∈ T := (Finset.mem_inter.1 hvW₀).2
                      simp [hvT, evenPart, hvW₀]
                    · have hvU : v ∈ U.erase j := Finset.mem_erase.2 ⟨hvj, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩⟩
                      have hvW : v ∉ insert j W₀ := by simp [hvj, hvW₀]
                      have hvST : v ∈ T ↔ v ∉ S := by
                        have hu : v ∈ S ∪ T := hST ▸ Finset.mem_univ v
                        have hi : v ∉ S ∩ T := hvW₀
                        rw [Finset.mem_union] at hu
                        rw [Finset.mem_inter] at hi
                        tauto
                      have hcard := insert_filter_lt_card W₀ j v hjW₀
                      rcases lt_trichotomy v j with hvlt | rfl | hjlt
                      · have hfv := (h v hvU).1 hvlt
                        have hiff : v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1 := of_decide_eq_true hfv
                        rw [if_neg (not_lt.2 (le_of_lt hvlt)), add_zero] at hcard
                        simp only [evenPart, Finset.mem_filter, Finset.mem_univ, true_and, hvW,
                          false_or, hcard, hvST]
                        rw [hiff]
                        omega
                      · exact absurd rfl hvj
                      · have hfv := (h v hvU).2 hjlt
                        have hiff : ¬ (v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1) := of_decide_eq_false hfv
                        rw [if_pos hjlt] at hcard
                        simp only [evenPart, Finset.mem_filter, Finset.mem_univ, true_and, hvW,
                          false_or, hcard, hvST]
                        by_cases hvS : v ∈ S
                        · simp [hvS] at hiff ⊢; omega
                        · simp [hvS] at hiff ⊢; omega
            rw [Finset.sum_congr rfl (fun W _ => if_congr (hcond W) rfl rfl)]
            simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · rw [if_neg hj]
            refine Finset.sum_eq_zero fun W _ => ?_
            rw [if_neg]
            rintro ⟨hjW, h1, h2⟩
            apply hj
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · rw [← h2]
              simp [evenPart, hjW]
            · rw [← h1]
              simp
        simp_rw [hinner]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hT2 :
          (∑ W : Finset (Fin N), ∑ j ∈ W,
            if oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0) =
          ∑ j ∈ S \ T,
            if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
            then (1 : ZMod 2) else 0 := by
        have hswap :
            (∑ W : Finset (Fin N), ∑ j ∈ W,
              if oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0) =
            ∑ j : Fin N, ∑ W : Finset (Fin N),
              if j ∈ W ∧ oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0 := by
          trans ∑ W : Finset (Fin N), ∑ j : Fin N,
              if j ∈ W ∧ oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0
          · refine Finset.sum_congr rfl fun W _ => ?_
            have hf : Finset.univ.filter (· ∈ W) = W := by ext j; simp
            have hs :
                (∑ j : Fin N, if j ∈ W ∧ oddPart W = S ∧ (evenPart W).erase j = T
                  then (1 : ZMod 2) else 0) =
                ∑ j : Fin N, if j ∈ W then
                  (if oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j ∈ W <;> simp [hj]
            conv_rhs => rw [hs, ← Finset.sum_filter, hf]
          · exact Finset.sum_comm
        rw [hswap]
        have hinner : ∀ j : Fin N,
            (∑ W : Finset (Fin N),
              if j ∈ W ∧ oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0) =
            if j ∈ S \ T then
              (if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
                then (1 : ZMod 2) else 0)
            else 0 := by
          intro j
          by_cases hj : j ∈ S \ T
          · rw [if_pos hj]
            have hjS : j ∈ S := (Finset.mem_sdiff.1 hj).1
            have hjT : j ∉ T := (Finset.mem_sdiff.1 hj).2
            have hjW₀ : j ∉ W₀ := fun h => hjT (Finset.mem_inter.1 h).2
            have hcond : ∀ W : Finset (Fin N),
                (j ∈ W ∧ oddPart W = S ∧ (evenPart W).erase j = T) ↔
                (W = insert j W₀ ∧ ∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false)) := by
              intro W
              constructor
              · rintro ⟨hjW, h1, h2⟩
                have hW_eq : W = insert j W₀ := by
                  have hinter : W.erase j = W₀ := by
                    dsimp only [W₀]
                    rw [← oddPart_inter_evenPart W]
                    ext x
                    simp only [Finset.mem_erase]
                    rw [← h1, ← h2]
                    simp only [Finset.mem_erase, Finset.mem_inter]
                    tauto
                  rw [← hinter, Finset.insert_erase hjW]
                refine ⟨hW_eq, fun v hv => ?_⟩
                rw [Finset.mem_erase] at hv
                have hvW₀ : v ∉ W₀ := (Finset.mem_sdiff.1 hv.2).2
                have hvW : v ∉ W := by rw [hW_eq]; simp [hv.1, hvW₀]
                have hvS_odd : v ∈ S ↔ (W.filter (· < v)).card % 2 = 1 := by
                  rw [← h1]
                  simp only [oddPart, Finset.mem_filter, Finset.mem_univ, true_and]
                  tauto
                have hcard := insert_filter_lt_card W₀ j v hjW₀
                rw [← hW_eq] at hcard
                constructor
                · intro hvj
                  rw [if_neg (not_lt.2 (le_of_lt hvj)), add_zero] at hcard
                  dsimp only [f]
                  rw [← hcard]
                  exact decide_eq_true hvS_odd
                · intro hjv
                  rw [if_pos hjv] at hcard
                  have hvS_even : v ∈ S ↔ (W₀.filter (· < v)).card % 2 ≠ 1 := by
                    rw [hvS_odd, hcard]
                    omega
                  dsimp only [f]
                  exact decide_eq_false (by tauto)
              · rintro ⟨rfl, h⟩
                refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
                · ext v
                  by_cases hvj : v = j
                  · subst hvj; simp [hjS, oddPart]
                  · by_cases hvW₀ : v ∈ W₀
                    · have hvS : v ∈ S := (Finset.mem_inter.1 hvW₀).1
                      simp [hvS, oddPart, hvW₀]
                    · have hvU : v ∈ U.erase j := Finset.mem_erase.2 ⟨hvj, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩⟩
                      have hvW : v ∉ insert j W₀ := by simp [hvj, hvW₀]
                      have hcard := insert_filter_lt_card W₀ j v hjW₀
                      rcases lt_trichotomy v j with hvlt | rfl | hjlt
                      · have hfv := (h v hvU).1 hvlt
                        have hiff : v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1 := of_decide_eq_true hfv
                        rw [if_neg (not_lt.2 (le_of_lt hvlt)), add_zero] at hcard
                        simp only [oddPart, Finset.mem_filter, Finset.mem_univ, true_and, hvW,
                          false_or, hcard, hiff]
                      · exact absurd rfl hvj
                      · have hfv := (h v hvU).2 hjlt
                        have hiff : ¬ (v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1) := of_decide_eq_false hfv
                        rw [if_pos hjlt] at hcard
                        simp only [oddPart, Finset.mem_filter, Finset.mem_univ, true_and, hvW,
                          false_or, hcard]
                        by_cases hvS : v ∈ S
                        · simp [hvS] at hiff ⊢; omega
                        · simp [hvS] at hiff ⊢; omega
                · ext v
                  by_cases hvj : v = j
                  · subst hvj; simp [hjT]
                  · by_cases hvW₀ : v ∈ W₀
                    · have hvT : v ∈ T := (Finset.mem_inter.1 hvW₀).2
                      simp [hvj, hvT, evenPart, hvW₀]
                    · have hvU : v ∈ U.erase j := Finset.mem_erase.2 ⟨hvj, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩⟩
                      have hvW : v ∉ insert j W₀ := by simp [hvj, hvW₀]
                      have hvST : v ∈ T ↔ v ∉ S := by
                        have hu : v ∈ S ∪ T := hST ▸ Finset.mem_univ v
                        have hi : v ∉ S ∩ T := hvW₀
                        rw [Finset.mem_union] at hu
                        rw [Finset.mem_inter] at hi
                        tauto
                      have hcard := insert_filter_lt_card W₀ j v hjW₀
                      rcases lt_trichotomy v j with hvlt | rfl | hjlt
                      · have hfv := (h v hvU).1 hvlt
                        have hiff : v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1 := of_decide_eq_true hfv
                        rw [if_neg (not_lt.2 (le_of_lt hvlt)), add_zero] at hcard
                        simp only [Finset.mem_erase, hvj, ne_eq, not_false_eq_true, evenPart,
                          Finset.mem_filter, Finset.mem_univ, true_and, hvW, false_or, hcard, hvST]
                        rw [hiff]
                        omega
                      · exact absurd rfl hvj
                      · have hfv := (h v hvU).2 hjlt
                        have hiff : ¬ (v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1) := of_decide_eq_false hfv
                        rw [if_pos hjlt] at hcard
                        simp only [Finset.mem_erase, hvj, ne_eq, not_false_eq_true, evenPart,
                          Finset.mem_filter, Finset.mem_univ, true_and, hvW, false_or, hcard, hvST]
                        by_cases hvS : v ∈ S
                        · simp [hvS] at hiff ⊢; omega
                        · simp [hvS] at hiff ⊢; omega
            rw [Finset.sum_congr rfl (fun W _ => if_congr (hcond W) rfl rfl)]
            simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · rw [if_neg hj]
            refine Finset.sum_eq_zero fun W _ => ?_
            rw [if_neg]
            rintro ⟨hjW, h1, h2⟩
            apply hj
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · rw [← h1]
              simp [oddPart, hjW]
            · rw [← h2]
              simp
        simp_rw [hinner]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hUsplit : U = (T \ S) ∪ (S \ T) := by
        ext v
        simp only [U, W₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_union]
        have hu : v ∈ S ∪ T := hST ▸ Finset.mem_univ v
        rw [Finset.mem_union] at hu
        tauto
      have hUdisj : Disjoint (T \ S) (S \ T) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_sdiff] at h1 h2
        exact h1.2 h2.1
      have hT3 :
          (∑ W : Finset (Fin N), if oddPart W = S ∧ evenPart W = T then (1 : ZMod 2) else 0) =
            if ∀ v ∈ U, f v = true then (1 : ZMod 2) else 0 := by
        have hcond : ∀ W : Finset (Fin N),
            (oddPart W = S ∧ evenPart W = T) ↔ (W = W₀ ∧ ∀ v ∈ U, f v = true) := by
          intro W
          constructor
          · rintro ⟨h1, h2⟩
            have hW_eq : W = W₀ := by
              rw [← oddPart_inter_evenPart W, h1, h2]
            refine ⟨hW_eq, fun v hv => ?_⟩
            have hvW₀ : v ∉ W₀ := (Finset.mem_sdiff.1 hv).2
            rw [← hW_eq] at hvW₀
            have hvS : v ∈ S ↔ (W.filter (· < v)).card % 2 = 1 := by
              rw [← h1]
              simp [oddPart, hvW₀]
            dsimp only [f]
            rw [← hW_eq]
            exact decide_eq_true hvS
          · rintro ⟨rfl, h⟩
            constructor
            · ext v
              by_cases hvW₀ : v ∈ W₀
              · have hvS : v ∈ S := (Finset.mem_inter.1 hvW₀).1
                simp [oddPart, hvW₀, hvS]
              · have hvU : v ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩
                have hiff : v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1 := of_decide_eq_true (h v hvU)
                simp [oddPart, hvW₀, hiff]
            · ext v
              by_cases hvW₀ : v ∈ W₀
              · have hvT : v ∈ T := (Finset.mem_inter.1 hvW₀).2
                simp [evenPart, hvW₀, hvT]
              · have hvU : v ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩
                have hiff : v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1 := of_decide_eq_true (h v hvU)
                have hvST : v ∈ T ↔ v ∉ S := by
                  have hu : v ∈ S ∪ T := hST ▸ Finset.mem_univ v
                  rw [Finset.mem_union] at hu
                  have hi : v ∉ S ∩ T := hvW₀
                  rw [Finset.mem_inter] at hi
                  tauto
                simp only [evenPart, Finset.mem_filter, Finset.mem_univ, true_and, hvW₀, false_or,
                  hvST]
                rw [hiff]
                omega
        rw [Finset.sum_congr rfl (fun W _ => if_congr (hcond W) rfl rfl)]
        simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hT4 :
          (∑ W : Finset (Fin N), if evenPart W = S ∧ oddPart W = T then (1 : ZMod 2) else 0) =
            if ∀ v ∈ U, f v = false then (1 : ZMod 2) else 0 := by
        have hcond : ∀ W : Finset (Fin N),
            (evenPart W = S ∧ oddPart W = T) ↔ (W = W₀ ∧ ∀ v ∈ U, f v = false) := by
          intro W
          constructor
          · rintro ⟨h1, h2⟩
            have hW_eq : W = W₀ := by
              rw [← oddPart_inter_evenPart W, h1, h2, Finset.inter_comm]
            refine ⟨hW_eq, fun v hv => ?_⟩
            have hvW₀ : v ∉ W₀ := (Finset.mem_sdiff.1 hv).2
            rw [← hW_eq] at hvW₀
            have hvS : v ∈ S ↔ (W.filter (· < v)).card % 2 = 0 := by
              rw [← h1]
              simp [evenPart, hvW₀]
            dsimp only [f]
            rw [← hW_eq]
            refine decide_eq_false ?_
            rw [hvS]
            omega
          · rintro ⟨rfl, h⟩
            constructor
            · ext v
              by_cases hvW₀ : v ∈ W₀
              · have hvS : v ∈ S := (Finset.mem_inter.1 hvW₀).1
                simp [evenPart, hvW₀, hvS]
              · have hvU : v ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩
                have hiff : ¬ (v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1) :=
                  of_decide_eq_false (h v hvU)
                simp only [evenPart, Finset.mem_filter, Finset.mem_univ, true_and, hvW₀, false_or]
                by_cases hvS : v ∈ S
                · simp [hvS] at hiff ⊢; omega
                · simp [hvS] at hiff ⊢; omega
            · ext v
              by_cases hvW₀ : v ∈ W₀
              · have hvT : v ∈ T := (Finset.mem_inter.1 hvW₀).2
                simp [oddPart, hvW₀, hvT]
              · have hvU : v ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvW₀⟩
                have hiff : ¬ (v ∈ S ↔ (W₀.filter (· < v)).card % 2 = 1) :=
                  of_decide_eq_false (h v hvU)
                have hvST : v ∈ T ↔ v ∉ S := by
                  have hu : v ∈ S ∪ T := hST ▸ Finset.mem_univ v
                  rw [Finset.mem_union] at hu
                  have hi : v ∉ S ∩ T := hvW₀
                  rw [Finset.mem_inter] at hi
                  tauto
                simp only [oddPart, Finset.mem_filter, Finset.mem_univ, true_and, hvW₀, false_or,
                  hvST]
                tauto
        rw [Finset.sum_congr rfl (fun W _ => if_congr (hcond W) rfl rfl)]
        simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hT1, hT2, hT3, hT4]
      have h12 :
          (∑ j ∈ T \ S,
            if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
            then (1 : ZMod 2) else 0) +
          (∑ j ∈ S \ T,
            if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
            then (1 : ZMod 2) else 0) =
          ∑ j ∈ U,
            if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
            then (1 : ZMod 2) else 0 := by
        rw [hUsplit, Finset.sum_union hUdisj]
      have hbool :
          (∑ j ∈ U, if (∀ v ∈ U.erase j, (v < j → f v = true) ∧ (j < v → f v = false))
            then (1 : ZMod 2) else 0) =
          (if ∀ v ∈ U, f v = true then (1 : ZMod 2) else 0) +
          (if ∀ v ∈ U, f v = false then (1 : ZMod 2) else 0) := by
        convert bool_split_count U.card U rfl hU f
      rw [h12, hbool, add_assoc]
      exact add_self_zmod2 _
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      have hW₀_univ : W₀ = Finset.univ := by
        ext v
        have hv : v ∉ U := by rw [hU]; exact Finset.notMem_empty v
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv
        exact ⟨fun _ => Finset.mem_univ v, fun _ => hv⟩
      have hS : S = Finset.univ := by
        ext v
        have hv : v ∈ W₀ := hW₀_univ ▸ Finset.mem_univ v
        exact ⟨fun _ => Finset.mem_univ v, fun _ => (Finset.mem_inter.1 hv).1⟩
      have hT : T = Finset.univ := by
        ext v
        have hv : v ∈ W₀ := hW₀_univ ▸ Finset.mem_univ v
        exact ⟨fun _ => Finset.mem_univ v, fun _ => (Finset.mem_inter.1 hv).2⟩
      have hs1 : (∑ W : Finset (Fin N), ∑ j ∈ W,
          if (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun W _ => Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        rintro ⟨h1, _⟩
        have hjS : j ∈ S := hS ▸ Finset.mem_univ j
        rw [← h1] at hjS
        exact (Finset.mem_erase.1 hjS).1 rfl
      have hs2 : (∑ W : Finset (Fin N), ∑ j ∈ W,
          if oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun W _ => Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        rintro ⟨_, h2⟩
        have hjT : j ∈ T := hT ▸ Finset.mem_univ j
        rw [← h2] at hjT
        exact (Finset.mem_erase.1 hjT).1 rfl
      have hs3 : (∑ W : Finset (Fin N),
          if oddPart W = S ∧ evenPart W = T then (1 : ZMod 2) else 0) = 1 := by
        have hcond : ∀ W : Finset (Fin N),
            (oddPart W = S ∧ evenPart W = T) ↔ W = Finset.univ := by
          intro W
          constructor
          · rintro ⟨h1, h2⟩
            rw [← oddPart_inter_evenPart W, h1, h2, hS, hT, Finset.inter_self]
          · rintro rfl
            rw [hS, hT]
            constructor <;>
              (ext v; simp only [oddPart, evenPart, Finset.mem_filter, Finset.mem_univ, true_or,
                and_self])
        rw [Finset.sum_congr rfl (fun W _ => if_congr (hcond W) rfl rfl)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs4 : (∑ W : Finset (Fin N),
          if evenPart W = S ∧ oddPart W = T then (1 : ZMod 2) else 0) = 1 := by
        have hcond : ∀ W : Finset (Fin N),
            (evenPart W = S ∧ oddPart W = T) ↔ W = Finset.univ := by
          intro W
          constructor
          · rintro ⟨h1, h2⟩
            rw [← oddPart_inter_evenPart W, h1, h2, hS, hT, Finset.inter_self]
          · rintro rfl
            rw [hS, hT]
            constructor <;>
              (ext v; simp only [oddPart, evenPart, Finset.mem_filter, Finset.mem_univ, true_or,
                and_self])
        rw [Finset.sum_congr rfl (fun W _ => if_congr (hcond W) rfl rfl)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hs1, hs2, hs3, hs4]
      decide
  · have hs1 : (∑ W : Finset (Fin N), ∑ j ∈ W,
        if (oddPart W).erase j = S ∧ evenPart W = T then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun W _ => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      apply hST
      have hj_even : j ∈ evenPart W := by
        simp only [evenPart, Finset.mem_filter, Finset.mem_univ, true_and, hj, true_or]
      ext v
      have hv : v ∈ oddPart W ∪ evenPart W := by rw [oddPart_union_evenPart]; exact Finset.mem_univ v
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, iff_true] at hv ⊢
      rcases hv with hv1 | hv2
      · by_cases hvj : v = j
        · exact Or.inr (hvj ▸ hj_even)
        · exact Or.inl ⟨hvj, hv1⟩
      · exact Or.inr hv2
    have hs2 : (∑ W : Finset (Fin N), ∑ j ∈ W,
        if oddPart W = S ∧ (evenPart W).erase j = T then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun W _ => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      apply hST
      have hj_odd : j ∈ oddPart W := by
        simp only [oddPart, Finset.mem_filter, Finset.mem_univ, true_and, hj, true_or]
      ext v
      have hv : v ∈ oddPart W ∪ evenPart W := by rw [oddPart_union_evenPart]; exact Finset.mem_univ v
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, iff_true] at hv ⊢
      rcases hv with hv1 | hv2
      · exact Or.inl hv1
      · by_cases hvj : v = j
        · exact Or.inl (hvj ▸ hj_odd)
        · exact Or.inr ⟨hvj, hv2⟩
    have hs3 : (∑ W : Finset (Fin N),
        if oddPart W = S ∧ evenPart W = T then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun W _ => ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hST (oddPart_union_evenPart W)
    have hs4 : (∑ W : Finset (Fin N),
        if evenPart W = S ∧ oddPart W = T then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun W _ => ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hST (Finset.union_comm (evenPart W) (oddPart W) ▸ oddPart_union_evenPart W)
    rw [hs1, hs2, hs3, hs4]
    decide

lemma sum_pair_expand {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (A B : ι → α) (G : α → α → ZMod 2) :
    (∑ i : ι, G (A i) (B i)) =
      ∑ S : α, ∑ T : α, (∑ i : ι, if A i = S ∧ B i = T then (1 : ZMod 2) else 0) * G S T := by
  have h1 : ∀ i : ι,
      G (A i) (B i) =
        ∑ S : α, ∑ T : α, (if A i = S ∧ B i = T then (1 : ZMod 2) else 0) * G S T := by
    intro i
    have hi : ∀ S : α,
        (∑ T : α, (if A i = S ∧ B i = T then (1 : ZMod 2) else 0) * G S T) =
          if A i = S then G S (B i) else 0 := by
      intro S
      by_cases hS : A i = S
      · simp [hS]
      · simp [hS]
    simp_rw [hi]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_mul]

lemma sum_sigma_pair_expand {N : ℕ}
    (P : Finset (Fin N) → Fin N → Finset (Fin N))
    (Q : Finset (Fin N) → Fin N → Finset (Fin N))
    (G : Finset (Fin N) → Finset (Fin N) → ZMod 2) :
    (∑ W : Finset (Fin N), ∑ j ∈ W, G (P W j) (Q W j)) =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (∑ W : Finset (Fin N), ∑ j ∈ W,
          if P W j = S ∧ Q W j = T then (1 : ZMod 2) else 0) * G S T := by
  have h1 : ∀ W : Finset (Fin N), ∀ j : Fin N,
      G (P W j) (Q W j) =
        ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          (if P W j = S ∧ Q W j = T then (1 : ZMod 2) else 0) * G S T := by
    intro W j
    have hi : ∀ S : Finset (Fin N),
        (∑ T : Finset (Fin N),
          (if P W j = S ∧ Q W j = T then (1 : ZMod 2) else 0) * G S T) =
          if P W j = S then G S (Q W j) else 0 := by
      intro S
      by_cases hS : P W j = S
      · simp [hS]
      · simp [hS]
    simp_rw [hi]
    simp
  calc
    (∑ W : Finset (Fin N), ∑ j ∈ W, G (P W j) (Q W j))
        = ∑ W : Finset (Fin N), ∑ j ∈ W, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
            (if P W j = S ∧ Q W j = T then (1 : ZMod 2) else 0) * G S T := by
          refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun j _ => h1 W j
    _ = ∑ W : Finset (Fin N), ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          (∑ j ∈ W, (if P W j = S ∧ Q W j = T then (1 : ZMod 2) else 0) * G S T) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          ∑ W : Finset (Fin N), ∑ j ∈ W,
            (if P W j = S ∧ Q W j = T then (1 : ZMod 2) else 0) * G S T := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          (∑ W : Finset (Fin N), ∑ j ∈ W,
            if P W j = S ∧ Q W j = T then (1 : ZMod 2) else 0) * G S T := by
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
        simp_rw [← Finset.sum_mul]

lemma universal_cup_G {N : ℕ} (G : Finset (Fin N) → Finset (Fin N) → ZMod 2) :
    (∑ W : Finset (Fin N), ∑ j ∈ W, G ((oddPart W).erase j) (evenPart W)) +
    (∑ W : Finset (Fin N), ∑ j ∈ W, G (oddPart W) ((evenPart W).erase j)) +
    (∑ W : Finset (Fin N), G (oddPart W) (evenPart W)) +
    (∑ W : Finset (Fin N), G (evenPart W) (oddPart W)) = 0 := by
  rw [sum_sigma_pair_expand (fun W j => (oddPart W).erase j) (fun W _ => evenPart W) G,
      sum_sigma_pair_expand (fun W _ => oddPart W) (fun W j => (evenPart W).erase j) G,
      sum_pair_expand oddPart evenPart G,
      sum_pair_expand evenPart oddPart G]
  have hsum2 : ∀ f g : Finset (Fin N) → Finset (Fin N) → ZMod 2,
      (∑ S, ∑ T, f S T) + (∑ S, ∑ T, g S T) = ∑ S, ∑ T, (f S T + g S T) := by
    intro f g
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => (Finset.sum_add_distrib).symm
  rw [hsum2, hsum2, hsum2]
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
  rw [← add_mul, ← add_mul, ← add_mul, universal_cup_count S T, zero_mul]

lemma cupIdentity_proof (X : SSet.{0}) :
    ∀ r s m : ℕ, r ≤ m → s ≤ m → m ≤ r + s →
      ∀ (a : (C X).X r) (b : (C X).X s),
        delta (cup m a b) =
          cup (m + 1) (delta a) b + cup (m + 1) a (delta b) +
            (cup (m + 1) a b + cup (m + 1) b a) := by
  intro r s m hr hs _ a b
  apply cochain_ext
  intro x
  simp only [eval_add]
  rw [eval_delta]
  have hL :
      (∑ i : Fin (m + 2), eval (cup m a b) (X.δ i x)) =
        ∑ W : Finset (Fin (m + 2)), ∑ i ∈ Finset.univ.filter (· ∉ W),
          faceValue (eval a) ((oddPart W).erase i) x *
            faceValue (eval b) ((evenPart W).erase i) x := by
    have h1 : ∀ i : Fin (m + 2),
        eval (cup m a b) (X.δ i x) =
          ∑ W : Finset (Fin (m + 2)),
            if i ∉ W then
              faceValue (eval a) ((oddPart W).erase i) x *
                faceValue (eval b) ((evenPart W).erase i) x
            else 0 := by
      intro i
      dsimp only [cup]
      rw [eval_ofValues, cupValue_eq_sum_W hr hs]
      have h2 : ∀ W : Finset (Fin (m + 1)),
          faceValue (eval a) (oddPart W) (X.δ i x) *
            faceValue (eval b) (evenPart W) (X.δ i x) =
          faceValue (eval a) ((oddPart (W.map (Fin.succAboveOrderEmb i).toEmbedding)).erase i) x *
            faceValue (eval b) ((evenPart (W.map (Fin.succAboveOrderEmb i).toEmbedding)).erase i) x := by
        intro W
        rw [faceValue_δ, faceValue_δ, oddPart_map_succAbove, evenPart_map_succAbove]
      rw [Finset.sum_congr rfl (fun W _ => h2 W)]
      exact sum_map_succAbove i (fun W =>
        faceValue (eval a) ((oddPart W).erase i) x *
          faceValue (eval b) ((evenPart W).erase i) x)
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [← Finset.sum_filter]
  let G : Finset (Fin (m + 2)) → Finset (Fin (m + 2)) → ZMod 2 :=
    fun S T => faceValue (eval a) S x * faceValue (eval b) T x
  have hT1 :
      eval (cup (m + 1) (delta a) b) x =
        (∑ W : Finset (Fin (m + 2)), ∑ j ∈ W, G ((oddPart W).erase j) (evenPart W)) +
        (∑ W : Finset (Fin (m + 2)),
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 1),
            G ((oddPart W).erase j) ((evenPart W).erase j)) := by
    dsimp only [cup]
    rw [eval_ofValues, cupValue_eq_sum_W (by omega : r + 1 ≤ m + 1) (by omega : s ≤ m + 1)]
    have h1 : ∀ W : Finset (Fin (m + 2)),
        faceValue (eval (delta a)) (oddPart W) x * faceValue (eval b) (evenPart W) x =
          (∑ j ∈ W, G ((oddPart W).erase j) (evenPart W)) +
          (∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 1),
            G ((oddPart W).erase j) ((evenPart W).erase j)) := by
      intro W
      rw [faceValue_delta, Finset.sum_mul]
      have hsplit : oddPart W =
          W ∪ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 1) := by
        ext j
        simp only [oddPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint W
          (Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_filter.1 hj2).2.1 hj1
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hjnot : j ∉ evenPart W := by
        simp only [evenPart, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨hj.2.1, by omega⟩
      rw [Finset.erase_eq_of_notMem hjnot]
    simp_rw [h1, Finset.sum_add_distrib]
  have hT2 :
      eval (cup (m + 1) a (delta b)) x =
        (∑ W : Finset (Fin (m + 2)), ∑ j ∈ W, G (oddPart W) ((evenPart W).erase j)) +
        (∑ W : Finset (Fin (m + 2)),
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 0),
            G ((oddPart W).erase j) ((evenPart W).erase j)) := by
    dsimp only [cup]
    rw [eval_ofValues, cupValue_eq_sum_W (by omega : r ≤ m + 1) (by omega : s + 1 ≤ m + 1)]
    have h1 : ∀ W : Finset (Fin (m + 2)),
        faceValue (eval a) (oddPart W) x * faceValue (eval (delta b)) (evenPart W) x =
          (∑ j ∈ W, G (oddPart W) ((evenPart W).erase j)) +
          (∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 0),
            G ((oddPart W).erase j) ((evenPart W).erase j)) := by
      intro W
      rw [faceValue_delta, Finset.mul_sum]
      have hsplit : evenPart W =
          W ∪ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 0) := by
        ext j
        simp only [evenPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint W
          (Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 0)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_filter.1 hj2).2.1 hj1
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hjnot : j ∉ oddPart W := by
        simp only [oddPart, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨hj.2.1, by omega⟩
      rw [Finset.erase_eq_of_notMem hjnot]
    simp_rw [h1, Finset.sum_add_distrib]
  have hT3 :
      eval (cup (m + 1) a b) x = ∑ W : Finset (Fin (m + 2)), G (oddPart W) (evenPart W) := by
    dsimp only [cup]
    rw [eval_ofValues, cupValue_eq_sum_W (by omega : r ≤ m + 1) (by omega : s ≤ m + 1)]
  have hT4 :
      eval (cup (m + 1) b a) x = ∑ W : Finset (Fin (m + 2)), G (evenPart W) (oddPart W) := by
    dsimp only [cup]
    rw [eval_ofValues, cupValue_eq_sum_W (by omega : s ≤ m + 1) (by omega : r ≤ m + 1)]
    refine Finset.sum_congr rfl fun W _ => mul_comm _ _
  have hL_split :
      (∑ W : Finset (Fin (m + 2)),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 1),
          G ((oddPart W).erase j) ((evenPart W).erase j)) +
      (∑ W : Finset (Fin (m + 2)),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 0),
          G ((oddPart W).erase j) ((evenPart W).erase j)) =
      ∑ W : Finset (Fin (m + 2)), ∑ j ∈ Finset.univ.filter (· ∉ W),
        G ((oddPart W).erase j) ((evenPart W).erase j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    have hdisj : Disjoint
        (Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 1))
        (Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 0)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      omega
    rw [← Finset.sum_union hdisj]
    congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod := Nat.mod_two_eq_zero_or_one (W.filter (· < j)).card
    tauto
  have hsum_zero :
      (∑ W : Finset (Fin (m + 2)), ∑ j ∈ W, G ((oddPart W).erase j) (evenPart W)) +
      (∑ W : Finset (Fin (m + 2)), ∑ j ∈ W, G (oddPart W) ((evenPart W).erase j)) +
      (∑ W : Finset (Fin (m + 2)), G (oddPart W) (evenPart W)) +
      (∑ W : Finset (Fin (m + 2)), G (evenPart W) (oddPart W)) = 0 :=
    universal_cup_G G
  rw [hL, hT1, hT2, hT3, hT4]
  change (∑ W : Finset (Fin (m + 2)), ∑ j ∈ Finset.univ.filter (· ∉ W),
      G ((oddPart W).erase j) ((evenPart W).erase j)) = _
  rw [← hL_split]
  set L1 := ∑ W : Finset (Fin (m + 2)),
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 1),
      G ((oddPart W).erase j) ((evenPart W).erase j)
  set L2 := ∑ W : Finset (Fin (m + 2)),
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ W ∧ (W.filter (· < j)).card % 2 = 0),
      G ((oddPart W).erase j) ((evenPart W).erase j)
  set A1 := ∑ W : Finset (Fin (m + 2)), ∑ j ∈ W, G ((oddPart W).erase j) (evenPart W)
  set A2 := ∑ W : Finset (Fin (m + 2)), ∑ j ∈ W, G (oddPart W) ((evenPart W).erase j)
  set A3 := ∑ W : Finset (Fin (m + 2)), G (oddPart W) (evenPart W)
  set A4 := ∑ W : Finset (Fin (m + 2)), G (evenPart W) (oddPart W)
  have heq_zero : A1 + A2 + (A3 + A4) = 0 := by rw [← add_assoc]; exact hsum_zero
  have hneg : A1 + A2 = -(A3 + A4) := eq_neg_of_add_eq_zero_left heq_zero
  have hneg' : -(A3 + A4) = A3 + A4 := neg_self (A3 + A4)
  rw [hneg'] at hneg
  calc
    L1 + L2 = L1 + L2 + 0 := (add_zero _).symm
    _ = L1 + L2 + (A1 + A2 + (A3 + A4)) := by rw [heq_zero]
    _ = (A1 + L1) + (A2 + L2) + (A3 + A4) := by abel

end

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Cup

end PartA

section PartB


-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial BigOperators
open Opposite

noncomputable section

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Sq

private abbrev F := ModuleCat.of (ZMod 2) (ZMod 2)
private abbrev K (X : SSet.{0}) := X.chainComplex (op F)
private abbrev C (X : SSet.{0}) := (K X).unop
private abbrev H (d : ℕ) := (SSet.homologyFunctor (op F) d).leftOp

private def removeParity {m : ℕ} (s : Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  s.filter fun v => (v.val + (s.sort (· ≤ ·)).idxOf v) % 2 = p

private def face {d m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = d + 1) :
    ⦋d⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom (s.orderEmbOfFin h).toOrderHom

private def faceValue {X : SSet.{0}} {d m : ℕ} (c : X _⦋d⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) : ZMod 2 :=
  if h : s.card = d + 1 then c (X.map (face s h).op x) else 0

/-- The parity-split face formula for the cup of index r + s - m. -/
private def cupValue {X : SSet.{0}} {r s m : ℕ} (a : X _⦋r⦌ → ZMod 2)
    (b : X _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) : ZMod 2 :=
  if m ≤ r + s then
    ∑ u ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (m + m - (r + s)),
      faceValue a (Finset.univ \ removeParity u 0) x *
        faceValue b (Finset.univ \ removeParity u 1) x
  else 0

lemma cupValue_pullback {X Y : SSet.{0}} (f : X ⟶ Y) {r s m : ℕ}
    (a : Y _⦋r⦌ → ZMod 2) (b : Y _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) :
    cupValue (fun y => a (f.app _ y)) (fun y => b (f.app _ y)) x =
      cupValue a b (f.app _ x) := by
  unfold cupValue
  split
  · apply Finset.sum_congr rfl
    intro u _
    congr 1 <;> unfold faceValue <;> split <;> rename_i h
    all_goals first | rfl | exact congrArg _ (ConcreteCategory.congr_hom (f.naturality (face _ h).op) x)
  · rfl

private def eval {X : SSet.{0}} {d : ℕ} (c : C X |>.X d)
    (x : X _⦋d⦌) : ZMod 2 :=
  (X.ιChainComplex (R := op F) x).unop c

private def ofValues {X : SSet.{0}} {d : ℕ} (v : X _⦋d⦌ → ZMod 2) : C X |>.X d :=
  ((X.isColimitChainComplexXCofan (op F) d).desc
    (Cofan.mk (op F) fun x => (ModuleCat.ofHom
      (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x))).op)).unop (1 : ZMod 2)

@[simp] lemma eval_ofValues {X : SSet.{0}} {d : ℕ} (v : X _⦋d⦌ → ZMod 2)
    (x : X _⦋d⦌) : eval (ofValues v) x = v x := by
  let t := X.isColimitChainComplexXCofan (op F) d
  let s := Cofan.mk (op F) fun x => (ModuleCat.ofHom
    (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x))).op
  have h := t.fac s ⟨x⟩
  change X.ιChainComplex (R := op F) x ≫ t.desc s = _ at h
  have e := ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) (1 : ZMod 2)
  change eval (ofValues v) x =
    LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x) 1 at e
  exact e.trans (LinearMap.toSpanSingleton_apply_one _ _ _)

lemma cochain_ext {X : SSet.{0}} {d : ℕ} {c c' : C X |>.X d}
    (h : ∀ x, eval c x = eval c' x) : c = c' := by
  let k (y : C X |>.X d) : F ⟶ (C X).X d :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ y)
  have h₁ : (k c).op = (k c').op := by
    apply SSet.chainComplex_hom_ext
    intro x
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ((k c) ≫ (X.ιChainComplex x).unop).hom r =
      ((k c') ≫ (X.ιChainComplex x).unop).hom r
    let l : (C X).X d ⟶ F := (X.ιChainComplex (R := op F) x).unop
    change l.hom (r • c) = l.hom (r • c')
    rw [map_smul, map_smul]
    exact congrArg (r • ·) (h x)
  have e := congrArg (fun f : op ((C X).X d) ⟶ op F => f.unop.hom (1 : ZMod 2)) h₁
  change (1 : ZMod 2) • c = (1 : ZMod 2) • c' at e
  simpa only [one_smul] using e

private def cup {X : SSet.{0}} {r s : ℕ} (m : ℕ)
    (a : (C X).X r) (b : (C X).X s) : (C X).X m :=
  ofValues (cupValue (eval a) (eval b))

private def sqCochain {X : SSet.{0}} {d : ℕ} (c : (C X).X d) : (C X).X (d + 4) :=
  cup (d + 4) c c

private def pullback {X Y : SSet.{0}} (f : X ⟶ Y) : C Y ⟶ C X :=
  (HomologicalComplex.unopFunctor _ _).map (SSet.chainComplexMap f (op F)).op

lemma eval_pullback {X Y : SSet.{0}} (f : X ⟶ Y) {d : ℕ}
    (c : C Y |>.X d) (x : X _⦋d⦌) :
    eval ((pullback f).f d c) x = eval c (f.app _ x) := by
  exact ConcreteCategory.congr_hom
    (congrArg Quiver.Hom.unop (SSet.ι_chainComplexMap_f X Y f (op F) x)) c

lemma sqCochain_pullback {X Y : SSet.{0}} (f : X ⟶ Y) {d : ℕ}
    (c : C Y |>.X d) :
    sqCochain ((pullback f).f d c) = (pullback f).f (d + 4) (sqCochain c) := by
  apply cochain_ext
  intro x
  rw [eval_pullback]
  simp only [sqCochain, cup, eval_ofValues]
  rw [show eval ((pullback f).f d c) = fun x => eval c (f.app _ x) from
    funext (eval_pullback f c), cupValue_pullback]

private abbrev sc (X : SSet.{0}) (d : ℕ) := (C X).sc d

private abbrev Z (X : SSet.{0}) (d : ℕ) := LinearMap.ker (sc X d).g.hom

private abbrev B (X : SSet.{0}) (d : ℕ) := LinearMap.range (sc X d).moduleCatToCycles

private def classIso (X : SSet.{0}) (d : ℕ) :
    ModuleCat.of (ZMod 2) (Z X d ⧸ B X d) ≅ (H d).obj (op X) :=
  (sc X d).moduleCatHomologyIso.symm ≪≫ (K X).homologyUnop d

private def classOf (X : SSet.{0}) (d : ℕ) : ModuleCat.of (ZMod 2) (Z X d) ⟶ (H d).obj (op X) :=
  ModuleCat.ofHom (B X d).mkQ ≫ (classIso X d).hom

lemma classOf_surjective (X : SSet.{0}) (d : ℕ) : Function.Surjective (classOf X d) := by
  apply (ModuleCat.epi_iff_surjective _).mp
  dsimp only [classOf]
  let : Epi (ModuleCat.ofHom (B X d).mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  infer_instance

lemma classOf_zero_iff (X : SSet.{0}) (d : ℕ) (a : Z X d) :
    classOf X d a = 0 ↔ a ∈ B X d := by
  let e := classIso X d
  have hinj : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  change e.hom.hom ((B X d).mkQ a) = 0 ↔ _
  rw [← map_zero e.hom.hom, hinj.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

private def cyclesPullback {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    ModuleCat.of (ZMod 2) (Z Y d) ⟶ ModuleCat.of (ZMod 2) (Z X d) :=
  (sc Y d).moduleCatCyclesIso.inv ≫ HomologicalComplex.cyclesMap (pullback f) d ≫
    (sc X d).moduleCatCyclesIso.hom

lemma cyclesPullback_val {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) (a : Z Y d) :
    (cyclesPullback f d a).val = (pullback f).f d a.val := by
  let i (T : SSet.{0}) : ModuleCat.of (ZMod 2) (Z T d) ⟶ (C T).X d :=
    (sc T d).moduleCatLeftHomologyData.i
  have e : cyclesPullback f d ≫ i X = i Y ≫ (pullback f).f d := by
    unfold cyclesPullback i
    erw [Category.assoc, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i]
    change (sc Y d).moduleCatCyclesIso.inv ≫
        HomologicalComplex.cyclesMap (pullback f) d ≫ (C X).iCycles d = _
    erw [HomologicalComplex.cyclesMap_i, ← Category.assoc]
    change ((sc Y d).moduleCatCyclesIso.inv ≫ (sc Y d).iCycles) ≫ _ = _
    rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  exact ConcreteCategory.congr_hom e a

lemma homologyUnop_natural {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    HomologicalComplex.homologyMap (pullback f) d ≫ ((K X).homologyUnop d).hom =
    ((K Y).homologyUnop d).hom ≫ (H d).map f.op := by
  have e := congrArg Quiver.Hom.unop
    (HomologicalComplex.homologyOp_hom_naturality (pullback f) d)
  erw [unop_comp, unop_comp, Quiver.Hom.unop_op] at e
  have hm : (HomologicalComplex.opFunctor _ _).map (pullback f).op =
      SSet.chainComplexMap f (op F) := by
    ext i
    rfl
  rw [hm] at e
  exact e.symm

lemma classOf_natural {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    cyclesPullback f d ≫ classOf X d = classOf Y d ≫ (H d).map f.op := by
  have q (T : SSet.{0}) : classOf T d =
      (sc T d).moduleCatCyclesIso.inv ≫ (C T).homologyπ d ≫ ((K T).homologyUnop d).hom := by
    have he := ShortComplex.moduleCatCyclesIso_inv_π (sc T d)
    change (sc T d).moduleCatLeftHomologyData.π ≫ (sc T d).moduleCatHomologyIso.inv ≫
        ((K T).homologyUnop d).hom = (sc T d).moduleCatCyclesIso.inv ≫
        (sc T d).homologyπ ≫ ((K T).homologyUnop d).hom
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ ((K T).homologyUnop d).hom) he.symm).trans
        (Category.assoc _ _ _))
  rw [q, q]
  unfold cyclesPullback
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← HomologicalComplex.homologyπ_naturality_assoc, homologyUnop_natural]
  change (sc Y d).moduleCatCyclesIso.inv ≫ (C Y).homologyπ d ≫
      ((K Y).homologyUnop d).hom ≫ (H d).map f.op = _
  exact (congrArg (fun k => (sc Y d).moduleCatCyclesIso.inv ≫ k)
    (Category.assoc ((C Y).homologyπ d) ((K Y).homologyUnop d).hom ((H d).map f.op))).symm.trans
      (Category.assoc _ _ _).symm

private def CocycleLaw (X : SSet.{0}) (d : ℕ) : Prop :=
  ∀ a : Z X d, sqCochain a.val ∈ Z X (d + 4)

private def sqCycle {X : SSet.{0}} {d : ℕ} (h : CocycleLaw X d) (a : Z X d) : Z X (d + 4) :=
  ⟨sqCochain a.val, h a⟩

private def AddLaw (X : SSet.{0}) (d : ℕ) (h : CocycleLaw X d) : Prop :=
  (∀ a b : Z X d, sqCycle h (a + b) - sqCycle h a - sqCycle h b ∈ B X (d + 4)) ∧
    ∀ a : Z X d, a ∈ B X d → sqCycle h a ∈ B X (d + 4)

lemma sqCycle_pullback {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ)
    (hx : CocycleLaw X d) (hy : CocycleLaw Y d) (a : Z Y d) :
    sqCycle hx (cyclesPullback f d a) = cyclesPullback f (d + 4) (sqCycle hy a) := by
  apply Subtype.ext
  change sqCochain (cyclesPullback f d a).val =
    (cyclesPullback f (d + 4) (sqCycle hy a)).val
  rw [cyclesPullback_val, cyclesPullback_val]
  exact sqCochain_pullback f a.val

private def sqClass {X : SSet.{0}} {d : ℕ} (h : CocycleLaw X d) (ha : AddLaw X d h) :
    (H d).obj (op X) ⟶ (H (d + 4)).obj (op X) := by
  let e := classIso X d
  let v (a : Z X d) := classOf X (d + 4) (sqCycle h a)
  have hadd (a b : Z X d) : v (a + b) = v a + v b := by
    have he := (classOf_zero_iff _ _ _).2 (ha.1 a b)
    change classOf X (d + 4) _ = 0 at he
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at he
    exact he.trans (add_comm _ _)
  let φ : Z X d →+ (H (d + 4)).obj (op X) := AddMonoidHom.mk'
    v hadd
  let ψ : Z X d →ₗ[ZMod 2] (H (d + 4)).obj (op X) := φ.toZModLinearMap 2
  exact e.inv ≫ ModuleCat.ofHom ((B X d).liftQ ψ
    fun a hb => (classOf_zero_iff _ _ _).2 (ha.2 a hb))

lemma sqClass_apply {X : SSet.{0}} {d : ℕ} (h : CocycleLaw X d) (ha : AddLaw X d h)
    (a : Z X d) :
    sqClass h ha (classOf X d a) = classOf X (d + 4) (sqCycle h a) := by
  have he : (classIso X d).inv (classOf X d a) = (B X d).mkQ a := by
    change (classIso X d).inv ((classIso X d).hom ((B X d).mkQ a)) = _
    exact ModuleCat.inv_hom_apply (classIso X d) _
  unfold sqClass
  rw [ModuleCat.comp_apply, he]
  rfl

private def squareNat (d : ℕ) (hc : ∀ X, CocycleLaw X d)
    (ha : ∀ X, AddLaw X d (hc X)) : H d ⟶ H (d + 4) where
  app X := sqClass (hc (unop X)) (ha (unop X))
  naturality {Y X} f := by
    apply ModuleCat.hom_ext
    ext a
    obtain ⟨b, rfl⟩ := classOf_surjective (unop Y) d a
    let g : unop X ⟶ unop Y := f.unop
    change sqClass (hc (unop X)) (ha (unop X)) ((H d).map g.op (classOf _ d b)) =
      (H (d + 4)).map g.op (sqClass (hc (unop Y)) (ha (unop Y)) (classOf _ d b))
    have natural (k : ℕ) (c : Z (unop Y) k) :
        (H k).map g.op (classOf _ k c) = classOf _ k (cyclesPullback g k c) :=
      (ConcreteCategory.congr_hom (classOf_natural g k) c).symm
    rw [natural d, sqClass_apply, sqClass_apply, natural (d + 4), sqCycle_pullback]

lemma eval_add {X : SSet.{0}} {d : ℕ} (a b : (C X).X d) (x : X _⦋d⦌) :
    eval (a + b) x = eval a x + eval b x :=
  map_add ((X.ιChainComplex (R := op F) x).unop.hom) a b

lemma faceValue_add {X : SSet.{0}} {d m : ℕ} (a b : X _⦋d⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) :
    faceValue (fun y => a y + b y) s x = faceValue a s x + faceValue b s x := by
  by_cases h : s.card = d + 1 <;> simp [faceValue, h]

lemma cup_add_left {X : SSet.{0}} {r s : ℕ} (m : ℕ)
    (a a' : (C X).X r) (b : (C X).X s) :
    cup m (a + a') b = cup m a b + cup m a' b := by
  apply cochain_ext
  intro x
  simp only [eval_add, cup, eval_ofValues]
  rw [show eval (a + a') = fun y => eval a y + eval a' y from funext (eval_add a a')]
  by_cases h : m ≤ r + s <;> simp [cupValue, h, faceValue_add, add_mul, Finset.sum_add_distrib]

lemma cup_add_right {X : SSet.{0}} {r s : ℕ} (m : ℕ)
    (a : (C X).X r) (b b' : (C X).X s) :
    cup m a (b + b') = cup m a b + cup m a b' := by
  apply cochain_ext
  intro x
  simp only [eval_add, cup, eval_ofValues]
  rw [show eval (b + b') = fun y => eval b y + eval b' y from funext (eval_add b b')]
  by_cases h : m ≤ r + s <;> simp [cupValue, h, faceValue_add, mul_add, Finset.sum_add_distrib]

lemma cup_zero_left {X : SSet.{0}} {r s : ℕ} (m : ℕ) (b : (C X).X s) :
    cup m (0 : (C X).X r) b = 0 := by
  have e := cup_add_left m (0 : (C X).X r) 0 b
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma cup_zero_right {X : SSet.{0}} {r s : ℕ} (m : ℕ) (a : (C X).X r) :
    cup m a (0 : (C X).X s) = 0 := by
  have e := cup_add_right m a (0 : (C X).X s) 0
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

private abbrev delta {X : SSet.{0}} {d : ℕ} (a : (C X).X d) : (C X).X (d + 1) :=
  (C X).d d (d + 1) a

private def CupIdentity (X : SSet.{0}) : Prop :=
  ∀ r s m : ℕ, r ≤ m → s ≤ m → m ≤ r + s →
    ∀ (a : (C X).X r) (b : (C X).X s),
      delta (cup m a b) =
        cup (m + 1) (delta a) b + cup (m + 1) a (delta b) +
          (cup (m + 1) a b + cup (m + 1) b a)

lemma add_self_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have e : (1 + 1 : ZMod 2) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, e, zero_smul]

lemma neg_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zero x)

lemma mem_cycles_iff {X : SSet.{0}} {d : ℕ} (a : (C X).X d) :
    a ∈ Z X d ↔ delta a = 0 := by
  change (C X).d d ((ComplexShape.down ℕ).symm.next d) a = 0 ↔ _
  rw [(ComplexShape.down ℕ).symm.next_eq' (show (ComplexShape.down ℕ).symm.Rel d (d + 1) from rfl)]

lemma delta_zero {X : SSet.{0}} {d : ℕ} (a : Z X d) : delta a.val = 0 :=
  (mem_cycles_iff a.val).1 a.property

lemma cup_cocycle {X : SSet.{0}} (h : CupIdentity X) (d : ℕ) (hd : 4 ≤ d) :
    CocycleLaw X d := by
  intro a
  apply (mem_cycles_iff _).2
  change delta (cup (d + 4) a.val a.val) = 0
  erw [h d d (d + 4) (by omega) (by omega) (by omega)]
  have h0 := delta_zero a
  let v : (C X).X d := a.val
  change delta v = 0 at h0
  change cup (d + 5) (delta v) v + cup (d + 5) v (delta v) +
    (cup (d + 5) v v + cup (d + 5) v v) = 0
  simp only [h0, cup_zero_left, cup_zero_right, add_self_zero]

lemma mem_boundary_iff {X : SSet.{0}} {d : ℕ} (a : Z X (d + 1)) :
    a ∈ B X (d + 1) ↔ ∃ b : (C X).X d, delta b = a.val := by
  have e : (ComplexShape.down ℕ).symm.prev (d + 1) = d :=
    (ComplexShape.down ℕ).symm.prev_eq' (show (ComplexShape.down ℕ).symm.Rel d (d + 1) from rfl)
  constructor
  · rintro ⟨b, hb⟩
    have lift (i : ℕ) (c : (C X).X i) (hi : i = d)
        (hc : (C X).d i (d + 1) c = a.val) : ∃ b : (C X).X d, delta b = a.val := by
      subst i
      exact ⟨c, hc⟩
    exact lift _ b e (congrArg Subtype.val hb)
  · have lift (b : (C X).X ((ComplexShape.down ℕ).symm.prev (d + 1)))
        (h : (C X).d _ (d + 1) b = a.val) : a ∈ B X (d + 1) :=
      ⟨b, Subtype.ext h⟩
    rw [e] at lift
    rintro ⟨b, hb⟩
    exact lift b hb

lemma delta_add {X : SSet.{0}} {d : ℕ} (a b : (C X).X d) :
    delta (a + b) = delta a + delta b :=
  map_add ((C X).d d (d + 1)).hom a b

lemma delta_delta {X : SSet.{0}} {d : ℕ} (b : (C X).X d) :
    delta (delta b) = 0 := by
  exact ConcreteCategory.congr_hom ((C X).d_comp_d d (d + 1) (d + 2)) b

lemma cup_add_law {X : SSet.{0}} (h : CupIdentity X) (d : ℕ) (hd : 5 ≤ d) :
    AddLaw X d (cup_cocycle h d (by omega)) := by
  constructor
  · intro a b
    apply (mem_boundary_iff _).2
    refine ⟨cup (d + 3) a.val b.val, ?_⟩
    erw [h d d (d + 3) (by omega) (by omega) (by omega)]
    let u : (C X).X d := a.val
    let v : (C X).X d := b.val
    have hu : delta u = 0 := delta_zero a
    have hv : delta v = 0 := delta_zero b
    change cup (d + 4) (delta u) v + cup (d + 4) u (delta v) +
      (cup (d + 4) u v + cup (d + 4) v u) =
      cup (d + 4) (u + v) (u + v) - cup (d + 4) u u - cup (d + 4) v v
    simp only [hu, hv, cup_zero_left, cup_zero_right, zero_add]
    rw [cup_add_left, cup_add_right, cup_add_right]
    abel
  · cases d with
    | zero => omega
    | succ d =>
      intro a ha
      obtain ⟨b, hb⟩ := (mem_boundary_iff a).1 ha
      apply (mem_boundary_iff _).2
      refine ⟨cup (d + 4) b a.val + cup (d + 4) b b, ?_⟩
      change delta (_ + _) = cup (d + 5) a.val a.val
      erw [delta_add, h d (d + 1) (d + 4) (by omega) (by omega) (by omega),
        h d d (d + 4) (by omega) (by omega) (by omega)]
      simp only [hb, delta_zero, cup_zero_right, add_zero, add_self_zero]
      rw [show cup (d + 5) a.val b + cup (d + 5) b a.val =
        cup (d + 5) b a.val + cup (d + 5) a.val b from add_comm _ _]
      let u : (C X).X (d + 5) := cup (d + 5) a.val a.val
      let v : (C X).X (d + 5) := cup (d + 5) b a.val + cup (d + 5) a.val b
      change u + v + v = u
      rw [add_assoc, add_self_zero, add_zero]

/-- The bar simplicial set of the additive group of order two, written as
vertex labels modulo common translation with the first label fixed at zero. -/
private def bar : SSet.{0} where
  obj Δ := {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
  map f := ↾fun v => ⟨fun i =>
    v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
  map_id A := by
    ext v i
    change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp f g := by
    ext v i
    dsimp
    abel

private def generator (d : ℕ) : bar _⦋d⦌ :=
  ⟨fun j => (j.val : ZMod 2), by simp⟩

lemma generator_succ_ne (d : ℕ) (i : Fin d) :
    (generator d).val i.castSucc ≠ (generator d).val i.succ := by
  change (i.val : ZMod 2) ≠ ((i.val + 1 : ℕ) : ZMod 2)
  simp

lemma eq_generator_of_adjacent (d : ℕ) (v : bar _⦋d⦌)
    (h : ∀ i : Fin d, v.val i.castSucc ≠ v.val i.succ) : v = generator d := by
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact v.property
  | succ i hi =>
    have hne := h i
    have hg := generator_succ_ne d i
    change v.val i.castSucc = (generator d).val i.castSucc at hi
    rw [hi] at hne
    exact (show ∀ x y z : ZMod 2, x ≠ y → x ≠ z → y = z by decide) _ _ _ hne hg

lemma bar_degenerate_iff_adjacent (d : ℕ) (v : bar _⦋d + 1⦌) :
    v ∈ bar.degenerate (d + 1) ↔ ∃ i : Fin (d + 1), v.val i.castSucc = v.val i.succ := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    refine ⟨i, ?_⟩
    change u.val (i.predAbove i.castSucc) - _ = u.val (i.predAbove i.succ) - _
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  · rintro ⟨i, hi⟩
    refine ⟨i, bar.δ i.castSucc v, ?_⟩
    apply Subtype.ext
    funext j
    change (v.val (i.castSucc.succAbove (i.predAbove j)) - _) -
      (v.val (i.castSucc.succAbove (i.predAbove 0)) - _) = v.val j
    rw [sub_sub_sub_cancel_right]
    have h0 : v.val (i.castSucc.succAbove (i.predAbove 0)) = 0 := by
      by_cases hz : (0 : Fin (d + 2)) = i.castSucc
      · have hz' := congrArg (fun j => i.castSucc.succAbove (i.predAbove j)) hz
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self] at hz'
        rw [hz', ← hi]
        exact (congrArg v.val hz.symm).trans v.property
      · rw [Fin.succAbove_predAbove hz]
        exact v.property
    rw [h0, sub_zero]
    by_cases h₁ : j = i.castSucc
    · subst j
      rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, hi]
    · rw [Fin.succAbove_predAbove h₁]

lemma generator_nondegenerate (d : ℕ) : generator d ∈ bar.nonDegenerate d := by
  cases d with
  | zero => simp
  | succ d =>
    by_contra h
    obtain ⟨i, hi⟩ := (bar_degenerate_iff_adjacent d _).1
      ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 h)
    exact generator_succ_ne _ i hi

lemma eq_generator_of_nondegenerate {d : ℕ} {v : bar _⦋d⦌} (h : v ∈ bar.nonDegenerate d) :
    v = generator d := by
  apply eq_generator_of_adjacent
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d =>
    intro i hi
    exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1
      ((bar_degenerate_iff_adjacent d v).2 ⟨i, hi⟩) h

lemma generator_δ_val (d : ℕ) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (bar.δ i (generator (d + 1))).val j =
      ((i.succAbove j).val : ZMod 2) - ((i.succAbove 0).val : ZMod 2) := rfl

lemma generator_face_left (d : ℕ) : bar.δ 0 (generator (d + 1)) = generator d := by
  apply Subtype.ext
  funext j
  rw [generator_δ_val, Fin.succAbove_zero_apply, Fin.succAbove_zero_apply]
  change ((j.val + 1 : ℕ) : ZMod 2) - 1 = (j.val : ZMod 2)
  simp

lemma generator_face_right (d : ℕ) :
    bar.δ (Fin.last (d + 1)) (generator (d + 1)) = generator d := by
  apply Subtype.ext
  funext j
  rw [generator_δ_val, Fin.succAbove_last_apply, Fin.succAbove_last_apply]
  change (j.val : ZMod 2) - 0 = _
  simp [generator]

lemma generator_face_inner (d : ℕ) (i : Fin (d + 2))
    (h0 : i ≠ 0) (hN : i ≠ Fin.last (d + 1)) :
    bar.δ i (generator (d + 1)) ∈ bar.degenerate d := by
  cases d with
  | zero => fin_cases i <;> contradiction
  | succ d =>
    let j : Fin (d + 1) := ⟨i.val - 1, by
      have hi : i.val < d + 2 := by
        have h := Fin.val_ne_of_ne hN
        simp at h
        omega
      omega⟩
    apply (bar_degenerate_iff_adjacent d _).2
    refine ⟨j, ?_⟩
    have hpos : 0 < i.val := Fin.pos_iff_ne_zero.2 h0
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    rw [generator_δ_val, generator_δ_val,
      Fin.succAbove_of_castSucc_lt i j.castSucc (by change j.val < i.val; omega),
      Fin.succAbove_of_le_castSucc i j.succ (by change i.val ≤ j.val + 1; omega)]
    change (j.val : ZMod 2) - _ = ((j.val + 1 + 1 : ℕ) : ZMod 2) - _
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, add_self_zero, add_zero]

private abbrev barN := bar.normalizedChainComplex (op F)

lemma signedF2 {M N : (ModuleCat (ZMod 2))ᵒᵖ} (a : M ⟶ N) (j : ℕ) :
    (-1 : ℤ) ^ j • a = a := by
  have hneg : -a = a := by
    apply Quiver.Hom.unop_inj
    rw [unop_neg]
    apply ModuleCat.hom_ext
    ext x
    exact neg_self (a.unop x)
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, ih, neg_one_zsmul, hneg]

lemma bar_d_zero (d : ℕ) : barN.d (d + 1) d = 0 := by
  apply SSet.normalizedChainComplex_hom_ext bar
  intro x hx
  rw [eq_generator_of_nondegenerate hx, comp_zero, SSet.ιNormalizedChainComplex_d]
  have hsub : ({0, Fin.last (d + 1)} : Finset (Fin (d + 2))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun i _ hi => by
    have h0 : i ≠ 0 := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have hN : i ≠ Fin.last (d + 1) := fun h => hi (h ▸ Finset.mem_insert_of_mem (by simp))
    rw [SSet.ιNormalizedChainComplex_eq_zero bar _ (generator_face_inner d i h0 hN), smul_zero])]
  rw [Finset.sum_pair (by simp), generator_face_left, generator_face_right,
    signedF2, signedF2]
  apply Quiver.Hom.unop_inj
  rw [unop_add, unop_zero]
  apply ModuleCat.hom_ext
  ext y
  exact add_self_zero _

lemma bar_d_zero_all (i j : ℕ) : barN.d i j = 0 := by
  by_cases hj : (ComplexShape.down ℕ).Rel i j
  · change j + 1 = i at hj
    subst i
    exact bar_d_zero j
  · exact barN.shape i j hj

private def barProjection (d : ℕ) : barN.X d ⟶ op F :=
  (bar.isColimitCofanNormalizedChainComplex (op F) d).desc
    (Cofan.mk (op F) fun _ => 𝟙 (op F))

lemma bar_incl_projection (d : ℕ) (x : bar _⦋d⦌) (hx : x ∈ bar.nonDegenerate d) :
    bar.ιNormalizedChainComplex x ≫ barProjection d = 𝟙 _ :=
  (bar.isColimitCofanNormalizedChainComplex (op F) d).fac _ ⟨⟨x, hx⟩⟩

private def barDegreeIso (d : ℕ) : barN.X d ≅ op F where
  hom := barProjection d
  inv := bar.ιNormalizedChainComplex (generator d)
  hom_inv_id := by
    apply SSet.normalizedChainComplex_hom_ext bar
    intro x hx
    rw [← Category.assoc, bar_incl_projection d x hx, Category.id_comp, Category.comp_id,
      eq_generator_of_nondegenerate hx]
  inv_hom_id := bar_incl_projection d _ (generator_nondegenerate d)

private def barHLine (d : ℕ) : (H d).obj (op bar) ≅ F := by
  let S := barN.sc d
  have hS₁ : S.f = 0 := bar_d_zero_all _ _
  have hS₂ : S.g = 0 := bar_d_zero_all _ _
  let e : barN.homology d ≅ barN.X d :=
    (S.asIsoHomologyπ hS₁).symm ≪≫ S.cyclesIsoX₂ hS₂
  exact (((bar.homotopyEquivNormalizedChainComplex (op F)).toHomologyIso d) ≪≫
    e ≪≫ barDegreeIso d).symm.unop

private def barValues (d : ℕ) (x : bar _⦋d⦌) : ZMod 2 := by
  classical
  exact if x = generator d then 1 else 0

private def barCochain (d : ℕ) : (C bar).X d :=
  ((bar.toNormalizedChainComplex (op F)).f d).unop ((barProjection d).unop (1 : ZMod 2))

lemma barCochain_eval (d : ℕ) (x : bar _⦋d⦌) :
    eval (barCochain d) x = barValues d x := by
  have he : eval (barCochain d) x =
      (bar.ιNormalizedChainComplex x ≫ barProjection d).unop (1 : ZMod 2) := rfl
  rw [he, barValues]
  by_cases hx : x ∈ bar.nonDegenerate d
  · rw [bar_incl_projection d x hx, if_pos (eq_generator_of_nondegenerate hx)]
    rfl
  · have HD := (SSet.mem_degenerate_iff_notMem_nonDegenerate bar x).2 hx
    rw [SSet.ιNormalizedChainComplex_eq_zero bar x HD, zero_comp,
      if_neg (fun (e : x = generator d) => hx (e.symm ▸ generator_nondegenerate d))]
    rfl

lemma barCochain_cycle (d : ℕ) : barCochain d ∈ Z bar d := by
  apply (mem_cycles_iff _).2
  let q := bar.toNormalizedChainComplex (op F)
  have he : (K bar).d (d + 1) d ≫ q.f d = 0 := by
    rw [← q.comm, bar_d_zero, comp_zero]
  have hf := congrArg Quiver.Hom.unop he
  rw [unop_comp, unop_zero] at hf
  exact ConcreteCategory.congr_hom hf ((barProjection d).unop (1 : ZMod 2))

lemma barCochain_not_boundary (d : ℕ) :
    (⟨barCochain (d + 1), barCochain_cycle (d + 1)⟩ : Z bar (d + 1)) ∉ B bar (d + 1) := by
  intro h
  obtain ⟨b, hb⟩ := (mem_boundary_iff _).1 h
  change delta b = barCochain (d + 1) at hb
  let j := bar.fromNormalizedChainComplex (op F)
  let q := bar.toNormalizedChainComplex (op F)
  have h₀ : j.f (d + 1) ≫ (K bar).d (d + 1) d = 0 := by
    rw [j.comm, bar_d_zero, zero_comp]
  have hf := congrArg Quiver.Hom.unop h₀
  rw [unop_comp, unop_zero] at hf
  have h₁ : (j.f (d + 1)).unop (delta b) = 0 := ConcreteCategory.congr_hom hf b
  have h₂ := congrArg Quiver.Hom.unop
    (bar.fromNormalizedChainComplex_f_toNormalizedChainComplex_f (op F) (d + 1))
  rw [unop_comp, unop_id] at h₂
  rw [hb] at h₁
  have h₃ : (barProjection (d + 1)).unop (1 : ZMod 2) = 0 := by
    rw [← h₁]
    exact (ConcreteCategory.congr_hom h₂ ((barProjection (d + 1)).unop (1 : ZMod 2))).symm
  have h₄ := ConcreteCategory.congr_hom
    (congrArg Quiver.Hom.unop
      (bar_incl_projection (d + 1) _ (generator_nondegenerate (d + 1)))) (1 : ZMod 2)
  change (bar.ιNormalizedChainComplex (R := op F) (generator (d + 1))).unop
    ((barProjection (d + 1)).unop (1 : ZMod 2)) = 1 at h₄
  rw [h₃, map_zero] at h₄
  exact zero_ne_one h₄

lemma adj_rank {m k : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = k)
    (i : Fin m) (h₀ : i.castSucc ∈ u) (h₁ : i.succ ∈ u) :
    ((u.orderIsoOfFin h).symm ⟨i.castSucc, h₀⟩).val + 1 =
      ((u.orderIsoOfFin h).symm ⟨i.succ, h₁⟩).val := by
  let e := u.orderIsoOfFin h
  let a := e.symm ⟨i.castSucc, h₀⟩
  let b := e.symm ⟨i.succ, h₁⟩
  have hab : a < b := e.symm.strictMono Fin.castSucc_lt_succ
  change a.val + 1 = b.val
  by_contra he
  have hgap : a.val + 1 < b.val := by omega
  let c : Fin k := ⟨a.val + 1, hgap.trans b.isLt⟩
  have ha : (e a).val = i.castSucc := congrArg Subtype.val (e.apply_symm_apply _)
  have hb : (e b).val = i.succ := congrArg Subtype.val (e.apply_symm_apply _)
  have hc₀ : a < c := by change a.val < a.val + 1; omega
  have hc₁ : c < b := hgap
  have hl : (e a).val < (e c).val := e.strictMono hc₀
  have hr : (e c).val < (e b).val := e.strictMono hc₁
  rw [ha] at hl
  rw [hb] at hr
  change i.val < (e c).val.val at hl
  change (e c).val.val < i.val + 1 at hr
  omega

lemma normalized_face_zero_of_repeat {d m : ℕ} (x : bar _⦋m⦌)
    (i : Fin m) (hx : x.val i.castSucc = x.val i.succ)
    (u : Finset (Fin (m + 1))) (h₀ : i.castSucc ∈ u) (h₁ : i.succ ∈ u) :
    faceValue (barValues d) u x = 0 := by
  unfold faceValue
  split
  next h =>
    let e := u.orderIsoOfFin h
    let a := e.symm ⟨i.castSucc, h₀⟩
    let b := e.symm ⟨i.succ, h₁⟩
    have he : a.val + 1 = b.val := adj_rank u h i h₀ h₁
    let c : Fin d := ⟨a.val, by omega⟩
    have ha : (u.orderEmbOfFin h) c.castSucc = i.castSucc :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have hb : (u.orderEmbOfFin h) c.succ = i.succ := by
      have eq : c.succ = b := Fin.ext he
      rw [eq]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    have hh : (bar.map (face u h).op x).val c.castSucc =
        (bar.map (face u h).op x).val c.succ := by
      change x.val ((u.orderEmbOfFin h) c.castSucc) - _ =
        x.val ((u.orderEmbOfFin h) c.succ) - _
      rw [ha, hb, hx]
    exact if_neg (fun hgen => generator_succ_ne d c (by simpa only [hgen] using hh))
  · rfl

lemma repeat_same_parity {m : ℕ} (u : Finset (Fin (m + 1))) (i : Fin m)
    (h₀ : i.castSucc ∈ u) (h₁ : i.succ ∈ u) :
    (i.castSucc.val + (u.sort (· ≤ ·)).idxOf i.castSucc) % 2 =
      (i.succ.val + (u.sort (· ≤ ·)).idxOf i.succ) % 2 := by
  have hr := adj_rank u rfl i h₀ h₁
  rw [Finset.orderIsoOfFin_symm_apply, Finset.orderIsoOfFin_symm_apply] at hr
  change (u.sort (· ≤ ·)).idxOf i.castSucc + 1 = (u.sort (· ≤ ·)).idxOf i.succ at hr
  change (i.val + _) % 2 = (i.val + 1 + _) % 2
  omega

lemma bar_square_zero_of_degenerate (d : ℕ) (x : bar _⦋d + 4⦌) (hx : x ≠ generator (d + 4)) :
    cupValue (barValues d) (barValues d) x = 0 := by
  have hd : x ∈ bar.degenerate (d + 4) := by
    apply (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2
    exact fun h => hx (eq_generator_of_nondegenerate h)
  obtain ⟨i, hi⟩ := (bar_degenerate_iff_adjacent (d + 3) x).1 hd
  unfold cupValue
  split
  next h =>
    apply Finset.sum_eq_zero
    intro u _
    by_contra hm
    have used (p : ℕ)
        (hne : faceValue (barValues d) (Finset.univ \ removeParity u p) x ≠ 0) :
        i.castSucc ∈ removeParity u p ∨ i.succ ∈ removeParity u p := by
      by_contra! hn
      exact hne (normalized_face_zero_of_repeat (d := d) x i hi _
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn.1⟩)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn.2⟩))
    obtain h₀ | h₀ := used 0 (fun h => hm (by rw [h, zero_mul]))
    all_goals obtain h₁ | h₁ := used 1 (fun h => hm (by rw [h, mul_zero]))
    all_goals rw [removeParity, Finset.mem_filter] at h₀ h₁
    · omega
    · have hr := repeat_same_parity u i h₀.1 h₁.1
      omega
    · have hr := repeat_same_parity u i h₁.1 h₀.1
      omega
    · omega
  · rfl


/-- Alternating parity along a set of labels, by ranks. -/
def altSet {m : ℕ} (s : Finset (Fin m)) : Prop :=
  (∀ v ∈ s, (v.val + (s.filter (· < v)).card) % 2 = 0) ∨
    ∀ v ∈ s, (v.val + (s.filter (· < v)).card) % 2 = 1

instance {m : ℕ} (s : Finset (Fin m)) : Decidable (altSet s) := by unfold altSet; infer_instance

lemma rank_emb {m k : ℕ} (s : Finset (Fin m)) (h : s.card = k) (j : Fin k) :
    (s.filter (· < s.orderEmbOfFin h j)).card = j.val := by
  have he : s.filter (· < s.orderEmbOfFin h j) =
      (Finset.Iio j).map (s.orderEmbOfFin h).toEmbedding := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hv, hlt⟩
      have hr : v ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      obtain ⟨i, rfl⟩ := hr
      exact ⟨i, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h i, (s.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  rw [he, Finset.card_map, Fin.card_Iio]

lemma face_generator_iff {d m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = d + 1) :
    bar.map (face s h).op (generator m) = generator d ↔ altSet s := by
  let e := s.orderEmbOfFin h
  have h1 : bar.map (face s h).op (generator m) = generator d ↔
      ∀ j : Fin (d + 1), ((e j).val + j.val) % 2 = (e 0).val % 2 := by
    constructor
    · intro hh j
      have hj := congrArg (fun z => z.val j) hh
      change ((e j).val : ZMod 2) - ((e 0).val : ZMod 2) = (j.val : ZMod 2) at hj
      rw [sub_eq_iff_eq_add] at hj
      have hk : (((e j).val : ℕ) : ZMod 2) = ((j.val + (e 0).val : ℕ) : ZMod 2) := by
        rw [hj]; push_cast; rfl
      have := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 hk
      omega
    · intro hh
      apply Subtype.ext
      funext j
      change ((e j).val : ZMod 2) - ((e 0).val : ZMod 2) = (j.val : ZMod 2)
      rw [sub_eq_iff_eq_add]
      have hk : (((e j).val : ℕ) : ZMod 2) = ((j.val + (e 0).val : ℕ) : ZMod 2) := by
        apply (ZMod.natCast_eq_natCast_iff' _ _ 2).2
        have := hh j
        omega
      rw [hk]; push_cast; rfl
  have h2 (p : ℕ) : (∀ v ∈ s, (v.val + (s.filter (· < v)).card) % 2 = p) ↔
      ∀ j : Fin (d + 1), ((e j).val + j.val) % 2 = p := by
    constructor
    · intro hh j
      have := hh (e j) (Finset.orderEmbOfFin_mem s h j)
      rwa [rank_emb s h j] at this
    · intro hh v hv
      have hr : v ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      obtain ⟨i, rfl⟩ := hr
      rw [rank_emb s h i]
      exact hh i
  rw [h1, altSet, h2, h2]
  constructor
  · intro hh
    rcases Nat.mod_two_eq_zero_or_one (e 0).val with h0 | h0
    · exact Or.inl fun j => (hh j).trans h0
    · exact Or.inr fun j => (hh j).trans h0
  · rintro (hh | hh) j
    · have h0 := hh 0
      simp only [Fin.val_zero, add_zero] at h0
      rw [hh j, h0]
    · have h0 := hh 0
      simp only [Fin.val_zero, add_zero] at h0
      rw [hh j, h0]

lemma faceValue_generator {d m : ℕ} (s : Finset (Fin (m + 1))) :
    faceValue (barValues d) s (generator m) = if s.card = d + 1 ∧ altSet s then 1 else 0 := by
  classical
  unfold faceValue
  by_cases h : s.card = d + 1
  · rw [dif_pos h, barValues]
    by_cases g : altSet s
    · rw [if_pos ((face_generator_iff s h).2 g), if_pos ⟨h, g⟩]
    · rw [if_neg (fun e => g ((face_generator_iff s h).1 e)), if_neg (fun e => g e.2)]
  · rw [dif_neg h, if_neg (fun e => h e.1)]

/-- Labels kept by the parity class p, by ranks. -/
def keep {m : ℕ} (u : Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun v => ¬ (v ∈ u ∧ (v.val + (u.filter (· < v)).card) % 2 = p)

lemma keep_eq {m : ℕ} (u : Finset (Fin m)) (p : ℕ) :
    Finset.univ \ removeParity u p = keep u p := by
  ext v
  simp only [keep, removeParity, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro hh ⟨hv, hm⟩
    exact hh ⟨hv, by rw [OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Cup.idxOf_sort_eq_card_filter u hv]; exact hm⟩
  · rintro hh ⟨hv, hm⟩
    exact hh ⟨hv, by rw [OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Cup.idxOf_sort_eq_card_filter u hv] at hm; exact hm⟩

/-- The parity count for the square of degree four on the generator of degree seven. -/
lemma count_seven :
    (∑ u ∈ (Finset.univ : Finset (Fin 12)).powersetCard 8,
      (if (keep u 0).card = 8 ∧ altSet (keep u 0) then (1 : ZMod 2) else 0) *
        (if (keep u 1).card = 8 ∧ altSet (keep u 1) then (1 : ZMod 2) else 0)) = 1 := by
  decide +kernel

lemma bar_square_seven : cupValue (barValues 7) (barValues 7) (generator 11) = 1 := by
  unfold cupValue
  rw [if_pos (by norm_num)]
  simp only [faceValue_generator, keep_eq]
  exact count_seven

theorem square_bar : ∃ s : H 7 ⟶ H 11, s.app (op bar) ≠ 0 := by
  have h₁ : ∀ X, CupIdentity X := fun X => OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Cup.cupIdentity_proof X
  let h := cup_cocycle (h₁ bar) 7 (by omega)
  let a : Z bar 7 := ⟨barCochain 7, barCochain_cycle 7⟩
  let s := squareNat 7 (fun X => cup_cocycle (h₁ X) 7 (by omega))
    (fun X => cup_add_law (h₁ X) 7 (by omega))
  refine ⟨s, ?_⟩
  change s.app (op bar) ≠ 0
  intro hz
  have hz' := ConcreteCategory.congr_hom hz (classOf bar 7 a)
  change sqClass h (cup_add_law (h₁ bar) 7 (by omega)) (classOf bar 7 a) = 0 at hz'
  rw [sqClass_apply] at hz'
  apply barCochain_not_boundary 10
  have e : sqCycle h a = ⟨barCochain 11, barCochain_cycle 11⟩ := by
    apply Subtype.ext
    apply cochain_ext
    intro x
    change eval (sqCochain (barCochain 7)) x = eval (barCochain 11) x
    unfold sqCochain cup
    simp only [eval_ofValues, funext (barCochain_eval 7), barCochain_eval]
    classical
    by_cases hx : x = generator 11
    · subst x
      refine bar_square_seven.trans ?_
      change (1 : ZMod 2) = ite _ _ _
      rw [if_pos rfl]
    · refine (bar_square_zero_of_degenerate 7 x hx).trans ?_
      simp only [barValues, if_neg hx]
  rw [← e]
  exact (classOf_zero_iff _ _ _).1 hz'

theorem bar_line : Nonempty ((H 11).obj (op bar) ≅ F) := ⟨barHLine 11⟩

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Sq

end

end PartB

section PartD


-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Cls

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

noncomputable section

private abbrev Sphere (n : ℕ) : Type :=
  {u : Fin n → ℝ // dotProduct u u = 1}

private abbrev ProjSpace (n : ℕ) : Type :=
  Quot (fun (x y : Sphere n) => x.val = y.val ∨ x.val = -y.val)

section Covering

private lemma dotProduct_neg_neg {n : ℕ} (x : Fin n → ℝ) : dotProduct (-x) (-x) = dotProduct x x := by
  simp [dotProduct]

private lemma dotProduct_single_one_self {n : ℕ} (k : Fin n) :
    dotProduct (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) = 1 := by
  simp

private lemma antipodal_rel_equiv (n : ℕ) :
    Equivalence (fun (x y : Sphere n) => x.val = y.val ∨ x.val = -y.val) where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  trans := by
    rintro x y z (hxy | hxy) (hyz | hyz)
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (hxy.trans hyz)
    · exact Or.inr (by rw [hxy, hyz])
    · exact Or.inl (by rw [hxy, hyz, neg_neg])

private lemma quot_mk_eq_iff {n : ℕ} {x y : Sphere n} :
    (Quot.mk _ x : ProjSpace n) = Quot.mk _ y ↔ (x.val = y.val ∨ x.val = -y.val) := by
  let s : Setoid (Sphere n) := ⟨_, antipodal_rel_equiv n⟩
  exact Quotient.eq (r := s)

private def zmod2VAdd {n : ℕ} (g : ZMod 2) (x : Sphere n) : Sphere n :=
  if g = 0 then x else ⟨-x.val, by rw [dotProduct_neg_neg, x.property]⟩

private lemma isCoveringMap_antipodal (n : ℕ) :
    IsCoveringMap (Quot.mk _ : Sphere n → ProjSpace n) := by
  let q : Sphere n → ProjSpace n := Quot.mk _
  let : VAdd (ZMod 2) (Sphere n) := ⟨zmod2VAdd⟩
  let : AddAction (ZMod 2) (Sphere n) :=
    { zero_vadd := fun x => by change zmod2VAdd 0 x = x; simp [zmod2VAdd]
      add_vadd := fun g₁ g₂ x => by
        change zmod2VAdd (g₁ + g₂) x = zmod2VAdd g₁ (zmod2VAdd g₂ x)
        apply Subtype.ext
        have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide +kernel
        by_cases hg1 : g₁ = 0 <;> by_cases hg2 : g₂ = 0
        · subst hg1; subst hg2; simp [zmod2VAdd]
        · have h2 := h1 g₂ hg2
          subst hg1; subst h2
          simp [zmod2VAdd, hg2]
        · have h1' := h1 g₁ hg1
          subst h1'; subst hg2
          simp [zmod2VAdd, hg1]
        · have h1' := h1 g₁ hg1
          have h2' := h1 g₂ hg2
          subst h1'; subst h2'
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide +kernel
          have hne : (1 : ZMod 2) ≠ 0 := by decide +kernel
          simp [zmod2VAdd, h11, hne] }
  have hcont : ContinuousConstVAdd (ZMod 2) (Sphere n) :=
    ⟨fun g => by
      by_cases hg : g = 0
      · subst hg
        have hid : (fun x : Sphere n => (0 : ZMod 2) +ᵥ x) = id := by
          funext x; change zmod2VAdd 0 x = x; simp [zmod2VAdd]
        rw [hid]
        exact continuous_id
      · have hneg : (fun x : Sphere n => g +ᵥ x) =
            fun x : Sphere n => ⟨-x.val, by rw [dotProduct_neg_neg, x.property]⟩ := by
          funext x
          change zmod2VAdd g x = _
          simp [zmod2VAdd, hg]
        rw [hneg]
        exact continuous_subtype_val.neg.subtype_mk _⟩
  have hadd : IsAddQuotientCoveringMap q (ZMod 2) :=
    { toIsQuotientMap := isQuotientMap_quot_mk
      toContinuousConstVAdd := hcont
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        rw [quot_mk_eq_iff]
        constructor
        · rintro (h | h)
          · exact ⟨0, Subtype.ext (show (zmod2VAdd 0 e₂).val = e₁.val by simp [zmod2VAdd, h])⟩
          · exact ⟨1, Subtype.ext (show (zmod2VAdd 1 e₂).val = e₁.val by simp [zmod2VAdd, h])⟩
        · rintro ⟨g, hg⟩
          fin_cases g
          · left
            have h0 : zmod2VAdd 0 e₂ = e₁ := hg
            simpa [zmod2VAdd] using congrArg Subtype.val h0.symm
          · right
            have h1 : zmod2VAdd 1 e₂ = e₁ := hg
            simpa [zmod2VAdd] using congrArg Subtype.val h1.symm
      disjoint := fun e => by
        let V : Set (Sphere n) := {y | 0 < dotProduct e.val y.val}
        have hVopen : IsOpen V := by
          refine isOpen_lt continuous_const ?_
          change Continuous (fun y : Sphere n => ∑ i : Fin n, e.val i * y.val i)
          exact continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
        have heV : e ∈ V := by
          change 0 < dotProduct e.val e.val
          rw [e.property]
          norm_num
        refine ⟨V, hVopen.mem_nhds heV, fun g ⟨y, ⟨z, hz, hgz⟩, hy⟩ => ?_⟩
        fin_cases g
        · rfl
        · exfalso
          have h1 : 0 < dotProduct e.val z.val := hz
          have h2 : 0 < dotProduct e.val y.val := hy
          have hgz' : zmod2VAdd 1 z = y := hgz
          have hzy : y.val = -z.val := by
            simpa [zmod2VAdd] using congrArg Subtype.val hgz'.symm
          rw [hzy, dotProduct_neg] at h2
          linarith }
  exact hadd.toMultiplicative.isCoveringMap

end Covering

section SectionMap

private def posRep {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ i : Fin n, 0 < x i ∧ ∀ j : Fin n, j < i → x j = 0

private lemma ne_neg_of_dot_one {n : ℕ} {x : Fin n → ℝ} (hx : dotProduct x x = 1) : x ≠ -x := by
  intro h
  have h0 : x = 0 := by
    funext i
    have hi := congrFun h i
    simp only [Pi.neg_apply] at hi
    simp only [Pi.zero_apply]
    linarith
  rw [h0, dotProduct_zero] at hx
  norm_num at hx

private lemma existsUnique_posRep {n : ℕ} (p : ProjSpace n) :
    ∃! u : Sphere n, (Quot.mk _ u : ProjSpace n) = p ∧ posRep u.val := by
  induction p using Quot.inductionOn with
  | _ x =>
    have hne : ∃ i : Fin n, x.val i ≠ 0 := by
      by_contra! h0
      have hx0 : x.val = 0 := funext h0
      have hd := x.property
      rw [hx0, dotProduct_zero] at hd
      norm_num at hd
    let Pnat : ℕ → Prop := fun k => ∃ hk : k < n, x.val ⟨k, hk⟩ ≠ 0
    have hnat : ∃ k, Pnat k := let ⟨i, hi⟩ := hne; ⟨i.val, i.isLt, hi⟩
    classical
    let k := Nat.find hnat
    have hk : Pnat k := Nat.find_spec hnat
    let i₀ : Fin n := ⟨k, hk.1⟩
    have hi₀_ne : x.val i₀ ≠ 0 := hk.2
    have hi₀_lt : ∀ j : Fin n, j < i₀ → x.val j = 0 := by
      intro j hj
      by_contra hjne
      have hle : k ≤ j.val := Nat.find_min' hnat ⟨j.isLt, hjne⟩
      exact absurd hle (not_le_of_gt hj)
    have hex : ∃ u : Sphere n, (Quot.mk _ u : ProjSpace n) = Quot.mk _ x ∧ posRep u.val := by
      rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
      · refine ⟨⟨-x.val, by rw [dotProduct_neg_neg, x.property]⟩, ?_, i₀, ?_, ?_⟩
        · exact quot_mk_eq_iff.2 (Or.inr rfl)
        · simp only [Pi.neg_apply]; linarith
        · intro j hj
          simp only [Pi.neg_apply, hi₀_lt j hj, neg_zero]
      · exact ⟨x, rfl, i₀, hpos, hi₀_lt⟩
    obtain ⟨u, huq, hup⟩ := hex
    refine ⟨u, ⟨huq, hup⟩, fun v ⟨hvq, hvp⟩ => ?_⟩
    have hrel : v.val = u.val ∨ v.val = -u.val := quot_mk_eq_iff.1 (hvq.trans huq.symm)
    rcases hrel with heq | heq
    · exact Subtype.ext heq
    · exfalso
      obtain ⟨iv, hiv1, hiv2⟩ := hvp
      obtain ⟨iu, hiu1, hiu2⟩ := hup
      have h1 : iv = iu := by
        rcases lt_trichotomy iv iu with hlt | rfl | hgt
        · exfalso
          have := hiu2 iv hlt
          have hveq := congrFun heq iv
          simp only [Pi.neg_apply, this, neg_zero] at hveq
          linarith
        · rfl
        · exfalso
          have := hiv2 iu hgt
          have hveq := congrFun heq iu
          simp only [Pi.neg_apply, this] at hveq
          linarith
      subst h1
      have hveq := congrFun heq iv
      simp only [Pi.neg_apply] at hveq
      linarith

private def canonicalSec (n : ℕ) (p : ProjSpace n) : Sphere n :=
  Classical.choose (existsUnique_posRep p).exists

private lemma canonicalSec_spec {n : ℕ} (p : ProjSpace n) :
    (Quot.mk _ (canonicalSec n p) : ProjSpace n) = p ∧ posRep (canonicalSec n p).val :=
  Classical.choose_spec (existsUnique_posRep p).exists

private lemma canonicalSec_basis {n : ℕ} (k : Fin n)
    (hk : dotProduct (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) = 1) :
    canonicalSec n (Quot.mk _ ⟨Pi.single k (1 : ℝ), hk⟩) = ⟨Pi.single k (1 : ℝ), hk⟩ := by
  refine (existsUnique_posRep _).unique (canonicalSec_spec _) ⟨rfl, k, ?_, ?_⟩
  · simp
  · intro j hj
    exact Pi.single_eq_of_ne (ne_of_lt hj) _

end SectionMap

section SimplicialLift

private def signAt {n : ℕ} (u₁ u₂ : Sphere n) : ZMod 2 :=
  if u₁ = u₂ then 0 else 1

private lemma signAt_self {n : ℕ} (u : Sphere n) : signAt u u = 0 := by
  simp [signAt]

private lemma signAt_neg_left {n : ℕ} {u₁ u₂ : Sphere n}
    (hq : (Quot.mk _ u₁ : ProjSpace n) = Quot.mk _ u₂) :
    signAt ⟨-u₁.val, by rw [dotProduct_neg_neg, u₁.property]⟩ u₂ = 1 + signAt u₁ u₂ := by
  have hrel := quot_mk_eq_iff.1 hq
  by_cases h : u₁ = u₂
  · subst h
    have hne : (⟨-u₁.val, by rw [dotProduct_neg_neg, u₁.property]⟩ : Sphere n) ≠ u₁ := by
      intro heq
      exact ne_neg_of_dot_one u₁.property (congrArg Subtype.val heq).symm
    simp [signAt, hne]
  · rcases hrel with hval | hneg
    · exact absurd (Subtype.ext hval) h
    · have heq : (⟨-u₁.val, by rw [dotProduct_neg_neg, u₁.property]⟩ : Sphere n) = u₂ :=
        Subtype.ext (show -u₁.val = u₂.val by rw [hneg, neg_neg])
      simp [signAt, h, heq]
      decide +kernel

private def liftSimplex {n k : ℕ} (g : C(stdSimplex ℝ (Fin (k + 1)), ProjSpace n)) :
    C(stdSimplex ℝ (Fin (k + 1)), Sphere n) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  exact Classical.choose ((isCoveringMap_antipodal n).existsUnique_continuousMap_lifts
    g (stdSimplex.vertex 0) (canonicalSec n (g (stdSimplex.vertex 0)))
    (canonicalSec_spec _).1).exists

private lemma liftSimplex_spec {n k : ℕ} (g : C(stdSimplex ℝ (Fin (k + 1)), ProjSpace n)) :
    liftSimplex g (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0)) ∧
    Quot.mk _ ∘ liftSimplex g = g := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  exact Classical.choose_spec ((isCoveringMap_antipodal n).existsUnique_continuousMap_lifts
    g (stdSimplex.vertex 0) (canonicalSec n (g (stdSimplex.vertex 0)))
    (canonicalSec_spec _).1).exists

private lemma lift_sign_indep {n k : ℕ}
    (g : C(stdSimplex ℝ (Fin (k + 1)), ProjSpace n))
    (L : C(stdSimplex ℝ (Fin (k + 1)), Sphere n))
    (hL : Quot.mk _ ∘ L = g) (i : Fin (k + 1)) :
    signAt (L (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) -
      signAt (L (stdSimplex.vertex 0)) (canonicalSec n (g (stdSimplex.vertex 0))) =
    signAt (liftSimplex g (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  have huniq := (isCoveringMap_antipodal n).existsUnique_continuousMap_lifts
    g (stdSimplex.vertex 0) (canonicalSec n (g (stdSimplex.vertex 0))) (canonicalSec_spec _).1
  have h0q : (Quot.mk _ (L (stdSimplex.vertex 0)) : ProjSpace n) =
      Quot.mk _ (canonicalSec n (g (stdSimplex.vertex 0))) := by
    have ha : (Quot.mk _ (L (stdSimplex.vertex 0)) : ProjSpace n) = g (stdSimplex.vertex 0) :=
      congrFun hL _
    exact ha.trans (canonicalSec_spec _).1.symm
  by_cases heq0 : L (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0))
  · have hLeq : L = liftSimplex g :=
      huniq.unique ⟨heq0, hL⟩ (liftSimplex_spec g)
    rw [hLeq, heq0.symm, ← hLeq]
    have h00 : L (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0)) := heq0
    rw [h00, signAt_self, sub_zero]
  · let Lneg : C(stdSimplex ℝ (Fin (k + 1)), Sphere n) :=
      ⟨fun t => ⟨-(L t).val, by rw [dotProduct_neg_neg, (L t).property]⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp L.continuous).neg
          (fun t => by dsimp; rw [dotProduct_neg_neg, (L t).property])⟩
    have hLneg_q : Quot.mk _ ∘ Lneg = g := by
      funext t
      have ht : (Quot.mk _ (Lneg t) : ProjSpace n) = Quot.mk _ (L t) :=
        quot_mk_eq_iff.2 (Or.inr rfl)
      rw [Function.comp_apply, ht]
      exact congrFun hL t
    have hLneg0 : Lneg (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0)) := by
      rcases quot_mk_eq_iff.1 h0q with h | h
      · exact absurd (Subtype.ext h) heq0
      · exact Subtype.ext (show -(L (stdSimplex.vertex 0)).val = _ by rw [h, neg_neg])
    have hLeq : Lneg = liftSimplex g :=
      huniq.unique ⟨hLneg0, hLneg_q⟩ (liftSimplex_spec g)
    have hqi : (Quot.mk _ (L (stdSimplex.vertex i)) : ProjSpace n) =
        Quot.mk _ (canonicalSec n (g (stdSimplex.vertex i))) := by
      have ha : (Quot.mk _ (L (stdSimplex.vertex i)) : ProjSpace n) = g (stdSimplex.vertex i) :=
        congrFun hL _
      exact ha.trans (canonicalSec_spec _).1.symm
    have h1 : signAt (Lneg (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) =
        1 + signAt (L (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) :=
      signAt_neg_left hqi
    have h2 : signAt (L (stdSimplex.vertex 0)) (canonicalSec n (g (stdSimplex.vertex 0))) = 1 := by
      simp [signAt, heq0]
    rw [← hLeq, h1, h2]
    have hchar : ∀ a : ZMod 2, a - 1 = 1 + a := by decide +kernel
    exact (hchar _).symm

private def barModel : SSet.{0} where
  obj Δ := {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
  map f := ↾fun v => ⟨fun i =>
    v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
  map_id := by
    intro Δ; ext v i; change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp := by
    intro Δ Δ' Δ'' f g; ext v i; dsimp; abel

private def classifyingMap (n : ℕ) :
    TopCat.toSSet.obj (TopCat.of (ProjSpace n)) ⟶ barModel where
  app Δ := ↾fun σ =>
    let g := TopCat.toSSetObjEquiv (TopCat.of (ProjSpace n)) Δ σ
    ⟨fun i => signAt (liftSimplex g (stdSimplex.vertex i))
        (canonicalSec n (g (stdSimplex.vertex i))),
      by dsimp; rw [(liftSimplex_spec g).1, signAt_self]⟩
  naturality := by
    intro Δ Δ' α
    ext σ
    apply Subtype.ext
    funext i
    dsimp [barModel]
    let g : C(stdSimplex ℝ (Fin (Δ.unop.len + 1)), ProjSpace n) :=
      TopCat.toSSetObjEquiv (TopCat.of (ProjSpace n)) Δ σ
    let g' : C(stdSimplex ℝ (Fin (Δ'.unop.len + 1)), ProjSpace n) :=
      TopCat.toSSetObjEquiv (TopCat.of (ProjSpace n)) Δ'
        ((TopCat.toSSet.obj (TopCat.of (ProjSpace n))).map α σ)
    let M : C(stdSimplex ℝ (Fin (Δ'.unop.len + 1)), Sphere n) :=
      (liftSimplex g).comp ⟨stdSimplex.map α.unop, stdSimplex.continuous_map _⟩
    have hg' : g' = g.comp ⟨stdSimplex.map α.unop, stdSimplex.continuous_map _⟩ := by
      ext t
      exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of (ProjSpace n)) α.unop σ t
    have hM : Quot.mk _ ∘ M = g' := by
      funext t
      change (Quot.mk _ (liftSimplex g (stdSimplex.map α.unop t)) : ProjSpace n) = g' t
      have h1 := congrFun (liftSimplex_spec g).2 (stdSimplex.map α.unop t)
      have h2 := congrFun (congrArg DFunLike.coe hg') t
      exact h1.trans h2.symm
    have hind := lift_sign_indep g' M hM i
    dsimp [M] at hind
    simp_rw [stdSimplex.map_vertex] at hind
    change signAt (liftSimplex g' (stdSimplex.vertex i))
        (canonicalSec n (g' (stdSimplex.vertex i))) =
      signAt (liftSimplex g (stdSimplex.vertex (α.unop.toOrderHom i)))
          (canonicalSec n (g (stdSimplex.vertex (α.unop.toOrderHom i)))) -
        signAt (liftSimplex g (stdSimplex.vertex (α.unop.toOrderHom 0)))
          (canonicalSec n (g (stdSimplex.vertex (α.unop.toOrderHom 0))))
    rw [← hind]
    have hgi : g' (stdSimplex.vertex i) = g (stdSimplex.vertex (α.unop.toOrderHom i)) := by
      rw [hg']
      simp [stdSimplex.map_vertex]
      rfl
    have hg0 : g' (stdSimplex.vertex 0) = g (stdSimplex.vertex (α.unop.toOrderHom 0)) := by
      rw [hg']
      simp [stdSimplex.map_vertex]
      rfl
    rw [hgi, hg0]
    rfl

end SimplicialLift

section CycleAndCocycle

private lemma sum_sq_pos_of_mem_stdSimplex {n : ℕ} (t : stdSimplex ℝ (Fin n)) :
    0 < ∑ i : Fin n, (t i) ^ 2 := by
  have hex : ∃ i : Fin n, 0 < t i := by
    by_contra! hle
    have h0 : ∑ i : Fin n, t i ≤ 0 := Finset.sum_nonpos fun i _ => hle i
    linarith [stdSimplex.sum_eq_one t]
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (sq_pos_of_pos hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i))

private def crossSimplexLift {n : ℕ} (δ : Fin n → ZMod 2) :
    C(stdSimplex ℝ (Fin n), Sphere n) where
  toFun t :=
    let r := Real.sqrt (∑ i : Fin n, (t i) ^ 2)
    ⟨fun i => (if δ i = 0 then (1 : ℝ) else -1) * t i / r, by
      have hr : 0 < r := Real.sqrt_pos.2 (sum_sq_pos_of_mem_stdSimplex t)
      have hsum : dotProduct (fun i => (if δ i = 0 then (1 : ℝ) else -1) * t i / r)
          (fun i => (if δ i = 0 then (1 : ℝ) else -1) * t i / r) =
          (∑ i : Fin n, (t i) ^ 2) / r ^ 2 := by
        simp only [dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : δ i = 0 <;> simp [h, pow_two] <;> ring
      rw [hsum, Real.sq_sqrt (le_of_lt (sum_sq_pos_of_mem_stdSimplex t)),
        div_self (ne_of_gt (sum_sq_pos_of_mem_stdSimplex t))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous (fun t : stdSimplex ℝ (Fin n) =>
        (if δ i = 0 then (1 : ℝ) else -1) * t i) :=
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
    have h2 : Continuous (fun t : stdSimplex ℝ (Fin n) =>
        Real.sqrt (∑ j : Fin n, (t j) ^ 2)) :=
      (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).pow 2).sqrt
    exact h1.div h2 fun t => ne_of_gt (Real.sqrt_pos.2 (sum_sq_pos_of_mem_stdSimplex t))

private lemma crossSimplexLift_vertex {n : ℕ} (δ : Fin n → ZMod 2) (k : Fin n) :
    (crossSimplexLift δ (stdSimplex.vertex k)).val =
      if δ k = 0 then Pi.single k (1 : ℝ) else -Pi.single k (1 : ℝ) := by
  funext j
  simp only [crossSimplexLift, ContinuousMap.coe_mk, stdSimplex.vertex_coe]
  have hsum : ∑ i : Fin n, ((Pi.single k (1 : ℝ) : Fin n → ℝ) i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum, Real.sqrt_one, div_one]
  by_cases hjk : j = k
  · subst hjk
    by_cases h : δ j = 0 <;> simp [h]
  · by_cases h : δ k = 0 <;> simp [h, Pi.single_eq_of_ne hjk]

private def crossSimplex {m : ℕ} (δ : Fin (m + 2) → ZMod 2) :
    (TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))).obj (op ⦋m + 1⦌) :=
  let qC : C(Sphere (m + 2), TopCat.of (ProjSpace (m + 2))) :=
    ⟨Quot.mk _, continuous_quot_mk⟩
  (TopCat.toSSetObjEquiv (TopCat.of (ProjSpace (m + 2))) (op ⦋m + 1⦌)).symm
    (qC.comp (crossSimplexLift δ))

private def flipSign {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    Fin (m + 2) → ZMod 2 :=
  if k = 0 then
    fun i => if i = 0 then δ 0 else δ i + 1
  else
    fun i => if i = k then δ i + 1 else δ i

private lemma flipSign_zero {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    flipSign k δ 0 = δ 0 := by
  by_cases hk : k = 0
  · simp [flipSign, hk]
  · simp [flipSign, hk, Ne.symm hk]

private lemma flipSign_invol {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    flipSign k (flipSign k δ) = δ := by
  funext i
  by_cases hk : k = 0
  · by_cases hi : i = 0
    · simp [flipSign, hk, hi]
    · simp only [flipSign, hk, hi, ↓reduceIte]
      have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide +kernel
      exact h2 _
  · by_cases hik : i = k
    · simp only [flipSign, hk, hik, ↓reduceIte]
      have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide +kernel
      exact h2 _
    · simp [flipSign, hk, hik]

private lemma flipSign_ne {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    flipSign k δ ≠ δ := by
  intro h
  by_cases hk : k = 0
  · have hi := congrFun h 1
    simp [flipSign, hk] at hi
  · have hi := congrFun h k
    simp [flipSign, hk] at hi

private lemma crossSimplex_face_flipSign {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    (TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))).δ k (crossSimplex (flipSign k δ)) =
    (TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))).δ k (crossSimplex δ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (ProjSpace (m + 2))) _).injective
  ext1 t
  rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
  dsimp only [crossSimplex]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  apply quot_mk_eq_iff.2
  by_cases hk : k = 0
  · right
    funext i
    simp only [crossSimplexLift, ContinuousMap.coe_mk, Pi.neg_apply]
    by_cases hi : i = 0
    · subst hi
      have h0 : (stdSimplex.map k.succAbove t) 0 = 0 := by
        rw [hk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        exfalso
        simp at hj
      simp [h0]
    · have h1 : flipSign k δ i = δ i + 1 := by simp [flipSign, hk, hi]
      rw [h1]
      by_cases hd : δ i = 0
      · simp [hd]
        ring
      · have hd1 : δ i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) _ hd
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide +kernel
        simp [hd1, h11]
        ring
  · left
    funext i
    simp only [crossSimplexLift, ContinuousMap.coe_mk]
    by_cases hik : i = k
    · subst hik
      have h0 : (stdSimplex.map i.succAbove t) i = 0 := by
        rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        exfalso
        simp at hj
      simp [h0]
    · have h1 : flipSign k δ i = δ i := by simp [flipSign, hk, hik]
      rw [h1]

private lemma two_smul_eq_zero_op {M N : (ModuleCat.{0} (ZMod 2))ᵒᵖ} (f : M ⟶ N) :
    (2 : ℤ) • f = 0 := by
  rw [two_zsmul]
  apply Quiver.Hom.unop_inj
  ext x
  change f.unop x + f.unop x = (0 : N.unop ⟶ M.unop) x
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  nth_rw 1 [← one_smul (ZMod 2) (f.unop x)]
  nth_rw 2 [← one_smul (ZMod 2) (f.unop x)]
  rw [← add_smul, show (1 + 1 : ZMod 2) = 0 by decide +kernel, zero_smul]

private lemma neg_eq_self_op {M N : (ModuleCat.{0} (ZMod 2))ᵒᵖ} (f : M ⟶ N) :
    -f = f := by
  have h : f + f = 0 := by
    simpa [two_zsmul] using two_smul_eq_zero_op f
  exact eq_neg_of_add_eq_zero_left h |>.symm

private lemma neg_one_zsmul_eq_self_op {M N : (ModuleCat.{0} (ZMod 2))ᵒᵖ} (k : ℕ) (f : M ⟶ N) :
    ((-1 : ℤ) ^ k) • f = f := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have he : (-1 : ℤ) ^ k = 1 := by
      rw [hr, ← two_mul, pow_mul]
      norm_num
    rw [he, one_zsmul]
  · have ho : (-1 : ℤ) ^ k = -1 := by
      rw [hr, pow_add, pow_mul]
      norm_num
    rw [ho, neg_one_zsmul]
    exact neg_eq_self_op f

private def cocycleVal {d : ℕ} (v : Fin (d + 1) → ZMod 2) : ZMod 2 :=
  ∏ i : Fin d, (v i.succ - v i.castSucc)

private lemma cocycleVal_eq_one_iff {d : ℕ} (v : Fin (d + 1) → ZMod 2) :
    cocycleVal v = 1 ↔ ∀ i : Fin d, v i.succ ≠ v i.castSucc := by
  simp only [cocycleVal]
  constructor
  · intro h i hi
    have hprod : ∏ j : Fin d, (v j.succ - v j.castSucc) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 hi)
    rw [hprod] at h
    exact zero_ne_one h
  · intro h
    refine Finset.prod_eq_one fun i _ => ?_
    have hne : v i.succ - v i.castSucc ≠ 0 := sub_ne_zero.2 (h i)
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) _ hne

private def faceOmit {d : ℕ} (P_omit : Fin (d + 1) → ZMod 2) (j : Fin (d + 2)) : ZMod 2 :=
  if h0 : j = 0 then P_omit 0
  else if hl : j = Fin.last (d + 1) then P_omit (Fin.last d)
  else
    let hjvl : j.val < d + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt)
      (fun h => hl (Fin.ext h))
    P_omit ⟨j.val - 1, by omega⟩ + P_omit ⟨j.val, hjvl⟩

private lemma cocycleVal_sum_faces {d : ℕ} (w : Fin (d + 2) → ZMod 2) :
    ∑ j : Fin (d + 2), cocycleVal (fun i => w (j.succAbove i)) = 0 := by
  let x : Fin (d + 1) → ZMod 2 := fun i => w i.succ - w i.castSucc
  let P_omit : Fin (d + 1) → ZMod 2 := fun r => ∏ s : Fin d, x (r.succAbove s)
  have hface : ∀ j : Fin (d + 2),
      cocycleVal (fun i => w (j.succAbove i)) = faceOmit P_omit j := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [faceOmit, dite_true, cocycleVal, P_omit, Fin.succAbove_zero, x]
      rfl
    · by_cases hjl : j = Fin.last (d + 1)
      · subst hjl
        simp only [faceOmit, dite_false, hj0, dite_true, cocycleVal, P_omit, Fin.succAbove_last, x]
        rfl
      · simp only [faceOmit, dif_neg hj0, dif_neg hjl]
        have hjv0 : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        have hjvl : j.val < d + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt)
          (fun h => hjl (Fin.ext h))
        let k : Fin d := ⟨j.val - 1, by omega⟩
        have hksucc : k.castSucc.succ = j := Fin.ext (by dsimp [k]; omega)
        have hlt_succ2 : ∀ a b : Fin (d + 2), a.val < b.val → a < b := fun _ _ h => h
        have hle_succ2 : ∀ a b : Fin (d + 2), a.val ≤ b.val → a ≤ b := fun _ _ h => h
        have hlt_succ1 : ∀ a b : Fin (d + 1), a.val < b.val → a < b := fun _ _ h => h
        have hle_succ1 : ∀ a b : Fin (d + 1), a.val ≤ b.val → a ≤ b := fun _ _ h => h
        have h1 : cocycleVal (fun i => w (j.succAbove i)) =
            (x k.castSucc + x k.succ) *
              ∏ i ∈ Finset.univ.erase k, x (if i < k then i.castSucc else i.succ) := by
          simp only [cocycleVal]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          congr 1
          · have ha : j.succAbove k.castSucc = k.castSucc.castSucc := by
              rw [← hksucc]
              exact Fin.succAbove_of_castSucc_lt k.castSucc.succ k.castSucc
                (hlt_succ2 _ _ (by simp))
            have hb : j.succAbove k.succ = k.succ.succ := by
              rw [← hksucc]
              exact Fin.succAbove_of_le_castSucc k.castSucc.succ k.succ
                (hle_succ2 _ _ (by simp))
            rw [ha, hb]
            simp only [x, Fin.succ_castSucc]
            ring
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            rcases lt_or_gt_of_ne hik with hlt | hgt
            · have ha : j.succAbove i.castSucc = i.castSucc.castSucc := by
                rw [← hksucc]
                exact Fin.succAbove_of_castSucc_lt k.castSucc.succ i.castSucc
                  (hlt_succ2 _ _ (by change i.val < k.val + 1; omega))
              have hb : j.succAbove i.succ = i.succ.castSucc := by
                rw [← hksucc]
                exact Fin.succAbove_of_castSucc_lt k.castSucc.succ i.succ
                  (hlt_succ2 _ _ (by change i.val + 1 < k.val + 1; omega))
              rw [ha, hb, if_pos hlt]
              rfl
            · have ha : j.succAbove i.castSucc = i.castSucc.succ := by
                rw [← hksucc]
                exact Fin.succAbove_of_le_castSucc k.castSucc.succ i.castSucc
                  (hle_succ2 _ _ (by change k.val + 1 ≤ i.val; omega))
              have hb : j.succAbove i.succ = i.succ.succ := by
                rw [← hksucc]
                exact Fin.succAbove_of_le_castSucc k.castSucc.succ i.succ
                  (hle_succ2 _ _ (by change k.val + 1 ≤ i.val + 1; omega))
              rw [ha, hb, if_neg (not_lt.2 (le_of_lt hgt))]
              rfl
        have h2 : P_omit ⟨j.val - 1, by omega⟩ =
            x k.succ * ∏ i ∈ Finset.univ.erase k, x (if i < k then i.castSucc else i.succ) := by
          change P_omit k.castSucc = _
          simp only [P_omit]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          rw [Fin.succAbove_castSucc_self]
          congr 1
        have h3 : P_omit ⟨j.val, hjvl⟩ =
            x k.castSucc * ∏ i ∈ Finset.univ.erase k, x (if i < k then i.castSucc else i.succ) := by
          have hkj : (⟨j.val, hjvl⟩ : Fin (d + 1)) = k.succ := Fin.ext (by dsimp [k]; omega)
          rw [hkj]
          simp only [P_omit]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          congr 1
          · rw [Fin.succAbove_of_castSucc_lt k.succ k (hlt_succ1 _ _ (by simp))]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            rcases lt_or_gt_of_ne hik with hlt | hgt
            · rw [Fin.succAbove_of_castSucc_lt k.succ i
                (hlt_succ1 _ _ (by change i.val < k.val + 1; omega)), if_pos hlt]
            · rw [Fin.succAbove_of_le_castSucc k.succ i
                (hle_succ1 _ _ (by change k.val + 1 ≤ i.val; omega)), if_neg (not_lt.2 (le_of_lt hgt))]
        rw [h1, h2, h3]
        ring
  simp_rw [hface]
  rw [Fin.sum_univ_succ]
  have hf0 : faceOmit P_omit 0 = P_omit 0 := by simp [faceOmit]
  rw [hf0, Fin.sum_univ_castSucc]
  have hflast : faceOmit P_omit (Fin.last d).succ = P_omit (Fin.last d) := by
    have h2 : (Fin.last d).succ = Fin.last (d + 1) := rfl
    simp [faceOmit, h2]
  rw [hflast]
  have hmid : ∑ k : Fin d, faceOmit P_omit k.castSucc.succ =
      ∑ k : Fin d, (P_omit k.castSucc + P_omit k.succ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : k.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
    have h2 : k.castSucc.succ ≠ Fin.last (d + 1) := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp only [faceOmit, dif_neg h1, dif_neg h2]
    rfl
  rw [hmid, Finset.sum_add_distrib]
  have hsum1 := Fin.sum_univ_castSucc P_omit
  have hsum2 := Fin.sum_univ_succ P_omit
  have hadd : (∑ i : Fin (d + 1), P_omit i) + (∑ i : Fin (d + 1), P_omit i) = 0 := by
    have : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
    exact this _
  conv_lhs at hadd => lhs; rw [hsum1]
  conv_lhs at hadd => rhs; rw [hsum2]
  calc P_omit 0 + ((∑ k : Fin d, P_omit k.castSucc + ∑ k : Fin d, P_omit k.succ) + P_omit (Fin.last d))
      = (∑ k : Fin d, P_omit k.castSucc + P_omit (Fin.last d)) + (P_omit 0 + ∑ k : Fin d, P_omit k.succ) := by ring
    _ = 0 := hadd

end CycleAndCocycle

theorem main_proof :
    (
  let F := ModuleCat.of (ZMod 2) (ZMod 2)
  let H := fun d => (SSet.homologyFunctor (op F) d).leftOp
  let A : SSet.{0} :=
    { obj := fun Δ => {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
      map := fun f => ↾fun v => ⟨fun i =>
        v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
      map_id := by intro Δ; ext v i; change v.val i - v.val 0 = v.val i
                   rw [v.property, sub_zero]
      map_comp := by intro Δ Δ' Δ'' f g; ext v i; dsimp; abel }
  ∀ n : ℕ, 6 ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
    ∃ f : TopCat.toSSet.obj (TopCat.of P) ⟶ A, (H (n - 1)).map f.op ≠ 0) := by
  classical
  intro _ _ _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  dsimp only
  let F := ModuleCat.of (ZMod 2) (ZMod 2)
  let R : (ModuleCat.{0} (ZMod 2))ᵒᵖ := op F
  let H := fun d => (SSet.homologyFunctor R d).leftOp
  let X := TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))
  let f : X ⟶ barModel := classifyingMap (m + 2)
  change ∃ f' : X ⟶ barModel, (H (m + 2 - 1)).map f'.op ≠ 0
  refine ⟨f, ?_⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  intro hzero
  have hmap0 : SSet.homologyMap f R (m + 1) = 0 := Quiver.Hom.unop_inj hzero
  let deltas : Finset (Fin (m + 2) → ZMod 2) :=
    Finset.univ.filter fun δ => δ 0 = 0
  let z : R ⟶ (X.chainComplex R).X (m + 1) :=
    ∑ δ ∈ deltas, X.ιChainComplex (crossSimplex δ)
  have hz : z ≫ (X.chainComplex R).d (m + 1) m = 0 := by
    simp only [z, Preadditive.sum_comp, SSet.ιChainComplex_d]
    have hneg : ∀ δ : Fin (m + 2) → ZMod 2,
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • X.ιChainComplex (R := R) (X.δ i (crossSimplex δ)) =
        ∑ i : Fin (m + 2), X.ιChainComplex (R := R) (X.δ i (crossSimplex δ)) := by
      intro δ
      refine Finset.sum_congr rfl fun i _ => neg_one_zsmul_eq_self_op i.val _
    simp_rw [hneg]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine Finset.sum_involution (fun δ _ => flipSign k δ) ?_ ?_ ?_ ?_
    · intro δ _
      rw [crossSimplex_face_flipSign]
      have h2 := two_smul_eq_zero_op (X.ιChainComplex (R := R) (X.δ k (crossSimplex δ)))
      simpa [two_zsmul] using h2
    · intro δ _ _
      exact flipSign_ne k δ
    · intro δ hδ
      simp only [deltas, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      rw [flipSign_zero, hδ]
    · intro δ _
      exact flipSign_invol k δ
  let c : (barModel.chainComplex R).X (m + 1) ⟶ R :=
    Sigma.desc fun (v : barModel.obj (op ⦋m + 1⦌)) =>
      if cocycleVal v.val = 1 then 𝟙 R else 0
  have hc_eval : ∀ (v : barModel.obj (op ⦋m + 1⦌)),
      barModel.ιChainComplex v ≫ c = if cocycleVal v.val = 1 then 𝟙 R else 0 := by
    intro v
    exact Sigma.ι_desc (fun (v : barModel.obj (op ⦋m + 1⦌)) =>
      if cocycleVal v.val = 1 then 𝟙 R else 0) v
  have hc : (barModel.chainComplex R).d (m + 2) (m + 1) ≫ c = 0 := by
    apply barModel.chainComplex_hom_ext
    intro w
    rw [comp_zero, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    have hterm : ∀ j : Fin (m + 3),
        ((-1 : ℤ) ^ j.val • barModel.ιChainComplex (barModel.δ j w)) ≫ c =
          if cocycleVal (fun i => w.val (j.succAbove i)) = 1 then 𝟙 R else 0 := by
      intro j
      rw [Preadditive.zsmul_comp, neg_one_zsmul_eq_self_op, hc_eval]
      have hval : cocycleVal (barModel.δ j w).val =
          cocycleVal (fun i => w.val (j.succAbove i)) := by
        simp only [cocycleVal, barModel]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (w.val (j.succAbove i.succ) - w.val (j.succAbove 0)) -
          (w.val (j.succAbove i.castSucc) - w.val (j.succAbove 0)) =
          w.val (j.succAbove i.succ) - w.val (j.succAbove i.castSucc)
        ring
      rw [hval]
    simp_rw [hterm]
    have hsum : ∀ (S : Finset (Fin (m + 3))) (g : Fin (m + 3) → ZMod 2),
        (∑ j ∈ S, if g j = 1 then 𝟙 R else (0 : R ⟶ R)) =
          if (∑ j ∈ S, g j) = 1 then 𝟙 R else 0 := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ih]
        rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide +kernel) (g a) with hga | hga <;>
        rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide +kernel) (∑ j ∈ s, g j) with hgs | hgs
        · simp [hga, hgs]
        · simp [hga, hgs]
        · simp [hga, hgs]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide +kernel
          have h2 : 𝟙 R + 𝟙 R = (0 : R ⟶ R) := by
            simpa [two_zsmul] using two_smul_eq_zero_op (𝟙 R)
          simp [hga, hgs, h11, h2]
    rw [hsum, cocycleVal_sum_faces]
    simp
  have hnext : (ComplexShape.down ℕ).next (m + 1) = m := by simp
  have hprev : (ComplexShape.down ℕ).prev (m + 1) = m + 2 := by simp
  let z_cyc := (X.chainComplex R).liftCycles z m hnext hz
  let c_opcyc := (barModel.chainComplex R).descOpcycles c (m + 2) hprev hc
  have hcomp_zero : z ≫ (SSet.chainComplexMap f R).f (m + 1) ≫ c = 0 := by
    have h1 : z = z_cyc ≫ (X.chainComplex R).iCycles (m + 1) :=
      ((X.chainComplex R).liftCycles_i z m hnext hz).symm
    have h2 : c = (barModel.chainComplex R).pOpcycles (m + 1) ≫ c_opcyc :=
      ((barModel.chainComplex R).p_descOpcycles c (m + 2) hprev hc).symm
    have h3 : (X.chainComplex R).iCycles (m + 1) ≫
        (SSet.chainComplexMap f R).f (m + 1) ≫
        (barModel.chainComplex R).pOpcycles (m + 1) =
        (X.chainComplex R).homologyπ (m + 1) ≫
        SSet.homologyMap f R (m + 1) ≫
        (barModel.chainComplex R).homologyι (m + 1) := by
      exact (ShortComplex.π_homologyMap_ι
        ((HomologicalComplex.shortComplexFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) _ (m + 1)).map
          (SSet.chainComplexMap f R))).symm
    calc z ≫ (SSet.chainComplexMap f R).f (m + 1) ≫ c
        = z_cyc ≫ ((X.chainComplex R).iCycles (m + 1) ≫
            (SSet.chainComplexMap f R).f (m + 1) ≫
            (barModel.chainComplex R).pOpcycles (m + 1)) ≫ c_opcyc := by
          rw [h1, h2]
          simp only [Category.assoc]
      _ = z_cyc ≫ ((X.chainComplex R).homologyπ (m + 1) ≫
            SSet.homologyMap f R (m + 1) ≫
            (barModel.chainComplex R).homologyι (m + 1)) ≫ c_opcyc := by rw [h3]
      _ = 0 := by rw [hmap0]; simp
  let δ₀ : Fin (m + 2) → ZMod 2 := fun i => (i.val : ZMod 2)
  have hδ₀_mem : δ₀ ∈ deltas := by
    simp [deltas, δ₀]
  have hf_cross : ∀ δ ∈ deltas,
      (f.app (op ⦋m + 1⦌) (crossSimplex δ)).val = δ := by
    intro δ hδ
    have hδ0 : δ 0 = 0 := (Finset.mem_filter.1 hδ).2
    let g := TopCat.toSSetObjEquiv (TopCat.of (ProjSpace (m + 2))) (op ⦋m + 1⦌) (crossSimplex δ)
    have hL : Quot.mk _ ∘ crossSimplexLift δ = g := by
      funext t
      dsimp only [g, crossSimplex]
      rw [Equiv.apply_symm_apply]
      rfl
    funext i
    have hind := lift_sign_indep g (crossSimplexLift δ) hL i
    have hval : ∀ j : Fin (m + 2),
        signAt (crossSimplexLift δ (stdSimplex.vertex j))
          (canonicalSec (m + 2) (g (stdSimplex.vertex j))) = δ j := by
      intro j
      have hgj : g (stdSimplex.vertex j) =
          Quot.mk _ ⟨Pi.single j (1 : ℝ), dotProduct_single_one_self j⟩ := by
        dsimp only [g, crossSimplex]
        rw [Equiv.apply_symm_apply]
        change (Quot.mk _ (crossSimplexLift δ (stdSimplex.vertex j)) : ProjSpace (m + 2)) = _
        apply quot_mk_eq_iff.2
        rw [crossSimplexLift_vertex]
        by_cases h : δ j = 0
        · left; simp [h]
        · right; simp [h]
      rw [hgj, canonicalSec_basis]
      by_cases h : δ j = 0
      · have heq : crossSimplexLift δ (stdSimplex.vertex j) =
            ⟨Pi.single j (1 : ℝ), dotProduct_single_one_self j⟩ := by
          ext k
          rw [crossSimplexLift_vertex]
          simp [h]
        rw [heq, signAt_self, h]
      · have hne : crossSimplexLift δ (stdSimplex.vertex j) ≠
            ⟨Pi.single j (1 : ℝ), dotProduct_single_one_self j⟩ := by
          intro heq
          have hv := congrArg Subtype.val heq
          rw [crossSimplexLift_vertex, if_neg h] at hv
          have hvj := congrFun hv j
          simp at hvj
          linarith
        have hj1 : δ j = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) _ h
        simp [signAt, hne, hj1]
    have hf_eq : (f.app (op ⦋m + 1⦌) (crossSimplex δ)).val i =
        signAt (liftSimplex g (stdSimplex.vertex i))
          (canonicalSec (m + 2) (g (stdSimplex.vertex i))) := rfl
    rw [hf_eq, ← hind, hval i, hval 0, hδ0, sub_zero]
  have heval_one : z ≫ (SSet.chainComplexMap f R).f (m + 1) ≫ c = 𝟙 R := by
    simp only [z, Preadditive.sum_comp, SSet.ι_chainComplexMap_f_assoc]
    have hterm : ∀ δ ∈ deltas,
        barModel.ιChainComplex (f.app (op ⦋m + 1⦌) (crossSimplex δ)) ≫ c =
          if δ = δ₀ then 𝟙 R else 0 := by
      intro δ hδ
      rw [hc_eval, hf_cross δ hδ]
      by_cases h : δ = δ₀
      · subst h
        have hc1 : cocycleVal δ₀ = 1 := by
          rw [cocycleVal_eq_one_iff]
          intro i
          simp only [δ₀, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          intro heq
          have h10 : (1 : ZMod 2) = 0 := add_left_cancel (a := (i.val : ZMod 2)) (by
            simp at heq)
          exact one_ne_zero h10
        rw [if_pos hc1, if_pos rfl]
      · have hc0 : cocycleVal δ ≠ 1 := by
          intro hc1
          rw [cocycleVal_eq_one_iff] at hc1
          apply h
          funext i
          induction i using Fin.induction with
          | zero =>
            have h0 := (Finset.mem_filter.1 hδ).2
            simpa [δ₀] using h0
          | succ j ih =>
            have hsub : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide +kernel
            have hval : δ j.succ = δ j.castSucc + 1 := hsub _ _ (hc1 j)
            rw [hval, ih]
            simp [δ₀, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        rw [if_neg hc0, if_neg h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hδ₀_mem]
  rw [heval_one] at hcomp_zero
  have hid : (𝟙 R : R ⟶ R).unop 1 = 1 := rfl
  have hz1 : (0 : R ⟶ R).unop 1 = 0 := rfl
  rw [hcomp_zero] at hid
  rw [hid] at hz1
  exact one_ne_zero hz1

end

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Cls

end PartD

section PartE


-- Credit: @bigdegenenergy

/-!
Integral sphere homology, using the PoincareLib construction of the singular subdivision, excision and sphere recurrence.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
This adaptation changes the coefficients to ZMod 2, computes the required sphere
groups, and identifies the opposite-category cohomology via vector space duality.
-/

noncomputable section ModTwoRelativeChains

/-!

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/

section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace OMA.OssermanSphereHomology

abbrev modTwoCoefficient : ModuleCat.{u} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))

abbrev modTwoChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj
    modTwoCoefficient

abbrev modTwoChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  modTwoChainsFunctor.obj (TopCat.of X)

abbrev sphereSingularHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} (ZMod 2) :=
  (modTwoChains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoSubspaceChains (A : Set X) : modTwoChains A ⟶ modTwoChains X :=
  modTwoChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem subspaceChains_mono (A : Set X) : Mono (modTwoSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (modTwoChainsFunctor.map i)
  infer_instance

abbrev relativeChains (A : Set X) : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  cokernel (modTwoSubspaceChains A)

abbrev modTwoRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} (ZMod 2) :=
  (relativeChains A).homology n

abbrev relativeProjection (A : Set X) :
    modTwoChains X ⟶ relativeChains A :=
  cokernel.π (modTwoSubspaceChains A)

abbrev toRelativeHomology (A : Set X) (n : Nat) :
    sphereSingularHomology X n ⟶ modTwoRelativeHomology A n :=
  HomologicalComplex.homologyMap (relativeProjection A) n

def relativeChainsMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : relativeChains A ⟶ relativeChains B :=
  cokernel.map (modTwoSubspaceChains A) (modTwoSubspaceChains B)
    (modTwoChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (modTwoChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [modTwoSubspaceChains, ← Functor.map_comp]
      rfl)

theorem modTwoRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (relativeProjection A ) ( relativeChainsMap f hf)) =
      (CategoryStruct.comp (modTwoChainsFunctor.map (TopCat.ofHom f) ) ( relativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev relativeChainSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} (ZMod 2)) Nat) :=
  ShortComplex.cokernelSequence (modTwoSubspaceChains A)

theorem relativeChainSequence_shortExact (A : Set X) :
    (relativeChainSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (modTwoSubspaceChains A)
  mono_f := subspaceChains_mono A

theorem contractible_homology_zero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (sphereSingularHomology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (sphereSingularHomology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} (ZMod 2)) n modTwoCoefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (modTwoChainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (modTwoChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (modTwoChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end OMA.OssermanSphereHomology
end

end ModTwoRelativeChains

noncomputable section ModTwoChainCoordinates

/-!

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/

section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace OMA.OssermanSphereHomology

abbrev modTwoSimplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def simplexFace (n : Nat) (i : Fin (n + 2)) :
    C(modTwoSimplex n, modTwoSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoSingularGenerator {n : Nat} (s : C(modTwoSimplex n, X)) :
    modTwoCoefficient.{u} ⟶ (modTwoChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def modTwoChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (modTwoChains X).X n ≃ₗ[(ZMod 2)]
      (C(modTwoSimplex n, X) →₀ ULift.{u} (ZMod 2)) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan modTwoCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem coordinates_generator {n : Nat}
    (s : C(modTwoSimplex n, X)) (a : ULift.{u} (ZMod 2)) :
    modTwoChainCoordinates X n (modTwoSingularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan modTwoCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan modTwoCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (modTwoSingularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) E
    (e.hom (modTwoSingularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem generator_comp_d {n : Nat}
    (s : C(modTwoSimplex (n + 1), X)) :
    (CategoryStruct.comp (modTwoSingularGenerator s ) ( (modTwoChains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        modTwoSingularGenerator (s.comp (simplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex modTwoCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (simplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := modTwoCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (simplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem generator_comp_map {n : Nat}
    (s : C(modTwoSimplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (modTwoSingularGenerator s ) (
      (modTwoChainsFunctor.map (TopCat.ofHom f)).f n)) =
        modTwoSingularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) modTwoCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem mem_subspaceChains_range_iff (A : Set X) (n : Nat)
    (c : (modTwoChains X).X n) :
    c ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom ↔
      ∀ s ∈ (modTwoChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(modTwoSimplex n, A) → C(modTwoSimplex n, X) := fun s => v.comp s
  let i := (modTwoSubspaceChains A).f n
  let EA := modTwoChainCoordinates A n
  let EX := modTwoChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(modTwoSimplex n, X) => k z) h
  have hgen (s : C(modTwoSimplex n, A)) :
      (CategoryStruct.comp (modTwoSingularGenerator s ) ( i)) = modTwoSingularGenerator (f s) :=
    generator_comp_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} (ZMod 2)) (ZMod 2) f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = modTwoSingularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (coordinates_generator s a).symm
    have hg : i (modTwoSingularGenerator s a) = modTwoSingularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, coordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (modTwoChains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(modTwoSimplex n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem chain_eq_sum_generators (n : Nat)
    (c : (modTwoChains X).X n) :
    c = ∑ s ∈ (modTwoChainCoordinates X n c).support,
      modTwoSingularGenerator s (modTwoChainCoordinates X n c s) := by
  apply (modTwoChainCoordinates X n).injective
  simp only [map_sum]
  calc
    modTwoChainCoordinates X n c =
        ∑ s ∈ (modTwoChainCoordinates X n c).support,
          Finsupp.single s (modTwoChainCoordinates X n c s) :=
      (Finsupp.sum_single (modTwoChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (coordinates_generator s _).symm

end OMA.OssermanSphereHomology
end

end ModTwoChainCoordinates

noncomputable section ModTwoHomologyZero

/-!

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/

section
open CategoryTheory Limits
open scoped Simplicial

universe u

namespace OMA.OssermanSphereHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    sphereSingularHomology X 0 ⟶ modTwoCoefficient :=
  (TopCat.of X).singularHomology₀ε modTwoCoefficient

def pointClass (x : X) : modTwoCoefficient ⟶ sphereSingularHomology X 0 :=
  (CategoryStruct.comp ((modTwoChains X).liftCycles
    (modTwoSingularGenerator (ContinuousMap.const (modTwoSimplex 0) x))
    0 (by simp) (by simp) ) ( (modTwoChains X).homologyπ 0))

theorem pointClass_augmentation (x : X) :
    (CategoryStruct.comp (pointClass x ) ( modTwoHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    modTwoCoefficient _

theorem modTwoHomologyZero_hom_ext {M : ModuleCat.{u} (ZMod 2)}
    (f g : sphereSingularHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (pointClass x ) ( f)) = (CategoryStruct.comp (pointClass x ) ( g))) : f = g := by
  let K := modTwoChains X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (modTwoSimplex 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (modTwoSingularGenerator s ) ( e.inv)) =
      K.liftCycles (modTwoSingularGenerator s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (modTwoSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (modTwoSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (modTwoSingularGenerator s), hl,
    ← Category.assoc (modTwoSingularGenerator s), hl, hs]
  exact h (s default)

theorem modTwoPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (pointClass x ) ( HomologicalComplex.homologyMap
        (modTwoChainsFunctor.map (TopCat.ofHom f)) 0)) = pointClass (f x) := by
  let F := modTwoChainsFunctor.map (TopCat.ofHom f)
  let sx := modTwoSingularGenerator (ContinuousMap.const (modTwoSimplex 0) x)
  let sy := modTwoSingularGenerator (ContinuousMap.const (modTwoSimplex 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact generator_comp_map (ContinuousMap.const (modTwoSimplex 0) x) f
  have hl : (modTwoChains Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (modTwoChains Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((modTwoChains Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((modTwoChains X).liftCycles sx 0 (by simp) (by simp) ) (
      (modTwoChains X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((modTwoChains Y).liftCycles sy 0 (by simp) (by simp) ) (
      (modTwoChains Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem augmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (modTwoChainsFunctor.map (TopCat.ofHom f)) 0 ) (
      modTwoHomologyZeroAugmentation Y)) = modTwoHomologyZeroAugmentation X := by
  apply modTwoHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, modTwoPointClass_map,
    pointClass_augmentation, pointClass_augmentation]

theorem modTwoHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (modTwoHomologyZeroAugmentation X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε modTwoCoefficient)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def modTwoHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (modTwoChainsFunctor.map (TopCat.ofHom f)) 0) ≅
      kernel (modTwoHomologyZeroAugmentation X) := by
  let := modTwoHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (modTwoHomologyZeroAugmentation Y)).symm ≪≫
    kernelIsoOfEq (augmentation_natural f)

end OMA.OssermanSphereHomology
end

end ModTwoHomologyZero

noncomputable section ModTwoZeroSphere

/-!

The two point classes give two free mod-two coordinates. Augmentation is
their sum, whose kernel is the mod-two module generated by their difference.
-/

section
open CategoryTheory Limits

universe u

namespace OMA.OssermanSphereHomology

private def boolPairSum :
    ModuleCat.of (ZMod 2) (Bool → ULift.{u} (ZMod 2)) ⟶ modTwoCoefficient :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} (ZMod 2)) →ₗ[(ZMod 2)] ULift.{u} (ZMod 2)) +
      LinearMap.proj true)

private def modTwoPairSumKernelIso : kernel boolPairSum.{u} ≅ modTwoCoefficient := by
  let e : LinearMap.ker boolPairSum.{u}.hom ≃ₗ[(ZMod 2)] ULift.{u} (ZMod 2) :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer boolPairSum ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel isomorphic to the coefficient module. -/
def modTwoTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (modTwoHomologyZeroAugmentation X) ≅ modTwoCoefficient := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} (ZMod 2) := fun _ => modTwoCoefficient
  let eS : (∐ Q) ≅ ModuleCat.of (ZMod 2) (ZerothHomotopy X →₀ ULift.{u} (ZMod 2)) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of (ZMod 2) (ZerothHomotopy X →₀ ULift.{u} (ZMod 2)) ≅
      ModuleCat.of (ZMod 2) (Bool → ULift.{u} (ZMod 2)) :=
    ((Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) e).trans
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ULift.{u} (ZMod 2)) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso modTwoCoefficient
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( boolPairSum)))) = Limits.Sigma.desc (fun _ => 𝟙 modTwoCoefficient) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := (ZMod 2)) (M := ULift.{u} (ZMod 2))) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ULift.{u} (ZMod 2)) Bool)
        ((Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ULift.{u} (ZMod 2)) Bool)
        ((Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (modTwoHomologyZeroAugmentation X ) ( (Iso.refl modTwoCoefficient).hom)) =
      (CategoryStruct.comp (E.hom ) ( boolPairSum)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change modTwoHomologyZeroAugmentation X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( boolPairSum))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id modTwoCoefficient).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ modTwoPairSumKernelIso

private def modTwoZerothHomotopyEquivOfTotallyDisconnected
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl

private def modTwoRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num

private def zeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans modTwoRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit mod-two base of sphere homology. -/
def modTwoZeroSphereAugmentationKernelIso :
    kernel (modTwoHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ modTwoCoefficient := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool zeroSphereEquivBool.symm
  exact modTwoTwoComponentsAugmentationKernelIso S
    ((modTwoZerothHomotopyEquivOfTotallyDisconnected S).trans zeroSphereEquivBool)

end OMA.OssermanSphereHomology
end

end ModTwoZeroSphere

noncomputable section ModTwoSmallChains

/-!

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IsSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(modTwoSimplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def modTwoSmallChains (U : I → Set X) (n : Nat) :
    Submodule (ZMod 2) ((modTwoChains X).X n) :=
  Submodule.span (ZMod 2) (Set.range (fun s : {s : C(modTwoSimplex n, X) //
    IsSmallSimplex U s} => modTwoSingularGenerator s.val (ULift.up 1)))

def smallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) Nat := by
  have hpres (i j : Nat) (c : modTwoSmallChains U i) :
      (modTwoChains X).d i j c.val ∈ modTwoSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : modTwoSmallChains U (j + 1) ≤
          (modTwoSmallChains U j).comap ((modTwoChains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (modTwoChains X).d (j + 1) j
          (modTwoSingularGenerator s.val (ULift.up 1)) ∈ modTwoSmallChains U j
        let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X j) →+
            (modTwoChains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (generator_comp_d s.val)
        rw [map_sum] at he
        change (modTwoChains X).d (j + 1) j
          (modTwoSingularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (modTwoSmallChains U j).toAddSubgroup.zsmul_mem
        change modTwoSingularGenerator (s.val.comp (simplexFace j k))
          (ULift.up 1) ∈ modTwoSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (simplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨simplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(modTwoChains X).shape i j hij]
      exact (modTwoSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} (ZMod 2) := fun n =>
    letI : Module (ZMod 2) (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    ModuleCat.of (ZMod 2) (modTwoSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module (ZMod 2) (modTwoSmallChains U i) := (modTwoSmallChains U i).module
    letI : Module (ZMod 2) (modTwoSmallChains U j) := (modTwoSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (modTwoSmallChains U j)
      (((modTwoChains X).d i j).hom.domRestrict (modTwoSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (modTwoChains X).d i j c.val = 0
    rw [(modTwoChains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (modTwoChains X).d j k ((modTwoChains X).d i j c.val) = 0
    exact congrArg (fun f : (modTwoChains X).X i ⟶ (modTwoChains X).X k =>
      f c.val) ((modTwoChains X).d_comp_d i j k)

def smallInclusion (U : I → Set X) :
    smallChainComplex U ⟶ modTwoChains X where
  f n := by
    letI : Module (ZMod 2) (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    exact ModuleCat.ofHom (modTwoSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem modTwoSmallChainInclusion_mono (U : I → Set X) :
    Mono (smallInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end OMA.OssermanSphereHomology
end

end ModTwoSmallChains

noncomputable section ModTwoChainSupport

/-!

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem coordinates_map (f : C(X, Y)) (n : Nat)
    (c : (modTwoChains X).X n) :
    modTwoChainCoordinates Y n ((modTwoChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (modTwoChainCoordinates X n c) := by
  let EX := modTwoChainCoordinates X n
  let EY := modTwoChainCoordinates Y n
  let q := (modTwoChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} (ZMod 2)) (ZMod 2) (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = modTwoSingularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (coordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (modTwoSingularGenerator s a) = modTwoSingularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (generator_comp_map s f)
    rw [hq, coordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem modTwoSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(modTwoSimplex n, X)) (hs : IsSmallSimplex U s)
    (a : ULift.{u} (ZMod 2)) : modTwoSingularGenerator s a ∈ modTwoSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
    apply ULift.ext
    simp
  rw [ha, LinearMap.map_smul]
  apply (modTwoSmallChains U n).smul_mem _
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem mem_small_of_support (U : I → Set X) (n : Nat)
    (c : (modTwoChains X).X n)
    (hc : ∀ s ∈ (modTwoChainCoordinates X n c).support, IsSmallSimplex U s) :
    c ∈ modTwoSmallChains U n := by
  rw [chain_eq_sum_generators n c]
  apply Submodule.sum_mem
  intro s hs
  exact modTwoSingularGenerator_mem_small U s (hc s hs) _

theorem modTwoSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : modTwoSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply mem_small_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem smallInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (smallInclusion U) := by
  have hdeg (n : Nat) : IsIso ((smallInclusion U).f n) := by
    let : Mono ((smallInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((smallInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [modTwoSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem subspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((modTwoSubspaceChains A).f n).hom ≤ modTwoSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply mem_small_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := coordinates_map v n c
  change modTwoChainCoordinates X n ((modTwoSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem generator_mem_subspaceChains_range (A : Set X) {n : Nat}
    (s : C(modTwoSimplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} (ZMod 2)) :
    modTwoSingularGenerator s a ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom := by
  classical
  apply (mem_subspaceChains_range_iff A n _).mpr
  rw [coordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem modTwoSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (modTwoChains B).X n) :
    (modTwoSubspaceChains B).f n c ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((modTwoSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(modTwoSimplex n, B) → C(modTwoSimplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(modTwoSimplex n, X) => q z) h
  rw [mem_subspaceChains_range_iff, mem_subspaceChains_range_iff]
  have hcoord := coordinates_map v n c
  change modTwoChainCoordinates X n ((modTwoSubspaceChains B).f n c) =
    Finsupp.mapDomain g (modTwoChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (modTwoChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (modTwoChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem modTwoSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    modTwoSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((modTwoSubspaceChains A).f n).hom ⊔
        LinearMap.range ((modTwoSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (generator_mem_subspaceChains_range B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (generator_mem_subspaceChains_range A s.val hb _)
  · apply sup_le
    · exact subspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact subspaceChains_range_le_small _ B false (fun _ h => h) n

end OMA.OssermanSphereHomology
end

end ModTwoChainSupport

noncomputable section ModTwoOrderedChains

/-!

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/

section
open scoped BigOperators

universe u v w

namespace OMA.OssermanSphereHomology

abbrev modTwoOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ (ZMod 2)

def modTwoOrderedBoundary (V : Type u) (k : Nat) :
    modTwoOrderedChains V (k + 1) →ₗ[(ZMod 2)] modTwoOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def orderedCone {V : Type u} (k : Nat) (b : V) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V (k + 1) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def modTwoOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains W k :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v : Fin k → V => f ∘ v)

theorem orderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : (ZMod 2)) :
    modTwoOrderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [modTwoOrderedBoundary, Finsupp.lmapDomain_apply]

theorem orderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : (ZMod 2)) :
    orderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [orderedCone, Finsupp.lmapDomain_apply]

theorem orderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : (ZMod 2)) :
    modTwoOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [modTwoOrderedMap, Finsupp.lmapDomain_apply]

theorem orderedBoundary_cone_zero {V : Type u} (b : V)
    (c : modTwoOrderedChains V 0) :
    modTwoOrderedBoundary V 0 (orderedCone 0 b c) = c := by
  have h : (modTwoOrderedBoundary V 0).comp (orderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedBoundary V 0 (orderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [orderedCone_single, orderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem orderedBoundary_cone {V : Type u} (k : Nat) (b : V)
    (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedBoundary V (k + 1) (orderedCone (k + 1) b c) =
      c - orderedCone k b (modTwoOrderedBoundary V k c) := by
  have h : (modTwoOrderedBoundary V (k + 1)).comp (orderedCone (k + 1) b) =
      LinearMap.id - (orderedCone k b).comp (modTwoOrderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedBoundary V (k + 1)
        (orderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - orderedCone k b
        (modTwoOrderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [orderedCone_single, orderedBoundary_single,
      orderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_zsmul, orderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem orderedBoundary_squared {V : Type u} (k : Nat)
    (c : modTwoOrderedChains V (k + 2)) :
    modTwoOrderedBoundary V k (modTwoOrderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (modTwoOrderedBoundary V 0).comp (modTwoOrderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change modTwoOrderedBoundary V 0
          (modTwoOrderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            orderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [orderedCone_single, Fin.cons_self_tail]
        rw [hv, orderedBoundary_cone, map_sub,
          orderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (modTwoOrderedBoundary V (k + 1)).comp
          (modTwoOrderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change modTwoOrderedBoundary V (k + 1)
          (modTwoOrderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            orderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [orderedCone_single, Fin.cons_self_tail]
        rw [hv, orderedBoundary_cone, map_sub,
          orderedBoundary_cone, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem orderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedMap k f (modTwoOrderedBoundary V k c) =
      modTwoOrderedBoundary W k (modTwoOrderedMap (k + 1) f c) := by
  have h : (modTwoOrderedMap k f).comp (modTwoOrderedBoundary V k) =
      (modTwoOrderedBoundary W k).comp (modTwoOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedMap k f (modTwoOrderedBoundary V k (Finsupp.single v a)) =
      modTwoOrderedBoundary W k (modTwoOrderedMap (k + 1) f (Finsupp.single v a))
    rw [orderedBoundary_single, map_sum, orderedMap_single,
      orderedBoundary_single]
    simp only [map_zsmul, orderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem orderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap (k + 1) f (orderedCone k b c) =
      orderedCone k (f b) (modTwoOrderedMap k f c) := by
  have h : (modTwoOrderedMap (k + 1) f).comp (orderedCone k b) =
      (orderedCone k (f b)).comp (modTwoOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedMap (k + 1) f (orderedCone k b (Finsupp.single v a)) =
      orderedCone k (f b) (modTwoOrderedMap k f (Finsupp.single v a))
    rw [orderedCone_single, orderedMap_single,
      orderedMap_single, orderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end OMA.OssermanSphereHomology
end

end ModTwoOrderedChains

noncomputable section ModTwoOrderedSubdivision

/-!

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/

section
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

def modTwoOrderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V k :=
  Nat.rec (motive := fun k => modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum (ZMod 2) (fun v : Fin (k + 1) → V =>
      (LinearMap.id : (ZMod 2) →ₗ[(ZMod 2)] (ZMod 2)).smulRight
        (orderedCone k (b k v)
          (S (modTwoOrderedBoundary V k (Finsupp.single v 1)))))) k

def modTwoOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum (ZMod 2) (fun v : Fin (k + 1) → V =>
      (LinearMap.id : (ZMod 2) →ₗ[(ZMod 2)] (ZMod 2)).smulRight
        (orderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (modTwoOrderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem subdivision_zero :
    modTwoOrderedSubdivision b 0 = LinearMap.id := rfl

theorem orderedSubdivision_single (k : Nat)
    (v : Fin (k + 1) → V) :
    modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1) =
      orderedCone k (b k v)
        (modTwoOrderedSubdivision b k
          (modTwoOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [modTwoOrderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem orderedPrism_zero : modTwoOrderedPrism b 0 = 0 := rfl

theorem orderedPrism_single (k : Nat)
    (v : Fin (k + 1) → V) :
    modTwoOrderedPrism b (k + 1) (Finsupp.single v 1) =
      orderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
          modTwoOrderedPrism b k
            (modTwoOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [modTwoOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem subdivision_singleton_eq_id
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    modTwoOrderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change modTwoOrderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [orderedSubdivision_single, subdivision_zero]
  change orderedCone 0 (b 0 v)
    (modTwoOrderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [orderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, orderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : (ZMod 2)))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem modTwoOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    modTwoOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change modTwoOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [orderedPrism_single, subdivision_singleton_eq_id b hb,
    orderedPrism_zero]
  simp

theorem orderedBoundary_subdivision (k : Nat)
    (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedBoundary V k (modTwoOrderedSubdivision b (k + 1) c) =
      modTwoOrderedSubdivision b k (modTwoOrderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (modTwoOrderedBoundary V 0).comp (modTwoOrderedSubdivision b 1) =
          (modTwoOrderedSubdivision b 0).comp (modTwoOrderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V 0
          (modTwoOrderedSubdivision b 1 (Finsupp.single v 1)) =
            modTwoOrderedSubdivision b 0
              (modTwoOrderedBoundary V 0 (Finsupp.single v 1))
        rw [orderedSubdivision_single, orderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (modTwoOrderedBoundary V (k + 1)).comp
          (modTwoOrderedSubdivision b (k + 2)) =
          (modTwoOrderedSubdivision b (k + 1)).comp
            (modTwoOrderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V (k + 1)
          (modTwoOrderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            modTwoOrderedSubdivision b (k + 1)
              (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [orderedSubdivision_single, orderedBoundary_cone,
          ih, orderedBoundary_squared, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedPrism_boundary (k : Nat)
    (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedBoundary V (k + 1) (modTwoOrderedPrism b (k + 1) c) +
      modTwoOrderedPrism b k (modTwoOrderedBoundary V k c) =
        c - modTwoOrderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (modTwoOrderedBoundary V 1).comp (modTwoOrderedPrism b 1) +
          (modTwoOrderedPrism b 0).comp (modTwoOrderedBoundary V 0) =
          LinearMap.id - modTwoOrderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V 1
            (modTwoOrderedPrism b 1 (Finsupp.single v 1)) +
          modTwoOrderedPrism b 0 (modTwoOrderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - modTwoOrderedSubdivision b 1 (Finsupp.single v 1)
        rw [orderedPrism_single, orderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : modTwoOrderedBoundary V 0
            (Finsupp.single v 1 - modTwoOrderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, orderedBoundary_subdivision, subdivision_zero]
          exact sub_self _
        rw [orderedBoundary_cone, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (modTwoOrderedBoundary V (k + 2)).comp
          (modTwoOrderedPrism b (k + 2)) +
          (modTwoOrderedPrism b (k + 1)).comp (modTwoOrderedBoundary V (k + 1)) =
          LinearMap.id - modTwoOrderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V (k + 2)
            (modTwoOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          modTwoOrderedPrism b (k + 1)
            (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - modTwoOrderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [orderedBoundary_squared, map_zero, add_zero] at ht
        have hz : modTwoOrderedBoundary V (k + 1)
            (Finsupp.single v 1 - modTwoOrderedSubdivision b (k + 2) (Finsupp.single v 1) -
              modTwoOrderedPrism b (k + 1)
                (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, orderedBoundary_subdivision, ht, sub_self]
        rw [orderedPrism_single, orderedBoundary_cone,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem orderedMap_subdivision {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap k f (modTwoOrderedSubdivision b k c) =
      modTwoOrderedSubdivision bW k (modTwoOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (modTwoOrderedMap (k + 1) f).comp (modTwoOrderedSubdivision b (k + 1)) =
          (modTwoOrderedSubdivision bW (k + 1)).comp (modTwoOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedMap (k + 1) f
            (modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          modTwoOrderedSubdivision bW (k + 1)
            (modTwoOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [orderedSubdivision_single, orderedMap_cone, ih,
          orderedMap_boundary, orderedMap_single,
          orderedSubdivision_single, hb]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap (k + 1) f (modTwoOrderedPrism b k c) =
      modTwoOrderedPrism bW k (modTwoOrderedMap k f c) := by
  induction k with
  | zero => simp only [orderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (modTwoOrderedMap (k + 2) f).comp (modTwoOrderedPrism b (k + 1)) =
          (modTwoOrderedPrism bW (k + 1)).comp (modTwoOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedMap (k + 2) f
            (modTwoOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          modTwoOrderedPrism bW (k + 1)
            (modTwoOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [orderedPrism_single, orderedMap_cone,
          (modTwoOrderedMap (k + 1) f).map_sub,
          (modTwoOrderedMap (k + 1) f).map_sub,
          orderedMap_single, orderedMap_subdivision b bW f hb,
          ih, orderedMap_boundary, orderedMap_single,
          orderedPrism_single, hb]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : modTwoOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (modTwoOrderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (modTwoOrderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [orderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • orderedCone k (b k v)
        (modTwoOrderedSubdivision b k
          (modTwoOrderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (modTwoOrderedSubdivision b k
          (modTwoOrderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end OMA.OssermanSphereHomology
end

end ModTwoOrderedSubdivision

noncomputable section ModTwoSimplexSubdivisionGeometry

/-!

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/

section
open scoped BigOperators

namespace OMA.OssermanSphereHomology

def modTwoSimplexVertices (n : Nat) : Fin (n + 1) → modTwoSimplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def modTwoSimplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → modTwoSimplex d) : modTwoSimplex d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def modTwoSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) :
    C(modTwoSimplex n, modTwoSimplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem barycenter_apply (d n : Nat)
    (v : Fin (n + 1) → modTwoSimplex d) :
    (modTwoSimplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem barycenter_singleton (d : Nat) (v : Fin 1 → modTwoSimplex d) :
    modTwoSimplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [barycenter_apply]

theorem simplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (x : modTwoSimplex n) :
    (modTwoSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem simplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (i : Fin (n + 1)) :
    modTwoSimplexAffine v (modTwoSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [modTwoSimplexAffine, modTwoSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem simplexAffine_vertices (n : Nat) :
    modTwoSimplexAffine (modTwoSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [modTwoSimplexAffine, modTwoSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem modTwoSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → modTwoSimplex d)
    (w : Fin (k + 1) → modTwoSimplex n) :
    (modTwoSimplexAffine v).comp (modTwoSimplexAffine w) =
      modTwoSimplexAffine (fun i => modTwoSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, simplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem simplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → modTwoSimplex d)
    (w : Fin (k + 1) → modTwoSimplex n) :
    modTwoSimplexAffine v (modTwoSimplexBarycenter n k w) =
      modTwoSimplexBarycenter d k (fun i => modTwoSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [simplexAffine_apply, barycenter_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem simplexAffine_comp_face {d n : Nat}
    (v : Fin (n + 2) → modTwoSimplex d) (i : Fin (n + 2)) :
    (modTwoSimplexAffine v).comp (simplexFace n i) =
      modTwoSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, simplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem modTwoSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : modTwoSimplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (modTwoSimplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (modTwoSimplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [barycenter_apply]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (modTwoSimplexBarycenter d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (modTwoSimplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (modTwoSimplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem modTwoSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : modTwoSimplex n) : dist (modTwoSimplexAffine v x)
      (modTwoSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : modTwoSimplex n) :
      (modTwoSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [simplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem modTwoSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → modTwoSimplex d)
    (hw : w ∈ (modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [orderedSubdivision_single] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → modTwoSimplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => modTwoSimplex d)
            (modTwoSimplexBarycenter d (n + 1) v) t)
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (n + 1)
          (modTwoOrderedBoundary (modTwoSimplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [orderedBoundary_single, map_sum] at ht
      simp only [map_zsmul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (modTwoSimplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → modTwoSimplex d)
          (hu : Set.range u ⊆ A) : modTwoSimplexBarycenter d m u ∈ A := by
        change (modTwoSimplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [barycenter_apply, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : (ZMod 2))).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        modTwoOrderedSubdivision_support (modTwoSimplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (modTwoSimplexBarycenter d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        modTwoSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem modTwoSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → modTwoSimplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → modTwoSimplex d)
    (hw : w ∈ (((modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • orderedCone n
        (modTwoSimplexBarycenter d n u)
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) n
          (modTwoOrderedBoundary (modTwoSimplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [orderedSubdivision_single]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := modTwoSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end OMA.OssermanSphereHomology
end

end ModTwoSimplexSubdivisionGeometry

noncomputable section ModTwoTupleRealization

/-!

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def modTwoTupleRealization (d n : Nat) (s : C(modTwoSimplex d, X)) :
    modTwoOrderedChains (modTwoSimplex d) (n + 1) →ₗ[(ZMod 2)]
      (modTwoChains X).X n :=
  letI : MulAction (ZMod 2) ((modTwoChains X).X n) :=
    ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
    (fun v : Fin (n + 1) → modTwoSimplex d =>
      (LinearMap.id : (ZMod 2) →ₗ[(ZMod 2)] (ZMod 2)).smulRight (M := (modTwoChains X).X n)
        (modTwoSingularGenerator (s.comp (modTwoSimplexAffine v)) (ULift.up 1)))

theorem tupleRealization_single (d n : Nat)
    (s : C(modTwoSimplex d, X))
    (v : Fin (n + 1) → modTwoSimplex d) (a : (ZMod 2)) :
    modTwoTupleRealization d n s (Finsupp.single v a) =
      a • modTwoSingularGenerator (s.comp (modTwoSimplexAffine v)) (ULift.up 1) := by
  simp only [modTwoTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]

theorem tupleRealization_boundary (d n : Nat)
    (s : C(modTwoSimplex d, X))
    (c : modTwoOrderedChains (modTwoSimplex d) (n + 2)) :
    (modTwoChains X).d (n + 1) n (modTwoTupleRealization d (n + 1) s c) =
      modTwoTupleRealization d n s
        (modTwoOrderedBoundary (modTwoSimplex d) (n + 1) c) := by
  have h : ((modTwoChains X).d (n + 1) n).hom.comp
        (modTwoTupleRealization d (n + 1) s) =
      (modTwoTupleRealization d n s).comp
        (modTwoOrderedBoundary (modTwoSimplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (modTwoChains X).d (n + 1) n
        (modTwoTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      modTwoTupleRealization d n s
        (modTwoOrderedBoundary (modTwoSimplex d) (n + 1) (Finsupp.single v 1))
    rw [tupleRealization_single, one_smul,
      orderedBoundary_single, map_sum]
    simp only [map_zsmul, tupleRealization_single, one_smul]
    let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X n) →+
        (modTwoChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (generator_comp_d (s.comp (modTwoSimplexAffine v)))
    rw [map_sum] at hg
    change (modTwoChains X).d (n + 1) n
      (modTwoSingularGenerator (s.comp (modTwoSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (modTwoChains X).X n => ((-1 : Int) ^ i.val) • x)
    change modTwoSingularGenerator
        (s.comp ((modTwoSimplexAffine v).comp (simplexFace n i)))
          (ULift.up 1) =
      modTwoSingularGenerator (s.comp (modTwoSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [simplexAffine_comp_face]
  exact LinearMap.congr_fun h c

theorem tupleRealization_comp_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → modTwoSimplex e) (s : C(modTwoSimplex e, X))
    (c : modTwoOrderedChains (modTwoSimplex d) (n + 1)) :
    modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v)) c =
      modTwoTupleRealization e n s
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v) c) := by
  have h : modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v)) =
      (modTwoTupleRealization e n s).comp
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v))
        (Finsupp.single w a) =
      modTwoTupleRealization e n s
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v) (Finsupp.single w a))
    rw [orderedMap_single, tupleRealization_single,
      tupleRealization_single]
    apply congrArg (fun x : (modTwoChains X).X n => a • x)
    change modTwoSingularGenerator
        (s.comp ((modTwoSimplexAffine v).comp (modTwoSimplexAffine w)))
          (ULift.up 1) =
      modTwoSingularGenerator
        (s.comp (modTwoSimplexAffine ((modTwoSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [modTwoSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem tupleRealization_mem_small (U : I → Set X) (d n : Nat)
    (s : C(modTwoSimplex d, X)) (hs : IsSmallSimplex U s)
    (c : modTwoOrderedChains (modTwoSimplex d) (n + 1)) :
    modTwoTupleRealization d n s c ∈ modTwoSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → modTwoSimplex d) (a : (ZMod 2)) :
      modTwoTupleRealization d n s (Finsupp.single v a) ∈
        modTwoSmallChains U n := by
    rw [tupleRealization_single]
    apply (modTwoSmallChains U n).smul_mem _
    apply Submodule.subset_span
    refine ⟨⟨s.comp (modTwoSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨modTwoSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change modTwoTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ modTwoSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end OMA.OssermanSphereHomology
end

end ModTwoTupleRealization

noncomputable section ModTwoSubdivision

/-!

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/

section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace OMA.OssermanSphereHomology

def modTwoBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    modTwoChains X ⟶ modTwoChains X := by
  classical
  let R (n : Nat) (s : C(modTwoSimplex n, X)) :=
    modTwoTupleRealization n n s
      (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
        (Finsupp.single (modTwoSimplexVertices n) 1))
  let F (n : Nat) : (modTwoChains X).X n ⟶ (modTwoChains X).X n :=
    letI : MulAction (ZMod 2) ((modTwoChains X).X n) :=
      ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
        (fun s : C(modTwoSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
            (M := (modTwoChains X).X n) (R n s))).comp
        (modTwoChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(modTwoSimplex n, X)) (a : ULift.{u} (ZMod 2)) :
      F n (modTwoSingularGenerator s a) = a.down • R n s := by
    let : MulAction (ZMod 2) ((modTwoChains X).X n) :=
      ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
      (fun t : C(modTwoSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X n) (R n t)))
      (modTwoChainCoordinates X n (modTwoSingularGenerator s a)) = _
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hface (n : Nat) (s : C(modTwoSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (simplexFace n i)) =
        modTwoTupleRealization (n + 1) n s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (modTwoSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := modTwoSimplexVertices (n + 1) ∘ i.succAbove
    have hw : modTwoSimplexAffine w = simplexFace n i := by
      simpa only [w, simplexAffine_vertices, ContinuousMap.id_comp] using
        (simplexAffine_comp_face (modTwoSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → modTwoSimplex n) :
        modTwoSimplexAffine w (modTwoSimplexBarycenter n k v) =
          modTwoSimplexBarycenter (n + 1) k (modTwoSimplexAffine w ∘ v) :=
      simplexAffine_barycenter w v
    have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices n = w := by
      funext j
      exact simplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, tupleRealization_comp_affine,
      orderedMap_subdivision (modTwoSimplexBarycenter n)
        (modTwoSimplexBarycenter (n + 1)) (modTwoSimplexAffine w) hb,
      orderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(modTwoSimplex (n + 1), X)) :
      (modTwoChains X).d (n + 1) n
          (F (n + 1) (modTwoSingularGenerator s (ULift.up 1))) =
        F n ((modTwoChains X).d (n + 1) n
          (modTwoSingularGenerator s (ULift.up 1))) := by
    let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X n) →+
        (modTwoChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (generator_comp_d s)
    rw [map_sum] at hd
    change (modTwoChains X).d (n + 1) n
      (modTwoSingularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [tupleRealization_boundary, orderedBoundary_subdivision,
      orderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (modTwoSingularGenerator (s.comp (simplexFace n i)))) =
        R n (s.comp (simplexFace n i)) := by
      change F n (modTwoSingularGenerator (s.comp (simplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_smul (ZMod 2) _)
    exact congrArg (fun c : (modTwoChains X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (modTwoSingularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (modTwoChains X).d (j + 1) j))))) =
    (CategoryStruct.comp (modTwoSingularGenerator s ) ( ((CategoryStruct.comp ((modTwoChains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
    apply ULift.ext
    simp
  change (modTwoChains X).d (j + 1) j (F (j + 1) (modTwoSingularGenerator s a)) =
    F j ((modTwoChains X).d (j + 1) j (modTwoSingularGenerator s a))
  rw [ha]
  simp only [LinearMap.map_smul]
  exact congrArg (fun c : (modTwoChains X).X j => a.down • c) (hunit j s)

def subdivision_homotopy (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (modTwoChains X)) (modTwoBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(modTwoSimplex n, X)) :=
    modTwoTupleRealization n (n + 1) s
      (modTwoOrderedPrism (modTwoSimplexBarycenter n) (n + 1)
        (Finsupp.single (modTwoSimplexVertices n) 1))
  let T (n : Nat) : (modTwoChains X).X n ⟶ (modTwoChains X).X (n + 1) :=
    letI : MulAction (ZMod 2) ((modTwoChains X).X (n + 1)) :=
      ((modTwoChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (modTwoChains X).X (n + 1)) (ZMod 2)
        (fun s : C(modTwoSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
            (M := (modTwoChains X).X (n + 1)) (R n s))).comp
        (modTwoChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (modTwoChains X).X i ⟶ (modTwoChains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (modTwoChains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(modTwoSimplex n, X)) (a : ULift.{u} (ZMod 2)) :
      T n (modTwoSingularGenerator s a) = a.down • R n s := by
    let : MulAction (ZMod 2) ((modTwoChains X).X (n + 1)) :=
      ((modTwoChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X (n + 1)) (ZMod 2)
      (fun t : C(modTwoSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X (n + 1)) (R n t)))
      (modTwoChainCoordinates X n (modTwoSingularGenerator s a)) = _
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hS (n : Nat) (s : C(modTwoSimplex n, X)) :
      (modTwoBarycentricSubdivision X).f n (modTwoSingularGenerator s (ULift.up 1)) =
        modTwoTupleRealization n n s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
            (Finsupp.single (modTwoSimplexVertices n) 1)) := by
    let Q (t : C(modTwoSimplex n, X)) :=
      modTwoTupleRealization n n t
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
          (Finsupp.single (modTwoSimplexVertices n) 1))
    let : MulAction (ZMod 2) ((modTwoChains X).X n) :=
      ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
      (fun t : C(modTwoSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X n) (Q t)))
      (modTwoChainCoordinates X n (modTwoSingularGenerator s (ULift.up 1))) = Q s
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    simp
  have hface (n : Nat) (s : C(modTwoSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (simplexFace n i)) =
        modTwoTupleRealization (n + 1) (n + 1) s
          (modTwoOrderedPrism (modTwoSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (modTwoSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := modTwoSimplexVertices (n + 1) ∘ i.succAbove
    have hw : modTwoSimplexAffine w = simplexFace n i := by
      simpa only [w, simplexAffine_vertices, ContinuousMap.id_comp] using
        (simplexAffine_comp_face (modTwoSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → modTwoSimplex n) :
        modTwoSimplexAffine w (modTwoSimplexBarycenter n k v) =
          modTwoSimplexBarycenter (n + 1) k (modTwoSimplexAffine w ∘ v) :=
      simplexAffine_barycenter w v
    have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices n = w := by
      funext j
      exact simplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, tupleRealization_comp_affine,
      modTwoOrderedPrism_map (modTwoSimplexBarycenter n)
        (modTwoSimplexBarycenter (n + 1)) (modTwoSimplexAffine w) hb,
      orderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(modTwoSimplex n, X)) :
      modTwoSingularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)
          (modTwoSingularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (modTwoSingularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [modTwoOrderedPrism_one _ (barycenter_singleton 0),
            LinearMap.zero_apply, map_zero]
          exact one_smul (ZMod 2) _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change modTwoSingularGenerator s (ULift.up 1) =
          0 + (modTwoChains X).d 1 0 (T 0 (modTwoSingularGenerator s (ULift.up 1))) +
            (modTwoBarycentricSubdivision X).f 0 (modTwoSingularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [subdivision_singleton_eq_id _ (barycenter_singleton 0)]
        simp only [LinearMap.id_apply, tupleRealization_single,
          one_smul, simplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X n) →+
            (modTwoChains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (generator_comp_d s)
        rw [map_sum] at hd
        change (modTwoChains X).d (n + 1) n
          (modTwoSingularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((modTwoChains X).d (n + 1) n
            (modTwoSingularGenerator s (ULift.up 1))) =
          modTwoTupleRealization (n + 1) (n + 1) s
            (modTwoOrderedPrism (modTwoSimplexBarycenter (n + 1)) (n + 1)
              (modTwoOrderedBoundary (modTwoSimplex (n + 1)) (n + 1)
                (Finsupp.single (modTwoSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, orderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (modTwoSingularGenerator (s.comp (simplexFace n i)))) =
              R n (s.comp (simplexFace n i)) := by
            change T n
              (modTwoSingularGenerator (s.comp (simplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_smul (ZMod 2) _)
          exact congrArg (fun c : (modTwoChains X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (modTwoTupleRealization (n + 1) (n + 1) s)
          (modTwoOrderedPrism_boundary (modTwoSimplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (modTwoSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, tupleRealization_single, one_smul,
          simplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change modTwoSingularGenerator s (ULift.up 1) =
          T n ((modTwoChains X).d (n + 1) n (modTwoSingularGenerator s (ULift.up 1))) +
            (modTwoChains X).d (n + 2) (n + 1)
              (T (n + 1) (modTwoSingularGenerator s (ULift.up 1))) +
            (modTwoBarycentricSubdivision X).f (n + 1)
              (modTwoSingularGenerator s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [tupleRealization_boundary]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (modTwoSingularGenerator s ) ( 𝟙 ((modTwoChains X).X n))) =
      (CategoryStruct.comp (modTwoSingularGenerator s ) (
        (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
      apply ULift.ext
      simp
    change modTwoSingularGenerator s a =
      (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)
        (modTwoSingularGenerator s a)
    rw [ha]
    simp only [LinearMap.map_smul]
    exact congrArg (fun c : (modTwoChains X).X n => a.down • c) (hunit n s)

def iteratedSubdivision (X : Type u) [TopologicalSpace X] (k : Nat) :
    modTwoChains X ⟶ modTwoChains X :=
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def iteratedSubdivision_homotopy (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (modTwoChains X)) (iteratedSubdivision X k) := by
  classical
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  let T := subdivision_homotopy X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((modTwoChains X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem subdivision_preserves_small (U : I → Set X) (n : Nat)
    (c : (modTwoChains X).X n) (hc : c ∈ modTwoSmallChains U n) :
    (modTwoBarycentricSubdivision X).f n c ∈ modTwoSmallChains U n := by
  have hle : modTwoSmallChains U n ≤
      (modTwoSmallChains U n).comap ((modTwoBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (modTwoBarycentricSubdivision X).f n
      (modTwoSingularGenerator s.val (ULift.up 1)) ∈ modTwoSmallChains U n
    have hS : (modTwoBarycentricSubdivision X).f n
        (modTwoSingularGenerator s.val (ULift.up 1)) =
      modTwoTupleRealization n n s.val
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
          (Finsupp.single (modTwoSimplexVertices n) 1)) := by
      let Q (t : C(modTwoSimplex n, X)) :=
        modTwoTupleRealization n n t
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
            (Finsupp.single (modTwoSimplexVertices n) 1))
      let : MulAction (ZMod 2) ((modTwoChains X).X n) :=
        ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
        (fun t : C(modTwoSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
            (M := (modTwoChains X).X n) (Q t)))
        (modTwoChainCoordinates X n (modTwoSingularGenerator s.val (ULift.up 1))) = Q s.val
      rw [coordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      simp
    rw [hS]
    exact tupleRealization_mem_small U n n s.val s.property _
  exact hle hc

theorem modTwoIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (modTwoChains X).X i) (hc : c ∈ modTwoSmallChains U i) :
    (iteratedSubdivision_homotopy X k).hom i j c ∈ modTwoSmallChains U j := by
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (modTwoChains X).X n)
      (hc : c ∈ modTwoSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ modTwoSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact subdivision_preserves_small U n _ ih
  have hT (a b : Nat) (c : (modTwoChains X).X a)
      (hc : c ∈ modTwoSmallChains U a) :
      (subdivision_homotopy X).hom a b c ∈ modTwoSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : modTwoSmallChains U a ≤ (modTwoSmallChains U (a + 1)).comap
          ((subdivision_homotopy X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (subdivision_homotopy X).hom a (a + 1)
          (modTwoSingularGenerator s.val (ULift.up 1)) ∈ modTwoSmallChains U (a + 1)
        have hgen : (subdivision_homotopy X).hom a (a + 1)
            (modTwoSingularGenerator s.val (ULift.up 1)) =
          modTwoTupleRealization a (a + 1) s.val
            (modTwoOrderedPrism (modTwoSimplexBarycenter a) (a + 1)
              (Finsupp.single (modTwoSimplexVertices a) 1)) := by
          let Q (t : C(modTwoSimplex a, X)) :=
            modTwoTupleRealization a (a + 1) t
              (modTwoOrderedPrism (modTwoSimplexBarycenter a) (a + 1)
                (Finsupp.single (modTwoSimplexVertices a) 1))
          let : MulAction (ZMod 2) ((modTwoChains X).X (a + 1)) :=
            ((modTwoChains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [subdivision_homotopy, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (modTwoChains X).X (a + 1)) (ZMod 2)
            (fun t : C(modTwoSimplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
                (M := (modTwoChains X).X (a + 1)) (Q t)))
            (modTwoChainCoordinates X a (modTwoSingularGenerator s.val (ULift.up 1))) = Q s.val
          rw [coordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          simp
        rw [hgen]
        exact tupleRealization_mem_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(subdivision_homotopy X).zero a b hab]
      exact (modTwoSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (subdivision_homotopy X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem exists_small_iterate (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (modTwoChains X).X n) :
    ∃ k : Nat, (iteratedSubdivision X k).f n c ∈ modTwoSmallChains U n := by
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  have hS (m : Nat) (s : C(modTwoSimplex m, X)) :
      (modTwoBarycentricSubdivision X).f m (modTwoSingularGenerator s (ULift.up 1)) =
        modTwoTupleRealization m m s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter m) (m + 1)
            (Finsupp.single (modTwoSimplexVertices m) 1)) := by
    let Q (t : C(modTwoSimplex m, X)) :=
      modTwoTupleRealization m m t
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter m) (m + 1)
          (Finsupp.single (modTwoSimplexVertices m) 1))
    let : MulAction (ZMod 2) ((modTwoChains X).X m) :=
      ((modTwoChains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X m) (ZMod 2)
      (fun t : C(modTwoSimplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X m) (Q t)))
      (modTwoChainCoordinates X m (modTwoSingularGenerator s (ULift.up 1))) = Q s
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    simp
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(modTwoSimplex d, X))
      (b : modTwoOrderedChains (modTwoSimplex d) (m + 1)) :
      (modTwoBarycentricSubdivision X).f m (modTwoTupleRealization d m s b) =
        modTwoTupleRealization d m s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1) b) := by
    have he : ((modTwoBarycentricSubdivision X).f m).hom.comp
          (modTwoTupleRealization d m s) =
        (modTwoTupleRealization d m s).comp
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (modTwoBarycentricSubdivision X).f m
          (modTwoTupleRealization d m s (Finsupp.single w 1)) =
        modTwoTupleRealization d m s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → modTwoSimplex m) :
          modTwoSimplexAffine w (modTwoSimplexBarycenter m k v) =
            modTwoSimplexBarycenter d k (modTwoSimplexAffine w ∘ v) :=
        simplexAffine_barycenter w v
      have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices m = w := by
        funext i
        exact simplexAffine_vertex w i
      rw [tupleRealization_single, one_smul, hS,
        tupleRealization_comp_affine,
        orderedMap_subdivision (modTwoSimplexBarycenter m)
          (modTwoSimplexBarycenter d) (modTwoSimplexAffine w) hb,
        orderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(modTwoSimplex d, X))
      (b : modTwoOrderedChains (modTwoSimplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (modTwoTupleRealization d m s b) =
        modTwoTupleRealization d m s
          ((modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (modTwoBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (modTwoTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (modTwoChains X).X m)
      (hb : b ∈ modTwoSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ modTwoSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact subdivision_preserves_small U m _ ih
  have hgen (s : C(modTwoSimplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (modTwoSingularGenerator s (ULift.up 1)) ∈ modTwoSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (modTwoSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IsSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (modTwoSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change modTwoSingularGenerator s (ULift.up 1) ∈ modTwoSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (modTwoSimplex (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (modTwoOrderedSubdivision (modTwoSimplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (modTwoSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (modTwoSimplexVertices (m + 1) i)
              (modTwoSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (modTwoSimplexVertices (m + 1) i).property
            (modTwoSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → modTwoSimplex (m + 1)) (hw : w ∈ b.support) :
            IsSmallSimplex U (s.comp (modTwoSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              modTwoSimplexSubdivision_iterate_mesh r (modTwoSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (modTwoSimplexAffine w z) (w 0) < δ
          have hd := modTwoSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (modTwoSimplexVertices (m + 1) 0)
          rw [simplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : modTwoTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (modTwoSimplexVertices (m + 1)) 1) =
              modTwoSingularGenerator s (ULift.up 1) := by
          rw [tupleRealization_single, one_smul,
            simplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change modTwoTupleRealization (m + 1) (m + 1) s b ∈ modTwoSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change modTwoTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ modTwoSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [tupleRealization_single]
        apply (modTwoSmallChains U (m + 1)).smul_mem _
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (modTwoChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ modTwoSmallChains U n
  rw [chain_eq_sum_generators n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := modTwoChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (modTwoSingularGenerator s a) ∈ _
  rw [ha]
  simp only [LinearMap.map_smul]
  apply (modTwoSmallChains U n).smul_mem _
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end OMA.OssermanSphereHomology
end

end ModTwoSubdivision

noncomputable section ModTwoSmallHomology

/-!

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/

section
open CategoryTheory Limits

universe u v

namespace OMA.OssermanSphereHomology

private theorem homologyClass_zero_iff_boundary
    (K : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem modTwoSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (modTwoChains X).X n)
    (hc : (modTwoChains X).d n (n - 1) c = 0)
    (hsmall : c ∈ modTwoSmallChains U n)
    (b : (modTwoChains X).X (n + 1))
    (hb : (modTwoChains X).d (n + 1) n b = c) :
    ∃ b' : (modTwoChains X).X (n + 1),
      b' ∈ modTwoSmallChains U (n + 1) ∧
      (modTwoChains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := exists_small_iterate U hU hcover (n + 1) b
  let K := modTwoChains X
  let S := iteratedSubdivision X k
  let H := iteratedSubdivision_homotopy X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (modTwoSmallChains U (n + 1)).add_mem hk
      (modTwoIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small mod-two chains induces an isomorphism in every degree. -/
theorem modTwoSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (smallInclusion U) n) := by
  let K := modTwoChains X
  let L := smallChainComplex U
  let f := smallInclusion U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (homologyClass_zero_iff_boundary K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := modTwoSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (homologyClass_zero_iff_boundary L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := exists_small_iterate U hU hcover n (K.iCycles n z)
    let S := iteratedSubdivision X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (iteratedSubdivision_homotopy X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same mod-two homology. -/
theorem smallInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (smallInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact modTwoSmallChainInclusion_homology_isIso U hU hcover n

end OMA.OssermanSphereHomology
end

end ModTwoSmallHomology

noncomputable section ModTwoSmallRelativeChains

/-!

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/

section
open CategoryTheory Limits

universe u v

namespace OMA.OssermanSphereHomology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem modTwoSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (modTwoChains A).X n)
    (hc : c ∈ modTwoSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (modTwoSubspaceChains A).f n c ∈ modTwoSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : modTwoSmallChains V n ≤
      (modTwoSmallChains U n).comap ((modTwoSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (generator_comp_map s.val v)
    change (modTwoSubspaceChains A).f n (modTwoSingularGenerator s.val (ULift.up 1)) =
      modTwoSingularGenerator (v.comp s.val) (ULift.up 1) at he
    change (modTwoSubspaceChains A).f n (modTwoSingularGenerator s.val (ULift.up 1))
      ∈ modTwoSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def smallSubspaceInclusion (U : I → Set X) (A : Set X) :
    smallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      smallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module (ZMod 2) (modTwoSmallChains V n) := (modTwoSmallChains V n).module
    letI : Module (ZMod 2) (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (modTwoSmallChains U n)
      (((modTwoSubspaceChains A).f n).hom.domRestrict (modTwoSmallChains V n))
      (fun c => modTwoSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((modTwoSubspaceChains A).comm i j)

theorem smallSubspaceInclusion_compare (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (smallSubspaceInclusion U A ) ( smallInclusion U)) =
      (CategoryStruct.comp (smallInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        modTwoSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem modTwoSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (smallSubspaceInclusion U A) := by
  let : Mono (modTwoSubspaceChains A) := subspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((modTwoSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev smallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  cokernel (smallSubspaceInclusion U A)

abbrev smallRelativeProjection (U : I → Set X) (A : Set X) :
    smallChainComplex U ⟶ smallRelativeChains U A :=
  cokernel.π (smallSubspaceInclusion U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def smallRelativeComparison (U : I → Set X) (A : Set X) :
    smallRelativeChains U A ⟶ relativeChains A :=
  cokernel.map (smallSubspaceInclusion U A) (modTwoSubspaceChains A)
    (smallInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (smallInclusion U) (smallSubspaceInclusion_compare U A)

theorem smallRelativeProjection_compare (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (smallRelativeProjection U A ) ( smallRelativeComparison U A)) =
      (CategoryStruct.comp (smallInclusion U ) ( relativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative mod-two homology for every open cover. -/
theorem modTwoSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (smallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (smallSubspaceInclusion U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := modTwoSmallSubspaceChains_mono U A }
  let φ : S ⟶ relativeChainSequence A :=
    { τ₁ := smallInclusion V
      τ₂ := smallInclusion U
      τ₃ := smallRelativeComparison U A
      comm₁₂ := smallSubspaceInclusion_compare U A
      comm₂₃ := (smallRelativeProjection_compare U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (relativeChainSequence_shortExact A)
    (smallInclusion_quasiIso V hV hcoverV)
    (smallInclusion_quasiIso U hU hcover)

theorem modTwoSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (smallRelativeComparison U A) n) := by
  let := modTwoSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end OMA.OssermanSphereHomology
end

end ModTwoSmallRelativeChains

noncomputable section ModTwoExcision

/-!

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/

section
open CategoryTheory Limits

universe u

namespace OMA.OssermanSphereHomology

private theorem modTwoCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} (ZMod 2)) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem modTwo_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := smallInclusion UA
  let jB := smallInclusion UB
  let j := smallInclusion U
  let : IsIso jA := smallInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := smallInclusion_isIso_of_univ UB false hUB
  let f := modTwoSubspaceChains AB
  let g := smallSubspaceInclusion U A
  let q := (CategoryStruct.comp (inv jB ) ( smallSubspaceInclusion U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := modTwoChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( modTwoSubspaceChains A)) :=
    smallSubspaceInclusion_compare U A
  have hq : (CategoryStruct.comp (q ) ( j)) = modTwoSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, smallSubspaceInclusion_compare U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( modTwoSubspaceChains B)) = (CategoryStruct.comp (t ) ( modTwoSubspaceChains A)) := by
    change (CategoryStruct.comp (modTwoChainsFunctor.map _ ) ( modTwoChainsFunctor.map _)) =
      (CategoryStruct.comp (modTwoChainsFunctor.map _ ) ( modTwoChainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := modTwoSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (modTwoChains B).X m) :
      j.f m (q.f m b) = (modTwoSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (smallChainComplex UA).X m) :
      j.f m (g.f m a') = (modTwoSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (smallChainComplex U).X m) :
      ∃ (b : (modTwoChains B).X m) (c : (smallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((modTwoSubspaceChains A).f m).hom ⊔
        LinearMap.range ((modTwoSubspaceChains B).f m).hom := by
      rw [← modTwoSmallChains_two_eq_sup A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (modTwoChains B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (modTwoSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := modTwoCokernelMap_isIso f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := smallRelativeComparison U A
  have hr : (CategoryStruct.comp (relativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( smallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = relativeChainsMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (relativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      smallRelativeProjection_compare, ← Category.assoc, hq]
    exact (modTwoRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    modTwoSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end OMA.OssermanSphereHomology
end

end ModTwoExcision

noncomputable section ModTwoCoverHomology

/-!

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/

section
open CategoryTheory Limits

universe u

namespace OMA.OssermanSphereHomology

variable {X : Type u} [TopologicalSpace X]

theorem modTwoSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  change HomologicalComplex.homologyMap (modTwoChainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (modTwoChainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive mod-two homology. -/
theorem modTwoToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (toRelativeHomology A (n + 1)) := by
  let S := relativeChainSequence_shortExact A
  have hA := contractible_homology_zero A (n + 1) (by omega)
  let : Mono (toRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n) :=
    modTwoSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (toRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def coverHomologySuccIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    sphereSingularHomology X (n + 2) ≅
      sphereSingularHomology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (toRelativeHomology A (n + 2)) :=
    modTwoToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    modTwo_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (toRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (relativeChainSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (contractible_homology_zero B (n + 2) (by omega))
      (contractible_homology_zero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero mod-two homology. -/
def modTwoContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    sphereSingularHomology X 1 ≅ kernel (HomologicalComplex.homologyMap
      (modTwoSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (toRelativeHomology A 1) :=
    modTwoToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    modTwo_open_cover_excision A B hA hB hcover 1
  let S := relativeChainSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (contractible_homology_zero B 1 (by omega))
  exact asIso (toRelativeHomology A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end OMA.OssermanSphereHomology
end

end ModTwoCoverHomology

noncomputable section ModTwoHomologyEquiv

/-!

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/

section
open CategoryTheory
open scoped ContinuousMap

universe u

namespace OMA.OssermanSphereHomology

def modTwoHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : sphereSingularHomology X n ≅ sphereSingularHomology Y n where
  hom := HomologicalComplex.homologyMap
    (modTwoChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (modTwoChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n

end OMA.OssermanSphereHomology
end

end ModTwoHomologyEquiv

noncomputable section SphereOpenCover

/-!

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/

section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace OMA.OssermanSphereHomology

/-- Radial normalization gives an equivalence with punctured space. -/
def puncturedSpaceSphereHomotopyEquiv
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem puncturedSphereChart
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem exists_sphere_contractible_open_cover (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := puncturedSphereChart (n + 1) p
  obtain ⟨hB, _⟩ := puncturedSphereChart (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

end OMA.OssermanSphereHomology
end

end SphereOpenCover

noncomputable section ModTwoSphereHomology

/-!

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/

section
open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace OMA.OssermanSphereHomology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end OMA.OssermanSphereHomology
end

end ModTwoSphereHomology

noncomputable section ModTwoSphereBase

/-!

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/

section
open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace OMA.OssermanSphereHomology

def modTwoSphereH1Iso :
    sphereSingularHomology (sphere (0 : EuclideanSpace Real (Fin 2)) 1) 1 ≅
      modTwoCoefficient := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace Real (Fin 2)) 1) ⁻¹' A
  let eCover := modTwoContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace Real (Fin 1)) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := modTwoHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := modTwoHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (modTwoHomologyZeroAugmentation AB) ≅
        kernel (modTwoHomologyZeroAugmentation
          (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
    apply kernel.mapIso (modTwoHomologyZeroAugmentation AB)
      (modTwoHomologyZeroAugmentation
      (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (modTwoHomologyZeroAugmentation AB ) ( 𝟙 _)) = _
    rw [Category.comp_id]
    exact (augmentation_natural eInter.toFun).symm
  exact ⟨eCover ≪≫ eKernelB ≪≫ eKernelS ≪≫
    modTwoZeroSphereAugmentationKernelIso⟩

end OMA.OssermanSphereHomology
end

end ModTwoSphereBase

namespace OMA.OssermanSphereDual

open CategoryTheory Limits AlgebraicTopology Opposite

noncomputable section

abbrev F := ZMod 2
abbrev V := ModuleCat.{0} F
abbrev R : V := ModuleCat.of F F
abbrev D : Vᵒᵖ ⥤ V := (linearYoneda F V).obj R

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : PreservesLimitsOfSize.{0, 0} D := by
  let G := forget V
  let : PreservesLimitsOfSize.{0, 0} (D ⋙ G) :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0} (yoneda.obj R))
  exact preservesLimits_of_reflects_of_preserves D G

local instance : PreservesFiniteColimits D := by
  let G := forget₂ V AddCommGrpCat.{0}
  let : Injective R := ⟨fun g f hf => by
    obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective
      ((ModuleCat.mono_iff_injective f).mp hf) g.hom
    refine ⟨ModuleCat.ofHom l, ModuleCat.hom_ext ?_⟩
    exact hl⟩
  let : PreservesFiniteColimits (D ⋙ G) :=
    inferInstanceAs (PreservesFiniteColimits
      (preadditiveYonedaObj R ⋙ forget₂ _ AddCommGrpCat.{0}))
  exact preservesFiniteColimits_of_reflects_of_preserves D G

local instance : PreservesColimitsOfSize.{0, 0} D.rightOp :=
  preservesColimitsOfSize_rightOp D

local instance : D.rightOp.PreservesHomology := by
  let := preservesFiniteLimits_rightOp D
  let := preservesFiniteColimits_rightOp D
  infer_instance

def selfDual : D.obj (op R) ≅ R :=
  ({ toFun := fun f => f.hom
     invFun := ModuleCat.ofHom
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
     (R ⟶ R) ≃ₗ[F] (F →ₗ[F] F)).trans
      (LinearMap.ringLmapEquivSelf F F F) |>.toModuleIso

def freeIso : sigmaConst.{0}.obj (D.rightOp.obj R) ≅ sigmaConst.obj R ⋙ D.rightOp := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso D.rightOp (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (Sigma.ι _ i ≫ Sigma.map' f (fun _ => 𝟙 _)) ≫
      sigmaComparison D.rightOp (fun _ : J => R) =
    Sigma.ι _ i ≫ (sigmaComparison D.rightOp (fun _ : I => R) ≫
      D.rightOp.map (Sigma.map' f (fun _ => 𝟙 _)))
  rw [Sigma.ι_comp_map', Category.id_comp, ι_comp_sigmaComparison,
    ι_comp_sigmaComparison_assoc, ← D.rightOp.map_comp, Sigma.ι_comp_map', Category.id_comp]

def chainIso (X : TopCat.{0}) :
    ((singularChainComplexFunctor Vᵒᵖ).obj (op R)).obj X ≅
    (D.rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((singularChainComplexFunctor V).obj R).obj X) := by
  let S := TopCat.toSSet.obj X
  let A := S ⋙ sigmaConst.obj R
  let e := (alternatingFaceMapComplex Vᵒᵖ).mapIso (Functor.isoWhiskerLeft S freeIso)
  have q := Functor.congr_obj (map_alternatingFaceMapComplex D.rightOp) A
  exact ((singularChainComplexFunctor Vᵒᵖ).mapIso selfDual.op).app X ≪≫
    e ≪≫ (eqToIso q).symm

abbrev Cohom (d : ℕ) (X : TopCat.{0}) :=
   (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).leftOp).obj (op X)

abbrev Homol (d : ℕ) (X : TopCat.{0}) :=
   ((singularHomologyFunctor V d).obj R).obj X

def duality (d : ℕ) (X : TopCat.{0}) :
    D.obj (op (Homol d X)) ≅ Cohom d X := by
  let C := ((singularChainComplexFunctor V).obj R).obj X
  exact (((HomologicalComplex.homologyFunctor Vᵒᵖ _ d).mapIso (chainIso X)) ≪≫
    (C.sc d).mapHomologyIso D.rightOp).unop

end

end OMA.OssermanSphereDual

namespace OMA.OssermanSphereHomology

open CategoryTheory Limits AlgebraicTopology Metric
open scoped ContinuousMap

noncomputable section

abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

def sphereHomologyStep (m k : ℕ) :
    sphereSingularHomology (Sphere (m + 2)) (k + 2) ≅ sphereSingularHomology (Sphere (m + 1)) (k + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (m + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨coverHomologySuccIso A B hA hB hcover k ≪≫
    modTwoHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (k + 1)⟩

def sphereHomologyOne (m : ℕ) :
    sphereSingularHomology (Sphere (m + 1)) 1 ≅ kernel (modTwoHomologyZeroAugmentation (Sphere m)) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover m
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → Sphere (m + 1)) ⁻¹' A
  let eInter : AB ≃ₕ Sphere m :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := modTwoHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : kernel (modTwoHomologyZeroAugmentation AB) ≅
      kernel (modTwoHomologyZeroAugmentation (Sphere m)) := by
    apply kernel.mapIso _ _ eH0 (Iso.refl _)
    rw [Iso.refl_hom, Category.comp_id]
    exact (augmentation_natural eInter.toFun).symm
  exact ⟨modTwoContractibleCoverHomologyOneIso A B hA hB hcover ≪≫
    modTwoHomologyZeroMapKernelIso iAB ≪≫ he⟩

def sphereTop (m : ℕ) : sphereSingularHomology (Sphere (m + 1)) (m + 1) ≅ modTwoCoefficient := by
  induction m with
  | zero => exact modTwoSphereH1Iso
  | succ m ih => exact sphereHomologyStep m m ≪≫ ih

theorem sphereBelow (k m : ℕ) (h : k < m) :
    IsZero (sphereSingularHomology (Sphere (m + 1)) (k + 1)) := by
  induction k generalizing m with
  | zero =>
    let : PathConnectedSpace (Sphere m) := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (show 1 < m + 1 by omega)) _ zero_le_one)
    let : IsIso (modTwoHomologyZeroAugmentation (Sphere m)) :=
      modTwoHomologyZeroAugmentation_isIso _
    exact (isZero_kernel_of_mono _).of_iso (sphereHomologyOne m)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact (ih m (by omega)).of_iso (sphereHomologyStep m k)

def homologySphereIso (n d : ℕ) :
    OMA.OssermanSphereDual.Homol d (TopCat.sphere n) ≅ sphereSingularHomology (Sphere n) d := by
  let H := singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d
  let e : OMA.OssermanSphereDual.R ≅ modTwoCoefficient :=
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).symm.toModuleIso
  let s : TopCat.sphere n ≅ TopCat.of (Sphere n) := TopCat.isoOfHomeo Homeomorph.ulift
  exact (H.obj _).mapIso s ≪≫ (H.mapIso e).app _

end
end OMA.OssermanSphereHomology

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Rp

open CategoryTheory Limits AlgebraicTopology Opposite Metric
open scoped ContinuousMap Topology unitInterval BigOperators

noncomputable section

open OMA.OssermanSphereHomology
open OMA.OssermanSphereDual

def sphereHomologyStepAll (m k : ℕ) :
    sphereSingularHomology (Sphere (m + 1)) (k + 2) ≅
      sphereSingularHomology (Sphere m) (k + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover m
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨coverHomologySuccIso A B hA hB hcover k ≪≫
    modTwoHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (k + 1)⟩

private def sphereZeroEquivBool : Sphere 0 ≃ Bool :=
  (Homeomorph.refl _).toEquiv.trans (by
    let e := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
    let eS : Sphere 0 ≃ Metric.sphere (0 : ℝ) 1 :=
      e.toEquiv.subtypeEquiv (fun x => by
        simp only [Metric.mem_sphere, dist_zero_right]
        change ‖x‖ = 1 ↔ ‖e x‖ = 1
        rw [e.norm_map]
        exact Iff.rfl)
    exact eS.trans
      { toFun := fun x => if x.val = 1 then true else false
        invFun := fun b => ⟨if b then 1 else -1, by cases b <;> simp⟩
        left_inv := fun x => by
          have hxnorm : |x.val| = 1 := by
            have hx : dist x.val (0 : ℝ) = 1 := x.property
            rw [Real.dist_eq, sub_zero] at hx
            exact hx
          have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
          apply Subtype.ext
          rcases hx with hx | hx <;> norm_num [hx]
        right_inv := fun b => by cases b <;> norm_num })

theorem sphereAbove (m k : ℕ) (h : m < k) :
    IsZero (sphereSingularHomology (Sphere m) k) := by
  induction m generalizing k with
  | zero =>
    let : Finite (Sphere 0) := Finite.of_equiv Bool sphereZeroEquivBool.symm
    exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} (ZMod 2)) k modTwoCoefficient (TopCat.of (Sphere 0)) (by omega)
  | succ m ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    exact (ih (k' + 1) (by omega)).of_iso (sphereHomologyStepAll m k')

abbrev RPSphere (m : ℕ) : Type := {u : Fin (m + 1) → ℝ // dotProduct u u = 1}

abbrev RPRel (m : ℕ) (x y : RPSphere m) : Prop := x.val = y.val ∨ x.val = -y.val

abbrev RP (m : ℕ) : Type := Quot (RPRel m)

lemma rp_zero_subsingleton : Subsingleton (RP 0) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.inductionOn with
  | _ x =>
    induction b using Quot.inductionOn with
    | _ y =>
      have hx : x.val 0 = 1 ∨ x.val 0 = -1 := by
        have h := x.property
        rw [dotProduct, Fin.sum_univ_one] at h
        exact mul_self_eq_one_iff.1 h
      have hy : y.val 0 = 1 ∨ y.val 0 = -1 := by
        have h := y.property
        rw [dotProduct, Fin.sum_univ_one] at h
        exact mul_self_eq_one_iff.1 h
      apply Quot.sound
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · left; ext i; fin_cases i; exact hx.trans hy.symm
      · right; ext i; fin_cases i; simp [hx, hy]
      · right; ext i; fin_cases i; simp [hx, hy]
      · left; ext i; fin_cases i; exact hx.trans hy.symm

def projNormSq {m : ℕ} (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), x i.castSucc * x i.castSucc

lemma projNormSq_nonneg {m : ℕ} (x : Fin (m + 2) → ℝ) : 0 ≤ projNormSq x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma projNormSq_neg {m : ℕ} (x : Fin (m + 2) → ℝ) : projNormSq (-x) = projNormSq x := by
  simp [projNormSq]

lemma projNormSq_add_last {m : ℕ} (x : Fin (m + 2) → ℝ) :
    projNormSq x + x (Fin.last (m + 1)) * x (Fin.last (m + 1)) = dotProduct x x := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  rfl

lemma projNormSq_pos_iff {m : ℕ} (x : Fin (m + 2) → ℝ) :
    0 < projNormSq x ↔ ∃ i : Fin (m + 1), x i.castSucc ≠ 0 := by
  constructor
  · intro h
    by_contra h0
    push Not at h0
    have hz : projNormSq x = 0 := Finset.sum_eq_zero (fun i _ => by simp [h0 i])
    linarith
  · rintro ⟨i, hi⟩
    exact lt_of_lt_of_le (mul_self_pos.2 hi)
      (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j.castSucc)) (Finset.mem_univ i))

def RPA (m : ℕ) : Set (RP (m + 1)) :=
  {p | Quot.lift (fun x : RPSphere (m + 1) => 0 < projNormSq x.val)
    (fun x y h => propext (by
      rcases h with h | h
      · rw [h]
      · simp [h, projNormSq_neg])) p}

def RPB (m : ℕ) : Set (RP (m + 1)) :=
  {p | Quot.lift (fun x : RPSphere (m + 1) => x.val (Fin.last (m + 1)) ≠ 0)
    (fun x y h => propext (by
      rcases h with h | h
      · rw [h]
      · simp [h])) p}

lemma mem_RPA_mk {m : ℕ} {x : RPSphere (m + 1)}
    (h : Quot.mk (RPRel (m + 1)) x ∈ RPA m) : 0 < projNormSq x.val :=
  h

lemma isOpen_RPA (m : ℕ) : IsOpen (RPA m) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have hc : Continuous (fun x : RPSphere (m + 1) => projNormSq x.val) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i.castSucc).comp continuous_subtype_val).mul
        ((continuous_apply i.castSucc).comp continuous_subtype_val)
  exact isOpen_Ioi.preimage hc

lemma isOpen_RPB (m : ℕ) : IsOpen (RPB m) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have hc : Continuous (fun x : RPSphere (m + 1) => x.val (Fin.last (m + 1))) :=
    (continuous_apply (Fin.last (m + 1))).comp continuous_subtype_val
  exact isOpen_compl_singleton.preimage hc

lemma RPA_union_RPB (m : ℕ) : RPA m ∪ RPB m = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  induction p using Quot.inductionOn with
  | _ x =>
    by_cases h : x.val (Fin.last (m + 1)) = 0
    · left
      change 0 < projNormSq x.val
      have hd := projNormSq_add_last x.val
      rw [x.property, h, mul_zero, add_zero] at hd
      linarith
    · exact Or.inr h

def RPBMap (m : ℕ) : RP (m + 1) → (Fin (m + 1) → ℝ) :=
  Quot.lift (fun x i => x.val i.castSucc / x.val (Fin.last (m + 1)))
    (fun x y h => by
      ext i
      rcases h with h | h
      · rw [h]
      · simp [h, neg_div_neg_eq])

def RPBInvRadius {m : ℕ} (y : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i : Fin (m + 1), y i * y i)

lemma RPBInvRadius_pos {m : ℕ} (y : Fin (m + 1) → ℝ) : 0 < RPBInvRadius y := by
  unfold RPBInvRadius
  apply Real.sqrt_pos.2
  have h0 : 0 ≤ ∑ i : Fin (m + 1), y i * y i :=
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  linarith

lemma RPBInvRadius_sq {m : ℕ} (y : Fin (m + 1) → ℝ) :
    RPBInvRadius y * RPBInvRadius y = 1 + ∑ i : Fin (m + 1), y i * y i := by
  unfold RPBInvRadius
  have h0 : 0 ≤ 1 + ∑ i : Fin (m + 1), y i * y i := by
    have hs : 0 ≤ ∑ i : Fin (m + 1), y i * y i :=
      Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    linarith
  exact Real.mul_self_sqrt h0

def RPBInvVec {m : ℕ} (y : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.snoc (fun i => y i / RPBInvRadius y) (1 / RPBInvRadius y)

lemma RPBInvVec_dot {m : ℕ} (y : Fin (m + 1) → ℝ) :
    dotProduct (RPBInvVec y) (RPBInvVec y) = 1 := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [RPBInvVec, Fin.snoc_castSucc, Fin.snoc_last]
  have hr : RPBInvRadius y ≠ 0 := (RPBInvRadius_pos y).ne'
  have hsq := RPBInvRadius_sq y
  have hsum : (∑ i : Fin (m + 1), (y i / RPBInvRadius y) * (y i / RPBInvRadius y)) =
      (∑ i : Fin (m + 1), y i * y i) / (RPBInvRadius y * RPBInvRadius y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum]
  have h1 : (1 / RPBInvRadius y) * (1 / RPBInvRadius y) = 1 / (RPBInvRadius y * RPBInvRadius y) := by
    ring
  rw [h1, ← add_div, add_comm, ← hsq, div_self (mul_ne_zero hr hr)]

def RPBHomeo (m : ℕ) : RPB m ≃ₜ (Fin (m + 1) → ℝ) where
  toFun p := RPBMap m p.val
  invFun y := ⟨Quot.mk _ ⟨RPBInvVec y, RPBInvVec_dot y⟩, by
    change (RPBInvVec y) (Fin.last (m + 1)) ≠ 0
    simp only [RPBInvVec, Fin.snoc_last, one_div, ne_eq, inv_eq_zero]
    exact (RPBInvRadius_pos y).ne'⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨p, hp⟩
    induction p using Quot.inductionOn with
    | _ x =>
      change Quot.mk _ _ = Quot.mk _ x
      apply Quot.sound
      change x.val (Fin.last (m + 1)) ≠ 0 at hp
      set c := x.val (Fin.last (m + 1))
      set y : Fin (m + 1) → ℝ := fun i => x.val i.castSucc / c
      have hsq : 1 + ∑ i : Fin (m + 1), y i * y i = 1 / (c * c) := by
        have hd : projNormSq x.val + c * c = 1 := by
          simpa [c] using (projNormSq_add_last x.val).trans x.property
        have hsum : ∑ i : Fin (m + 1), y i * y i = projNormSq x.val / (c * c) := by
          rw [projNormSq, Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [y]; ring
        rw [hsum]
        field_simp
        linarith
      have hr : RPBInvRadius y = 1 / |c| := by
        unfold RPBInvRadius
        rw [hsq, one_div, Real.sqrt_inv, Real.sqrt_mul_self_eq_abs, one_div]
      rcases lt_or_gt_of_ne hp with hc_neg | hc_pos
      · right
        ext j
        have habs : |c| = -c := abs_of_neg hc_neg
        have hr' : 1 / RPBInvRadius y = -c := by rw [hr, habs, one_div_one_div]
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [RPBInvVec, Fin.snoc_last, Pi.neg_apply]; exact hr'
        · simp only [RPBInvVec, Fin.snoc_castSucc, Pi.neg_apply]
          change y i / RPBInvRadius y = -x.val i.castSucc
          have hyi : y i / RPBInvRadius y = y i * (1 / RPBInvRadius y) := div_eq_mul_one_div _ _
          rw [hyi, hr']
          dsimp [y]
          field_simp
      · left
        ext j
        have habs : |c| = c := abs_of_pos hc_pos
        have hr' : 1 / RPBInvRadius y = c := by rw [hr, habs, one_div_one_div]
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [RPBInvVec, Fin.snoc_last]; exact hr'
        · simp only [RPBInvVec, Fin.snoc_castSucc]
          change y i / RPBInvRadius y = x.val i.castSucc
          have hyi : y i / RPBInvRadius y = y i * (1 / RPBInvRadius y) := div_eq_mul_one_div _ _
          rw [hyi, hr']
          dsimp [y]
          field_simp
  right_inv y := by
    ext i
    change RPBInvVec y i.castSucc / RPBInvVec y (Fin.last (m + 1)) = y i
    simp only [RPBInvVec, Fin.snoc_castSucc, Fin.snoc_last]
    have hr : RPBInvRadius y ≠ 0 := (RPBInvRadius_pos y).ne'
    field_simp
  continuous_toFun := by
    have hq := isQuotientMap_quot_mk.restrictPreimage_isOpen (isOpen_RPB m)
    rw [hq.continuous_iff]
    apply continuous_pi
    intro i
    change Continuous (fun x : (Quot.mk (RPRel (m + 1))) ⁻¹' RPB m =>
      x.val.val i.castSucc / x.val.val (Fin.last (m + 1)))
    have hc_sub : Continuous (fun x : (Quot.mk (RPRel (m + 1))) ⁻¹' RPB m => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_apply i.castSucc).comp hc_sub).div
      ((continuous_apply (Fin.last (m + 1))).comp hc_sub) (fun x => x.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    have hc_r : Continuous (fun y : Fin (m + 1) → ℝ => RPBInvRadius y) := by
      unfold RPBInvRadius
      fun_prop
    refine continuous_pi (fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [RPBInvVec, Fin.snoc_last]
      exact continuous_const.div hc_r (fun y => (RPBInvRadius_pos y).ne')
    · simp only [RPBInvVec, Fin.snoc_castSucc]
      exact (continuous_apply i).div hc_r (fun y => (RPBInvRadius_pos y).ne')

lemma RPB_contractible (m : ℕ) : ContractibleSpace (RPB m) :=
  (RPBHomeo m).contractibleSpace

def RPABHomotopyEquiv (m : ℕ) :
    ((Subtype.val : RPB m → RP (m + 1)) ⁻¹' RPA m) ≃ₕ Sphere m := by
  let AB := (Subtype.val : RPB m → RP (m + 1)) ⁻¹' RPA m
  have hmem : ∀ p : RPB m, p ∈ AB ↔ RPBHomeo m p ≠ 0 := by
    intro ⟨p, hp⟩
    induction p using Quot.inductionOn with
    | _ x =>
      change (0 < projNormSq x.val) ↔ RPBMap m (Quot.mk _ x) ≠ 0
      rw [projNormSq_pos_iff]
      constructor
      · rintro ⟨i, hi⟩ h0
        have h0i := congrFun h0 i
        change x.val i.castSucc / x.val (Fin.last (m + 1)) = 0 at h0i
        rcases div_eq_zero_iff.1 h0i with h1 | h2
        · exact hi h1
        · exact hp h2
      · intro h0
        by_contra hnone
        push Not at hnone
        apply h0
        ext i
        change x.val i.castSucc / x.val (Fin.last (m + 1)) = 0
        rw [hnone i, zero_div]
  let e1 : AB ≃ₜ {y : Fin (m + 1) → ℝ | y ≠ 0} :=
    (RPBHomeo m).subtype hmem
  let lp := (PiLp.homeomorph 2 (fun _ : Fin (m + 1) => ℝ)).symm
  let e2 : {y : Fin (m + 1) → ℝ | y ≠ 0} ≃ₜ {z : EuclideanSpace ℝ (Fin (m + 1)) | z ≠ 0} :=
    lp.subtype (fun y => ⟨fun hy h0 => hy (congrArg WithLp.ofLp h0),
      fun hy h0 => hy (by rw [h0]; rfl)⟩)
  exact ((e1.trans e2).toHomotopyEquiv).trans
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace ℝ (Fin (m + 1))))

def RPA_projVec {m : ℕ} (x : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  fun i => x i.castSucc / Real.sqrt (projNormSq x)

lemma RPA_projVec_dot {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : 0 < projNormSq x) :
    dotProduct (RPA_projVec x) (RPA_projVec x) = 1 := by
  rw [dotProduct]
  have hsq : Real.sqrt (projNormSq x) * Real.sqrt (projNormSq x) = projNormSq x :=
    Real.mul_self_sqrt hx.le
  have hsum : (∑ i : Fin (m + 1), RPA_projVec x i * RPA_projVec x i) =
      projNormSq x / (Real.sqrt (projNormSq x) * Real.sqrt (projNormSq x)) := by
    rw [show projNormSq x / (Real.sqrt (projNormSq x) * Real.sqrt (projNormSq x)) =
      (∑ i : Fin (m + 1), x i.castSucc * x i.castSucc) /
        (Real.sqrt (projNormSq x) * Real.sqrt (projNormSq x)) from rfl, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [RPA_projVec]; ring
  rw [hsum, hsq, div_self hx.ne']

lemma RPA_projVec_neg {m : ℕ} (x : Fin (m + 2) → ℝ) :
    RPA_projVec (-x) = -RPA_projVec x := by
  ext i
  simp [RPA_projVec, projNormSq_neg, neg_div]

def RP_default (m : ℕ) : RP m :=
  Quot.mk _ ⟨Pi.single 0 1, by
    simp [dotProduct, Pi.single_apply]⟩

def RPA_projFun (m : ℕ) : RPA m → RP m :=
  fun p => Quot.lift
    (fun x : RPSphere (m + 1) =>
      if h : 0 < projNormSq x.val then Quot.mk _ ⟨RPA_projVec x.val, RPA_projVec_dot h⟩
      else RP_default m)
    (fun x y h => by
      rcases h with h | h
      · rw [h]
      · have hn : projNormSq y.val = projNormSq x.val := by rw [h, projNormSq_neg]
        by_cases hx : 0 < projNormSq x.val
        · have hy : 0 < projNormSq y.val := by rw [hn]; exact hx
          rw [dif_pos hx, dif_pos hy]
          apply Quot.sound
          right
          ext i
          change RPA_projVec x.val i = -(RPA_projVec y.val i)
          rw [h, RPA_projVec_neg]
          simp
        · have hy : ¬ 0 < projNormSq y.val := by rw [hn]; exact hx
          rw [dif_neg hx, dif_neg hy])
    p.val

def RPA_proj (m : ℕ) : C(RPA m, RP m) where
  toFun := RPA_projFun m
  continuous_toFun := by
    have hq := isQuotientMap_quot_mk.restrictPreimage_isOpen (isOpen_RPA m)
    rw [hq.continuous_iff]
    have heq : (RPA_projFun m ∘ (RPA m).restrictPreimage (Quot.mk (RPRel (m + 1)))) =
        fun x => Quot.mk _ ⟨RPA_projVec x.val.val, RPA_projVec_dot (mem_RPA_mk x.property)⟩ := by
      ext x
      dsimp [RPA_projFun, Set.restrictPreimage]
      have hx : 0 < projNormSq x.val.val := mem_RPA_mk x.property
      rw [dif_pos hx]
    rw [heq]
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    dsimp [RPA_projVec]
    have hc_coord (j : Fin (m + 2)) :
        Continuous (fun x : (Quot.mk (RPRel (m + 1))) ⁻¹' RPA m => x.val.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hc_s : Continuous (fun x : (Quot.mk (RPRel (m + 1))) ⁻¹' RPA m =>
        Real.sqrt (projNormSq x.val.val)) :=
      Continuous.sqrt (continuous_finsetSum _ fun j _ =>
        (hc_coord j.castSucc).mul (hc_coord j.castSucc))
    exact (hc_coord i.castSucc).div hc_s
      (fun x => (Real.sqrt_pos.2 (mem_RPA_mk x.property)).ne')

def RP_inclVec {m : ℕ} (y : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.snoc y 0

lemma RP_inclVec_dot {m : ℕ} (y : RPSphere m) :
    dotProduct (RP_inclVec y.val) (RP_inclVec y.val) = 1 := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [RP_inclVec, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  exact y.property

lemma RP_inclVec_projNormSq {m : ℕ} (y : RPSphere m) :
    0 < projNormSq (RP_inclVec y.val) := by
  have h : projNormSq (RP_inclVec y.val) = 1 := by
    have hd := projNormSq_add_last (RP_inclVec y.val)
    rw [RP_inclVec_dot y] at hd
    simp only [RP_inclVec, Fin.snoc_last, mul_zero, add_zero] at hd
    exact hd
  linarith

def RPA_incl (m : ℕ) : C(RP m, RPA m) where
  toFun := Quot.lift
    (fun y : RPSphere m => ⟨Quot.mk _ ⟨RP_inclVec y.val, RP_inclVec_dot y⟩, RP_inclVec_projNormSq y⟩)
    (fun x y h => by
      apply Subtype.ext
      apply Quot.sound
      rcases h with h | h
      · left; simp [RP_inclVec, h]
      · right; ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [RP_inclVec]
        · simp [RP_inclVec, h])
  continuous_toFun := by
    rw [isQuotientMap_quot_mk.continuous_iff]
    apply Continuous.subtype_mk
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [RP_inclVec, Fin.snoc_last]
      exact continuous_const
    · simp only [RP_inclVec, Fin.snoc_castSucc]
      exact (continuous_apply i).comp continuous_subtype_val

def RPA_deformVec {m : ℕ} (t : unitInterval) (x : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.snoc (fun i => x i.castSucc) ((1 - (t : ℝ)) * x (Fin.last (m + 1)))

lemma RPA_deformVec_projNormSq {m : ℕ} (t : unitInterval) (x : Fin (m + 2) → ℝ) :
    projNormSq (RPA_deformVec t x) = projNormSq x := by
  unfold projNormSq RPA_deformVec
  simp [Fin.snoc_castSucc]

lemma RPA_deformVec_dot_pos {m : ℕ} (t : unitInterval) {x : Fin (m + 2) → ℝ} (hx : 0 < projNormSq x) :
    0 < dotProduct (RPA_deformVec t x) (RPA_deformVec t x) := by
  rw [← projNormSq_add_last, RPA_deformVec_projNormSq]
  have hsq : 0 ≤ RPA_deformVec t x (Fin.last (m + 1)) * RPA_deformVec t x (Fin.last (m + 1)) :=
    mul_self_nonneg _
  linarith

def RPA_deformUnit {m : ℕ} (t : unitInterval) (x : Fin (m + 2) → ℝ) (hx : 0 < projNormSq x) :
    RPSphere (m + 1) :=
  let r := Real.sqrt (dotProduct (RPA_deformVec t x) (RPA_deformVec t x))
  ⟨fun j => RPA_deformVec t x j / r, by
    have hrpos : 0 < dotProduct (RPA_deformVec t x) (RPA_deformVec t x) :=
      RPA_deformVec_dot_pos t hx
    have hsq : r * r = dotProduct (RPA_deformVec t x) (RPA_deformVec t x) :=
      Real.mul_self_sqrt hrpos.le
    rw [dotProduct]
    have hsum : (∑ j : Fin (m + 2), (RPA_deformVec t x j / r) * (RPA_deformVec t x j / r)) =
        dotProduct (RPA_deformVec t x) (RPA_deformVec t x) / (r * r) := by
      rw [dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hsum, hsq, div_self hrpos.ne']⟩

lemma RPA_deformUnit_projNormSq {m : ℕ} (t : unitInterval) (x : Fin (m + 2) → ℝ)
    (hx : 0 < projNormSq x) :
    0 < projNormSq (RPA_deformUnit t x hx).val := by
  rw [projNormSq_pos_iff]
  obtain ⟨i, hi⟩ := (projNormSq_pos_iff x).1 hx
  refine ⟨i, ?_⟩
  change RPA_deformVec t x i.castSucc /
      Real.sqrt (dotProduct (RPA_deformVec t x) (RPA_deformVec t x)) ≠ 0
  simp only [RPA_deformVec, Fin.snoc_castSucc]
  exact div_ne_zero hi (Real.sqrt_pos.2 (RPA_deformVec_dot_pos t hx)).ne'

def RPAHomotopyEquiv (m : ℕ) : RPA m ≃ₕ RP m where
  toFun := RPA_proj m
  invFun := RPA_incl m
  left_inv := by
    let H : ContinuousMap.Homotopy (ContinuousMap.id (RPA m)) ((RPA_incl m).comp (RPA_proj m)) := {
      toFun := fun z => Quot.lift
        (fun x : RPSphere (m + 1) =>
          if h : 0 < projNormSq x.val then
            ⟨Quot.mk _ (RPA_deformUnit z.1 x.val h), RPA_deformUnit_projNormSq z.1 x.val h⟩
          else z.2)
        (fun x y h => by
          rcases h with h | h
          · rw [h]
          · have hn : projNormSq y.val = projNormSq x.val := by rw [h, projNormSq_neg]
            by_cases hx : 0 < projNormSq x.val
            · have hy : 0 < projNormSq y.val := by rw [hn]; exact hx
              rw [dif_pos hx, dif_pos hy]
              apply Subtype.ext
              apply Quot.sound
              right
              have hd : RPA_deformVec z.1 x.val = -RPA_deformVec z.1 y.val := by
                ext j
                refine Fin.lastCases ?_ (fun i => ?_) j
                · simp [RPA_deformVec, h]
                · simp [RPA_deformVec, h]
              ext j
              dsimp [RPA_deformUnit]
              rw [hd, dotProduct_neg, neg_dotProduct, neg_neg, Pi.neg_apply, neg_div]
            · have hy : ¬ 0 < projNormSq y.val := by rw [hn]; exact hx
              rw [dif_neg hx, dif_neg hy])
        z.2.val
      continuous_toFun := by
        have hq := isQuotientMap_quot_mk.restrictPreimage_isOpen (isOpen_RPA m)
        apply hq.continuous_lift_prod_right
        have hc_coord (j : Fin (m + 2)) :
            Continuous (fun p : unitInterval × ((Quot.mk (RPRel (m + 1))) ⁻¹' RPA m) =>
              p.2.val.val j) :=
          (continuous_apply j).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        have hc_def : Continuous (fun p : unitInterval × ((Quot.mk (RPRel (m + 1))) ⁻¹' RPA m) =>
            RPA_deformVec p.1 p.2.val.val) := by
          apply continuous_pi
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [RPA_deformVec, Fin.snoc_last]
            exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (hc_coord (Fin.last (m + 1)))
          · simp only [RPA_deformVec, Fin.snoc_castSucc]
            exact hc_coord i.castSucc
        have hc_r : Continuous (fun p : unitInterval × ((Quot.mk (RPRel (m + 1))) ⁻¹' RPA m) =>
            Real.sqrt (dotProduct (RPA_deformVec p.1 p.2.val.val) (RPA_deformVec p.1 p.2.val.val))) := by
          apply Continuous.sqrt
          simp_rw [dotProduct]
          exact continuous_finsetSum _ (fun j _ =>
            ((continuous_apply j).comp hc_def).mul ((continuous_apply j).comp hc_def))
        have hcont : Continuous (fun p : unitInterval × ((Quot.mk (RPRel (m + 1))) ⁻¹' RPA m) =>
            (⟨Quot.mk _ (RPA_deformUnit p.1 p.2.val.val (mem_RPA_mk p.2.property)),
              RPA_deformUnit_projNormSq p.1 p.2.val.val (mem_RPA_mk p.2.property)⟩ : RPA m)) := by
          apply Continuous.subtype_mk
          apply continuous_quot_mk.comp
          apply Continuous.subtype_mk
          apply continuous_pi
          intro j
          exact ((continuous_apply j).comp hc_def).div hc_r
            (fun p => (Real.sqrt_pos.2 (RPA_deformVec_dot_pos p.1 (mem_RPA_mk p.2.property))).ne')
        refine hcont.congr (fun p => ?_)
        dsimp [Set.restrictPreimage, Set.MapsTo.restrict, Subtype.map]
        have hp : 0 < projNormSq p.2.val.val := mem_RPA_mk p.2.property
        rw [dif_pos hp]
      map_zero_left := fun p => by
        rcases p with ⟨p, hp⟩
        induction p using Quot.inductionOn with
        | _ x =>
          dsimp only
          have hx : 0 < projNormSq x.val := mem_RPA_mk hp
          rw [dif_pos hx]
          apply Subtype.ext
          apply Quot.sound
          left
          have hvec : RPA_deformVec 0 x.val = x.val := by
            ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [RPA_deformVec]
            · simp [RPA_deformVec]
          ext j
          change RPA_deformVec 0 x.val j /
              Real.sqrt (dotProduct (RPA_deformVec 0 x.val) (RPA_deformVec 0 x.val)) = x.val j
          rw [hvec, x.property, Real.sqrt_one, div_one]
      map_one_left := fun p => by
        rcases p with ⟨p, hp⟩
        induction p using Quot.inductionOn with
        | _ x =>
          dsimp only
          have hx : 0 < projNormSq x.val := mem_RPA_mk hp
          rw [dif_pos hx]
          dsimp only [ContinuousMap.comp_apply, RPA_proj, ContinuousMap.coe_mk, RPA_projFun]
          rw [dif_pos hx]
          change (⟨Quot.mk _ (RPA_deformUnit 1 x.val hx), _⟩ : RPA m) =
            RPA_incl m (Quot.mk _ ⟨RPA_projVec x.val, RPA_projVec_dot hx⟩)
          apply Subtype.ext
          apply Quot.sound
          left
          have hvec : RPA_deformVec 1 x.val = RP_inclVec (fun i => x.val i.castSucc) := by
            ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [RPA_deformVec, RP_inclVec]
            · simp [RPA_deformVec, RP_inclVec]
          have hdot : dotProduct (RPA_deformVec 1 x.val) (RPA_deformVec 1 x.val) = projNormSq x.val := by
            rw [← projNormSq_add_last, RPA_deformVec_projNormSq]
            simp [RPA_deformVec]
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · change RPA_deformVec 1 x.val (Fin.last (m + 1)) /
                Real.sqrt (dotProduct (RPA_deformVec 1 x.val) (RPA_deformVec 1 x.val)) =
              RP_inclVec (RPA_projVec x.val) (Fin.last (m + 1))
            simp [RPA_deformVec, RP_inclVec]
          · change RPA_deformVec 1 x.val i.castSucc /
                Real.sqrt (dotProduct (RPA_deformVec 1 x.val) (RPA_deformVec 1 x.val)) =
              RP_inclVec (RPA_projVec x.val) i.castSucc
            rw [hdot]
            simp [RPA_deformVec, RP_inclVec, RPA_projVec]
    }
    exact ⟨H.symm⟩
  right_inv := by
    have heq : (RPA_proj m).comp (RPA_incl m) = ContinuousMap.id (RP m) := by
      ext p
      induction p using Quot.inductionOn with
      | _ y =>
        change RPA_projFun m ⟨Quot.mk _ ⟨RP_inclVec y.val, RP_inclVec_dot y⟩,
          RP_inclVec_projNormSq y⟩ = Quot.mk _ y
        dsimp [RPA_projFun]
        rw [dif_pos (RP_inclVec_projNormSq y)]
        apply Quot.sound
        left
        have hpnorm : projNormSq (RP_inclVec y.val) = 1 := by
          have hd := projNormSq_add_last (RP_inclVec y.val)
          rw [RP_inclVec_dot y] at hd
          simp only [RP_inclVec, Fin.snoc_last, mul_zero, add_zero] at hd
          exact hd
        ext i
        change RPA_projVec (RP_inclVec y.val) i = y.val i
        dsimp [RPA_projVec]
        rw [hpnorm, Real.sqrt_one, div_one]
        simp [RP_inclVec]
    rw [heq]

theorem rp_homology_above (m d : ℕ) (h : m < d) :
    IsZero (sphereSingularHomology (RP m) d) := by
  induction m generalizing d with
  | zero =>
    let : Subsingleton (RP 0) := rp_zero_subsingleton
    exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} (ZMod 2)) d modTwoCoefficient (TopCat.of (RP 0)) (by omega)
  | succ m ih =>
    obtain ⟨k', rfl⟩ : ∃ k', d = k' + 2 := ⟨d - 2, by omega⟩
    let : ContractibleSpace (RPB m) := RPB_contractible m
    let AB : Set (RPB m) := (Subtype.val : RPB m → RP (m + 1)) ⁻¹' RPA m
    let eExc := modTwo_open_cover_excision (RPA m) (RPB m) (isOpen_RPA m) (isOpen_RPB m)
      (RPA_union_RPB m) (k' + 2)
    let eRel : modTwoRelativeHomology (RPA m) (k' + 2) ≅ sphereSingularHomology (Sphere m) (k' + 1) :=
      (asIso (HomologicalComplex.homologyMap
        (relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(RPB m, RP (m + 1)))
          (A := AB) (B := RPA m) (fun _ hb => hb)) (k' + 2))).symm ≪≫
      (relativeChainSequence_shortExact AB).δIso (k' + 2) (k' + 1) rfl
        (contractible_homology_zero (RPB m) (k' + 2) (by omega))
        (contractible_homology_zero (RPB m) (k' + 1) (by omega)) ≪≫
      modTwoHomologyIsoOfHomotopyEquiv (RPABHomotopyEquiv m) (k' + 1)
    have hRelZero : IsZero (modTwoRelativeHomology (RPA m) (k' + 2)) :=
      (sphereAbove m (k' + 1) (by omega)).of_iso eRel
    have hAZero : IsZero (sphereSingularHomology (RPA m) (k' + 2)) :=
      (ih (k' + 2) (by omega)).of_iso (modTwoHomologyIsoOfHomotopyEquiv (RPAHomotopyEquiv m) (k' + 2))
    have hEx := (relativeChainSequence_shortExact (RPA m)).homology_exact₂ (k' + 2)
    let : Mono (toRelativeHomology (RPA m) (k' + 2)) := hEx.mono_g (hAZero.eq_of_src _ _)
    have hg0 : toRelativeHomology (RPA m) (k' + 2) = 0 := hRelZero.eq_of_tgt _ _
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (toRelativeHomology (RPA m) (k' + 2))).mp
    simp [hg0]

lemma rp_homology_top_mono (m : ℕ) (hm : 1 ≤ m) :
    ∃ ι : sphereSingularHomology (RP (m + 1)) (m + 1) ⟶ modTwoCoefficient, Mono ι := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let : ContractibleSpace (RPB (m' + 1)) := RPB_contractible (m' + 1)
  let AB : Set (RPB (m' + 1)) := (Subtype.val : RPB (m' + 1) → RP (m' + 2)) ⁻¹' RPA (m' + 1)
  let eExc := modTwo_open_cover_excision (RPA (m' + 1)) (RPB (m' + 1))
    (isOpen_RPA (m' + 1)) (isOpen_RPB (m' + 1)) (RPA_union_RPB (m' + 1)) (m' + 2)
  let eTop : modTwoRelativeHomology (RPA (m' + 1)) (m' + 2) ≅ modTwoCoefficient :=
    (asIso (HomologicalComplex.homologyMap
      (relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(RPB (m' + 1), RP (m' + 2)))
        (A := AB) (B := RPA (m' + 1)) (fun _ hb => hb)) (m' + 2))).symm ≪≫
      (relativeChainSequence_shortExact AB).δIso (m' + 2) (m' + 1) rfl
        (contractible_homology_zero (RPB (m' + 1)) (m' + 2) (by omega))
        (contractible_homology_zero (RPB (m' + 1)) (m' + 1) (by omega)) ≪≫
      modTwoHomologyIsoOfHomotopyEquiv (RPABHomotopyEquiv (m' + 1)) (m' + 1) ≪≫
      sphereTop m'
  have hAZero : IsZero (sphereSingularHomology (RPA (m' + 1)) (m' + 2)) :=
    (rp_homology_above (m' + 1) (m' + 2) (by omega)).of_iso
      (modTwoHomologyIsoOfHomotopyEquiv (RPAHomotopyEquiv (m' + 1)) (m' + 2))
  have hEx := (relativeChainSequence_shortExact (RPA (m' + 1))).homology_exact₂ (m' + 2)
  let : Mono (toRelativeHomology (RPA (m' + 1)) (m' + 2)) := hEx.mono_g (hAZero.eq_of_src _ _)
  refine ⟨toRelativeHomology (RPA (m' + 1)) (m' + 2) ≫ eTop.hom, inferInstance⟩

lemma epi_dual_of_mono {M : V} (ι : M ⟶ R) [Mono ι] : Epi (D.map ι.op) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro g
  obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective
    ((ModuleCat.mono_iff_injective ι).mp inferInstance) g.hom
  refine ⟨ModuleCat.ofHom l, ?_⟩
  apply ModuleCat.hom_ext
  exact hl

def homolIsoSphereSingularHomology (X : Type) [TopologicalSpace X] (d : ℕ) :
    Homol d (TopCat.of X) ≅ sphereSingularHomology X d :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).mapIso
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).symm.toModuleIso).app (TopCat.of X)

theorem rp_cohom_epi (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : R ⟶ Cohom (m + 1) (TopCat.of (RP (m + 1))), Epi g := by
  obtain ⟨ι, hι⟩ := rp_homology_top_mono m hm
  let eCoeff : R ≅ modTwoCoefficient :=
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).symm.toModuleIso
  let ι' : Homol (m + 1) (TopCat.of (RP (m + 1))) ⟶ R :=
    (homolIsoSphereSingularHomology (RP (m + 1)) (m + 1)).hom ≫ ι ≫ eCoeff.inv
  let : Mono ι' := inferInstance
  let : Epi (D.map ι'.op) := epi_dual_of_mono ι'
  refine ⟨selfDual.inv ≫ D.map ι'.op ≫ (duality (m + 1) (TopCat.of (RP (m + 1)))).hom,
    inferInstance⟩

end

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.Rp

end PartE

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Opposite

noncomputable section

private lemma epi_of_nonzero_to_line {M N : ModuleCat.{0} (ZMod 2)}
    (f : M ⟶ N) (e : N ≅ ModuleCat.of (ZMod 2) (ZMod 2)) (h : f ≠ 0) : Epi f := by
  have hex : ∃ a : M, f a ≠ 0 := by
    by_contra! he
    apply h
    apply ModuleCat.hom_ext
    ext a
    exact he a
  obtain ⟨a, ha⟩ := hex
  have hinj : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hne : e.hom (f a) ≠ 0 := by
    intro he
    exact ha (hinj (he.trans (map_zero e.hom.hom).symm))
  have h_one : e.hom (f a) = 1 :=
    (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne
  apply (ModuleCat.epi_iff_surjective _).2
  intro x
  refine ⟨e.hom x • a, hinj ?_⟩
  change e.hom.hom (f.hom (e.hom x • a)) = e.hom x
  rw [map_smul, map_smul]
  change e.hom x * e.hom (f a) = e.hom x
  rw [h_one, mul_one]

private lemma epi_of_nonzero_of_epi_from_line {M N : ModuleCat.{0} (ZMod 2)}
    (φ : M ⟶ N) (g : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ N)
    (hφ : φ ≠ 0) (hg : Epi g) : Epi φ := by
  have hex : ∃ a : M, φ a ≠ 0 := by
    by_contra! he
    apply hφ
    apply ModuleCat.hom_ext
    ext a
    exact he a
  obtain ⟨a, ha⟩ := hex
  have hgsurj : Function.Surjective g := (ModuleCat.epi_iff_surjective g).1 hg
  obtain ⟨c₀, hc₀⟩ := hgsurj (φ a)
  have hc₀1 : c₀ = 1 := by
    have hne : c₀ ≠ 0 := by
      rintro rfl
      change g.hom 0 = φ a at hc₀
      rw [map_zero] at hc₀
      exact ha hc₀.symm
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) c₀ hne
  rw [hc₀1] at hc₀
  apply (ModuleCat.epi_iff_surjective φ).2
  intro y
  obtain ⟨c, rfl⟩ := hgsurj y
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide +kernel) c with rfl | rfl
  · refine ⟨0, ?_⟩
    change φ.hom 0 = g.hom 0
    simp
  · exact ⟨a, hc₀.symm⟩

theorem square_epi :
    let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
      (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
    let U := {u : Fin 12 → ℝ // dotProduct u u = 1}
    let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
    ∃ sq : H 7 ⟶ H 11, Epi (sq.app (Opposite.op (TopCat.of P))) := by
  obtain ⟨f, hf0⟩ := Cls.main_proof 12 (by omega)
  obtain ⟨g, hg⟩ := Rp.rp_cohom_epi 10 (by omega)
  obtain ⟨sq, hsq⟩ := Sq.square_bar
  obtain ⟨e⟩ := Sq.bar_line
  let H := fun d => (SSet.homologyFunctor (op (ModuleCat.of (ZMod 2) (ZMod 2))) d).leftOp
  have hf : Epi ((H 11).map f.op) := epi_of_nonzero_of_epi_from_line _ g hf0 hg
  refine ⟨Functor.whiskerLeft TopCat.toSSet.op sq, ?_⟩
  have hc := epi_comp' (epi_of_nonzero_to_line _ e hsq) hf
  erw [← sq.naturality f.op] at hc
  exact @epi_of_epi _ _ _ _ _ _ _ hc

end

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2.H4 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H4.square_epi
