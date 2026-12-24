import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1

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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1.cupIdentity_proof
