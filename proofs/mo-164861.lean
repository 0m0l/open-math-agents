import OMAStatements.S_mo_164861

namespace OMA.X_mo_164861

open Set
open scoped BigOperators Topology

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev RatVec (m : ℕ) := Fin m → ℚ

def castVec {m : ℕ} (v : RatVec m) : Vec m := fun i => (v i : ℝ)

/-- An affine form with rational coefficients. -/
abbrev Form (m : ℕ) := RatVec m × ℚ

def formQ {m : ℕ} (f : Form m) (x : RatVec m) : ℚ :=
  (∑ i, f.1 i * x i) + f.2

def formR {m : ℕ} (f : Form m) (x : Vec m) : ℝ :=
  (∑ i, (f.1 i : ℝ) * x i) + f.2

lemma form_cast {m : ℕ} (f : Form m) (x : RatVec m) :
    formR f (castVec x) = (formQ f x : ℝ) := by
  simp [formR,formQ,castVec]

lemma form_combo {m : ℕ} {ι : Type*} [Fintype ι] (f : Form m) (w : ι → ℝ)
    (v : ι → Vec m) (hw : (∑ i, w i) = 1) :
    formR f (∑ i, w i • v i) = ∑ i, w i * formR f (v i) := by
  simp only [formR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
  congr 1
  rw [Finset.sum_comm]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  ring

def splice {m : ℕ} (f : Form m) (x y : RatVec m) : RatVec m :=
  (formQ f y / (formQ f y - formQ f x)) • x +
    (-formQ f x / (formQ f y - formQ f x)) • y

lemma splice_cast {m : ℕ} (f : Form m) (x y : RatVec m) :
    castVec (splice f x y) =
      (formR f (castVec y) / (formR f (castVec y) - formR f (castVec x))) • castVec x +
        (-formR f (castVec x) / (formR f (castVec y) - formR f (castVec x))) • castVec y := by
  funext i
  simp [splice, castVec, form_cast]

noncomputable def cut {m : ℕ} (f : Form m) (s : Finset (RatVec m)) : Finset (RatVec m) :=
  let L := s.filter (fun x => formQ f x ≤ 0)
  let R := s.filter (fun x => 0 < formQ f x)
  L ∪ (L ×ˢ R).image (fun ij => splice f ij.1 ij.2)

noncomputable def hullQ {m : ℕ} (s : Finset (RatVec m)) : Set (Vec m) :=
  convexHull ℝ (castVec '' (s : Set (RatVec m)))

lemma form_aff {m : ℕ} (f : Form m) (p q : Vec m) (a b : ℝ) (hab : a+b=1) :
    formR f (a • p + b • q) = a * formR f p + b * formR f q := by
  simp only [formR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have he (r : ℝ) (x : Vec m) :
      (∑ i, (f.1 i : ℝ) * (r * x i)) = r * ∑ i, (f.1 i : ℝ) * x i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, he]
  linear_combination -(f.2 : ℝ) * hab

lemma convex_half {m : ℕ} (f : Form m) : Convex ℝ {x | formR f x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  change formR f (a • x + b • y) ≤ 0
  rw [form_aff _ _ _ _ _ hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

lemma cut_inside {m : ℕ} (f : Form m) (s : Finset (RatVec m)) :
    hullQ (cut f s) ⊆ hullQ s ∩ {x | formR f x ≤ 0} := by
  classical
  apply convexHull_min _ ((convex_convexHull _ _).inter (convex_half _))
  rintro _ ⟨z,hz,rfl⟩
  simp only [cut, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product] at hz
  rcases hz with ⟨hz,hf⟩ | ⟨⟨x,y⟩,⟨⟨hx,hfx⟩,⟨hy,hfy⟩⟩,rfl⟩
  · exact ⟨subset_convexHull _ _ ⟨z,hz,rfl⟩, by simpa [form_cast] using hf⟩
  · let a := -(formR f (castVec x))
    let b := formR f (castVec y)
    have ha : 0 ≤ a := by dsimp [a]; rw [form_cast]; exact neg_nonneg.mpr (by exact_mod_cast hfx)
    have hb : 0 < b := by dsimp [b]; rw [form_cast]; exact_mod_cast hfy
    have hd : 0 < b+a := add_pos_of_pos_of_nonneg hb ha
    have hab : b/(b+a) + a/(b+a) = 1 := by rw [← add_div, div_self hd.ne']
    have he : castVec (splice f x y) = (b/(b+a)) • castVec x + (a/(b+a)) • castVec y := by
      rw [splice_cast]
      rfl
    rw [he]
    have hx' : castVec x ∈ hullQ s := subset_convexHull _ _ ⟨x,hx,rfl⟩
    have hy' : castVec y ∈ hullQ s := subset_convexHull _ _ ⟨y,hy,rfl⟩
    refine ⟨(convex_convexHull _ _) hx' hy' (div_nonneg hb.le hd.le) (div_nonneg ha hd.le) hab,?_⟩
    change formR f _ ≤ 0
    rw [form_aff _ _ _ _ _ hab, show formR f (castVec x) = -a by simp [a],
      show formR f (castVec y) = b by rfl]
    have hz : b/(b+a)*(-a) + a/(b+a)*b = 0 := by
      field_simp
      ring
    exact hz.le


section CutWeights

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]

noncomputable def mixWeight (a l : ι → ℝ) (b r : κ → ℝ) (A : ℝ) (ij : ι × κ) : ℝ :=
  l ij.1 * r ij.2 * (b ij.2+a ij.1) / A

noncomputable def mixPoint (a : ι → ℝ) (b : κ → ℝ) (u : ι → E) (v : κ → E) (ij : ι × κ) : E :=
  (b ij.2/(b ij.2+a ij.1)) • u ij.1 + (a ij.1/(b ij.2+a ij.1)) • v ij.2

lemma cut_weightedSum (a l : ι → ℝ) (b r : κ → ℝ) (u : ι → E) (v : κ → E)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j)
    (A B : ℝ) (hA : (∑ i, l i*a i) = A) (hB : (∑ j, r j*b j) = B) (hAp : 0 < A) :
    (∑ i, ((1-B/A)*l i) • u i) +
      ∑ ij, mixWeight a l b r A ij • mixPoint a b u v ij =
        (∑ i, l i • u i) + ∑ j, r j • v j := by
  have hc (i : ι) (j : κ) : b j+a i ≠ 0 :=
    (add_pos_of_pos_of_nonneg (hb j) (ha i)).ne'
  have h₁ (i : ι) (j : κ) :
      (mixWeight a l b r A (i,j))*(b j/(b j+a i)) = (r j*b j/A)*l i := by
    unfold mixWeight
    dsimp
    field_simp [hc i j, hAp.ne']
  have h₂ (i : ι) (j : κ) :
      (mixWeight a l b r A (i,j))*(a i/(b j+a i)) = (l i*a i/A)*r j := by
    unfold mixWeight
    dsimp
    field_simp [hc i j, hAp.ne']
  have hL : (∑ i, l i*a i/A) = 1 := by rw [← Finset.sum_div, hA, div_self hAp.ne']
  have hR : (∑ j, r j*b j/A) = B/A := by rw [← Finset.sum_div, hB]
  have hs₁ : (∑ i, ∑ j, ((r j*b j/A)*l i) • u i) = (B/A) • ∑ i, l i • u i := by
    simp_rw [mul_smul, ← Finset.sum_smul, hR, Finset.smul_sum]
  have hs₂ : (∑ i, ∑ j, ((l i*a i/A)*r j) • v j) = ∑ j, r j • v j := by
    rw [Finset.sum_comm]
    simp_rw [mul_smul, ← Finset.sum_smul, hL, one_smul]
  rw [Fintype.sum_prod_type]
  simp_rw [mixPoint, smul_add, smul_smul, h₁, h₂, Finset.sum_add_distrib]
  rw [hs₁, hs₂, ← add_assoc]
  congr 1
  simp_rw [mul_smul, ← Finset.smul_sum, ← add_smul, sub_add_cancel, one_smul]

end CutWeights

lemma cut_hull {m : ℕ} (f : Form m) (s : Finset (RatVec m)) :
    hullQ (cut f s) = hullQ s ∩ {x | formR f x ≤ 0} := by
  classical
  apply (cut_inside f s).antisymm
  rintro x ⟨hx,hfx⟩
  obtain ⟨ι,inst,w,v,hw₀,hw₁,hv,hwv⟩ := mem_convexHull_iff_exists_fintype.mp hx
  letI := inst
  choose rat hrat hvc using hv
  let L := {i : ι // formQ f (rat i) ≤ 0}
  let R := {i : ι // ¬ formQ f (rat i) ≤ 0}
  let l : L → ℝ := fun i => w i
  let r : R → ℝ := fun i => w i
  let u : L → Vec m := fun i => v i
  let z : R → Vec m := fun i => v i
  let a : L → ℝ := fun i => -formR f (u i)
  let b : R → ℝ := fun i => formR f (z i)
  let A := ∑ i, l i*a i
  let B := ∑ j, r j*b j
  have ha (i : L) : 0 ≤ a i := by
    change 0 ≤ -formR f (v i)
    rw [← hvc i, form_cast]
    exact neg_nonneg.mpr (by exact_mod_cast i.property)
  have hb (i : R) : 0 < b i := by
    change 0 < formR f (v i)
    rw [← hvc i, form_cast]
    exact_mod_cast (lt_of_not_ge i.property)
  have hsplit {M : Type} [AddCommMonoid M] (p : ι → M) :
      (∑ i : L, p i) + (∑ i : R, p i) = ∑ i, p i := by
    simpa only [L,R] using Fintype.sum_subtype_add_sum_subtype (fun i => formQ f (rat i) ≤ 0) p
  have hmass : (∑ i, l i) + (∑ j, r j) = 1 := (hsplit w).trans hw₁
  have hpoint : (∑ i, l i • u i) + (∑ j, r j • z j) = x := (hsplit _).trans hwv
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ _) (ha i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ _) (hb i).le
  have hBA : B ≤ A := by
    have he := hsplit (fun i => w i*formR f (v i))
    rw [← form_combo f w v hw₁, hwv] at he
    have hL : (∑ i : L, w i * formR f (v i)) = -A := by
      dsimp [A,a,l,u]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hL] at he
    change -A+B = formR f x at he
    exact sub_nonpos.mp (by rw [sub_eq_neg_add, he]; exact hfx)
  have hU (i : L) : u i ∈ castVec '' (cut f s : Set (RatVec m)) := by
    refine ⟨rat i,?_,hvc _⟩
    simp only [cut, Finset.mem_coe, Finset.mem_union]
    exact Or.inl (Finset.mem_filter.mpr ⟨hrat _,i.property⟩)
  by_cases hAz : A = 0
  · have hBz : B = 0 := le_antisymm (hAz ▸ hBA) hB
    have hr₀ (i : R) : r i = 0 := by
      have hle : r i * b i ≤ B := Finset.single_le_sum
        (f := fun j : R => r j*b j) (fun j _ => mul_nonneg (hw₀ _) (hb j).le) (Finset.mem_univ _)
      by_contra hh
      have hpos := mul_pos (lt_of_le_of_ne (hw₀ i.val) (Ne.symm hh)) (hb i)
      have hle' : r i*b i ≤ 0 := hBz ▸ hle
      linarith
    simp only [hr₀, zero_smul, Finset.sum_const_zero, add_zero] at hmass hpoint
    exact mem_convexHull_of_exists_fintype l u (fun i => hw₀ _) hmass hU hpoint
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    let ll : L → ℝ := fun i => (1-B/A)*l i
    let mm := mixWeight a l b r A
    let vv := mixPoint a b u z
    have hV (ij : L × R) : vv ij ∈ castVec '' (cut f s : Set (RatVec m)) := by
      rcases ij with ⟨i,j⟩
      refine ⟨splice f (rat i) (rat j),?_,?_⟩
      · simp only [cut, Finset.mem_coe, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr ⟨(rat i,rat j),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hrat _,i.property⟩,Finset.mem_filter.mpr ⟨hrat _,lt_of_not_ge j.property⟩⟩,rfl⟩)
      · simp only [vv,mixPoint,a,b,u,z,splice_cast,← hvc, sub_eq_add_neg]
    have hl (i : L) : 0 ≤ ll i :=
      mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hAp).mpr (by simpa using hBA))) (hw₀ _)
    have hm (ij : L × R) : 0 ≤ mm ij :=
      div_nonneg (mul_nonneg (mul_nonneg (hw₀ _) (hw₀ _))
        (add_nonneg (hb ij.2).le (ha ij.1))) hAp.le
    have hmass' : (∑ i, ll i) + ∑ ij, mm ij = 1 := by
      have hh := cut_weightedSum a l b r (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) ha hb A B rfl rfl hAp
      have h1 (ij : L × R) : mixPoint a b (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) ij = 1 := by
        simp only [mixPoint, smul_eq_mul, mul_one]
        rw [← add_div, div_self (add_pos_of_pos_of_nonneg (hb ij.2) (ha ij.1)).ne']
      simpa only [h1, smul_eq_mul, mul_one, hmass] using hh
    have hpoint' : (∑ i, ll i • u i) + ∑ ij, mm ij • vv ij = x :=
      (cut_weightedSum a l b r u z ha hb A B rfl rfl hAp).trans hpoint
    refine mem_convexHull_of_exists_fintype (Sum.elim ll mm) (Sum.elim u vv)
      (fun i => Sum.recOn i hl hm) ?_ (fun i => Sum.recOn i hU hV) ?_
    · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hmass'
    · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hpoint'


section Cells

open OMA.S_mo_164861

abbrev Pairs (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev NDist (n : ℕ) := n.choose 2
abbrev Enumeration (n : ℕ) := Fin (NDist n) ≃ Pairs n

noncomputable def enumerate (n : ℕ) : Enumeration n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    have h := Fintype.card_product_filter_lt (α := Fin n)
    rw [Fintype.card_fin] at h
    simpa only [Fintype.card_subtype] using h.symm)

def pairOrder {n : ℕ} (i j : Fin n) (ne : i ≠ j) : Pairs n :=
  ⟨(min i j,max i j), by
    rcases lt_or_gt_of_ne ne with h|h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h⟩

lemma pairOrder_mk {n : ℕ} (p : Pairs n) :
    pairOrder p.1.1 p.1.2 p.2.ne = p := by
  apply Subtype.ext
  simp [pairOrder,min_eq_left p.2.le,max_eq_right p.2.le]

lemma pairOrder_comm {n : ℕ} (i j : Fin n) (ne : i ≠ j) :
    pairOrder i j ne = pairOrder j i ne.symm := by
  apply Subtype.ext
  simp [pairOrder,min_comm,max_comm]

def pairAction {n : ℕ} (s : Equiv.Perm (Fin n)) (p : Pairs n) : Pairs n :=
  pairOrder (s p.1.1) (s p.1.2) (fun h => p.2.ne (s.injective h))

lemma pairAction_inv {n : ℕ} (s : Equiv.Perm (Fin n)) (p : Pairs n) :
    pairAction s.symm (pairAction s p) = p := by
  rcases lt_or_gt_of_ne (show s p.1.1 ≠ s p.1.2 from fun h => p.2.ne (s.injective h)) with h|h
  · unfold pairAction
    simp only [pairOrder,min_eq_left h.le,max_eq_right h.le, Equiv.symm_apply_apply]
    apply Subtype.ext
    simp [min_eq_left p.2.le,max_eq_right p.2.le]
  · unfold pairAction
    simp only [pairOrder,min_eq_right h.le,max_eq_left h.le,Equiv.symm_apply_apply]
    apply Subtype.ext
    simp [min_eq_right p.2.le,max_eq_left p.2.le]

def pairPerm {n : ℕ} (s : Equiv.Perm (Fin n)) : Equiv.Perm (Pairs n) where
  toFun := pairAction s
  invFun := pairAction s.symm
  left_inv := pairAction_inv s
  right_inv := fun p => by simpa using pairAction_inv s.symm p

lemma arc_swap (x y : ℝ) : arc x y = arc y x := by
  unfold arc
  rw [abs_sub_comm]

def pairArc {n : ℕ} (x : Vec n) (p : Pairs n) : ℝ := arc (x p.1.1) (x p.1.2)

lemma pairArc_action {n : ℕ} (x : Vec n) (s : Equiv.Perm (Fin n)) (p : Pairs n) :
    pairArc (x ∘ s) p = pairArc x (pairAction s p) := by
  rcases lt_or_gt_of_ne (show s p.1.1 ≠ s p.1.2 from fun h => p.2.ne (s.injective h)) with h|h
  · simp [pairArc,pairAction,pairOrder,min_eq_left h.le,max_eq_right h.le,Function.comp_def]
  · simpa [pairArc,pairAction,pairOrder,min_eq_right h.le,max_eq_left h.le,Function.comp_def]
      using arc_swap (x (s p.1.1)) (x (s p.1.2))

lemma multiset_reindex {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ : Finset α).val.map (f ∘ e) = (Finset.univ : Finset β).val.map f := by
  rw [← Multiset.map_map]
  exact congrArg (Multiset.map f) (Multiset.map_univ_val_equiv e)

lemma distances_pairs {n : ℕ} (x : Vec n) :
    distances x = (Finset.univ : Finset (Pairs n)).val.map (pairArc x) := by
  classical
  let s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let e : Pairs n ≃ s :=
    Equiv.subtypeEquivRight (fun p => by simp [s])
  have h₁ : (Finset.univ : Finset s).val.map (fun p : s => (p : Fin n × Fin n)) = s.val := by
    rw [Finset.univ_eq_attach]
    change (s.attach.map (Function.Embedding.subtype (fun p => p ∈ s))).val = s.val
    rw [Finset.attach_map_val]
  have he := multiset_reindex e (fun p : s => arc (x p.1.1) (x p.1.2))
  change (Finset.univ : Finset (Pairs n)).val.map (pairArc x) =
    (Finset.univ : Finset s).val.map (fun p : s => arc (x p.1.1) (x p.1.2)) at he
  rw [he]
  change s.val.map (fun p => arc (x p.1) (x p.2)) = _
  rw [← h₁, Multiset.map_map]
  rfl

lemma distances_equiv {n : ℕ} (x : Vec n) (e : Enumeration n) :
    distances x = (Finset.univ : Finset (Fin (NDist n))).val.map (pairArc x ∘ e) :=
  (distances_pairs x).trans (multiset_reindex e (pairArc x)).symm

lemma distances_perm {n : ℕ} (x : Vec n) (s : Equiv.Perm (Fin n)) :
    distances (x ∘ s) = distances x := by
  rw [distances_pairs,distances_pairs]
  have h : pairArc (x ∘ s) = pairArc x ∘ pairPerm s := funext (pairArc_action x s)
  rw [h,multiset_reindex]

lemma distances_translate {n : ℕ} (x : Vec n) (c : ℝ) :
    distances (fun i => x i+c) = distances x := by
  simp [distances,arc,add_sub_add_right_eq_sub]

def cube (m : ℕ) : Set (Vec m) := {x | ∀ i, x i ∈ Icc 0 1}

lemma sorted_unique {n : ℕ} (a b : Vec n) (ha : Monotone a) (hb : Monotone b)
    (he : (Finset.univ : Finset (Fin n)).val.map a = (Finset.univ : Finset (Fin n)).val.map b) :
    a = b := by
  classical
  have hcount (r : ℝ) :
      ((Finset.univ : Finset (Fin n)).filter (fun i => a i ≤ r)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun i => b i ≤ r)).card := by
    have hc := congrArg (Multiset.countP fun x : ℝ => x ≤ r) he
    change Multiset.countP (fun t : ℝ => t ≤ r) _ =
      Multiset.countP (fun t : ℝ => t ≤ r) _ at hc
    rw [Multiset.countP_map, Multiset.countP_map] at hc
    exact hc
  funext i
  apply le_antisymm
  · apply (Tuple.lt_card_le_iff_apply_le_of_monotone ha).mp
    rw [hcount]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone hb).mpr le_rfl
  · apply (Tuple.lt_card_le_iff_apply_le_of_monotone hb).mp
    rw [← hcount]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone ha).mpr le_rfl

lemma spectra_shape {n : ℕ} (d : Vec (NDist n)) :
    d ∈ spectra n ↔ Monotone d ∧ ∃ x : Vec n, x ∈ cube n ∧ Monotone x ∧
      ∃ e : Enumeration n, d = pairArc x ∘ e := by
  constructor
  · rintro ⟨hd,x,hx,he⟩
    let y := x ∘ Tuple.sort x
    have hy : y ∈ cube n := fun i => hx _
    have hm : Monotone y := Tuple.monotone_sort x
    let f := pairArc y ∘ enumerate n
    let e := (Tuple.sort f).trans (enumerate n)
    have hmon : Monotone (pairArc y ∘ e) := Tuple.monotone_sort f
    have he' := distances_equiv y e
    rw [show distances y = distances x from distances_perm x _,he] at he'
    exact ⟨hd,y,hy,hm,e,sorted_unique _ _ hd hmon he'⟩
  · rintro ⟨hd,x,hx,hmon,e,rfl⟩
    exact ⟨hd,x,hx,distances_equiv x e⟩

def formDiff {m : ℕ} (f g : Form m) : Form m := (f.1-g.1,f.2-g.2)

lemma formR_diff {m : ℕ} (f g : Form m) (x : Vec m) :
    formR (formDiff f g) x = formR f x - formR g x := by
  simp only [formR, formDiff, Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

def coord {m : ℕ} (i : Fin m) : Form m := (fun j => if j=i then 1 else 0,0)

lemma formR_coord {m : ℕ} (i : Fin m) (x : Vec m) : formR (coord i) x = x i := by
  simp [formR, coord, apply_ite, ite_mul]

def gapForm {n : ℕ} (p : Pairs n) : Form n := formDiff (coord p.1.2) (coord p.1.1)
def oneForm (n : ℕ) : Form n := (0,1)

def selectedForm {n : ℕ} (b : Pairs n → Bool) (p : Pairs n) : Form n :=
  if b p then gapForm p else formDiff (oneForm n) (gapForm p)

def alternateForm {n : ℕ} (b : Pairs n → Bool) (p : Pairs n) : Form n :=
  selectedForm (fun p => !(b p)) p

lemma formR_gap {n : ℕ} (p : Pairs n) (x : Vec n) :
    formR (gapForm p) x = x p.1.2 - x p.1.1 := by simp [gapForm,formR_diff,formR_coord]

lemma formR_one {n : ℕ} (x : Vec n) : formR (oneForm n) x = 1 := by simp [formR,oneForm]

lemma pairArc_selected {n : ℕ} (b : Pairs n → Bool) (x : Vec n) (hx : Monotone x) (p : Pairs n)
    (hf : formR (selectedForm b p) x ≤ formR (alternateForm b p) x) :
    pairArc x p = formR (selectedForm b p) x := by
  have hm := hx p.2.le
  cases hp : b p <;>
    simp only [selectedForm,alternateForm,hp,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_false,if_true,formR_diff,formR_gap,formR_one] at hf ⊢
  · rw [pairArc,arc,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm), min_eq_right hf]
  · rw [pairArc,arc,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm), min_eq_left hf]

lemma exists_selected {n : ℕ} (x : Vec n) :
    ∃ b : Pairs n → Bool, ∀ p, formR (selectedForm b p) x ≤ formR (alternateForm b p) x := by
  classical
  refine ⟨fun p => decide (formR (gapForm p) x ≤ 1-formR (gapForm p) x),?_⟩
  intro p
  by_cases h : formR (gapForm p) x ≤ 1-formR (gapForm p) x
  · simpa [selectedForm,alternateForm,h,formR_diff,formR_one]
  · simpa [selectedForm,alternateForm,h,formR_diff,formR_one] using le_of_lt (lt_of_not_ge h)

noncomputable def corners (m : ℕ) : Finset (RatVec m) :=
  Finset.univ.image (fun b : Fin m → Bool => fun i => if b i then 1 else 0)

lemma hull_corners (m : ℕ) : hullQ (corners m) = cube m := by
  classical
  have he : castVec '' (corners m : Set (RatVec m)) = univ.pi (fun _ : Fin m => ({0,1} : Set ℝ)) := by
    rw [corners, Finset.coe_image, image_image, Finset.coe_univ, image_univ]
    ext x
    simp only [mem_range, mem_univ_pi, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨b,rfl⟩ i
      cases h : b i <;> simp [castVec,h]
    · intro hx
      let b : Fin m → Bool := fun i => decide (x i = 1)
      refine ⟨b,funext (fun i => ?_)⟩
      rcases hx i with h|h <;> simp [castVec,b,h]
  rw [hullQ, he, convexHull_pi]
  have hI : convexHull ℝ ({0,1} : Set ℝ) = Icc 0 1 := by
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
  ext x
  simp only [hI, mem_univ_pi, cube, mem_ofPred_eq]

noncomputable def clipAll {m : ℕ} (s : Finset (RatVec m)) : List (Form m) → Finset (RatVec m)
  | [] => s
  | f :: fs => cut f (clipAll s fs)

lemma mem_clipAll {m : ℕ} (s : Finset (RatVec m)) (fs : List (Form m)) (x : Vec m) :
    x ∈ hullQ (clipAll s fs) ↔ x ∈ hullQ s ∧ ∀ f ∈ fs, formR f x ≤ 0 := by
  induction fs with
  | nil => simp [clipAll]
  | cons f fs IH =>
    simp only [clipAll,cut_hull,mem_inter_iff,mem_ofPred_eq,IH,List.mem_cons,forall_eq_or_imp]
    tauto

noncomputable def conditions {n : ℕ} (b : Pairs n → Bool) (e : Enumeration n) : List (Form n) :=
  ((Finset.univ : Finset (Pairs n)).toList.map (fun p => formDiff (coord p.1.1) (coord p.1.2))) ++
  ((Finset.univ : Finset (Pairs n)).toList.map (fun p => formDiff (selectedForm b p) (alternateForm b p))) ++
  ((Finset.univ : Finset (Pairs (NDist n))).toList.map (fun p =>
    formDiff (selectedForm b (e p.1.1)) (selectedForm b (e p.1.2))))

lemma mem_region {n : ℕ} (b : Pairs n → Bool) (e : Enumeration n) (x : Vec n) :
    x ∈ hullQ (clipAll (corners n) (conditions b e)) ↔
      x ∈ cube n ∧ Monotone x ∧
      (∀ p, formR (selectedForm b p) x ≤ formR (alternateForm b p) x) ∧
      Monotone (fun i => formR (selectedForm b (e i)) x) := by
  rw [mem_clipAll,hull_corners]
  simp only [conditions,List.mem_append,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,monotone_iff_forall_lt.mpr ?_,?_,monotone_iff_forall_lt.mpr ?_⟩
    · intro i j hij
      have h' := h (formDiff (coord i) (coord j)) (Or.inl (Or.inl ⟨⟨(i,j),hij⟩,rfl⟩))
      simpa only [formR_diff, formR_coord, sub_nonpos] using h'
    · intro p
      have h' := h (formDiff (selectedForm b p) (alternateForm b p)) (Or.inl (Or.inr ⟨p,rfl⟩))
      simpa only [formR_diff, sub_nonpos] using h'
    · intro i j hij
      have h' := h (formDiff (selectedForm b (e i)) (selectedForm b (e j))) (Or.inr ⟨⟨(i,j),hij⟩,rfl⟩)
      simpa only [formR_diff, sub_nonpos] using h'
  · rintro ⟨hx,hy,hz,ht⟩
    refine ⟨hx,?_⟩
    rintro f ((⟨p,rfl⟩ | ⟨p,rfl⟩) | ⟨p,rfl⟩)
    · simpa only [formR_diff,formR_coord,sub_nonpos] using hy p.2.le
    · simpa only [formR_diff,sub_nonpos] using hz p
    · simpa only [formR_diff,sub_nonpos] using ht p.2.le

def affineForms {m k : ℕ} (f : Fin k → Form m) : Vec m →ᵃ[ℝ] Vec k where
  toFun x i := formR (f i) x
  linear :=
    { toFun := fun x i => ∑ j, ((f i).1 j : ℝ) * x j
      map_add' := fun x y => by
        funext i
        simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  map_vadd' p v := by
    funext i
    simp [formR,vadd_eq_add,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_assoc]

def mapForms {m k : ℕ} (f : Fin k → Form m) (x : RatVec m) : RatVec k :=
  fun i => formQ (f i) x

lemma affineForms_cast {m k : ℕ} (f : Fin k → Form m) (x : RatVec m) :
    affineForms f (castVec x) = castVec (mapForms f x) := funext (fun i => form_cast (f i) x)

lemma hull_image {m k : ℕ} (f : Fin k → Form m) (s : Finset (RatVec m)) :
    hullQ (s.image (mapForms f)) = affineForms f '' hullQ s := by
  have he : (fun x => castVec (mapForms f x)) = (fun x => affineForms f (castVec x)) :=
    funext (fun x => (affineForms_cast f x).symm)
  simp only [hullQ,Finset.coe_image,AffineMap.image_convexHull,image_image,he]

noncomputable def cell {n : ℕ} (b : Pairs n → Bool) (e : Enumeration n) :
    Finset (RatVec (NDist n)) :=
  (clipAll (corners n) (conditions b e)).image (mapForms fun i => selectedForm b (e i))

lemma spectra_finite_poly {n : ℕ} :
    ∃ cells : Finset (Finset (RatVec (NDist n))),
      spectra n = ⋃ s ∈ cells, hullQ s := by
  classical
  let cells := (Finset.univ : Finset ((Pairs n → Bool) × Enumeration n)).image
    (fun be => cell be.1 be.2)
  refine ⟨cells,?_⟩
  ext d
  simp only [mem_iUnion, cells,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨hd,x,hx,hmon,e,rfl⟩ := (spectra_shape _).mp h
    obtain ⟨b,hb⟩ := exists_selected x
    have he : affineForms (fun i => selectedForm b (e i)) x = pairArc x ∘ e :=
      funext (fun i => (pairArc_selected b x hmon (e i) (hb _)).symm)
    refine ⟨cell b e,⟨⟨b,e⟩,rfl⟩,?_⟩
    rw [cell,hull_image,← he]
    have hd' : Monotone (affineForms (fun i => selectedForm b (e i)) x) := he.symm ▸ hd
    exact ⟨x,(mem_region _ _ _).mpr ⟨hx,hmon,hb,hd'⟩,rfl⟩
  · rintro ⟨s,⟨⟨b,e⟩,rfl⟩,hs⟩
    rw [cell,hull_image] at hs
    obtain ⟨x,hx,rfl⟩ := hs
    obtain ⟨hxc,hxm,hb,hd⟩ := (mem_region _ _ _).mp hx
    exact (spectra_shape _).mpr ⟨hd,x,hxc,hxm,e,
      funext (fun i => (pairArc_selected b x hxm (e i) (hb _)).symm)⟩

end Cells

section Three

open OMA.S_mo_164861

def packet {n : ℕ} (d : Vec n) : Multiset ℝ :=
  (Finset.univ : Finset (Fin n)).val.map d

lemma packet_three (d : Vec 3) :
    packet d = {d 0} + {d 1} + {d 2} := by
  have h : (Finset.univ : Finset (Fin 3)).val = {0} + {1} + {2} := by decide
  simp [packet, h]

lemma distances_three (x : Vec 3) :
    distances x = {arc (x 0) (x 1)} + {arc (x 0) (x 2)} + {arc (x 1) (x 2)} := by
  have h : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun ij => ij.1 < ij.2)).val =
      {(0,1)} + {(0,2)} + {(1,2)} := by decide
  rw [distances,h]
  simp

def foldGap (r : ℝ) : ℝ := min r (1-r)

def gapsThree (x : Vec 3) : Vec 3 := ![x 1-x 0,x 2-x 1,1-(x 2-x 0)]

lemma arc_ordered {a b : ℝ} (h : a ≤ b) : arc a b = foldGap (b-a) := by
  simp [arc, foldGap, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]

lemma foldGap_compl (a : ℝ) : foldGap (1-a) = foldGap a := by
  unfold foldGap
  rw [show 1-(1-a)=a by ring, min_comm]

lemma distances_gap_three (x : Vec 3) (hx : Monotone x) :
    distances x = packet (foldGap ∘ gapsThree x) := by
  have h₀ : x 0 ≤ x 1 := hx (by decide)
  have h₁ : x 0 ≤ x 2 := hx (by decide)
  have h₂ : x 1 ≤ x 2 := hx (by decide)
  rw [distances_three,packet_three,arc_ordered h₀,arc_ordered h₁,arc_ordered h₂]
  simp only [Function.comp_apply,gapsThree,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ,foldGap_compl]
  ac_rfl

lemma gaps_nonneg (x : Vec 3) (hx : x ∈ cube 3) (hm : Monotone x) :
    ∀ i, 0 ≤ gapsThree x i := by
  have h₀ : x 0 ≤ x 1 := hm (by decide)
  have h₁ : x 1 ≤ x 2 := hm (by decide)
  have h₂ : 0 ≤ x 0 := (hx 0).1
  have h₃ : x 2 ≤ 1 := (hx 2).2
  intro i
  fin_cases i <;> simp [gapsThree] <;> linarith

lemma gaps_sum (x : Vec 3) : (∑ i, gapsThree x i) = 1 := by
  simp [Fin.sum_univ_three,gapsThree,Matrix.vecHead,Matrix.vecTail] <;> ring

def threeVec (a b : ℝ) : Vec 3 := ![a,b,min (1-a-b) (a+b)]

lemma threeVec_monotone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : a+2*b ≤ 1) :
    Monotone (threeVec a b) := by
  have h : b ≤ min (1-a-b) (a+b) := le_min (by linarith) (by linarith)
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i
  · change a ≤ b
    exact hab
  · change b ≤ min (1-a-b) (a+b)
    exact h

lemma folded_sorted_gaps (y : Vec 3) (hm : Monotone y) (hn : ∀ i, 0 ≤ y i)
    (hs : (∑ i, y i) = 1) :
    (y 0,y 1) ∈ gapTriangle ∧ (foldGap ∘ y) = threeVec (y 0) (y 1) := by
  have h₁ : y 0 ≤ y 1 := hm (by decide)
  have h₂ : y 1 ≤ y 2 := hm (by decide)
  have h₀ : 0 ≤ y 0 := hn _
  rw [Fin.sum_univ_three] at hs
  have a : y 0 ≤ 1-y 0 := by linarith
  have b : y 1 ≤ 1-y 1 := by linarith
  refine ⟨⟨h₀,h₁,by linarith⟩,?_⟩
  funext i
  fin_cases i <;> simp [foldGap,threeVec,min_eq_left a,min_eq_left b]
  congr 1 <;> linarith

lemma spectra_three_shape (d : Vec 3) (hd : d ∈ spectra 3) :
    (d 0,d 1) ∈ gapTriangle ∧ d = threeVec (d 0) (d 1) := by
  obtain ⟨hm,x,hx,hxmon,e,he⟩ := (spectra_shape (n := 3) d).mp hd
  let g := gapsThree x
  let y := g ∘ Tuple.sort g
  have hy : Monotone y := Tuple.monotone_sort g
  have hy₀ : ∀ i, 0 ≤ y i := fun i => gaps_nonneg x hx hxmon _
  have hy₁ : (∑ i, y i) = 1 := by
    change (∑ i, g (Tuple.sort g i)) = 1
    exact (Equiv.sum_comp (Tuple.sort g) g).trans (gaps_sum x)
  obtain ⟨htri,hfol⟩ := folded_sorted_gaps y hy hy₀ hy₁
  have hmon : Monotone (foldGap ∘ y) := by
    rw [hfol]
    exact threeVec_monotone htri.1 htri.2.1 htri.2.2
  have hpk : packet d = packet (foldGap ∘ y) := by
    calc
      packet d = packet (pairArc x ∘ e) := congrArg packet he
      _ = distances x := (distances_equiv x e).symm
      _ = packet (foldGap ∘ g) := distances_gap_three x hxmon
      _ = packet (foldGap ∘ y) := (multiset_reindex (Tuple.sort g) (foldGap ∘ g)).symm
  have hdy : d = threeVec (y 0) (y 1) :=
    (sorted_unique _ _ hm hmon hpk).trans hfol
  rw [hdy]
  simpa [threeVec,Matrix.vecHead,Matrix.vecTail] using htri

lemma threeVec_mem {a b : ℝ} (h : (a,b) ∈ gapTriangle) : threeVec a b ∈ spectra 3 := by
  have ha : 0 ≤ a := h.1
  have hab : a ≤ b := h.2.1
  have hs : a+2*b ≤ 1 := h.2.2
  have hb : 0 ≤ b := ha.trans hab
  let x : Vec 3 := ![0,a,a+b]
  have hx : x ∈ cube 3 := by
    intro i
    fin_cases i
    · change (0 : ℝ) ∈ Icc 0 1
      exact ⟨le_rfl,zero_le_one⟩
    · change a ∈ Icc 0 1
      exact ⟨ha,by linarith⟩
    · change a+b ∈ Icc 0 1
      exact ⟨by linarith,by linarith⟩
  have hmon : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x,Matrix.vecHead,Matrix.vecTail] at hij ⊢ <;> linarith
  refine ⟨threeVec_monotone ha hab hs,x,hx,?_⟩
  rw [distances_gap_three x hmon]
  have he : foldGap ∘ gapsThree x = threeVec a b := by
    have ha' : a ≤ 1-a := by linarith
    have hb' : b ≤ 1-b := by linarith
    funext i
    fin_cases i <;> simp [gapsThree,x,foldGap,threeVec,min_eq_left ha',min_eq_left hb',Matrix.vecHead,Matrix.vecTail]
    congr 1 <;> ring
  rw [he]
  rfl

def gapRead (d : spectra 3) : gapTriangle :=
  ⟨(d.1 (0 : Fin 3),d.1 (1 : Fin 3)),(spectra_three_shape d.1 d.2).1⟩

def gapWrite (p : gapTriangle) : spectra 3 :=
  ⟨threeVec p.1.1 p.1.2,threeVec_mem p.2⟩

def gapHomeo : spectra 3 ≃ₜ gapTriangle where
  toFun := gapRead
  invFun := gapWrite
  left_inv d := by
    apply Subtype.ext
    change threeVec (d.1 (0 : Fin 3)) (d.1 (1 : Fin 3)) = d.1
    exact (spectra_three_shape d.1 d.2).2.symm
  right_inv p := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_apply (⟨0,by decide⟩ : Fin (Nat.choose 3 2))).comp continuous_subtype_val).prodMk
      ((continuous_apply (⟨1,by decide⟩ : Fin (Nat.choose 3 2))).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [threeVec,Matrix.vecHead,Matrix.vecTail]
    all_goals fun_prop

end Three

section Four

open OMA.S_mo_164861

def pairsFour : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

lemma pairsFour_lt (k : Fin 6) : (pairsFour k).1 < (pairsFour k).2 := by decide +revert

noncomputable def equivFour : Fin 6 ≃ Pairs 4 :=
  Equiv.ofBijective (fun k => ⟨pairsFour k,pairsFour_lt k⟩) (by decide)

def gapNat (a : Fin 4 → Fin 13) (k : Fin 6) : ℕ :=
  (a (pairsFour k).2).val - (a (pairsFour k).1).val

def arcNat (a : Fin 4 → Fin 13) (k : Fin 6) : ℕ :=
  min (gapNat a k) (12-gapNat a k)

def rankPair (a : Fin 4 → Fin 13) (i : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? (fun k => arcNat a k == i.val+1)).getD 0

lemma rankPair_spec {a : Fin 4 → Fin 13} {i : Fin 6} {k : Fin 6}
    (h : arcNat a k = i.val+1) : arcNat a (rankPair a i) = i.val+1 := by
  have he : ∃ j ∈ List.finRange 6, (arcNat a j == i.val+1) = true :=
    ⟨k,List.mem_finRange k,beq_iff_eq.mpr h⟩
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr he)
  exact beq_iff_eq.mp (by simpa [rankPair,hl] using List.find?_some hl)

def gridCoeffs (a : Fin 4 → Fin 13) (i : Fin 6) (j : Fin 4) : ℤ :=
  let p := pairsFour (rankPair a i)
  let base := (if p.2=j then 1 else 0) - (if p.1=j then 1 else 0)
  if i=5 ∨ gapNat a (rankPair a i) ≤ 6 then base else -base

def anchored (a : Fin 4 → Fin 13) : Prop :=
  a 0 = 0 ∧ (∀ i j : Fin 4, i ≤ j → a i ≤ a j) ∧ ∀ i, arcNat a (rankPair a i) = i.val+1

instance (a : Fin 4 → Fin 13) : Decidable (anchored a) := by
  unfold anchored
  infer_instance

def anchorCheck (a : Fin 4 → Fin 13) : Prop :=
  let c := gridCoeffs a
  ((∀ j, c 3 j-c 0 j-c 2 j = 0 ∧ c 4 j-c 1 j-c 2 j = 0) ∨
   (∀ j, c 1 j-c 2 j+c 0 j = 0 ∧ c 4 j+c 3 j+c 2 j = 0)) ∧
  ∃ i k : Fin 5, ∃ s t : Bool, ∀ j, c 5 j =
    (if s then c i.castSucc j else -c i.castSucc j) +
      (if t then c k.castSucc j else -c k.castSucc j)

instance (a : Fin 4 → Fin 13) : Decidable (anchorCheck a) := by
  unfold anchorCheck
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma anchorCheck_table (u v w : Fin 13) :
    anchored ![0,u,v,w] → anchorCheck ![0,u,v,w] := by
  decide +revert

lemma anchorCheck_of_anchored (a : Fin 4 → Fin 13) (h : anchored a) : anchorCheck a := by
  have he : a = ![0,a 1,a 2,a 3] := by
    funext i
    fin_cases i
    · exact h.1
    · rfl
    · rfl
    · rfl
  have hh := anchorCheck_table (a 1) (a 2) (a 3)
  exact he ▸ hh (he ▸ h)

end Four

section FourGeometry

open OMA.S_mo_164861

def gapReal (y : Vec 4) (k : Fin 6) : ℝ := y (pairsFour k).2-y (pairsFour k).1
def arcReal (y : Vec 4) (k : Fin 6) : ℝ := min (gapReal y k) (12-gapReal y k)
def scaled (x : Vec 4) : Vec 4 := fun i => 12*(x i-x 0)
def offsets (d : Vec 6) : Vec 6 := fun i => 12*d i-((i.val : ℝ)+1)
def nearExceptional (d : Vec 6) : Prop := ∀ i, |offsets d i| < 1/20

lemma scaled_arc (x : Vec 4) (hm : Monotone x) (k : Fin 6) :
    arcReal (scaled x) k = 12 * pairArc x (equivFour k) := by
  have h := hm (pairsFour_lt k).le
  change min (gapReal (scaled x) k) (12-gapReal (scaled x) k) =
    12 * arc (x (pairsFour k).1) (x (pairsFour k).2)
  rw [arc_ordered h, foldGap,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 12)]
  congr 1 <;> simp only [gapReal,scaled] <;> ring

lemma scaled_coords (x : Vec 4) (hx : x ∈ cube 4) (hm : Monotone x) :
    ∀ i, scaled x i ∈ Icc 0 12 := by
  intro i
  change 0 ≤ 12*(x i-x 0) ∧ 12*(x i-x 0) ≤ 12
  have h₀ := hm (Fin.zero_le i)
  have h₁ := (hx 0).1
  have h₂ := (hx i).2
  constructor <;> linarith

lemma grid_rounding {y : Vec 4} {d : Vec 6} (hnear : nearExceptional d) (hy₀ : y 0 = 0)
    (hmatch : ∀ i : Fin 4, i ≠ 0 → ∃ j : Fin 6, min (y i) (12-y i) = 12*d j) :
    ∃ a : Fin 4 → Fin 13, ∀ i, |y i-((a i).val : ℝ)| < 1/20 := by
  have h : ∀ i : Fin 4, ∃ v : Fin 13, |y i-(v.val : ℝ)| < 1/20 := by
    intro i
    by_cases hi : i=0
    · subst i
      exact ⟨0, by norm_num [hy₀]⟩
    obtain ⟨j,hj⟩ := hmatch i hi
    have hn := hnear j
    unfold offsets at hn
    by_cases h : y i ≤ 6
    · have h₁ : y i ≤ 12-y i := by linarith
      rw [min_eq_left h₁] at hj
      refine ⟨⟨j.val+1,by omega⟩,?_⟩
      simpa [Nat.cast_add,hj] using hn
    · have h₁ : 12-y i ≤ y i := by linarith
      rw [min_eq_right h₁] at hj
      let v : Fin 13 := ⟨12-(j.val+1),by omega⟩
      refine ⟨v,?_⟩
      have hv : (v.val : ℝ) = 12-((j.val:ℝ)+1) := by
        dsimp [v]
        rw [Nat.cast_sub (by omega),Nat.cast_add]
        norm_num
      rw [hv,show y i-(12-((j.val:ℝ)+1)) = -(12*d j-((j.val:ℝ)+1)) by linarith,abs_neg]
      exact hn
  choose a ha using h
  exact ⟨a,ha⟩

lemma grid_monotone {y : Vec 4} (hy : Monotone y) (a : Fin 4 → Fin 13)
    (ha : ∀ i, |y i-((a i).val : ℝ)| < 1/20) : Monotone a := by
  intro i j hij
  by_contra h
  have hnat : (a j).val+1 ≤ (a i).val := by exact Nat.succ_le_of_lt (lt_of_not_ge h)
  have hcast : ((a j).val : ℝ)+1 ≤ ((a i).val : ℝ) := by exact_mod_cast hnat
  obtain ⟨hi₁,hi₂⟩ := abs_lt.mp (ha i)
  obtain ⟨hj₁,hj₂⟩ := abs_lt.mp (ha j)
  linarith [hy hij]

lemma gapNat_cast (a : Fin 4 → Fin 13) (ha : Monotone a) (k : Fin 6) :
    (gapNat a k : ℝ) = ((a (pairsFour k).2).val : ℝ)-((a (pairsFour k).1).val : ℝ) := by
  apply Nat.cast_sub
  exact ha (pairsFour_lt k).le

lemma arcNat_cast (a : Fin 4 → Fin 13) (k : Fin 6) :
    (arcNat a k : ℝ) = min (gapNat a k : ℝ) (12-(gapNat a k : ℝ)) := by
  have hg : gapNat a k ≤ 12 := by
    unfold gapNat
    have h := (a (pairsFour k).2).isLt
    omega
  simp [arcNat,Nat.cast_min,Nat.cast_sub hg]

lemma grid_near_gap {y : Vec 4} (a : Fin 4 → Fin 13) (ham : Monotone a)
    (ha : ∀ i, |y i-((a i).val : ℝ)| < 1/20) (k : Fin 6) :
    |gapReal y k-(gapNat a k:ℝ)| < 1/10 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (ha (pairsFour k).1)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (ha (pairsFour k).2)
  rw [gapNat_cast a ham]
  unfold gapReal
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma grid_near_arc {y : Vec 4} (a : Fin 4 → Fin 13) (ham : Monotone a)
    (ha : ∀ i, |y i-((a i).val : ℝ)| < 1/20) (k : Fin 6) :
    |arcReal y k-(arcNat a k:ℝ)| < 1/10 := by
  rw [arcNat_cast,arcReal]
  have h := grid_near_gap a ham ha k
  apply (abs_min_sub_min_le_max _ _ _ _).trans_lt
  rw [show 12-gapReal y k-(12-(gapNat a k:ℝ)) = -(gapReal y k-(gapNat a k:ℝ)) by ring,abs_neg,max_self]
  exact h

lemma nat_close_equal {a b : ℕ} (h : |(a:ℝ)-(b:ℝ)| < 1) : a=b := by
  have h' := abs_lt.mp h
  rcases lt_trichotomy a b with hl|he|hr
  · have hc : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl
    linarith [h'.1]
  · exact he
  · have hc : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    linarith [h'.2]

lemma matched_ranks (d : Vec 6) (hnear : nearExceptional d) (y : Vec 4)
    (a : Fin 4 → Fin 13) (ha₀ : a 0 = 0) (ham : Monotone a)
    (ha : ∀ i, |y i-((a i).val : ℝ)| < 1/20) (e : Fin 6 ≃ Fin 6)
    (he : ∀ j, arcReal y (e j) = 12*d j) :
    anchored a ∧ ∀ j, arcReal y (rankPair a j) = 12*d j := by
  have hm (j : Fin 6) : arcNat a (e j) = j.val+1 := by
    apply nat_close_equal
    push_cast
    have hg := grid_near_arc a ham ha (e j)
    have hn := hnear j
    rw [he] at hg
    unfold offsets at hn
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hg
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hn
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hspec (j : Fin 6) : arcNat a (rankPair a j) = j.val+1 := rankPair_spec (hm j)
  refine ⟨⟨ha₀,ham,hspec⟩,?_⟩
  intro j
  obtain ⟨k,hk⟩ := e.surjective (rankPair a j)
  have hh := hm k
  rw [hk,hspec] at hh
  have heq : k=j := Fin.ext (by omega)
  rw [← hk,he,heq]

lemma anchor_exists (d : Vec 6) (hd : d ∈ spectra 4) (hnear : nearExceptional d) :
    ∃ (y : Vec 4) (a : Fin 4 → Fin 13),
      anchored a ∧ (∀ i, |y i-((a i).val : ℝ)| < 1/20) ∧
      ∀ j, arcReal y (rankPair a j) = 12*d j := by
  obtain ⟨hmono,x,hx,hxmon,e,he⟩ := (spectra_shape (n:=4) d).mp hd
  let y := scaled x
  let r : Fin 6 ≃ Fin 6 := e.trans equivFour.symm
  have hmatch (j : Fin 6) : arcReal y (r j) = 12*d j := by
    rw [show y=scaled x by rfl,scaled_arc x hxmon,he]
    change 12 * pairArc x (equivFour (equivFour.symm (e j))) = 12 * pairArc x (e j)
    rw [Equiv.apply_symm_apply]
  have hy₀ : y 0 = 0 := by simp [y,scaled]
  have hy : Monotone y := by
    intro i j hij
    change 12*(x i-x 0) ≤ 12*(x j-x 0)
    linarith [hxmon hij]
  have hzero (i : Fin 4) (hi : i ≠ 0) : ∃ j : Fin 6, min (y i) (12-y i) = 12*d j := by
    let p : Pairs 4 := ⟨(0,i),lt_of_le_of_ne (Fin.zero_le _) hi.symm⟩
    obtain ⟨j,hj⟩ := e.surjective p
    refine ⟨j,?_⟩
    have hk : equivFour (r j) = p := by
      change equivFour (equivFour.symm (e j)) = p
      rwa [Equiv.apply_symm_apply]
    have hs : pairsFour (r j) = (0,i) := congrArg Subtype.val hk
    simpa only [arcReal,gapReal,hs,hy₀,sub_zero] using hmatch j
  obtain ⟨a,ha⟩ := grid_rounding hnear hy₀ hzero
  have ha₀ : a 0 = 0 := by
    have hh := ha 0
    rw [hy₀,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ((a 0).val:ℝ))] at hh
    apply Fin.ext
    by_contra hn
    have hn' : (1:ℝ) ≤ ((a 0).val:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    linarith
  obtain ⟨hanch,hm⟩ := matched_ranks d hnear y a ha₀ (grid_monotone hy a ha) ha r hmatch
  exact ⟨y,a,hanch,ha,hm⟩

end FourGeometry

section FourSheets

open OMA.S_mo_164861

def deltaForm (a : Fin 4 → Fin 13) (y : Vec 4) (i : Fin 6) : ℝ :=
  ∑ j, (gridCoeffs a i j : ℝ) * (y j-((a j).val:ℝ))

lemma deltaForm_eq (a : Fin 4 → Fin 13) (ham : Monotone a) (y : Vec 4) (i : Fin 6) :
    deltaForm a y i =
    if i=5 ∨ gapNat a (rankPair a i) ≤ 6 then
      gapReal y (rankPair a i)-(gapNat a (rankPair a i):ℝ)
    else -(gapReal y (rankPair a i)-(gapNat a (rankPair a i):ℝ)) := by
  let p := pairsFour (rankPair a i)
  let f : Fin 4 → ℝ := fun j => y j-((a j).val:ℝ)
  have hc (k j : Fin 4) : (((if k=j then 1 else 0 : ℤ) : ℝ)) =
      if k=j then 1 else 0 := by split_ifs <;> norm_num
  have hs (k : Fin 4) : (∑ j : Fin 4, (if k=j then 1 else 0) * f j) = f k := by
    simp [ite_mul]
  have hg : gapReal y (rankPair a i)-(gapNat a (rankPair a i):ℝ) = f p.2-f p.1 := by
    rw [gapNat_cast a ham]
    change (y p.2-y p.1)-((a p.2).val-(a p.1).val:ℝ)=f p.2-f p.1
    simp only [f]
    ring
  rw [hg]
  by_cases h : i=5 ∨ gapNat a (rankPair a i) ≤ 6
  · rw [if_pos h]
    change (∑ j, (gridCoeffs a i j : ℝ)*f j) = f p.2-f p.1
    simp only [gridCoeffs,if_pos h,Int.cast_sub,hc,sub_mul,Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (hs p.2) (hs p.1)
  · rw [if_neg h]
    change (∑ j, (gridCoeffs a i j : ℝ)*f j) = -(f p.2-f p.1)
    simp only [gridCoeffs,if_neg h,Int.cast_neg,Int.cast_sub,hc,neg_mul,sub_mul,
      Finset.sum_neg_distrib,Finset.sum_sub_distrib]
    exact congrArg Neg.neg (congrArg₂ (· - ·) (hs p.2) (hs p.1))

lemma first_five_delta (d : Vec 6) (y : Vec 4) (a : Fin 4 → Fin 13)
    (ha : anchored a) (hnear : ∀ i, |y i-((a i).val:ℝ)| < 1/20)
    (hd : ∀ i, arcReal y (rankPair a i) = 12*d i) (i : Fin 5) :
    offsets d i.castSucc = deltaForm a y i.castSucc := by
  let k := rankPair a i.castSucc
  have hs₀ := ha.2.2 i.castSucc
  change arcNat a k = i.val+1 at hs₀
  have hn : i.val+1 ≤ 5 := by omega
  have he := abs_lt.mp (grid_near_gap a ha.2.1 hnear k)
  have hm := hd i.castSucc
  rw [deltaForm_eq a ha.2.1 y]
  have hnot : (i.castSucc : Fin 6) ≠ 5 := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  change 12*d i.castSucc-((i.val : ℝ)+1) = if i.castSucc=5 ∨ gapNat a k ≤ 6 then
    gapReal y k-(gapNat a k : ℝ) else -(gapReal y k-(gapNat a k:ℝ))
  by_cases h : gapNat a k ≤ 6
  · have hg : gapNat a k = i.val+1 := by
      unfold arcNat at hs₀
      rwa [min_eq_left (by omega)] at hs₀
    have hgc : (gapNat a k : ℝ) = (i.val:ℝ)+1 := by exact_mod_cast hg
    have hi : (i.val:ℝ)+1 ≤ 5 := by exact_mod_cast hn
    have hy : gapReal y k ≤ 12-gapReal y k := by linarith [he.2]
    change min (gapReal y k) (12-gapReal y k) = 12*d i.castSucc at hm
    rw [min_eq_left hy] at hm
    rw [if_pos (Or.inr h)]
    linarith
  · have hf : 12-gapNat a k = i.val+1 := by
      unfold arcNat at hs₀
      rwa [min_eq_right (by omega)] at hs₀
    have hg₁ : gapNat a k ≤ 12 := by unfold gapNat; have hh := (a (pairsFour k).2).isLt; omega
    have hgc : 12-(gapNat a k : ℝ) = (i.val:ℝ)+1 := by
      exact_mod_cast (show (12 : ℕ)-gapNat a k=i.val+1 from hf)
    have hi : (i.val:ℝ)+1 ≤ 5 := by exact_mod_cast hn
    have hy : 12-gapReal y k ≤ gapReal y k := by linarith [he.1]
    change min (gapReal y k) (12-gapReal y k) = 12*d i.castSucc at hm
    rw [min_eq_right hy] at hm
    rw [if_neg (not_or.mpr ⟨hnot,h⟩)]
    linarith

lemma sixth_delta (d : Vec 6) (y : Vec 4) (a : Fin 4 → Fin 13) (ha : anchored a)
    (hd : ∀ i, arcReal y (rankPair a i) = 12*d i) :
    offsets d 5 = -|deltaForm a y 5| := by
  let k := rankPair a 5
  have hg : gapNat a k=6 := by
    have hh := ha.2.2 5
    change min (gapNat a k) (12-gapNat a k) = 6 at hh
    omega
  have hc : (gapNat a k:ℝ)=6 := by exact_mod_cast hg
  have he := hd 5
  change min (gapReal y k) (12-gapReal y k) = 12*d 5 at he
  rw [deltaForm_eq a ha.2.1,if_pos (Or.inl rfl),hc]
  have h5 : offsets d 5 = 12*d 5-6 := by norm_num [offsets]
  rw [h5]
  by_cases hh : gapReal y k ≤ 6
  · rw [abs_of_nonpos (by linarith : gapReal y k-6 ≤ 0)]
    rw [min_eq_left (by linarith : gapReal y k ≤ 12-gapReal y k)] at he
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ gapReal y k-6)]
    rw [min_eq_right (by linarith : 12-gapReal y k ≤ gapReal y k)] at he
    linarith

def testA₁ (d : Vec 6) : ℝ := d 3-d 0-d 2
def testA₂ (d : Vec 6) : ℝ := d 4-d 1-d 2
def testB₁ (d : Vec 6) : ℝ := d 1-d 2+d 0
def testB₂ (d : Vec 6) : ℝ := d 4+d 3+d 2

noncomputable def windingCoordinate (d : Vec 6) : ℂ := ⟨offsets d 0,
  (|testB₁ (offsets d)|+|testB₂ (offsets d)|-
    |testA₁ (offsets d)|-|testA₂ (offsets d)|)/4⟩

lemma windingCoordinate_cont : Continuous windingCoordinate := by
  unfold windingCoordinate testA₁ testA₂ testB₁ testB₂ offsets
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

lemma affine_tests_of_near (d : Vec 6) (hd : d ∈ spectra 4) (hn : nearExceptional d) :
    ((testA₁ (offsets d)=0 ∧ testA₂ (offsets d)=0) ∨
        (testB₁ (offsets d)=0 ∧ testB₂ (offsets d)=0)) ∧
      ((∀ i : Fin 5, offsets d i.castSucc=0) → offsets d 5=0) := by
  obtain ⟨y,a,ha,hny,hy⟩ := anchor_exists d hd hn
  obtain ⟨hcheck,h6⟩ := anchorCheck_of_anchored a ha
  have h5 (i : Fin 5) : offsets d i.castSucc = deltaForm a y i.castSucc :=
    first_five_delta d y a ha hny hy i
  have hδ (i : Fin 5) (hi : offsets d i.castSucc=0) : deltaForm a y i.castSucc=0 :=
    (h5 i).symm.trans hi
  constructor
  · have h₀ := h5 0
    have h₁ := h5 1
    have h₂ := h5 2
    have h₃ := h5 3
    have h₄ := h5 4
    change offsets d 0 = deltaForm a y 0 at h₀
    change offsets d 1 = deltaForm a y 1 at h₁
    change offsets d 2 = deltaForm a y 2 at h₂
    change offsets d 3 = deltaForm a y 3 at h₃
    change offsets d 4 = deltaForm a y 4 at h₄
    simp only [testA₁,testA₂,testB₁,testB₂,h₀,h₁,h₂,h₃,h₄,deltaForm,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    rcases hcheck with hA|hB
    · apply Or.inl
      constructor <;> apply Finset.sum_eq_zero <;> intro j _
      · have h : (gridCoeffs a 3 j : ℝ)-gridCoeffs a 0 j-gridCoeffs a 2 j = 0 :=
          by exact_mod_cast (hA j).1
        linear_combination (y j-((a j).val:ℝ))*h
      · have h : (gridCoeffs a 4 j : ℝ)-gridCoeffs a 1 j-gridCoeffs a 2 j = 0 :=
          by exact_mod_cast (hA j).2
        linear_combination (y j-((a j).val:ℝ))*h
    · apply Or.inr
      constructor <;> apply Finset.sum_eq_zero <;> intro j _
      · have h : (gridCoeffs a 1 j : ℝ)-gridCoeffs a 2 j+gridCoeffs a 0 j = 0 :=
          by exact_mod_cast (hB j).1
        linear_combination (y j-((a j).val:ℝ))*h
      · have h : (gridCoeffs a 4 j : ℝ)+gridCoeffs a 3 j+gridCoeffs a 2 j = 0 :=
          by exact_mod_cast (hB j).2
        linear_combination (y j-((a j).val:ℝ))*h
  · intro hfirst
    obtain ⟨i,k,s,t,hh⟩ := h6
    have he : deltaForm a y 5 = (if s then deltaForm a y i.castSucc else -deltaForm a y i.castSucc) +
        (if t then deltaForm a y k.castSucc else -deltaForm a y k.castSucc) := by
      cases s <;> cases t <;>
        simp only [Bool.true_eq, Bool.false_eq_true, if_true, if_false] at hh ⊢ <;>
        simp only [deltaForm, ← Finset.sum_neg_distrib,← Finset.sum_add_distrib] <;>
        apply Finset.sum_congr rfl <;> intro j _ <;>
        rw [hh j] <;> push_cast <;> ring
    rw [sixth_delta d y a ha hy,he,hδ i (hfirst i),hδ k (hfirst k)]
    split_ifs <;> simp

lemma windingCoordinate_zero (d : Vec 6) (hd : d ∈ spectra 4) (hn : nearExceptional d)
    (hz : windingCoordinate d=0) : d=exceptional := by
  have h₀ : offsets d 0=0 := congrArg Complex.re hz
  have hIm : (|testB₁ (offsets d)|+|testB₂ (offsets d)|-
      |testA₁ (offsets d)|-|testA₂ (offsets d)|)/4=0 := congrArg Complex.im hz
  obtain ⟨htest,h6⟩ := affine_tests_of_near d hd hn
  have hall : testA₁ (offsets d)=0 ∧ testA₂ (offsets d)=0 ∧
      testB₁ (offsets d)=0 ∧ testB₂ (offsets d)=0 := by
    rcases htest with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,hb,abs_zero,sub_zero,sub_zero] at hIm
      have h₁ : |testB₁ (offsets d)|=0 := by linarith [abs_nonneg (testB₁ (offsets d)),abs_nonneg (testB₂ (offsets d))]
      have h₂ : |testB₂ (offsets d)|=0 := by linarith [abs_nonneg (testB₁ (offsets d)),abs_nonneg (testB₂ (offsets d))]
      exact ⟨ha,hb,abs_eq_zero.mp h₁,abs_eq_zero.mp h₂⟩
    · rw [ha,hb,abs_zero,zero_add] at hIm
      have h₁ : |testA₁ (offsets d)|=0 := by linarith [abs_nonneg (testA₁ (offsets d)),abs_nonneg (testA₂ (offsets d))]
      have h₂ : |testA₂ (offsets d)|=0 := by linarith [abs_nonneg (testA₁ (offsets d)),abs_nonneg (testA₂ (offsets d))]
      exact ⟨abs_eq_zero.mp h₁,abs_eq_zero.mp h₂,ha,hb⟩
  obtain ⟨hA,hA',hB,hB'⟩ := hall
  simp only [testA₁,testA₂,testB₁,testB₂] at hA hA' hB hB'
  have h₁ : offsets d 1=0 := by linarith
  have h₂ : offsets d 2=0 := by linarith
  have h₃ : offsets d 3=0 := by linarith
  have h₄ : offsets d 4=0 := by linarith
  have h₅ := h6 (fun i => by fin_cases i <;> assumption)
  funext i
  have he : offsets d i = 0 := by fin_cases i <;> assumption
  unfold offsets at he
  change d i=((i.val:ℝ)+1)/12
  linarith

end FourSheets

section FourLoop

open OMA.S_mo_164861

def loopOffsets (a b : ℝ) : Vec 6 := ![a,-a-b,|b|,a+b,-a,0]

noncomputable def loopSpectrum (a b : ℝ) : Vec 6 :=
  fun i => (((i.val:ℝ)+1)+loopOffsets a b i)/12

lemma loopOffsets_eq (a b : ℝ) : offsets (loopSpectrum a b) = loopOffsets a b := by
  funext i
  simp [offsets,loopSpectrum] <;> ring

lemma loopSpectrum_cont : Continuous (fun p : ℝ × ℝ => loopSpectrum p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [loopSpectrum,loopOffsets]
  all_goals fun_prop

lemma loopSpectrum_zero : loopSpectrum 0 0 = exceptional := by
  funext i
  fin_cases i <;> norm_num [loopSpectrum,loopOffsets,exceptional]

lemma loopWinding (a b : ℝ) : windingCoordinate (loopSpectrum a b) = ⟨a,b⟩ := by
  rw [windingCoordinate,loopOffsets_eq]
  apply Complex.ext
  · rfl
  · change (abs (-a-b-abs b+a) + abs (-a+(a+b)+abs b) - abs (a+b-a-abs b) - abs (-a-(-a-b)-abs b))/4 = b
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb]
      rw [abs_of_nonpos (by linarith : -a-b-b+a ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ -a+(a+b)+b),
        abs_of_nonneg (by linarith : 0 ≤ a+b-a-b),
        abs_of_nonneg (by linarith : 0 ≤ -a-(-a-b)-b)]
      ring
    · rw [abs_of_nonpos (le_of_not_ge hb)]
      rw [abs_of_nonneg (by linarith : 0 ≤ -a-b-(-b)+a),
        abs_of_nonneg (by linarith : 0 ≤ -a+(a+b)+(-b)),
        abs_of_nonpos (by linarith : a+b-a-(-b) ≤ 0),
        abs_of_nonpos (by linarith : -a-(-a-b)-(-b) ≤ 0)]
      ring

lemma loopOffsets_bound {a b ε : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) (i : Fin 6) :
    |loopOffsets a b i| ≤ 2*ε := by
  have hp : 0 ≤ ε := (abs_nonneg a).trans ha
  have hf : |a+b| ≤ 2*ε := (abs_add_le a b).trans (by linarith)
  fin_cases i
  · change |a| ≤ 2*ε
    linarith
  · change |-a-b| ≤ 2*ε
    rwa [show -a-b=-(a+b) by ring,abs_neg]
  · change abs (abs b) ≤ 2*ε
    rw [abs_abs]
    linarith
  · change |a+b| ≤ 2*ε
    exact hf
  · change |-a| ≤ 2*ε
    rw [abs_neg]
    linarith
  · change |(0:ℝ)| ≤ 2*ε
    simp [hp]

lemma loopSpectrum_mono {a b : ℝ} (ha : |a| ≤ 1/100) (hb : |b| ≤ 1/100) :
    Monotone (loopSpectrum a b) := by
  apply monotone_iff_forall_lt.mpr
  intro i j hij
  have hc : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hᵢ := abs_le.mp (loopOffsets_bound ha hb i)
  have hⱼ := abs_le.mp (loopOffsets_bound ha hb j)
  unfold loopSpectrum
  linarith [hᵢ.2,hⱼ.1]

noncomputable def orderA : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![0,5,3,1,4,2] (by decide)

noncomputable def orderB : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![0,3,1,5,2,4] (by decide)

lemma equivFour_val (i : Fin 6) : (equivFour i).val = pairsFour i := rfl

lemma orderA_apply (i : Fin 6) : orderA i = ![0,5,3,1,4,2] i := rfl

lemma orderB_apply (i : Fin 6) : orderB i = ![0,3,1,5,2,4] i := rfl

noncomputable def sampleA (a b : ℝ) : Vec 4 := ![0,(1+a)/12,(4+a+b)/12,1/2]
noncomputable def sampleB (a b : ℝ) : Vec 4 := ![0,(1+a)/12,(3-b)/12,(7+a)/12]

lemma loopA {a b : ℝ} (ha : |a| ≤ 1/100) (hb : |b| ≤ 1/100) (h : 0 ≤ b) :
    loopSpectrum a b ∈ spectra 4 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  refine ⟨loopSpectrum_mono ha hb,sampleA a b,?_,?_⟩
  · intro i
    fin_cases i <;> change (_ : ℝ) ∈ Icc 0 1 <;>
      norm_num [sampleA,Set.mem_Icc] <;> constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2]
  · rw [distances_equiv (sampleA a b) (orderA.trans equivFour)]
    congr 1
    funext i
    simp only [Function.comp_apply,Equiv.trans_apply,pairArc,equivFour_val,orderA_apply]
    fin_cases i
    · change arc (0) ((1+a)/12) = loopSpectrum a b (0:Fin 6)
      rw [show loopSpectrum a b (0:Fin 6) = (1+(a))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (0:Fin 6) = (a) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc ((4+a+b)/12) ((1:ℝ)/2) = loopSpectrum a b (1:Fin 6)
      rw [show loopSpectrum a b (1:Fin 6) = (2+(-a-b))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (1:Fin 6) = (-a-b) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc ((1+a)/12) ((4+a+b)/12) = loopSpectrum a b (2:Fin 6)
      rw [show loopSpectrum a b (2:Fin 6) = (3+(abs b))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (2:Fin 6) = (abs b) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [abs_of_nonneg h]
      ring
    · change arc (0) ((4+a+b)/12) = loopSpectrum a b (3:Fin 6)
      rw [show loopSpectrum a b (3:Fin 6) = (4+(a+b))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (3:Fin 6) = (a+b) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc ((1+a)/12) ((1:ℝ)/2) = loopSpectrum a b (4:Fin 6)
      rw [show loopSpectrum a b (4:Fin 6) = (5+(-a))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (4:Fin 6) = (-a) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc (0) ((1:ℝ)/2) = loopSpectrum a b (5:Fin 6)
      rw [show loopSpectrum a b (5:Fin 6) = (6+(0))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (5:Fin 6) = (0) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring

lemma loopB {a b : ℝ} (ha : |a| ≤ 1/100) (hb : |b| ≤ 1/100) (h : b ≤ 0) :
    loopSpectrum a b ∈ spectra 4 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  refine ⟨loopSpectrum_mono ha hb,sampleB a b,?_,?_⟩
  · intro i
    fin_cases i <;> change (_ : ℝ) ∈ Icc 0 1 <;>
      norm_num [sampleB,Set.mem_Icc] <;> constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2]
  · rw [distances_equiv (sampleB a b) (orderB.trans equivFour)]
    congr 1
    funext i
    simp only [Function.comp_apply,Equiv.trans_apply,pairArc,equivFour_val,orderB_apply]
    fin_cases i
    · change arc (0) ((1+a)/12) = loopSpectrum a b (0:Fin 6)
      rw [show loopSpectrum a b (0:Fin 6) = (1+(a))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (0:Fin 6) = (a) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc ((1+a)/12) ((3-b)/12) = loopSpectrum a b (1:Fin 6)
      rw [show loopSpectrum a b (1:Fin 6) = (2+(-a-b))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (1:Fin 6) = (-a-b) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc (0) ((3-b)/12) = loopSpectrum a b (2:Fin 6)
      rw [show loopSpectrum a b (2:Fin 6) = (3+(abs b))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (2:Fin 6) = (abs b) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [abs_of_nonpos h]
      ring
    · change arc ((3-b)/12) ((7+a)/12) = loopSpectrum a b (3:Fin 6)
      rw [show loopSpectrum a b (3:Fin 6) = (4+(a+b))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (3:Fin 6) = (a+b) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc (0) ((7+a)/12) = loopSpectrum a b (4:Fin 6)
      rw [show loopSpectrum a b (4:Fin 6) = (5+(-a))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (4:Fin 6) = (-a) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_right (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring
    · change arc ((1+a)/12) ((7+a)/12) = loopSpectrum a b (5:Fin 6)
      rw [show loopSpectrum a b (5:Fin 6) = (6+(0))/12 by
        unfold loopSpectrum
        rw [show loopOffsets a b (5:Fin 6) = (0) from rfl]
        norm_num]
      unfold arc
      rw [abs_of_nonpos (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      rw [min_eq_left (by linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
      ring

lemma loopSpectrum_mem {a b : ℝ} (ha : |a| ≤ 1/100) (hb : |b| ≤ 1/100) :
    loopSpectrum a b ∈ spectra 4 := by
  rcases le_total 0 b with h|h
  · exact loopA ha hb h
  · exact loopB ha hb h

lemma exceptional_mem : exceptional ∈ spectra 4 := by
  rw [← loopSpectrum_zero]
  exact loopSpectrum_mem (by norm_num) (by norm_num)

end FourLoop

section Winding

open scoped unitInterval
open Topology

noncomputable def knot (n : ℕ) (hn : 0 < n) (i : Fin (n+1)) : I :=
  ⟨(i.val:ℝ)/n,⟨by positivity,(div_le_iff₀ (by exact_mod_cast hn)).mpr (by
    rw [one_mul]
    exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩⟩

def hat (n : ℕ) (i : Fin (n+1)) (t : I) : ℝ :=
  max 0 (1-|((n:ℝ)*(t:ℝ)-(i.val:ℝ))|)

noncomputable def polygonal (n : ℕ) (hn : 0 < n) (f : I → Vec 3) (t : I) : Vec 3 :=
  ∑ i, hat n i t • f (knot n hn i)

lemma polygonal_cont (n : ℕ) (hn : 0 < n) (f : I → Vec 3) :
    Continuous (polygonal n hn f) := by
  unfold polygonal hat
  fun_prop

lemma lens_index (n : ℕ) (hn : 0 < n) (t : I) :
    ∃ i : Fin n, (i.val:ℝ) ≤ (n:ℝ)*(t:ℝ) ∧ (n:ℝ)*(t:ℝ) ≤ (i.val:ℝ)+1 := by
  have ht : 0 ≤ (n:ℝ)*(t:ℝ) := mul_nonneg (by positivity) t.2.1
  have hu : (n:ℝ)*(t:ℝ) ≤ (n:ℝ) := by simpa using mul_le_mul_of_nonneg_left t.2.2 (by positivity : (0:ℝ) ≤ n)
  by_cases h : (n:ℝ)*(t:ℝ) = n
  · refine ⟨⟨n-1,by omega⟩,?_⟩
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [h]
    rw [Nat.cast_sub hn]
    norm_num <;> constructor <;> linarith
  · let j := ⌊(n:ℝ)*(t:ℝ)⌋₊
    have hl : (j:ℝ) ≤ (n:ℝ)*(t:ℝ) := Nat.floor_le ht
    have hk : (n:ℝ)*(t:ℝ) < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hlt : j < n := by exact_mod_cast hl.trans_lt (lt_of_le_of_ne hu h)
    exact ⟨⟨j,hlt⟩,hl,hk.le⟩

lemma polygonal_segment (n : ℕ) (hn : 0 < n) (f : I → Vec 3) (t : I) (i : Fin n)
    (hlo : (i.val:ℝ) ≤ (n:ℝ)*(t:ℝ)) (hhi : (n:ℝ)*(t:ℝ) ≤ (i.val:ℝ)+1) :
    polygonal n hn f t =
      (1-((n:ℝ)*(t:ℝ)-(i.val:ℝ))) • f (knot n hn i.castSucc) +
        ((n:ℝ)*(t:ℝ)-(i.val:ℝ)) • f (knot n hn i.succ) := by
  classical
  have hin : i.castSucc ≠ i.succ := fun e => by have he := congrArg Fin.val e; simp at he
  have hzero (j : Fin (n+1)) (hj : j∉({i.castSucc,i.succ} : Finset (Fin (n+1)))) :
      hat n j t = 0 := by
    have hne₀ : j.val ≠ i.val := by
      intro e
      have he : j=i.castSucc := Fin.ext e
      exact hj (by simp [he])
    have hne₁ : j.val ≠ i.val+1 := by
      intro e
      have he : j=i.succ := Fin.ext e
      exact hj (by simp [he])
    have hh : j.val + 1 ≤ i.val ∨ i.val+2 ≤ j.val := by omega
    rcases hh with h|h
    · have hc : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast h
      unfold hat
      rw [abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)*(t:ℝ)-j.val),max_eq_left (by linarith)]
    · have hc : (i.val:ℝ)+2 ≤ (j.val:ℝ) := by exact_mod_cast h
      unfold hat
      rw [abs_of_nonpos (by linarith : (n:ℝ)*(t:ℝ)-j.val ≤ 0),max_eq_left (by linarith)]
  unfold polygonal
  rw [← Finset.sum_subset (Finset.subset_univ ({i.castSucc,i.succ} : Finset (Fin (n+1))))
      (fun j _ hj => by rw [hzero j hj,zero_smul]), Finset.sum_pair hin]
  have hcl : hat n i.castSucc t = 1-((n:ℝ)*(t:ℝ)-(i.val:ℝ)) := by
    unfold hat
    change max 0 (1-|(n:ℝ)*(t:ℝ)-(i.val:ℝ)|) = _
    rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]
  have hcr : hat n i.succ t = (n:ℝ)*(t:ℝ)-(i.val:ℝ) := by
    unfold hat
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
    rw [abs_of_nonpos (by linarith : (n:ℝ)*(t:ℝ)-((i.val:ℝ)+1) ≤ 0),
      max_eq_right (by linarith)]
    ring
  rw [hcl,hcr]

lemma polygonal_zero (n : ℕ) (hn : 0 < n) (f : I → Vec 3) :
    polygonal n hn f 0=f 0 := by
  let i : Fin n := ⟨0,hn⟩
  rw [polygonal_segment n hn f 0 i (by norm_num [i]) (by norm_num [i])]
  have he : knot n hn i.castSucc = 0 := by
    apply Subtype.ext
    norm_num [knot,i]
  simp only [show ((0 : I):ℝ)=0 by rfl,mul_zero,show i.val=0 by rfl,Nat.cast_zero,sub_zero,
    sub_self,one_smul,zero_smul,add_zero,he]

lemma polygonal_one (n : ℕ) (hn : 0 < n) (f : I → Vec 3) :
    polygonal n hn f 1=f 1 := by
  let i : Fin n := ⟨n-1,by omega⟩
  have hc : (i.val:ℝ) = (n:ℝ)-1 := by simp [i,Nat.cast_sub hn]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [polygonal_segment n hn f 1 i (by simp [hc]) (by simp [hc])]
  have he : knot n hn i.succ = 1 := by
    apply Subtype.ext
    simp [knot,hc,hn'.ne']
  simp [hc,he]

lemma knot_dist (n : ℕ) (hn : 0 < n) (t : I) (i : Fin n)
    (hlo : (i.val:ℝ) ≤ (n:ℝ)*(t:ℝ)) (hhi : (n:ℝ)*(t:ℝ) ≤ (i.val:ℝ)+1) :
    dist (knot n hn i.castSucc) t ≤ 1/(n:ℝ) ∧ dist (knot n hn i.succ) t ≤ 1/(n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : (i.val:ℝ)/(n:ℝ) ≤ (t:ℝ) := (div_le_iff₀ hp).mpr (by linarith)
  have h₂ : (t:ℝ) ≤ ((i.val:ℝ)+1)/(n:ℝ) := (le_div_iff₀ hp).mpr (by linarith)
  change |(i.val:ℝ)/(n:ℝ)-(t:ℝ)| ≤ 1/(n:ℝ) ∧
    |((i.succ.val : ℕ) : ℝ)/(n:ℝ)-(t:ℝ)| ≤ 1/(n:ℝ)
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂)]
  constructor
  · linarith only [h₂,show ((i.val:ℝ)+1)/(n:ℝ) = (i.val:ℝ)/(n:ℝ)+1/(n:ℝ) by ring]
  · linarith only [h₁,show ((i.val:ℝ)+1)/(n:ℝ) = (i.val:ℝ)/(n:ℝ)+1/(n:ℝ) by ring]

lemma polygonal_mem {D : Set (Vec 3)} (hD : Convex ℝ D) (n : ℕ) (hn : 0 < n)
    (f : I → Vec 3) (hf : ∀ t, f t∈D) (t : I) : polygonal n hn f t ∈ D := by
  obtain ⟨i,hl,hh⟩ := lens_index n hn t
  rw [polygonal_segment n hn f t i hl hh]
  exact hD (hf _) (hf _) (by linarith) (by linarith) (by ring)

lemma polygonal_near (f : I → Vec 3) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (hn : 0 < n), ∀ t, dist (polygonal n hn f t) (f t) < ε := by
  obtain ⟨δ,hδ,hfδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hp : 0 < n := by
    exact_mod_cast (div_pos zero_lt_one hδ).trans hn
  have hnδ : (1:ℝ)/n < δ := by
    have hh := (div_lt_iff₀ hδ).mp hn
    exact (div_lt_iff₀ (by exact_mod_cast hp)).mpr (by linarith)
  refine ⟨n,hp,?_⟩
  intro t
  obtain ⟨i,hl,hh⟩ := lens_index n hp t
  obtain ⟨ha,hb⟩ := knot_dist n hp t i hl hh
  rw [polygonal_segment n hp f t i hl hh]
  exact (convex_ball (f t) ε) (hfδ (ha.trans_lt hnδ)) (hfδ (hb.trans_lt hnδ))
    (by linarith) (by linarith) (by ring)

end Winding

section Puncture

open scoped unitInterval
open Topology

def planeOf (p a b : Vec 3) : Submodule ℝ (Vec 3) :=
  Submodule.span ℝ ({a-p,b-p} : Set (Vec 3))

lemma planeOf_proper (p a b : Vec 3) : planeOf p a b ≠ ⊤ := by
  intro he
  classical
  let s : Finset (Vec 3) := {a-p,b-p}
  have hs : s.card ≤ 2 := by
    dsimp [s]
    by_cases h : a-p=b-p <;> simp [h]
  have hse : (s : Set (Vec 3)) = {a-p,b-p} := by ext v; simp [s]
  have hh : Module.finrank ℝ (planeOf p a b) ≤ s.card := by
    rw [planeOf,← hse]
    exact finrank_span_finset_le_card (R := ℝ) s
  rw [he,finrank_top,Module.finrank_pi] at hh
  simp at hh
  omega

lemma plane_avoid {ι : Type*} [Finite ι] (p : Vec 3) (A B : ι → Vec 3)
    {D : Set (Vec 3)} (hD : (interior D).Nonempty) :
    ∃ z ∈ D, ∀ i, z-p ∉ planeOf p (A i) (B i) := by
  let S i := planeOf p (A i) (B i)
  let V (i : ι) : Set (Vec 3) := (S i : Set (Vec 3))ᶜ
  have hV (i : ι) : IsOpen (V i) := (S i).closed_of_finiteDimensional.isOpen_compl
  have hVd (i : ι) : Dense (V i) := by
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hn
    exact planeOf_proper p (A i) (B i) ((S i).eq_top_of_nonempty_interior' hn)
  have hd := dense_iInter_of_isOpen hV hVd
  let U := (fun (x : Vec 3) => x+p) ⁻¹' interior D
  have hu : IsOpen U := isOpen_interior.preimage (continuous_id.add continuous_const)
  obtain ⟨z,hz⟩ := hD
  have hz' : z-p∈U := by simpa [U] using hz
  obtain ⟨w,hw,hW⟩ := hd.inter_open_nonempty U hu ⟨_,hz'⟩
  refine ⟨w+p,interior_subset hw,?_⟩
  intro i hi
  have hv : w ∈ V i := mem_iInter.mp hW i
  apply hv
  change w ∈ S i
  simpa only [add_sub_cancel_right] using hi

def mix (a b : Vec 3) (t : I) : Vec 3 :=
  (1-(t:ℝ)) • a + (t:ℝ) • b

lemma mix_zero (a b : Vec 3) : mix a b 0 = a := by simp [mix]
lemma mix_one (a b : Vec 3) : mix a b 1 = b := by simp [mix]

lemma mix_mem {D : Set (Vec 3)} (hD : Convex ℝ D) {a b : Vec 3} (ha : a∈D) (hb : b∈D) (t : I) :
    mix a b t ∈ D := by
  exact hD ha hb (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

lemma mix_not_center (p a b z : Vec 3) (t : I)
    (ha : a-p ∈ planeOf p a b) (hb : b-p ∈ planeOf p a b)
    (hz : z-p ∉ planeOf p a b) (h : mix a b t ≠ p) (s : I) :
    mix (mix a b t) z s ≠ p := by
  let S := planeOf p a b
  have hq : mix a b t-p ∈ S := by
    have ht : mix a b t-p = (1-(t:ℝ)) • (a-p) + (t:ℝ) • (b-p) := by
      unfold mix
      module
    rw [ht]
    exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)
  by_cases hs : s=0
  · rwa [hs,mix_zero]
  · intro hz'
    have hs' : (s:ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr hs
    have hw : (s:ℝ) • (z-p) = -((1-(s:ℝ)) • (mix a b t-p)) := by
      have hw' : (s:ℝ) • (z-p) + (1-(s:ℝ)) • (mix a b t-p) =
          mix (mix a b t) z s-p := by unfold mix; module
      rw [hz',sub_self] at hw'
      exact eq_neg_of_add_eq_zero_left hw'
    have hm : (s:ℝ) • (z-p) ∈ S := hw ▸ S.neg_mem (S.smul_mem _ hq)
    exact hz ((S.smul_mem_iff hs').mp hm)

abbrev Punctured (D : Set (Vec 3)) (p : Vec 3) := {x : Vec 3 // x∈D ∧ x≠p}

noncomputable def basedMap {X : Type*} [TopologicalSpace X] (g : C(X,Circle)) (f : C(I,X)) :
    C(I,Circle) :=
  ⟨fun t => g (f t)/g (f 0), by fun_prop⟩

lemma based_homotopy {X : Type*} [TopologicalSpace X] (g : C(X,Circle)) (f₀ f₁ : C(I,X))
    (H : C(I × I,X)) (h₀ : ∀ t, H (0,t)=f₀ t) (h₁ : ∀ t, H (1,t)=f₁ t)
    (hloop : ∀ t, H (t,0)=H (t,1)) :
    (basedMap g f₀).HomotopicRel (basedMap g f₁) {0,1} := by
  let K : C(I × I,Circle) := ⟨fun p => g (H p)/g (H (p.1,0)),by fun_prop⟩
  let hK : (basedMap g f₀).Homotopy (basedMap g f₁) :=
    { toContinuousMap := K
      map_zero_left := fun t => by simp [K,h₀,basedMap]
      map_one_left := fun t => by simp [K,h₁,basedMap] }
  refine ⟨{ toHomotopy := hK, prop' := ?_ }⟩
  intro t u hu
  rcases (show u=0 ∨ u=1 from by simpa using hu) with rfl|rfl
  · simp [hK,K,basedMap]
  · have he := hloop t
    have he₀ := hloop 0
    rw [h₀,h₀] at he₀
    simp [hK,K,basedMap,←he,←he₀]

lemma punctured_loop_null {D : Set (Vec 3)} {p : Vec 3} (hD : Convex ℝ D) (hDi : (interior D).Nonempty)
    (f : C(I,Punctured D p)) (hf : f 0=f 1) (g : C(Punctured D p,Circle)) :
    (basedMap g f).HomotopicRel (ContinuousMap.const I 1) {0,1} := by
  let F : I → Vec 3 := fun t => (f t).val
  have hF : Continuous F := continuous_subtype_val.comp f.continuous
  obtain ⟨t₀,_,ht₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := I))
    (hF.dist continuous_const).continuousOn
  let ε := dist (F t₀) p
  have hε : 0 < ε := dist_pos.mpr (f t₀).2.2
  have hεle (t : I) : ε ≤ dist (F t) p := ht₀ (mem_univ t)
  obtain ⟨n,hn,hnear⟩ := polygonal_near F hF hε
  let q := polygonal n hn F
  have hq : Continuous q := polygonal_cont n hn F
  have hqD (t : I) : q t∈D := polygonal_mem hD n hn F (fun t => (f t).2.1) t
  have hAvoid (s t : I) : mix (F t) (q t) s ≠ p := by
    have hm : mix (F t) (q t) s ∈ Metric.ball (F t) ε :=
      mix_mem (convex_ball _ _) (Metric.mem_ball_self hε) (hnear t) s
    intro he
    rw [he,Metric.mem_ball,dist_comm] at hm
    exact (not_lt_of_ge (hεle t)) hm
  have hqne (t : I) : q t ≠ p := by simpa only [mix_one] using hAvoid 1 t
  let q' : C(I,Punctured D p) :=
    ⟨fun t => ⟨q t,hqD t,hqne t⟩,hq.subtype_mk _⟩
  have hqe : q 0=q 1 := by
    rw [show q 0=F 0 from polygonal_zero n hn F,show q 1=F 1 from polygonal_one n hn F]
    exact congrArg Subtype.val hf
  let H : C(I × I,Punctured D p) :=
    ⟨fun st => ⟨mix (F st.2) (q st.2) st.1, mix_mem hD (f st.2).2.1 (hqD st.2) st.1,
      hAvoid st.1 st.2⟩,by apply Continuous.subtype_mk; unfold mix; fun_prop⟩
  have hH := based_homotopy g f q' H (fun t => Subtype.ext (mix_zero _ _))
    (fun t => Subtype.ext (mix_one _ _))
    (fun s => Subtype.ext (by change mix (F 0) (q 0) s = mix (F 1) (q 1) s; rw [show F 0=F 1 from congrArg Subtype.val hf,hqe]))
  let a (i : Fin n) := F (knot n hn i.castSucc)
  let b (i : Fin n) := F (knot n hn i.succ)
  obtain ⟨z,hz,hzplane⟩ := plane_avoid p a b hDi
  have hzne : z≠p := by
    intro he
    have i : Fin n := ⟨0,hn⟩
    apply hzplane i
    rw [he,sub_self]
    exact Submodule.zero_mem _
  have hcone (s t : I) : mix (q t) z s ≠ p := by
    obtain ⟨i,hlo,hhi⟩ := lens_index n hn t
    let u : I := ⟨(n:ℝ)*(t:ℝ)-i.val,⟨by linarith,by linarith⟩⟩
    have he : q t = mix (a i) (b i) u := polygonal_segment n hn F t i hlo hhi
    have hA : a i-p ∈ planeOf p (a i) (b i) := Submodule.subset_span (by simp)
    have hB : b i-p ∈ planeOf p (a i) (b i) := Submodule.subset_span (by simp)
    rw [he]
    exact mix_not_center p (a i) (b i) z u hA hB (hzplane i) (he ▸ hqne t) s
  let z' : Punctured D p := ⟨z,hz,hzne⟩
  let H' : C(I × I,Punctured D p) :=
    ⟨fun st => ⟨mix (q st.2) z st.1, mix_mem hD (hqD st.2) hz st.1,hcone st.1 st.2⟩,
      by apply Continuous.subtype_mk; unfold mix; fun_prop⟩
  have hH' := based_homotopy g q' (ContinuousMap.const I z') H'
    (fun t => Subtype.ext (mix_zero _ _)) (fun t => Subtype.ext (mix_one _ _))
    (fun s => Subtype.ext (by change mix (q 0) z s = mix (q 1) z s; rw [hqe]))
  have hh : basedMap g (ContinuousMap.const I z') = ContinuousMap.const I 1 := by
    ext t
    simp [basedMap]
  rw [hh] at hH'
  exact hH.trans hH'

noncomputable def turn : C(I,Circle) :=
  ⟨fun t => Circle.exp (2*Real.pi*(t:ℝ)), by fun_prop⟩

lemma turn_not_null : ¬ turn.HomotopicRel (ContinuousMap.const I 1) {0,1} := by
  intro h
  let cov := Circle.isCoveringMap_exp
  have h₀ : turn 0 = Circle.exp 0 := by simp [turn]
  have h₁ : (ContinuousMap.const I (1:Circle)) 0 = Circle.exp 0 := by simp
  have he := cov.liftPath_apply_one_eq_of_homotopicRel h 0 h₀ h₁
  let lift₀ : I → ℝ := fun t => 2*Real.pi*(t:ℝ)
  have hl₀ : lift₀ = cov.liftPath turn 0 h₀ :=
    (cov.eq_liftPath_iff h₀).mpr ⟨by fun_prop,rfl,by simp [lift₀]⟩
  have hl₁ : (fun _ : I => (0:ℝ)) = cov.liftPath (ContinuousMap.const I 1) 0 h₁ :=
    (cov.eq_liftPath_iff h₁).mpr ⟨continuous_const,by funext t; simp,rfl⟩
  have hzero : lift₀ 1 = 0 := by
    rw [hl₀,he,←hl₁]
  have hp := Real.pi_pos
  simp [lift₀] at hzero

end Puncture

section Chart

open OMA.S_mo_164861
open scoped unitInterval
open Topology

abbrev HalfSpace := {v : Vec 3 // 0 ≤ v 0}
abbrev Box := {p : ℝ × ℝ // |p.1| ≤ 1/100 ∧ |p.2| ≤ 1/100}

noncomputable def originBox : Box := ⟨(0,0),by norm_num⟩

noncomputable def boxSpectrum (p : Box) : spectra 4 :=
  ⟨loopSpectrum p.val.1 p.val.2,loopSpectrum_mem p.2.1 p.2.2⟩

lemma boxSpectrum_cont : Continuous boxSpectrum :=
  (loopSpectrum_cont.comp continuous_subtype_val).subtype_mk _

lemma boxSpectrum_origin : boxSpectrum originBox = ⟨exceptional,exceptional_mem⟩ :=
  Subtype.ext loopSpectrum_zero

lemma isOpen_nearExceptional : IsOpen {d : spectra 4 | nearExceptional d.val} := by
  have he : {d : spectra 4 | nearExceptional d.val} =
      ⋂ i : Fin 6, {d : spectra 4 | |offsets d.val i| < 1/20} := by
    ext d
    simp [nearExceptional]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt _ continuous_const
  have hc : Continuous fun d : spectra 4 => (d.val : Fin (Nat.choose 4 2) → ℝ) i :=
    (continuous_apply (show Fin (Nat.choose 4 2) from i)).comp continuous_subtype_val
  exact ((continuous_const.mul hc).sub continuous_const).abs

lemma exceptional_is_near : nearExceptional exceptional := by
  intro i
  unfold offsets exceptional
  have h : 12*(((i.val:ℝ)+1)/12)-((i.val:ℝ)+1) = 0 := by ring
  rw [h]
  norm_num

noncomputable def unitize (z : ℂ) (hz : z≠0) : Circle :=
  ⟨z/(‖z‖:ℂ),by
    change z/(‖z‖:ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

lemma unitize_cont {X : Type*} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (hne : ∀ x, f x ≠ 0) : Continuous (fun x => unitize (f x) (hne x)) := by
  apply Continuous.subtype_mk
  apply hf.div
  · exact Complex.continuous_ofReal.comp hf.norm
  · intro x
    exact_mod_cast norm_ne_zero_iff.mpr (hne x)

lemma unitize_scaled {r : ℝ} (hr : 0 < r) (z : Circle) (h : (r:ℂ)*(z:ℂ) ≠ 0) :
    unitize ((r:ℂ)*(z:ℂ)) h = z := by
  apply Subtype.ext
  change (r:ℂ)*(z:ℂ) / (‖(r:ℂ)*(z:ℂ)‖:ℂ) = z
  rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_of_nonneg hr.le]
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hn]

def halfBall (x : Vec 3) (r : ℝ) : Set (Vec 3) :=
  Metric.ball x r ∩ {v | 0 ≤ v 0}

lemma halfBall_convex (x : Vec 3) (r : ℝ) : Convex ℝ (halfBall x r) := by
  apply (convex_ball x r).inter
  intro u hu v hv a b ha hb hab
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

lemma halfBall_interior {x : Vec 3} (hx : 0 ≤ x 0) {r : ℝ} (hr : 0 < r) :
    (interior (halfBall x r)).Nonempty := by
  let z : Vec 3 := fun i => x i+r/2
  have h₁ : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_pi_lt_iff hr]
    intro i
    change |x i+r/2-x i| < r
    rw [show x i+r/2-x i=r/2 by ring,abs_of_pos (by positivity)]
    linarith
  have h₂ : 0 < z 0 := by dsimp [z]; linarith
  have ho : IsOpen (Metric.ball x r ∩ {v : Vec 3 | 0 < v 0}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))
  exact ⟨z, mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (ho.mem_nhds ⟨h₁,h₂⟩) (fun v h => by
      have hv : 0 < v 0 := h.2
      exact ⟨h.1,hv.le⟩)⟩

noncomputable def paramVec (r : ℝ) (t : I) : ℝ × ℝ :=
  (r*((turn t:Circle):ℂ).re,r*((turn t:Circle):ℂ).im)

lemma paramVec_cont (r : ℝ) : Continuous (paramVec r) := by
  have ht : Continuous (fun t : I => (turn t:ℂ)) :=
    continuous_subtype_val.comp turn.continuous
  unfold paramVec
  exact (continuous_const.mul (Complex.continuous_re.comp ht)).prodMk
    (continuous_const.mul (Complex.continuous_im.comp ht))

lemma paramVec_bound {r : ℝ} (hr : 0 ≤ r) (t : I) :
    |(paramVec r t).1| ≤ r ∧ |(paramVec r t).2| ≤ r := by
  have ha : |(turn t:ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
  have hb : |(turn t:ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le
  simp only [paramVec,abs_mul,abs_of_nonneg hr]
  exact ⟨(mul_le_mul_of_nonneg_left ha hr).trans_eq (mul_one r),
    (mul_le_mul_of_nonneg_left hb hr).trans_eq (mul_one r)⟩

lemma paramVec_loop (r : ℝ) : paramVec r 0 = paramVec r 1 := by
  have h : turn 0=turn 1 := by
    change Circle.exp (2*Real.pi*0) = Circle.exp (2*Real.pi*1)
    simp only [mul_zero,mul_one,Circle.exp_zero]
    exact (Circle.exp_eq_one.mpr ⟨1,by simp⟩).symm
  simp only [paramVec,h]

lemma no_chart :
    ¬ ∃ (U : TopologicalSpace.Opens (spectra 4)) (W : TopologicalSpace.Opens HalfSpace),
      (⟨exceptional,exceptional_mem⟩ : spectra 4) ∈ U ∧ Nonempty (U ≃ₜ W) := by
  rintro ⟨U,W,hU,⟨chart⟩⟩
  let d₀ : spectra 4 := ⟨exceptional,exceptional_mem⟩
  let u₀ : U := ⟨d₀,hU⟩
  let w₀ := chart u₀
  let x₀ : Vec 3 := w₀.val.val
  let back : W → spectra 4 := fun w => (chart.symm w).val
  have hback : Continuous back := continuous_subtype_val.comp chart.symm.continuous
  have hback₀ : back w₀=d₀ := by simp [back,w₀,u₀]
  let V : Set W := back ⁻¹' {d : spectra 4 | nearExceptional d.1}
  have hV : IsOpen V := isOpen_nearExceptional.preimage hback
  have hwV : w₀∈V := by change nearExceptional (back w₀).val; rw [hback₀]; exact exceptional_is_near
  have hopen : IsOpen ((Subtype.val : W → HalfSpace) '' V) :=
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp hopen w₀.val ⟨w₀,hwV,rfl⟩
  let D := halfBall x₀ r
  have hD (x : Vec 3) (hx : x∈D) :
      ∃ w∈V, (w.val.val : Vec 3)=x := by
    have hm : (⟨x,hx.2⟩ : HalfSpace) ∈ Metric.ball w₀.val r := hx.1
    obtain ⟨w,hw,he⟩ := hrsub hm
    exact ⟨w,hw,congrArg Subtype.val he⟩
  have hDin (x : D) : (⟨x.val,x.2.2⟩ : HalfSpace)∈W := by
    obtain ⟨w,_,he⟩ := hD x.val x.2
    have hw : w.val=(⟨x.val,x.2.2⟩ : HalfSpace) := Subtype.ext he
    exact hw ▸ w.2
  let intoW (x : D) : W := ⟨⟨x.val,x.2.2⟩,hDin x⟩
  have hinW : Continuous intoW := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hinV (x : D) : intoW x∈V := by
    obtain ⟨w,hw,he⟩ := hD x.val x.2
    have he' : w=intoW x := Subtype.ext (Subtype.ext he)
    exact he' ▸ hw
  let raw (x : Punctured D x₀) : Vec 6 := (back (intoW ⟨x.val,x.2.1⟩)).val
  have hraw : Continuous raw := by
    have hval : Continuous (fun d : spectra 4 => (d.val : Vec (Nat.choose 4 2))) := continuous_subtype_val
    exact hval.comp (hback.comp (hinW.comp (continuous_subtype_val.subtype_mk _)))
  have hNZ (x : Punctured D x₀) : windingCoordinate (raw x)≠0 := by
    intro hh
    have hne : nearExceptional (raw x) := hinV ⟨x.val,x.2.1⟩
    have he := windingCoordinate_zero (raw x) (back (intoW ⟨x.val,x.2.1⟩)).2 hne hh
    have hsub : (chart.symm (intoW ⟨x.val,x.2.1⟩)).val = d₀ := Subtype.ext he
    have hu : chart.symm (intoW ⟨x.val,x.2.1⟩)=u₀ := Subtype.ext hsub
    have hw : intoW ⟨x.val,x.2.1⟩=w₀ := by simpa [w₀] using congrArg chart hu
    exact x.2.2 (congrArg (fun w : W => w.val.val) hw)
  let g : C(Punctured D x₀,Circle) :=
    ⟨fun x => unitize (windingCoordinate (raw x)) (hNZ x),
      unitize_cont _ (windingCoordinate_cont.comp hraw) hNZ⟩
  let toward (u : U) : HalfSpace := (chart u).val
  let C : Set U := toward ⁻¹' Metric.ball w₀.val r
  let J : Set (spectra 4) := (Subtype.val : U → spectra 4) '' C
  have hC : IsOpen C := Metric.isOpen_ball.preimage (continuous_subtype_val.comp chart.continuous)
  have hJ : IsOpen J := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap C hC
  have hdJ : d₀∈J := ⟨u₀,Metric.mem_ball_self hr,rfl⟩
  have ho : IsOpen (boxSpectrum ⁻¹' J) := hJ.preimage boxSpectrum_cont
  have ho₀ : originBox∈boxSpectrum ⁻¹' J := by
    change boxSpectrum originBox∈J
    rw [boxSpectrum_origin]
    exact hdJ
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp ho originBox ho₀
  let s := min (ε/2) (1/100)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs₁ : s ≤ 1/100 := min_le_right _ _
  have hs₂ : s < ε := (min_le_left _ _).trans_lt (by linarith)
  let B : I → Box := fun t => ⟨paramVec s t,(paramVec_bound hs.le t).1.trans hs₁,
    (paramVec_bound hs.le t).2.trans hs₁⟩
  have hBcont : Continuous B := (paramVec_cont s).subtype_mk _
  have hBl (t : I) : B t ∈ Metric.ball originBox ε := by
    have hb := paramVec_bound hs.le t
    change max |(paramVec s t).1-0| |(paramVec s t).2-0| < ε
    simp only [sub_zero]
    exact max_lt (hb.1.trans_lt hs₂) (hb.2.trans_lt hs₂)
  have hL (t : I) : boxSpectrum (B t)∈J := hεsub (hBl t)
  have hLU (t : I) : boxSpectrum (B t)∈U := by
    obtain ⟨u,_,hu⟩ := hL t
    exact hu ▸ u.2
  let l : I → U := fun t => ⟨boxSpectrum (B t),hLU t⟩
  have hlcont : Continuous l := (boxSpectrum_cont.comp hBcont).subtype_mk _
  have hlC (t : I) : l t∈C := by
    obtain ⟨u,hu,he⟩ := hL t
    exact (show u=l t from Subtype.ext he) ▸ hu
  let L : I → Vec 3 := fun t => (chart (l t)).val.val
  have hLcont : Continuous L :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (chart.continuous.comp hlcont))
  have hLD (t : I) : L t∈D := ⟨hlC t,(chart (l t)).val.2⟩
  have hWinding (t : I) : windingCoordinate (boxSpectrum (B t)).val = (s:ℂ)*(turn t:ℂ) := by
    change windingCoordinate (loopSpectrum (paramVec s t).1 (paramVec s t).2) = _
    rw [loopWinding]
    exact Complex.ext (by simp [paramVec]) (by simp [paramVec])
  have hLne (t : I) : L t≠x₀ := by
    intro h
    have hu : l t=u₀ := chart.injective (Subtype.ext (Subtype.ext h))
    have hd : boxSpectrum (B t)=d₀ := congrArg Subtype.val hu
    have hw := hWinding t
    rw [hd] at hw
    have he : windingCoordinate d₀.val=0 := by
      change windingCoordinate exceptional=0
      rw [← loopSpectrum_zero,loopWinding]
      rfl
    rw [he] at hw
    have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    exact (mul_ne_zero hn (Circle.coe_ne_zero _)) hw.symm
  let f : C(I,Punctured D x₀) := ⟨fun t => ⟨L t,hLD t,hLne t⟩,hLcont.subtype_mk _⟩
  have hfl : f 0=f 1 := by
    have hb : B 0=B 1 := Subtype.ext (paramVec_loop s)
    have hl : l 0=l 1 := Subtype.ext (congrArg boxSpectrum hb)
    exact Subtype.ext (congrArg (fun u : U => (chart u).val.val) hl)
  have hgf (t : I) : g (f t)=turn t := by
    have he : intoW ⟨L t,hLD t⟩=chart (l t) := Subtype.ext (Subtype.ext rfl)
    have hrawf : raw (f t) = (boxSpectrum (B t)).val := by
      change (back (intoW ⟨L t,hLD t⟩)).val = _
      rw [he]
      simp [back,l]
    have hz : windingCoordinate (raw (f t)) = (s:ℂ)*(turn t:ℂ) :=
      (congrArg windingCoordinate hrawf).trans (hWinding t)
    have hne : (s:ℂ)*(turn t:ℂ) ≠ 0 := hz ▸ hNZ (f t)
    change unitize (windingCoordinate (raw (f t))) (hNZ (f t)) = turn t
    calc
      _ = unitize ((s:ℂ)*(turn t:ℂ)) hne := Subtype.ext (by change _ / _ = _ / _; rw [hz])
      _ = turn t := unitize_scaled hs _ hne
  have hh : basedMap g f=turn := by
    apply ContinuousMap.ext
    intro t
    change g (f t)/g (f 0)=turn t
    rw [hgf,hgf]
    simp [turn]
  apply turn_not_null
  rw [← hh]
  exact punctured_loop_null (halfBall_convex x₀ r) (halfBall_interior w₀.val.2 hr) f hfl g

end Chart

lemma solve_spectra : type_of% @OMA.S_mo_164861.main := by
  refine ⟨fun n => spectra_finite_poly,⟨gapHomeo⟩,exceptional_mem,no_chart⟩

end OMA.X_mo_164861

theorem OMA.solution : type_of% @OMA.S_mo_164861.main := by
  exact OMA.X_mo_164861.solve_spectra
