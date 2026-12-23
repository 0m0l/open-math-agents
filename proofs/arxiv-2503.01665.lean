import OMAStatements.S_arxiv_2503_01665
import Mathlib

/-!
Cone over a complete tripartite complex. A residue modulo six assigns each
tetrahedron an edge, covering every edge. Scaling the three parts about
the cone point with infinitesimal weights 1, 1, -2 preserves all volumes
to first order while changing a radial length.
-/

open Finset Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_01665.main) := by
  intro H
  let a (i : Fin 6) : Fin 19 := ⟨i.val + 1, by omega⟩
  let b (i : Fin 6) : Fin 19 := ⟨i.val + 7, by omega⟩
  let c (i : Fin 6) : Fin 19 := ⟨i.val + 13, by omega⟩
  let T (i j k : Fin 6) : Finset (Fin 19) := {0, a i, b j, c k}
  have tc (i j k : Fin 6) : (T i j k).card = 4 := by
    have ha : a i ≠ 0 := by intro he; have he' := congrArg Fin.val he; change i.val + 1 = 0 at he'; omega
    have hb : b j ≠ 0 := by intro he; have he' := congrArg Fin.val he; change j.val + 7 = 0 at he'; omega
    have hc : c k ≠ 0 := by intro he; have he' := congrArg Fin.val he; change k.val + 13 = 0 at he'; omega
    have hab : a i ≠ b j := by intro he; have he' := congrArg Fin.val he; change i.val + 1 = j.val + 7 at he'; omega
    have hac : a i ≠ c k := by intro he; have he' := congrArg Fin.val he; change i.val + 1 = k.val + 13 at he'; omega
    have hbc : b j ≠ c k := by intro he; have he' := congrArg Fin.val he; change j.val + 7 = k.val + 13 at he'; omega
    simp [T, ha.symm, hb.symm, hc.symm, hab, hac, hbc]
  classical
  obtain ⟨X,xm⟩ : ∃ X : Finset (Finset (Fin 19)), ∀ s, s ∈ X ↔ ∃ i j k, s ⊆ T i j k :=
    ⟨univ.filter fun s => ∃ i j k, s ⊆ T i j k, by simp⟩
  have cover (v : Fin 19) : ∃ i j k, v ∈ T i j k := by
    by_cases h : v = 0
    · exact ⟨0, 0, 0, by simp [T, h]⟩
    by_cases u : v.val ≤ 6
    · exact ⟨⟨v.val - 1, by omega⟩, 0, 0, by simp only [T, mem_insert, mem_singleton]; right; left; apply Fin.ext; simp only [a]; omega⟩
    by_cases w : v.val ≤ 12
    · exact ⟨0, ⟨v.val - 7, by omega⟩, 0, by simp only [T, mem_insert, mem_singleton]; right; right; left; apply Fin.ext; simp only [b]; omega⟩
    exact ⟨0, 0, ⟨v.val - 13, by omega⟩, by simp only [T, mem_insert, mem_singleton]; right; right; right; apply Fin.ext; simp only [c]; omega⟩
  have tm (i j k) : T i j k ∈ X := (xm _).mpr ⟨i,j,k,Subset.rfl⟩
  have h := H 4 3 19 (by decide) (by decide) (by decide) (by decide) X
    (by intro v; simpa [xm] using cover v)
    (by
      intro A ha B hb
      obtain ⟨i,j,k,hij⟩ := (xm _).mp ha
      exact (xm _).mpr ⟨i,j,k,hb.trans hij⟩)
    (by
      intro A ha
      obtain ⟨i,j,k,hij⟩ := (xm _).mp ha
      exact (card_le_card hij).trans (tc i j k).le)
    ⟨_, tm 0 0 0, tc 0 0 0⟩
  clear H
  let E := X.filter fun s => s.card = 2
  let F := X.filter fun s => s.card = 4
  have fm (i j k) : T i j k ∈ F := mem_filter.mpr ⟨tm i j k, tc i j k⟩
  have fs (s : ↥F) : ∃ i j k, s.val = T i j k := by
    obtain ⟨hx,hc⟩ := mem_filter.mp s.property
    obtain ⟨i,j,k,hs⟩ := (xm _).mp hx
    exact ⟨i,j,k,eq_of_subset_of_card_le hs ((tc i j k).trans hc.symm).le⟩
  let D (p : Fin 19 → Fin 4 → ℝ) (u v : Fin 19) := ∑ j, (p u j - p v j)^2
  let L (p : Fin 19 → Fin 4 → ℝ) (e : Finset (Fin 19)) :=
    ∑ u ∈ e, ∑ v ∈ e, if u < v then D p u v else 0
  let M (p : Fin 19 → Fin 4 → ℝ) (s : Finset (Fin 19)) : Matrix (Option ↥s) (Option ↥s) ℝ :=
    fun | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some u, some v => D p u.val v.val
  let V (p : Fin 19 → Fin 4 → ℝ) (s : Finset (Fin 19)) := (M p s).det
  let J (S : Finset (Finset (Fin 19))) (f : (Fin 19 → Fin 4 → ℝ) → Finset (Fin 19) → ℝ)
      (p : Fin 19 → Fin 4 → ℝ) : Matrix ↥S (Fin 19 × Fin 4) ℝ :=
    fun r d => fderiv ℝ (fun q => f q r.val) p (Pi.single d.1 (Pi.single d.2 1))
  let R (S : Finset (Finset (Fin 19))) f := sSup (Set.range fun p => (J S f p).rank)
  have bridge (f : (Fin 19 → Fin 4 → ℝ) → Finset (Fin 19) → ℝ)
      (_hf : R F f = sSup {m | ∃ S : Finset (Finset (Fin 19)), S ⊆ E ∧ S.card = m ∧
        R S L = m ∧ ∃ g : ↥S → ↥F, Function.Injective g ∧ ∀ e, e.val ⊆ (g e).val})
      (he : f = V) : R F V = R F f := by rw [he]
  have hv := bridge _ h
  have hh : R F V = sSup {m | ∃ S : Finset (Finset (Fin 19)), S ⊆ E ∧ S.card = m ∧
    R S L = m ∧ ∃ g : ↥S → ↥F, Function.Injective g ∧ ∀ e, e.val ⊆ (g e).val} := by
    refine (hv ?_).trans h
    funext p s
    unfold V
    apply congrArg Matrix.det
    ext x y
    cases x <;> cases y <;> rfl
  clear bridge hv h
  have rem6 (x y r : Fin 6) : ∃ z : Fin 6, (x.val + y.val + z.val) % 6 = r.val :=
    ⟨⟨(12 + r.val - x.val - y.val) % 6, by omega⟩, by change (x.val + y.val + (12 + r.val - x.val - y.val) % 6) % 6 = r.val; omega⟩
  let pick (i j k : Fin 6) : Finset (Fin 19) :=
    match (i.val + j.val + k.val) % 6 with
    | 0 => {a i,b j}
    | 1 => {a i,c k}
    | 2 => {b j,c k}
    | 3 => {0,a i}
    | 4 => {0,b j}
    | _ => {0,c k}
  have em (e : ↥E) : ∃ i j k, pick i j k = e.val := by
    obtain ⟨hx,hc⟩ := mem_filter.mp e.property
    obtain ⟨i,j,k,hs⟩ := (xm _).mp hx
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hc
    rw [he] at hs ⊢
    have choices : {x,y} = ({a i,b j} : Finset _) ∨ {x,y} = ({a i,c k} : Finset _) ∨
        {x,y} = ({b j,c k} : Finset _) ∨ {x,y} = ({0,a i} : Finset _) ∨
        {x,y} = ({0,b j} : Finset _) ∨ {x,y} = ({0,c k} : Finset _) := by
      simp only [T, insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hs
      rcases hs with ⟨hx,hy⟩
      have rev := Finset.pair_comm x y
      grind only
    rcases choices with h0|h1|h2|h3|h4|h5
    · obtain ⟨l,hl⟩ := rem6 i j 0
      exact ⟨i,j,l,by simp [pick,hl,h0]⟩
    · obtain ⟨l,hl⟩ := rem6 i k 1
      exact ⟨i,l,k,by rw [h1]; unfold pick; rw [Nat.add_right_comm,hl]; rfl⟩
    · obtain ⟨l,hl⟩ := rem6 j k 2
      exact ⟨l,j,k,by rw [h2]; unfold pick; rw [show l.val + j.val + k.val = j.val + k.val + l.val by omega,hl]; rfl⟩
    · obtain ⟨l,hl⟩ := rem6 i 0 3
      exact ⟨i,0,l,by rw [h3]; unfold pick; rw [hl]; rfl⟩
    · obtain ⟨l,hl⟩ := rem6 0 j 4
      exact ⟨0,j,l,by rw [h4]; unfold pick; rw [hl]; rfl⟩
    · obtain ⟨l,hl⟩ := rem6 0 k 5
      exact ⟨0,l,k,by rw [h5]; unfold pick; rw [Nat.add_right_comm,hl]; rfl⟩
  choose i j k hp using em
  let assign (e : ↥E) : ↥F := ⟨T (i e) (j e) (k e), fm _ _ _⟩
  have inc (e : ↥E) : e.val ⊆ (assign e).val := by
    change e.val ⊆ T (i e) (j e) (k e)
    rw [← hp e]
    unfold pick
    split <;> simp [T, insert_subset_iff]
  have inj : Function.Injective assign := by
    intro x y he
    have ht : T (i x) (j x) (k x) = T (i y) (j y) (k y) := congrArg Subtype.val he
    have ha : a (i x) ∈ T (i y) (j y) (k y) := ht ▸ (by simp [T] : a (i x) ∈ T (i x) (j x) (k x))
    have hb : b (j x) ∈ T (i y) (j y) (k y) := by rw [← ht]; simp [T]
    have hc : c (k x) ∈ T (i y) (j y) (k y) := by rw [← ht]; simp [T]
    simp only [T,mem_insert,mem_singleton] at ha hb hc
    simp only [Fin.ext_iff, a, b, c, Fin.val_zero] at ha hb hc
    apply Subtype.ext
    rw [← hp x, ← hp y, show i x = i y by omega, show j x = j y by omega, show k x = k y by omega]
  have ub (S : Finset (Finset (Fin 19))) f (p : Fin 19 → Fin 4 → ℝ) :
      (J S f p).rank ≤ S.card := by
    exact (J S f p).rank_le_card_height.trans_eq (Fintype.card_coe S)
  have bound (p : Fin 19 → Fin 4 → ℝ) : (J E L p).rank ≤ R F V := by
    obtain ⟨ι,g,hg,hs,hi⟩ := exists_linearIndependent' ℝ (J E L p).row
    let _ : Finite ι := Finite.of_injective g hg
    let _ : Fintype ι := Fintype.ofFinite ι
    let S := univ.image fun x => (g x).val
    have se : S ⊆ E := by
      intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact (g x).property
    let u : ↥S → ↥E := fun e => ⟨e.val,se e.property⟩
    have hu : Function.Injective u := fun _ _ he => Subtype.ext (congrArg (fun z : ↥E => z.val) he)
    have hspan : Set.range (J S L p).row = Set.range ((J E L p).row ∘ g) := by
      ext z
      constructor
      · rintro ⟨⟨e,he⟩,rfl⟩
        obtain ⟨x,_,rfl⟩ := mem_image.mp he
        exact ⟨x,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨⟨_,mem_image_of_mem _ (mem_univ x)⟩,rfl⟩
    have hr : (J S L p).rank = (J E L p).rank := by
      rw [rank_eq_finrank_span_row, hspan, hs, rank_eq_finrank_span_row]
    have hc : S.card = (J E L p).rank := by
      rw [rank_eq_finrank_span_row, ← hs]
      exact ((card_image_of_injective _ (Subtype.val_injective.comp hg)).trans card_univ).trans
        (linearIndependent_iff_card_eq_finrank_span.mp hi)
    have heq : R S L = (J E L p).rank := by
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨q,rfl⟩
        exact (ub S L q).trans hc.le
      · rw [← hr]
        exact le_csSup ⟨S.card, by rintro _ ⟨q,rfl⟩; exact ub S L q⟩ ⟨p,rfl⟩
    rw [hh]
    exact le_csSup ⟨E.card, by
      rintro _ ⟨A,ha,rfl,_⟩
      exact card_le_card ha⟩ ⟨S,se,hc,heq,assign ∘ u,inj.comp hu,fun e => inc (u e)⟩
  clear inj inc assign hp k j i pick rem6 hh fm tm tc
  let flat (v : Fin 19 → Fin 4 → ℝ) (x : Fin 19 × Fin 4) := v x.1 x.2
  have evalJ (S : Finset (Finset (Fin 19))) f p v (e : ↥S) :
      (J S f p).mulVecLin (flat v) e = fderiv ℝ (fun q => f q e.val) p v := by
    have splitV : ∑ x : Fin 19 × Fin 4, flat v x •
        (Pi.single x.1 (Pi.single x.2 (1 : ℝ)) : Fin 19 → Fin 4 → ℝ) = v := by
      ext i j
      simp [Fintype.sum_prod_type, Finset.sum_apply, Pi.single_apply, flat, ite_apply]
    change (∑ x, J S f p e x * flat v x) = fderiv ℝ (fun q => f q e.val) p v
    exact (show (∑ x, J S f p e x * flat v x) =
        fderiv ℝ (fun q => f q e.val) p (∑ x : Fin 19 × Fin 4, flat v x •
          (Pi.single x.1 (Pi.single x.2 (1 : ℝ)) : Fin 19 → Fin 4 → ℝ)) by
      simp only [map_sum, map_smul, smul_eq_mul, J, mul_comm]).trans (congrArg _ splitV)
  have pair (x y : Fin 19) (hn : x ≠ y) :
      (fun p => L p {x,y}) = fun p => D p x y := by
    funext p
    have symm : D p y x = D p x y := by
      unfold D
      apply sum_congr rfl
      intro j _
      ring
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · simp [L,hn,hlt,not_lt.mpr hlt.le]
    · simp [L,hn,hlt,not_lt.mpr hlt.le,symm]
  have dd (x y : Fin 19) : Differentiable ℝ (fun p => D p x y) := by
    unfold D
    fun_prop
  have dv (s : Finset (Fin 19)) : Differentiable ℝ (fun p => V p s) := by
    have dm (x y : Option ↥s) : Differentiable ℝ (fun p => M p s x y) := by
      cases x <;> cases y <;> simp only [M,D] <;> fun_prop
    simp only [V, Matrix.det_apply']
    apply Differentiable.fun_sum
    intro σ _
    apply Differentiable.const_mul
    suffices hd : ∀ t : Finset (Option ↥s), Differentiable ℝ
        (fun p => ∏ i ∈ t, M p s (σ i) i) from hd univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      simp only [prod_insert hx]
      exact (dm (σ x) x).mul ih
  have sub (p : Fin 19 → Fin 4 → ℝ) :
      LinearMap.ker (J E L p).mulVecLin ≤ LinearMap.ker (J F V p).mulVecLin := by
    intro z hz
    let v := Function.curry z
    have hz' : (J E L p).mulVecLin (flat v) = 0 := hz
    change (J F V p).mulVecLin (flat v) = 0
    ext s
    rw [evalJ]
    have dz (x y : Option ↥s.val) : fderiv ℝ (fun q => M q s.val x y) p v = 0 := by
      cases x with
      | none => cases y <;> simp [M]
      | some x =>
        cases y with
        | none => simp [M]
        | some y =>
          change fderiv ℝ (fun q => D q x.val y.val) p v = 0
          by_cases hxy : x.val = y.val
          · simp [hxy,D]
          have he : ({x.val,y.val} : Finset _) ∈ E := by
            obtain ⟨r,t,l,hs⟩ := fs s
            exact mem_filter.mpr ⟨(xm _).mpr ⟨r,t,l,(show ({x.val,y.val} : Finset _) ⊆ s.val by simp [insert_subset_iff,x.property,y.property]).trans hs.subset⟩,
              by simp [hxy]⟩
          rw [← pair _ _ hxy]
          exact (evalJ E L p v ⟨_,he⟩).symm.trans (congrFun hz' ⟨_,he⟩)
    let path := fun t : ℝ => p + t • v
    have dp : HasDerivAt path v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
    have dM (x y : Option ↥s.val) :
        HasDerivAt (fun t => M (path t) s.val x y) 0 0 := by
      have dm : Differentiable ℝ (fun q => M q s.val x y) := by
        cases x <;> cases y <;> simp only [M,D] <;> fun_prop
      have hm := (dm (path 0)).hasFDerivAt.comp_hasDerivAt 0 dp
      simpa only [Function.comp_def, show path 0 = p by simp [path], dz] using hm
    have dV : HasDerivAt (fun t => V (path t) s.val) 0 0 := by
      simp only [V, Matrix.det_apply']
      have dm (σ : Equiv.Perm (Option ↥s.val)) :
          HasDerivAt (fun t => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i, M (path t) s.val (σ i) i) 0 0 := by
        simpa using (HasDerivAt.fun_finsetProd (u := univ)
          (f := fun i t => M (path t) s.val (σ i) i) (f' := fun _ => (0 : ℝ))
          (fun i _ => dM (σ i) i)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
      simpa only [sum_const_zero] using HasDerivAt.fun_sum (u := univ)
        (A := fun (σ : Equiv.Perm (Option ↥s.val)) t =>
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (path t) s.val (σ i) i)
        (A' := fun _ => (0 : ℝ)) (fun σ _ => dm σ)
    have ht := ((dv s.val (path 0)).hasFDerivAt.comp_hasDerivAt 0 dp).unique dV
    rw [show path 0 = p by simp [path]] at ht
    exact ht
  have shear {α : Type} [Fintype α] [DecidableEq α] (A B : Matrix α α ℝ)
      (u : α) (r : α → ℝ) (hr : r u = 0) (hu : B u u = 0)
      (he : ∀ x y, A x y = B x y + r x * B u y + r y * B x u) : A.det = B.det := by
    let C : Matrix α α ℝ := fun x y => B x y + r x * B u y
    have hc : C.det = B.det := det_eq_of_forall_row_eq_smul_add_const r u hr fun _ _ => rfl
    rw [← hc, ← det_transpose, ← det_transpose C]
    apply det_eq_of_forall_row_eq_smul_add_const r u hr
    intro x y
    change A y x = C y x + r x * C y u
    have hu' : C y u = B y u := by
      change B y u + r y * B u u = _
      rw [hu,mul_zero,add_zero]
    rw [hu']
    exact he y x
  let G (p : Fin 19 → Fin 4 → ℝ) (s : Finset (Fin 19)) : Matrix (Option ↥s) (Option ↥s) ℝ :=
    fun | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some u, some v => ∑ j, -2 * (p u.val j - p 0 j) * (p v.val j - p 0 j)
  have gram (p s) : V p s = (G p s).det := by
    apply shear (M p s) (G p s) none (fun x => x.elim 0 fun u => D p u.val 0) rfl rfl
    intro x y
    cases x <;> cases y <;> simp [M,G,D,Option.elim]
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    ring
  let w (u : Fin 19) : ℝ := if u = 0 then 0 else if u.val ≤ 12 then 1 else -2
  have wa (l) : w (a l) = 1 := by
    have hv : (a l).val = l.val + 1 := rfl
    simp only [w, if_neg (show (a l) ≠ 0 by omega), if_pos (show (a l).val ≤ 12 by omega)]
  have wb (l) : w (b l) = 1 := by
    have hv : (b l).val = l.val + 7 := rfl
    simp only [w, if_neg (show (b l) ≠ 0 by omega), if_pos (show (b l).val ≤ 12 by omega)]
  have wc (l) : w (c l) = -2 := by
    have hv : (c l).val = l.val + 13 := rfl
    simp only [w, if_neg (show (c l) ≠ 0 by omega), if_neg (show ¬(c l).val ≤ 12 by omega)]
  let motion (p : Fin 19 → Fin 4 → ℝ) (u : Fin 19) (l : Fin 4) := w u * (p u l - p 0 l)
  have motionKer (p : Fin 19 → Fin 4 → ℝ) :
      flat (motion p) ∈ LinearMap.ker (J F V p).mulVecLin := by
    rw [LinearMap.mem_ker]
    ext s
    rw [evalJ]
    let path := fun t : ℝ => p + t • motion p
    have dp : HasDerivAt path (motion p) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (motion p)).const_add p
    obtain ⟨l,m,n,hs⟩ := fs s
    have h0 : (0 : Fin 19) ∈ s.val := by rw [hs]; simp [T]
    let u : Option ↥s.val := some ⟨0,h0⟩
    let z (x : Option ↥s.val) : ℝ := x.elim 0 fun v => w v.val
    have wz : ∑ x, z x = 0 := by
      rw [Fintype.sum_option]
      change 0 + ∑ v : ↥s.val, w v.val = 0
      rw [sum_coe_sort, hs]
      have h1 : a l ≠ 0 := fun he => by simpa [he,w] using wa l
      have h2 : b m ≠ 0 := fun he => by simpa [he,w] using wb m
      have h3 : c n ≠ 0 := fun he => by have h := wc n; norm_num [he,w] at h
      have h4 : a l ≠ b m := by
        intro he
        have eq : l.val + 1 = m.val + 7 := congrArg Fin.val he
        omega
      have h5 : a l ≠ c n := fun he => by have h := wa l; rw [he,wc] at h; norm_num at h
      have h6 : b m ≠ c n := fun he => by have h := wb m; rw [he,wc] at h; norm_num at h
      norm_num [T,h1.symm,h2.symm,h3.symm,h4,h5,h6,wa,wb,wc,show w 0 = 0 by simp [w]]
    let f (x : Option ↥s.val) (t : ℝ) := 1 + t * z x
    have scale (t : ℝ) : V (path t) s.val = (∏ x, f x t) * ((∏ x, f x t) * V p s.val) := by
      rw [gram,gram,← det_mul_row (fun x => f x t),← det_mul_column (fun x => f x t)]
      apply shear _ _ u (fun x => 1 - f x t)
      · simp [f,z,u,w,Option.elim]
      · simp [u,G]
      intro x y
      cases x <;> cases y <;>
        simp [u,f,z,Option.elim,G,path,motion,show w 0 = 0 by simp [w],Fin.sum_univ_succ]
      all_goals ring
    have df (x) : HasDerivAt (f x) (z x) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (z x)).const_add 1
    have dg : HasDerivAt (fun t => ∏ x, f x t) 0 0 := by
      simpa only [show ∀ x, f x 0 = 1 by intro x; simp [f], prod_const_one, one_smul,wz]
        using HasDerivAt.fun_finsetProd (u := univ) (f := f) (f' := z) (fun x _ => df x)
    have dh : HasDerivAt (fun t => V (path t) s.val) 0 0 := by
      simp_rw [scale]
      have hd := dg.fun_mul (dg.mul_const (V p s.val))
      simp only [zero_mul, mul_zero, add_zero] at hd
      exact hd
    have ht := ((dv s.val (path 0)).hasFDerivAt.comp_hasDerivAt 0 dp).unique dh
    rw [show path 0 = p by simp [path]] at ht
    exact ht
  have maxEq (p : Fin 19 → Fin 4 → ℝ) (hp : (J F V p).rank = R F V) :
      LinearMap.ker (J E L p).mulVecLin = LinearMap.ker (J F V p).mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le (sub p)
    have be := (bound p).trans hp.ge
    unfold Matrix.rank at be
    have h₁ := (J E L p).mulVecLin.finrank_range_add_finrank_ker
    have h₂ := (J F V p).mulVecLin.finrank_range_add_finrank_ker
    omega
  have collapse (p : Fin 19 → Fin 4 → ℝ) (hp : (J F V p).rank = R F V) (x : Fin 19) :
      p x = p 0 := by
    by_cases hn : x = 0
    · rw [hn]
    obtain ⟨l,m,n,hx⟩ := cover x
    have he : ({x,0} : Finset _) ∈ E := mem_filter.mpr
      ⟨(xm _).mpr ⟨l,m,n,by simp [insert_subset_iff,hx,show (0 : Fin 19) ∈ T l m n by simp [T]]⟩,
       by simp [hn]⟩
    have hk := motionKer p
    rw [← maxEq p hp, LinearMap.mem_ker] at hk
    have hf := congrFun hk (⟨_,he⟩ : ↥E)
    rw [evalJ] at hf
    change fderiv ℝ (fun q => L q {x,0}) p (motion p) = 0 at hf
    rw [pair x 0 hn] at hf
    let path := fun t : ℝ => p + t • motion p
    have dp : HasDerivAt path (motion p) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (motion p)).const_add p
    have ds (t : ℝ) : D (path t) x 0 = (1 + t * w x)^2 * D p x 0 := by
      unfold D
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      simp [path,motion]
      ring
    have dh : HasDerivAt (fun t => D (path t) x 0) (2 * w x * D p x 0) 0 := by
      simp_rw [ds]
      simpa [mul_assoc] using ((((hasDerivAt_id' (0 : ℝ)).mul_const (w x)).const_add 1).pow 2).mul_const (D p x 0)
    have ht := ((dd x 0 (path 0)).hasFDerivAt.comp_hasDerivAt 0 dp).unique dh
    rw [show path 0 = p by simp [path],hf] at ht
    have hw : w x ≠ 0 := by unfold w; rw [if_neg hn]; split <;> norm_num
    have hd := (mul_eq_zero.mp ht.symm).resolve_left (mul_ne_zero (by norm_num) hw)
    funext r
    have hle : (p x r - p 0 r)^2 ≤ D p x 0 :=
      single_le_sum (f := fun j => (p x j - p 0 j)^2) (fun j _ => sq_nonneg _) (mem_univ r)
    rw [hd] at hle
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have fin : (Set.range fun p => (J F V p).rank).Finite :=
    (Set.finite_Iic F.card).subset (by rintro _ ⟨p,rfl⟩; exact ub F V p)
  obtain ⟨p,hp⟩ := (Set.range_nonempty _).csSup_mem fin
  change (J F V p).rank = R F V at hp
  have hz : J E L p = 0 := by
    ext e d
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (mem_filter.mp e.property).2
    unfold J
    rw [he,pair x y hxy]
    let v : Fin 19 → Fin 4 → ℝ := Pi.single d.1 (Pi.single d.2 1)
    let path := fun t : ℝ => p + t • v
    have dp : HasDerivAt path v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
    have ds (t : ℝ) : D (path t) x y = t^2 * D v x y := by
      unfold D
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      simp only [path,Pi.add_apply,Pi.smul_apply,smul_eq_mul,collapse p hp x,collapse p hp y]
      ring
    have dh : HasDerivAt (fun t => D (path t) x y) 0 0 := by
      simp_rw [ds]
      simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (D v x y)
    have ht := ((dd x y (path 0)).hasFDerivAt.comp_hasDerivAt 0 dp).unique dh
    rw [show path 0 = p by simp [path]] at ht
    exact ht
  have hk := (maxEq p hp)
  rw [hz, Matrix.mulVecLin_zero, LinearMap.ker_zero] at hk
  have hzero := LinearMap.ker_eq_top.mp hk.symm
  have hr : R F V = 0 := by
    rw [← hp, Matrix.rank,hzero,LinearMap.range_zero,finrank_bot]
  let q (x : Fin 19) (_ : Fin 4) : ℝ := x.val
  have hq : (J F V q).rank = R F V :=
    le_antisymm (le_csSup fin.bddAbove ⟨q,rfl⟩) (by rw [hr]; exact Nat.zero_le _)
  have contra := congrFun (collapse q hq 1) 0
  norm_num [q] at contra