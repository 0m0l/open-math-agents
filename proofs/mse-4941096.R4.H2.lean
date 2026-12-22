import OMAReductions.R_mse_4941096_R4

open Finset OMA.S_mse_4941096 OMA.R_mse_4941096_R4

/-!
A cyclic obstruction for every width. Developed by GPT-6.2 Astra with
the coordinating agent's extremal-step observation.

Count signed arcs by the residue of the left endpoint and the positive
length. Saturation forces each slot to be occupied. The overlap lemma
aligns the two longest lengths, so all longest arcs point the same way.
A maximal step against that direction would force two translated rows
to have at most one common target, contradicting the same lemma.
Residues label rows only. The targets and all cardinalities of local
neighborhoods are computed on the integer line.
-/

open scoped Classical
variable {q : ℕ} [NeZero q]

variable {A : ZMod q → Finset ℤ} {W : ℤ}
  (size : ∀ v, W.toNat ≤ (A v).card)
  (bounds : ∀ v i, i ∈ A v → -W ≤ i ∧ i ≤ W ∧ i ≠ 0)
  (no : ∀ v i, i ∈ A v → -i ∉ A (v+i))
  (tight : ∀ v, (((A v).biUnion fun i => (A (v+i)).image (i+·)) \ A v).card = (A v).card)
include size bounds no in

lemma saturation : (∀ v, (A v).card = W.toNat) ∧
    ∀ v (i : ℤ), 1 ≤ i → i ≤ W → i ∈ A v ∨ -i ∈ A (v+i) := by
  let E := (univ : Finset (ZMod q)).sigma A
  let T := (univ : Finset (ZMod q)) ×ˢ Icc (1 : ℤ) W
  let f : (Σ _ : ZMod q, ℤ) → ZMod q × ℤ := fun e =>
    if 0 < e.2 then (e.1,e.2) else (e.1+e.2,-e.2)
  have into : Set.MapsTo f E T := by
    rintro ⟨v,i⟩ hi
    have b := bounds v i (mem_sigma.mp hi).2
    simp only [T, f, SetLike.mem_coe, mem_product, mem_univ, true_and, mem_Icc]
    split <;> simp <;> omega
  have inj : Set.InjOn f E := by
    rintro ⟨v,i⟩ hv ⟨w,j⟩ hw he
    have hi : i ∈ A v := (mem_sigma.mp hv).2
    have hj : j ∈ A w := (mem_sigma.mp hw).2
    dsimp [f] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he
    · obtain ⟨rfl,rfl⟩ := he; rfl
    · obtain ⟨rfl,rfl⟩ := he
      exact False.elim (no w j hj hi)
    · obtain ⟨rfl,rfl⟩ := he
      exact False.elim (no v i hi hj)
    · obtain ⟨he,eq⟩ := he
      have : i = j := by omega
      subst j
      obtain rfl := add_right_cancel he
      rfl
  have le := card_le_card_of_injOn f into inj
  have ct : T.card = ∑ _v : ZMod q, W.toNat := by simp [T,Int.card_Icc]
  have ce : E.card = ∑ v : ZMod q, (A v).card := card_sigma _ _
  have ge : T.card ≤ E.card := by
    rw [ct,ce]
    exact sum_le_sum fun v _ => size v
  constructor
  · intro v
    apply le_antisymm _ (size v)
    by_contra! big
    apply (not_lt.mpr le)
    rw [ce,ct]
    exact sum_lt_sum (fun w _ => size w) ⟨v,mem_univ _,big⟩
  · intro v i lo up
    have eq := eq_of_subset_of_card_le (show E.image f ⊆ T from image_subset_iff.mpr into)
      (by rw [card_image_iff.mpr inj]; exact ge)
    have e : (v,i) ∈ E.image f := by rw [eq]; simp [T,lo,up]
    obtain ⟨⟨w,j⟩,hw,he⟩ := mem_image.mp e
    have hj : j ∈ A w := (mem_sigma.mp hw).2
    dsimp [f] at he
    split at he <;> simp only [Prod.mk.injEq] at he
    · obtain ⟨rfl,rfl⟩ := he; exact .inl hj
    · obtain ⟨rfl,rfl⟩ := he; right; simpa using hj


/- Two widely separated targets cannot hit one another. Since their
translated rows fit in the double neighborhood with those two targets
removed, they must share at least two entries. -/
include size bounds no tight in
lemma overlap (v : ZMod q) (l r : ℤ) (hl : l ∈ A v) (hr : r ∈ A v)
    (gap : W < r-l) (c : ℤ)
    (one : ∀ x y : ℤ, x ∈ A (v+l) → y ∈ A (v+r) →
      l+x = r+y → l+x = c ∨ l+x = 0) : False := by
  have deg := (saturation size bounds no).1
  let X := (A (v+l)).image (l+·)
  let Y := (A (v+r)).image (r+·)
  let B := (A v).biUnion fun i => (A (v+i)).image (i+·)
  have small : X ∩ Y ⊆ {c} := by
    intro u hu
    obtain ⟨hx,hy⟩ := mem_inter.mp hu
    obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hyy,e⟩ := mem_image.mp hy
    apply mem_singleton.mpr
    exact (one x y hxx hyy e.symm).resolve_right fun he =>
      no v l hl (by rw [show -l=x by omega]; exact hxx)
  have ci := card_le_card small
  rw [card_singleton] at ci
  have cu := card_union_add_card_inter X Y
  have cx : X.card = W.toNat := by rw [show X = _ from rfl, card_image_of_injective _ (add_right_injective l),deg]
  have cy : Y.card = W.toNat := by rw [show Y = _ from rfl, card_image_of_injective _ (add_right_injective r),deg]
  have sub : insert l (insert r (X ∪ Y)) ⊆ B ∪ A v := by
    apply insert_subset (mem_union_right _ hl)
    apply insert_subset (mem_union_right _ hr)
    intro z hz
    apply mem_union_left
    rcases mem_union.mp hz with e | e
    · exact mem_biUnion.mpr ⟨l,hl,e⟩
    · exact mem_biUnion.mpr ⟨r,hr,e⟩
  have b := bounds _ _ hl
  have avoid (z : ℤ) (hz : z ∈ X ∪ Y) : z ≠ l ∧ z ≠ r := by
    rcases mem_union.mp hz with e | e
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp e
      have := bounds _ _ hx
      omega
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp e
      have := bounds _ _ hx
      omega
  have cc := card_le_card sub
  rw [card_insert_of_notMem (by simp only [mem_insert]; exact not_or.mpr ⟨by omega,fun h => (avoid _ h).1 rfl⟩),
    card_insert_of_notMem (fun h => (avoid _ h).2 rfl)] at cc
  have cb : (B \ A v).card = (A v).card := tight _
  have ce := card_sdiff_add_card_eq_card (show A v ⊆ B ∪ A v from subset_union_right)
  rw [union_sdiff_right] at ce
  have := deg v
  omega


include size bounds no tight in
lemma obstruction (hw : 4 ≤ W) (neg : ∃ v i, i ∈ A v ∧ i < 0)
    (pos : ∃ v i, i ∈ A v ∧ 0 < i) : False := by
  have sat := (saturation size bounds no).2
  have far (v : ZMod q) (l r : ℤ) (hl : l ∈ A v) (hr : r ∈ A v)
      (g : 2*W-1 ≤ r-l) : False := by
    apply overlap size bounds no tight v l r hl hr (by omega) (if l = -W then -1 else 1)
    intro x y hx hy eq
    have := bounds _ _ hx
    have := bounds _ _ hy
    have := bounds _ _ hl
    have := bounds _ _ hr
    split <;> omega
  let P (v : ZMod q) := W ∈ A v
  have back (v : ZMod q) (hv : P (v+W)) : P v := by
    rcases sat v W (by omega) le_rfl with e | e
    · exact e
    · exact False.elim (far _ _ _ e hv (by omega))
  have forward (v : ZMod q) (hv : P v) : P (v+W) := by
    let S := univ.filter P
    have eq : S.image (· - (W : ZMod q)) = S := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _,back _ (by simpa using (mem_filter.mp hy).2)⟩
      · rw [card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)]
    have mem : v ∈ S.image (· - (W : ZMod q)) := by rw [eq]; exact mem_filter.mpr ⟨mem_univ _,hv⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp mem
    rw [← he,sub_add_cancel]
    exact (mem_filter.mp hy).2
  have step (v : ZMod q) (hv : P v) : P (v+1) := by
    have e := sat (v+1) (W-1) (by omega) (by omega)
    rw [Int.cast_sub,Int.cast_one,show v+1+((W : ZMod q)-1)=v+W by abel] at e
    have e1 := e.resolve_right fun h => far _ _ _ h (forward v hv) (by omega)
    rcases sat (v+1-W) W (by omega) le_rfl with h | h
    · simpa using forward _ h
    · have hn : -W ∈ A (v+1) := by simpa using h
      exact False.elim (far _ _ _ hn e1 (by omega))
  let S := univ.biUnion A
  rcases neg with ⟨vn,i,hi,ineg⟩
  rcases pos with ⟨vp,j,hj,jpos⟩
  have si : i ∈ S := mem_biUnion.mpr ⟨vn,mem_univ _,hi⟩
  have sj : j ∈ S := mem_biUnion.mpr ⟨vp,mem_univ _,hj⟩
  have sn : S.Nonempty := ⟨i,si⟩
  by_cases hp : ∃ v, P v
  · obtain ⟨v,hv⟩ := hp
    have all (n : ℕ) : P (v+n) := by
      induction n with
      | zero => simpa using hv
      | succ n ih => simpa [add_assoc] using step _ ih
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp (min'_mem S sn)
    have pu : P u := by simpa using all (u-v).val
    have low := min'_le S i si
    apply overlap size bounds no tight u _ _ hu pu (by omega) (S.min' sn + W)
    intro x y hx hy e
    have := bounds _ _ hx
    have := min'_le S y (mem_biUnion.mpr ⟨_,mem_univ _,hy⟩)
    left; omega
  · obtain ⟨u,_,hu⟩ := mem_biUnion.mp (max'_mem S sn)
    have nu : -W ∈ A u := by
      simpa using (sat (u-W) W (by omega) le_rfl).resolve_left (fun h => hp ⟨_,h⟩)
    have high := le_max' S j sj
    apply overlap size bounds no tight u _ _ nu hu (by omega) (S.max' sn - W)
    intro x y hx hy e
    have := bounds _ _ hy
    have := le_max' S x (mem_biUnion.mpr ⟨_,mem_univ _,hx⟩)
    left; omega


theorem OMA.solution : OMA.R_mse_4941096_R4.H2 := by
  intro W hW q hq _ word
  let _ : NeZero q := ⟨hq.ne'⟩
  by_contra! ok
  let A (v : ZMod q) := (word ⟨v.val,v.val_lt⟩).image (fun d => (d.val : ℤ)-W)
  let row (j : Fin q) (i : ℕ) := (word ⟨(j.val+i)%q,Nat.mod_lt _ hq⟩).image
      (fun d => (i : ℤ) + d.val - W)
  have mem (j : Fin q) (i : ℕ) (x : ℤ) :
      x ∈ row j i ↔ x-i ∈ A (j.val+i) := by
    have e : (⟨(j.val+i)%q,Nat.mod_lt _ hq⟩ : Fin q) =
        ⟨((j.val:ZMod q)+i).val,ZMod.val_lt _⟩ := by
      apply Fin.ext
      simp only [← Nat.cast_add,ZMod.val_natCast]
    dsimp only [row,A]
    rw [e]
    simp only [mem_image]
    apply exists_congr
    intro d
    exact and_congr_right fun _ => by omega
  have localData (v : ZMod q) :
      (W ≤ (A v).card ∧ (0:ℤ) ∉ A v ∧
      (∀ i ∈ A v, -i ∉ A (v+i)) ∧
      (((A v).biUnion fun i => (A (v+i)).image (i+·)) \ A v).card = (A v).card) := by
    let j : Fin q := ⟨(v-W).val,ZMod.val_lt _⟩
    have cen : (j.val:ZMod q)+W = v := by simp [j]
    have hm (x : ℤ) : x ∈ row j W ↔ x-W ∈ A v := by rw [mem,cen]
    have hr (x y : ℤ) (hx : x ∈ row j W) :
        y ∈ row j x.toNat ↔ y-x ∈ A (v+↑(x-(W:ℤ))) := by
      have xp : 0 ≤ x := by
        obtain ⟨d,_,hd⟩ := mem_image.mp hx
        omega
      rw [mem,Int.toNat_of_nonneg xp]
      have e : (j.val:ZMod q) + x.toNat = v + ↑(x-(W:ℤ)) := by
        rw [Int.cast_sub, Int.cast_natCast, ← Int.cast_natCast (R := ZMod q) x.toNat,
          Int.toNat_of_nonneg xp]
        linear_combination cen
      rw [e]
    have trans (S T : Finset ℤ) (hh : ∀ x : ℤ, x ∈ S ↔ x-W ∈ T) : S.card = T.card := by
      have eq : S.image (· - (W:ℤ)) = T := by
        ext y
        constructor
        · intro hy
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          exact (hh _).mp hx
        · intro hy
          refine mem_image.mpr ⟨y+W,(hh _).mpr ?_,by omega⟩
          simpa using hy
      rw [← eq,card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)]
    obtain ⟨sz,lp,no',tight',_,_⟩ := ok j
    change (row j W).card = ((row j W).biUnion (fun x => row j x.toNat) \ row j W).card at tight'
    have hc := trans _ _ hm
    refine ⟨hc ▸ sz,fun he => lp ((hm _).mpr (by simpa using he)),?_,?_⟩
    · intro i hi hn
      have hx := (hm (i+W)).mpr (by simpa using hi)
      apply no' _ hx
      apply (hr _ _ hx).mpr
      simpa using hn
    · rw [← hc,tight']
      symm
      apply trans
      intro y
      simp only [mem_sdiff,mem_biUnion,mem_image]
      rw [hm]
      apply and_congr_left
      intro _
      constructor
      · rintro ⟨x,hx,hy⟩
        exact ⟨x-W,(hm _).mp hx,y-x,(hr _ _ hx).mp hy,by omega⟩
      · rintro ⟨i,hi,z,hz,he⟩
        have hx := (hm (i+W)).mpr (by simpa using hi)
        refine ⟨_,hx,(hr _ _ hx).mpr ?_⟩
        rw [show y-(i+W)=z by omega, add_sub_cancel_right]
        exact hz
  have b (v : ZMod q) (i : ℤ) (hi : i ∈ A v) : -(W:ℤ) ≤ i ∧ i ≤ W ∧ i ≠ 0 := by
    obtain ⟨d,_,hd⟩ := mem_image.mp hi
    have := d.isLt
    have hn : i ≠ 0 := fun e => (localData v).2.1 (e ▸ hi)
    omega
  apply obstruction (W := W) (A := A) (by simpa using fun v => (localData v).1) b
    (fun v => (localData v).2.2.1) (fun v => (localData v).2.2.2) (by omega)
  · obtain ⟨u,v,hu,hv,he⟩ := (ok (0 : Fin q)).2.2.2.2.2
    exact ⟨_,_,(mem _ _ _).mp he,by omega⟩
  · obtain ⟨u,v,hu,hv,he⟩ := (ok (0 : Fin q)).2.2.2.2.1
    exact ⟨_,_,(mem _ _ _).mp he,by omega⟩
