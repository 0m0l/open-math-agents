import OMAStatements.S_mo_503576

/-! ## Nonempty blocks and unique ownership -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {A B I J K L : Labels} {i j k : ℕ}

lemma live (i : ℕ) : (block i).Nonempty := (numbering.symm i).property

lemma decode (h : A.Nonempty) : block (code A) = A := by
  unfold code block
  rw [dif_pos h,Equiv.symm_apply_apply]

lemma encode (i : ℕ) : code (block i) = i := by
  unfold code
  rw [dif_pos (live _)]
  exact numbering.apply_symm_apply _

lemma inj_block : Function.Injective block := Function.LeftInverse.injective encode

lemma inside (hi : i ∈ J) : block i ⊆ merge J :=
  fun _ h => mem_biUnion.mpr ⟨_,hi,h⟩

lemma lift_live (h : J.Nonempty) : (merge J).Nonempty := by
  obtain ⟨i,hi⟩ := h
  exact (live i).mono (inside hi)

lemma owner (h : J ∈ parts A) (hi : i ∈ J) : block i ⊆ A := by
  rw [← (mem_filter.mp h).2.1]
  exact inside hi

lemma merged (h : J ∈ parts A) : merge J = A := (mem_filter.mp h).2.1

lemma separate (h : J ∈ parts A) : (J : Set ℕ).PairwiseDisjoint block :=
  (mem_filter.mp h).2.2

lemma unique (h : J ∈ parts A) (hi : i ∈ J) (hj : j ∈ J)
    (xi : k ∈ block i) (xj : k ∈ block j) : i = j := by
  by_contra ne
  exact disjoint_left.mp (separate h hi hj ne) xi xj

lemma covers (h : J ∈ parts A) (hk : k ∈ A) : ∃ i ∈ J, k ∈ block i := by
  rw [← merged h] at hk
  exact mem_biUnion.mp hk

lemma partition (h : merge J = A)
    (u : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ block i, k ∈ block j → i = j) : J ∈ parts A := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h,?_⟩
  · intro i hi
    exact mem_image.mpr ⟨block i,mem_powerset.mpr (h ▸ inside hi),encode i⟩
  · intro i hi j hj ne
    exact disjoint_left.mpr fun k a b => ne (u _ hi _ hj k a b)

lemma partition_iff (h : J ∈ parts A) : J.Nonempty ↔ A.Nonempty := by
  refine ⟨fun n => (merged h) ▸ lift_live n,?_⟩
  rintro ⟨k,hk⟩
  obtain ⟨i,a,-⟩ := covers h hk
  exact ⟨i,a⟩

lemma singleton_part (i : ℕ) : {i} ∈ parts (block i) :=
  partition (by simp [merge]) (by simp)

lemma one_block (h : A.Nonempty) : {code A} ∈ parts A := by
  simpa [decode h] using singleton_part (code A)

def tick (i : ℕ) := code {i}

lemma tick_block (i : ℕ) : block (tick i) = {i} := decode (singleton_nonempty _)

lemma tick_inj : Function.Injective tick := by
  intro i j e
  simpa only [tick_block,singleton_inj] using congrArg block e

lemma discrete (A : Labels) : A.image tick ∈ parts A := by
  refine partition ?_ ?_
  · ext i
    simp [merge,image_biUnion,tick_block]
  · intro i hi j hj k hk hl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    simp only [tick_block,mem_singleton] at hk hl
    rw [← hk,← hl]

lemma squeeze (h : A.Nonempty) (e : A ⊆ {i}) : A = {i} := by
  obtain ⟨x,hx⟩ := h
  have ne := mem_singleton.mp (e hx)
  rw [← ne] at e ⊢
  exact Subset.antisymm e (singleton_subset_iff.mpr hx)

lemma singleton_eq (h : J ∈ parts {i}) : J = {tick i} := by
  have sub : J ⊆ {tick i} := by
    intro j hj
    rw [mem_singleton]
    apply inj_block
    rw [tick_block]
    exact squeeze (live _) (owner h hj)
  exact squeeze ((partition_iff h).mpr (singleton_nonempty _)) sub

end
end Tensors503

/-! ## Transporting partitions by injections on the label set -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {A B I J K L : Labels} {i j k : ℕ}

def along (h : ℕ → ℕ) (i : ℕ) := code ((block i).image h)

lemma along_block (h : ℕ → ℕ) (i : ℕ) :
    block (along h i) = (block i).image h := decode ((live i).image h)

lemma along_left {h g : ℕ → ℕ} (back : ∀ a ∈ A, g (h a) = a)
    (hj : J ∈ parts A) (hi : i ∈ J) : along g (along h i) = i := by
  apply inj_block
  rw [along_block,along_block,image_image]
  exact image_congr (fun a ha => back _ (owner hj hi ha)) |>.trans (image_id)

lemma along_inj {h : ℕ → ℕ} (hh : Set.InjOn h A)
    (hj : J ∈ parts A) : Set.InjOn (along h) J := by
  intro i hi j hj' e
  let g := Function.invFunOn h A
  have bk : ∀ a ∈ A, g (h a) = a := fun _ ha => hh.leftInvOn_invFunOn ha
  exact (along_left bk hj hi).symm.trans ((congrArg (along g) e).trans (along_left bk hj hj'))

lemma travel {h : ℕ → ℕ} (hh : Set.InjOn h A) (hj : J ∈ parts A) :
    J.image (along h) ∈ parts (A.image h) := by
  apply partition
  · rw [← merged hj,merge,merge,image_biUnion,biUnion_image]
    exact biUnion_congr rfl fun i _ => along_block _ i
  intro i hi j hj' a ha hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj'
  rw [along_block] at ha hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,e⟩ := mem_image.mp hb
  obtain rfl := hh (owner hj hv hy) (owner hj hu hx) e
  rw [unique hj hu hv hx hy]

lemma undo {h g : ℕ → ℕ} (back : ∀ a ∈ A, g (h a) = a)
    (hj : J ∈ parts A) : (J.image (along h)).image (along g) = J := by
  rw [image_image]
  calc
    _ = J.image id := image_congr (fun i hi => along_left back hj hi)
    _ = _ := image_id

lemma travel_sum {C : Type} [AddCommMonoid C] {h : ℕ → ℕ} (hh : Set.InjOn h A)
    (f : Labels → C) :
    ∑ J ∈ parts A, f (J.image (along h)) = ∑ L ∈ parts (A.image h), f L := by
  let g := Function.invFunOn h A
  have bk : ∀ a ∈ A, g (h a) = a := fun _ ha => hh.leftInvOn_invFunOn ha
  have bk' : ∀ a ∈ A.image h, h (g a) = a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [bk _ hx]
  have hg : Set.InjOn g (A.image h) := by
    intro a ha b hb e
    exact (bk' a ha).symm.trans ((congrArg h e).trans (bk' b hb))
  have eq : (A.image h).image g = A := by
    rw [image_image]
    exact (show _ = A.image id from image_congr (fun i hi => bk _ hi)).trans (image_id)
  refine sum_bij' (fun J _ => J.image (along h)) (fun L _ => L.image (along g))
    (fun _ hj => travel hh hj) ?_ (fun _ hj => undo bk hj) (fun _ hl => undo bk' hl)
    (fun _ _ => rfl)
  intro l hl
  exact eq ▸ travel hg hl

end
end Tensors503

/-! ## Cutting a two-level partition at its outer blocks -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {A B I J K L : Labels} {i j k : ℕ}

def tower (A : Labels) : Finset Labels := (parts A).biUnion parts

def flat (k : ℕ) := code (merge (block k))

lemma flat_block (k : ℕ) : block (flat k) = merge (block k) :=
  decode (lift_live (live k))

lemma tower_sum {C : Type} [AddCommMonoid C] (A : Labels) (f : Labels → C) :
    ∑ K ∈ tower A, f K = ∑ J ∈ parts A, ∑ K ∈ parts J, f K := by
  apply sum_biUnion
  intro J hJ K hK ne
  exact disjoint_left.mpr fun _ u v => ne ((merged u).symm.trans (merged v))

lemma flat_unique (h : K ∈ tower A) (hi : i ∈ K) (hj : j ∈ K)
    (xi : k ∈ block (flat i)) (xj : k ∈ block (flat j)) : i = j := by
  obtain ⟨J,hJ,hK⟩ := mem_biUnion.mp h
  rw [flat_block] at xi xj
  obtain ⟨r,a,b⟩ := mem_biUnion.mp xi
  obtain ⟨s,c,e⟩ := mem_biUnion.mp xj
  obtain rfl := unique hJ (owner hK hi a) (owner hK hj c) b e
  exact unique hK hi hj a c

lemma flat_inj (h : K ∈ tower A) : Set.InjOn flat K := by
  intro i hi j hj e
  obtain ⟨k,a⟩ := live (flat i)
  exact flat_unique h hi hj a (e ▸ a)

lemma upper (h : K ∈ tower A) : K.image flat ∈ parts A := by
  apply partition
  · obtain ⟨J,hJ,hK⟩ := mem_biUnion.mp h
    rw [← merged hJ,← merged hK]
    ext i
    simp only [merge,image_biUnion,flat_block,mem_biUnion]
    grind
  · intro i hi j hj k xi xj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact congrArg flat (flat_unique h ha hb xi xj)

lemma lower (h : K ∈ tower A) (hi : i ∈ K) : block i ∈ parts (block (flat i)) := by
  obtain ⟨J,hJ,hK⟩ := mem_biUnion.mp h
  apply partition (flat_block i).symm
  intro a ha b hb k ka kb
  exact unique hJ (owner hK hi ha) (owner hK hi hb) ka kb

def pick (K : Labels) (l : ℕ) := block (Function.invFunOn flat K l)

lemma pick_flat (h : K ∈ tower A) (hi : i ∈ K) :
    pick K (flat i) = block i :=
  congrArg block ((flat_inj h).leftInvOn_invFunOn hi)

lemma pick_ok (h : K ∈ tower A) (hi : i ∈ K.image flat) : pick K i ∈ parts (block i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [pick_flat h hj]
  exact lower h hj

lemma rebuild (h : K ∈ tower A) :
    (K.image flat).image (fun l => code (pick K l)) = K := by
  rw [image_image]
  refine Eq.trans (b := K.image id) (image_congr ?_) image_id
  intro i hi
  exact (congrArg code (pick_flat h hi)).trans (encode i)

end
end Tensors503

/-! ## Assembling partitions inside the blocks -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {A B I J K L : Labels} {i j k : ℕ}

abbrev Selection (L : Labels) := ∀ i ∈ L, Labels

def choices (L : Labels) := L.pi (fun i => parts (block i))

def atBlock (p : Selection L) (i : ℕ) : Labels :=
  if h : i ∈ L then p i h else ∅

def named (p : Selection L) (i : ℕ) := code (atBlock p i)

def nested (p : Selection L) := L.image (named p)

lemma selected {p : Selection L} (hp : p ∈ choices L) (hi : i ∈ L) :
    atBlock p i ∈ parts (block i) := by
  rw [atBlock,dif_pos hi]
  exact mem_pi.mp hp _ _

lemma named_block {p : Selection L} (hp : p ∈ choices L) (hi : i ∈ L) :
    block (named p i) = atBlock p i :=
  decode ((partition_iff (selected hp hi)).mpr (live i))

lemma flat_named {p : Selection L} (hp : p ∈ choices L) (hi : i ∈ L) :
    flat (named p i) = i := by
  apply inj_block
  rw [flat_block,named_block hp hi,merged (selected hp hi)]

lemma outer {p : Selection L} (hp : p ∈ choices L) :
    (nested p).image flat = L := by
  rw [nested,image_image]
  exact (show _ = L.image id from image_congr (fun _ hi => flat_named hp hi)).trans image_id

lemma nest_ok (hl : L ∈ parts A) {p : Selection L} (hp : p ∈ choices L) :
    nested p ∈ tower A := by
  let J := L.biUnion (atBlock p)
  have cover : merge J = A := by
    rw [← merged hl]
    ext a
    constructor
    · intro ha
      obtain ⟨t,ht,h⟩ := mem_biUnion.mp ha
      obtain ⟨i,hi,m⟩ := mem_biUnion.mp ht
      exact mem_biUnion.mpr ⟨i,hi,owner (selected hp hi) m h⟩
    · intro ha
      obtain ⟨i,hi,m⟩ := mem_biUnion.mp ha
      obtain ⟨t,ht,h⟩ := covers (selected hp hi) m
      exact mem_biUnion.mpr ⟨t,mem_biUnion.mpr ⟨i,hi,ht⟩,h⟩
  have hJ : J ∈ parts A := by
    apply partition cover
    intro r hr s hs a ar as'
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hr
    obtain ⟨j,hj,n⟩ := mem_biUnion.mp hs
    obtain rfl := unique hl hi hj (owner (selected hp hi) m ar) (owner (selected hp hj) n as')
    exact unique (selected hp hi) m n ar as'
  refine mem_biUnion.mpr ⟨J,hJ,partition ?_ ?_⟩
  · rw [merge,nested,image_biUnion]
    exact biUnion_congr rfl fun _ hi => named_block hp hi
  intro i hi j hj a m n
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
  rw [named_block hp hr] at m
  rw [named_block hp hs] at n
  obtain ⟨b,hb⟩ := live a
  rw [unique hl hr hs (owner (selected hp hr) m hb) (owner (selected hp hs) n hb)]

lemma inner (hl : L ∈ parts A) {p : Selection L} (hp : p ∈ choices L) (hi : i ∈ L) :
    pick (nested p) i = p i hi := by
  have e := pick_flat (nest_ok hl hp) (mem_image_of_mem (named p) hi)
  rw [flat_named hp hi,named_block hp hi] at e
  rw [e,atBlock,dif_pos hi]

lemma grouping {C : Type} [AddCommMonoid C] (A : Labels) (f : Labels → C) :
    ∑ K ∈ tower A, f K = ∑ L ∈ parts A, ∑ p ∈ choices L, f (nested p) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun x _ => nested x.2) ?_ ?_ ?_ (by intros; rfl)
  · exact fun _ hx => nest_ok (mem_sigma.mp hx).1 (mem_sigma.mp hx).2
  · rintro ⟨L,p⟩ h ⟨L',q⟩ h' e
    obtain ⟨hl,hp⟩ := mem_sigma.mp h
    obtain ⟨hl',hq⟩ := mem_sigma.mp h'
    dsimp at hl hp hl' hq e
    have eq := outer hp
    rw [e,outer hq] at eq
    subst L'
    have u : p = q := by
      funext i hi
      rw [← inner hl hp hi,← inner hl hq hi,e]
    rw [u]
  · intro K h
    let p : Selection (K.image flat) := fun i _ => pick K i
    have hp : p ∈ choices _ := mem_pi.mpr fun _ hi => pick_ok h hi
    refine ⟨⟨_,p⟩,mem_sigma.mpr ⟨upper h,hp⟩,?_⟩
    change nested p = K
    refine Eq.trans (b := (K.image flat).image (fun l => code (pick K l))) ?_ (rebuild h)
    refine image_congr fun i hi => ?_
    rw [named,atBlock,dif_pos (show i ∈ K.image flat from hi)]

end
end Tensors503

/-! ## Testing linear identities on labelled pure tensors -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

variable {A B : Labels}

lemma on_gen {C : Type} [CommRing C] [Algebra R C] (f : ℕ → X →ₗ[R] C)
    (i : ℕ) (x : X) : subst R X f (gen R X i x) = f i x := by
  change SymmetricAlgebra.lift (Finsupp.lsum R f)
    (SymmetricAlgebra.ι R (ℕ →₀ X) (Finsupp.single i x)) = _
  rw [SymmetricAlgebra.lift_ι_apply,Finsupp.lsum_single]

lemma renamed (h : ℕ → ℕ) (i : ℕ) (x : X) :
    relab R X h (gen R X i x) = gen R X (h i) x :=
  on_gen _ _ _

lemma at_gen (i : ℕ) (x : X) : readLinear R X (gen R X i x) = x := by
  let : Module Rᵐᵒᵖ X := Module.compHom X (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R X := ⟨fun _ _ => rfl⟩
  unfold readLinear
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,on_gen]
  rfl

lemma get (v : Pos R X) (A : Labels) :
    v.val A ∈ sheet R X A (fun _ => 0) 0 := by
  obtain ⟨n,h⟩ := v.property.2.2 (fun _ => 0)
  refine (show sheet R X A (fun _ => 0) n ≤ sheet R X A (fun _ => 0) 0
    from Submodule.span_mono ?_) (h A)
  rintro u ⟨x,-,e⟩
  exact ⟨x,by simp,e⟩

lemma test {V : Type} [AddCommGroup V] [Module R V] (v : Pos R X) (A : Labels)
    (f g : U R X →ₗ[R] V)
    (h : ∀ x : ℕ → X, f (∏ i ∈ A, gen R X i (x i)) = g (∏ i ∈ A, gen R X i (x i))) :
    f (v.val A) = g (v.val A) := by
  suffices H : ∀ u ∈ sheet R X A (fun _ => 0) 0, f u = g u from H _ (get v A)
  intro u m
  unfold sheet at m
  induction m using Submodule.span_induction with
  | mem u h' =>
    obtain ⟨x,-,rfl⟩ := h'
    exact h _
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]

lemma singleton_val (v : Pos R X) (i : ℕ) :
    v.val {i} = gen R X i (linearPart R X v) := by
  have e : v.val {0} = gen R X 0 (linearPart R X v) := by
    refine test v {0} LinearMap.id ((gen R X 0).comp (readLinear R X)) ?_
    intro x
    simp [at_gen]
  have h := v.property.2.1 {0} (fun _ => i) (by simp)
  rw [e,renamed] at h
  simpa using h.symm

lemma equal_at {V : Type} [CommRing V] [Algebra R V] (v : Pos R X) {A : Labels}
    (f g : U R X →ₐ[R] V) (h : ∀ i ∈ A, ∀ x, f (gen R X i x) = g (gen R X i x)) :
    f (v.val A) = g (v.val A) := by
  refine test v A f.toLinearMap g.toLinearMap ?_
  intro x
  simp only [AlgHom.toLinearMap_apply,map_prod]
  exact prod_congr rfl fun i hi => h _ hi _

end
end Tensors503

/-! ## Finite support without flatness or uniform bounds on a map -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

variable {A B J : Labels} {m n : ℕ}

lemma sheet_mono (b : X → ℕ) (h : m ≤ n) :
    sheet R X A b m ≤ sheet R X A b n := by
  apply Submodule.span_mono
  rintro u ⟨x,hx,e⟩
  exact ⟨x,hx.trans h,e⟩

lemma sheet_mul (b : X → ℕ) (dis : Disjoint A B)
    {u v : U R X} (hu : u ∈ sheet R X A b m) (hv : v ∈ sheet R X B b n) :
    u*v ∈ sheet R X (A ∪ B) b (m+n) := by
  unfold sheet at hu hv
  induction hu using Submodule.span_induction with
  | zero => simp
  | add u w _ _ a c => rw [add_mul]; exact Submodule.add_mem _ a c
  | smul r u _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | mem u e =>
    obtain ⟨x,hx,rfl⟩ := e
    induction hv using Submodule.span_induction with
    | zero => simp
    | add u w _ _ a c => rw [mul_add]; exact Submodule.add_mem _ a c
    | smul r u _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    | mem v e =>
      obtain ⟨y,hy,rfl⟩ := e
      let z := fun i => if i ∈ A then x i else y i
      have za : ∀ i ∈ A, z i = x i := fun _ h => if_pos h
      have zb : ∀ i ∈ B, z i = y i :=
        fun _ h => if_neg (fun h' => disjoint_left.mp dis h' h)
      apply Submodule.subset_span
      refine ⟨z,?_,?_⟩
      · rw [sum_union dis, sum_congr rfl (fun i hi => congrArg b (za i hi)),
          sum_congr rfl (fun i hi => congrArg b (zb i hi))]
        exact Nat.add_le_add hx hy
      · rw [prod_union dis]
        congr 1
        · exact prod_congr rfl fun i hi => congrArg _ (za i hi).symm
        · exact prod_congr rfl fun i hi => congrArg _ (zb i hi).symm

lemma sheet_prod (b : X → ℕ) (u : ℕ → U R X) (w : ℕ → ℕ)
    (sep : (J : Set ℕ).PairwiseDisjoint block)
    (hw : ∀ i ∈ J, u i ∈ sheet R X (block i) b (w i)) :
    ∏ i ∈ J, u i ∈ sheet R X (merge J) b (∑ i ∈ J, w i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [prod_empty,show merge ∅ = ∅ by simp [merge],sum_empty]
    exact Submodule.subset_span ⟨fun _ => 0,by simp,by simp⟩
  | @insert i J hi ih =>
    have d : Disjoint (block i) (merge J) := by
      apply disjoint_left.mpr
      intro k a c
      obtain ⟨j,hj,hk⟩ := mem_biUnion.mp c
      have ne : i ≠ j := fun e => hi (e ▸ hj)
      exact disjoint_left.mp (sep (mem_insert_self ..) (mem_insert_of_mem hj) ne) a hk
    have sj : (J : Set ℕ).PairwiseDisjoint block :=
      fun _ a _ c e => sep (mem_insert_of_mem a) (mem_insert_of_mem c) e
    rw [prod_insert hi,sum_insert hi,show merge (insert i J) = block i ∪ merge J by
      simp [merge]]
    exact sheet_mul b d (hw _ (mem_insert_self ..))
      (ih sj (fun j hj => hw j (mem_insert_of_mem hj)))

def plug (f : X →ₗ[R] Pos R Y) := subst R X (fun i => (ev R Y (block i)).comp f)

lemma plug_on (f : X →ₗ[R] Pos R Y) (i : ℕ) (x : X) :
    plug f (gen R X i x) = (f x).val (block i) := on_gen _ _ _

lemma shifted (f : X →ₗ[R] Pos R Y) (b : Y → ℕ) (c : X → ℕ)
    (cost : ∀ x A, (f x).val A ∈ sheet R Y A b (c x))
    {u : U R X} (hu : u ∈ sheet R X J c n)
    (hj : J ∈ parts A) : plug f u ∈ sheet R Y A b n := by
  unfold sheet at hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r u _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
  | mem u h =>
    obtain ⟨x,hx,rfl⟩ := h
    rw [map_prod,← merged hj]
    exact sheet_mono b hx (sheet_prod b _ _ (separate hj)
      (fun i _ => by rw [plug_on];exact cost _ _))

lemma bounded (f : X →ₗ[R] Pos R Y) (v : Pos R X) (b : Y → ℕ) :
    ∃ n, ∀ A, bell f v A ∈ sheet R Y A b n := by
  choose c cost using fun x => (f x).property.2.2 b
  obtain ⟨n,h⟩ := v.property.2.2 c
  exact ⟨n,fun A => Submodule.sum_mem _ fun J hj => shifted f b c cost (h J) hj⟩

end
end Tensors503

/-! ## The squarefree component really is a tensor power -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

open PiTensorProduct
variable (R : Type) [CommRing R] (X : Type) [AddCommGroup X] [Module R X] (A : Labels)

def toSheet : PiTensorProduct R (fun _ : A => X) →ₗ[R] U R X :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R A (U R X)).compLinearMap
    (fun i => gen R X i.val))

lemma toSheet_pure (v : A → X) : toSheet R X A (PiTensorProduct.tprod R v) =
    ∏ i : A, gen R X i.val (v i) := by
  rw [toSheet,PiTensorProduct.lift.tprod]
  rfl

lemma toSheet_range :
    LinearMap.range (toSheet R X A) = sheet R X A (fun _ => 0) 0 := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    induction u using PiTensorProduct.induction_on with
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul_tprod r v =>
      rw [map_smul,toSheet_pure]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      let z := fun i => if h : i ∈ A then v ⟨i,h⟩ else 0
      refine ⟨z,by simp,?_⟩
      rw [← prod_attach A (fun i => gen R X i (z i))]
      exact prod_congr rfl fun i _ => by simp [z,i.property]
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,-,rfl⟩
    refine ⟨PiTensorProduct.tprod R (fun i : A => v i.val),?_⟩
    rw [toSheet_pure]
    exact prod_attach A (fun i => gen R X i (v i))

lemma tensor_inj : Function.Injective (toSheet R X A) := by
  let : Module Rᵐᵒᵖ X := Module.compHom X (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R X := ⟨fun _ _ => rfl⟩
  let D := fun _ : A => TrivSqZeroExt R X
  let e := fun i : ℕ => if h : i ∈ A then
      (PiTensorProduct.singleAlgHom (R := R) (A := D) (⟨i,h⟩ : A)).toLinearMap.comp
        (TrivSqZeroExt.inrHom R X)
    else 0
  let g := (PiTensorProduct.map (fun _ : A => TrivSqZeroExt.sndHom R X)).comp
    (subst R X e).toLinearMap
  have h : ∀ v : A → X, g (toSheet R X A (PiTensorProduct.tprod R v)) =
      PiTensorProduct.tprod R v := by
    intro v
    rw [toSheet_pure]
    unfold g
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_prod]
    have eu : ∀ i : A, subst R X e (gen R X i.val (v i)) =
        PiTensorProduct.tprodMonoidHom R
          (MonoidHom.mulSingle D i (TrivSqZeroExt.inr (v i))) := by
      intro i
      rw [on_gen]
      dsimp only [e]
      rw [dif_pos i.property]
      rfl
    simp only [eu, ← map_prod]
    rw [PiTensorProduct.tprodMonoidHom_apply,PiTensorProduct.map_tprod]
    congr 1
    funext i
    rw [Finset.prod_apply]
    rw [prod_eq_single i]
    · simp
    · intro j _ ne
      change (Pi.mulSingle j (TrivSqZeroExt.inr (v j)) : ∀ i, D i) i = 1
      rw [Pi.mulSingle_eq_of_ne ne.symm]
    · simp
  have inv : Function.LeftInverse g (toSheet R X A) := by
    intro u
    induction u using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | smul_tprod r v => rw [map_smul,map_smul,h]
  exact inv.injective

end
end Tensors503

/-! ## The weighted support condition is precisely bounded degree -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

lemma enumerate_labels (A : Labels) :
    ∃ h : ℕ → ℕ, Set.InjOn h (range A.card) ∧ (range A.card).image h = A := by
  let h (i : ℕ) := if e : i < A.card then A.orderEmbOfFin rfl ⟨i,e⟩ else 0
  have inj : Set.InjOn h (range A.card) := by
    intro i hi j hj e
    unfold h at e
    rw [dif_pos (mem_range.mp hi),dif_pos (mem_range.mp hj)] at e
    exact congrArg Fin.val ((A.orderEmbOfFin rfl).injective e)
  refine ⟨h,inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    unfold h
    rw [dif_pos (mem_range.mp hj)]
    exact orderEmbOfFin_mem ..
  · rw [card_image_of_injOn inj,card_range]

lemma cost_of_sheet {A : Labels} {u : U R X}
    (h : u ∈ sheet R X A (fun _ => 0) 0) (b : X → ℕ) :
    ∃ n, u ∈ sheet R X A b n := by
  unfold sheet at h
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | mem u h =>
    obtain ⟨x,-,e⟩ := h
    exact ⟨_, Submodule.subset_span ⟨x,le_rfl,e⟩⟩
  | add u v _ _ hu hv =>
    obtain ⟨m,a⟩ := hu
    obtain ⟨n,c⟩ := hv
    exact ⟨m+n,Submodule.add_mem _ (sheet_mono b (Nat.le_add_right _ _) a)
      (sheet_mono b (Nat.le_add_left _ _) c)⟩
  | smul r u _ h =>
    obtain ⟨m,a⟩ := h
    exact ⟨m,Submodule.smul_mem _ _ a⟩

lemma relab_sheet {A : Labels} {u : U R X} {b : X → ℕ} {n : ℕ}
    (e : u ∈ sheet R X A b n) {h : ℕ → ℕ} (inj : Set.InjOn h A) :
    relab R X h u ∈ sheet R X (A.image h) b n := by
  unfold sheet at e
  induction e using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul r u _ hu => rw [map_smul];exact Submodule.smul_mem _ _ hu
  | mem u e =>
    obtain ⟨x,a,rfl⟩ := e
    let z := x ∘ Function.invFunOn h A
    have t : ∀ i ∈ A, z (h i) = x i :=
      fun _ hi => congrArg x (inj.leftInvOn_invFunOn hi)
    refine Submodule.subset_span ⟨z,?_,?_⟩
    · rw [sum_image inj, sum_congr rfl (fun i hi => congrArg b (t i hi))]
      exact a
    · rw [map_prod,prod_image inj]
      exact prod_congr rfl fun i hi => by rw [renamed,t i hi]

lemma cost_equiv (v : Labels → U R X) :
    v ∈ series R X ↔ v ∅ = 0 ∧
    (∀ A : Labels, ∀ h : ℕ → ℕ, Set.InjOn h A → relab R X h (v A) = v (A.image h)) ∧
    (∀ A, v A ∈ sheet R X A (fun _ => 0) 0) ∧
    ∃ n, ∀ A : Labels, n < A.card → v A = 0 := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,get (⟨v,h⟩ : Pos R X),?_⟩
    obtain ⟨n,hn⟩ := h.2.2 (fun _ => 1)
    refine ⟨n,fun A ha => ?_⟩
    have z : sheet R X A (fun _ => 1) n ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,-⟩
      exact (ha.not_ge (by simpa using hx)).elim
    exact (Submodule.mem_bot R).mp (z (hn A))
  · rintro ⟨e,h,t,n,hn⟩
    refine ⟨e,h,fun b => ?_⟩
    choose c hc using fun k => cost_of_sheet (t (range k)) b
    refine ⟨∑ k ∈ range (n+1), c k, fun A => ?_⟩
    by_cases ha : n < A.card
    · rw [hn A ha]
      exact Submodule.zero_mem _
    obtain ⟨g,inj,eq⟩ := enumerate_labels A
    have hy := relab_sheet (hc A.card) inj
    rw [h _ _ inj,eq] at hy
    exact sheet_mono b (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_range.mpr
      (Nat.lt_succ_of_le (le_of_not_gt ha)))) hy

end
end Tensors503

/-! ## Equivariant partition substitution -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

lemma relab_bell (f : X →ₗ[R] Pos R Y) (v : Pos R X) (A : Labels)
    (h : ℕ → ℕ) (inj : Set.InjOn h A) :
    relab R Y h (bell f v A) = bell f v (A.image h) := by
  change relab R Y h (∑ J ∈ parts A, plug f (v.val J)) =
    ∑ J ∈ parts (A.image h), plug f (v.val J)
  rw [map_sum,← travel_sum inj (fun J => plug f (v.val J))]
  refine sum_congr rfl fun J hj => ?_
  rw [← v.property.2.1 J (along h) (along_inj inj hj)]
  refine equal_at v ((relab R Y h).comp (plug f)) ((plug f).comp (relab R X (along h))) ?_
  intro i hi x
  rw [AlgHom.comp_apply,AlgHom.comp_apply,plug_on,renamed,plug_on,along_block]
  exact (f x).property.2.1 _ _ (inj.mono (owner hj hi))

lemma bell_ok (f : X →ₗ[R] Pos R Y) (v : Pos R X) : bell f v ∈ series R Y := by
  refine ⟨?_,relab_bell f v,bounded f v⟩
  apply sum_eq_zero
  intro J hj
  have hz : J = ∅ := by
    by_contra e
    exact ((partition_iff hj).mp (nonempty_iff_ne_empty.mpr e)).ne_empty rfl
  rw [hz,v.property.1,map_zero]

def liftB (f : X →ₗ[R] Pos R Y) : Pos R X →ₗ[R] Pos R Y where
  toFun v := ⟨bell f v,bell_ok f v⟩
  map_add' u v := by
    apply Subtype.ext
    funext A
    change bell f (u+v) A = bell f u A + bell f v A
    simp [bell,sum_add_distrib]
  map_smul' a v := by
    apply Subtype.ext
    funext A
    change bell f (a • v) A = a • bell f v A
    simp [bell,smul_sum]

lemma lift_val (f : X →ₗ[R] Pos R Y) (v : Pos R X) (A : Labels) :
    (liftB f v).val A = ∑ J ∈ parts A, plug f (v.val J) := rfl

lemma first_lift (f : X →ₗ[R] Pos R Y) (v : Pos R X) :
    linearPart R Y (liftB f v) = linearPart R Y (f (linearPart R X v)) := by
  change readLinear R Y ((liftB f v).val {0}) = readLinear R Y ((f _).val {0})
  rw [lift_val,sum_eq_single {tick 0}]
  · rw [singleton_val,plug_on,tick_block]
  · intro J h ne
    exact (ne (singleton_eq h)).elim
  · intro h
    exact (h (one_block (singleton_nonempty _))).elim

end
end Tensors503

/-! ## Pure divided powers and the degree-one unit -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

lemma pure_mem (n : ℕ) (hn : 0 < n) (x : X) :
    pureWord (R := R) n x ∈ series R X := by
  refine ⟨by simp [pureWord,Ne.symm hn.ne'],?_,?_⟩
  · intro A h inj
    by_cases e : A.card = n
    · simp only [pureWord,card_image_of_injOn inj,e,if_true,map_prod,prod_image inj,renamed]
    · simp [pureWord,card_image_of_injOn inj,e]
  · intro b
    refine ⟨n * b x, fun A => ?_⟩
    unfold pureWord
    split
    next e => exact Submodule.subset_span ⟨fun _ => x,by simp [sum_const,e],rfl⟩
    next => exact Submodule.zero_mem _

def power (R : Type) [CommRing R] {X : Type} [AddCommGroup X] [Module R X] (n : ℕ) (hn : 0 < n) (x : X) : Pos R X :=
  ⟨pureWord n x,pure_mem _ hn _⟩

lemma annihilate (n : ℕ) (hn : 0 < n) (x : X) (r : R) (h : r • x = 0) :
    r • power R n hn x = 0 := by
  apply Subtype.ext
  funext A
  change r • pureWord n x A = (0 : U R X)
  unfold pureWord
  split
  next e =>
    obtain ⟨i,hi⟩ := card_pos.mp (e.symm ▸ hn)
    rw [← prod_erase_mul _ _ hi,← mul_smul_comm,← map_smul,h,map_zero,mul_zero]
  next => rw [smul_zero]

def one (R : Type) [CommRing R] (X : Type) [AddCommGroup X] [Module R X] : X →ₗ[R] Pos R X where
  toFun := power R 1 (by decide)
  map_add' x y := by
    apply Subtype.ext
    funext A
    change pureWord 1 (x+y) A = pureWord 1 x A + pureWord (R := R) 1 y A
    by_cases h : A.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp [pureWord]
    · simp [pureWord,h]
  map_smul' a x := by
    apply Subtype.ext
    funext A
    change pureWord (R := R) 1 (a • x) A = a • pureWord (R := R) 1 x A
    by_cases h : A.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp [pureWord]
    · simp [pureWord,h]

lemma one_val (x : X) (A : Labels) :
    (one R X x).val A = if A.card = 1 then ∏ i ∈ A, gen R X i x else 0 := rfl

lemma one_at (x : X) (i : ℕ) : (one R X x).val {i} = gen R X i x := by simp [one_val]

lemma first_one (x : X) : linearPart R X (one R X x) = x := by
  change readLinear R X ((one R X x).val {0}) = _
  rw [one_at,at_gen]

lemma one_lift (f : X →ₗ[R] Pos R Y) (x : X) : liftB f (one R X x) = f x := by
  apply Subtype.ext
  funext A
  by_cases hn : A.Nonempty
  · rw [lift_val,sum_eq_single {code A}]
    · rw [one_at,plug_on,decode hn]
    · intro J hj ne
      have nc : J.card ≠ 1 := by
        intro e
        obtain ⟨i,rfl⟩ := card_eq_one.mp e
        have h : block i = A := by simpa [merge] using merged hj
        exact ne (by rw [← h,encode])
      rw [one_val,if_neg nc,map_zero]
    · exact fun h => (h (one_block hn)).elim
  · have h : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [h,(liftB f _).property.1,(f x).property.1]

end
end Tensors503

/-! ## The given functor is recovered on linear substitutions -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

lemma nonsingle {A J : Labels} (hj : J ∈ parts A) (ne : J ≠ A.image tick) :
    ∃ i ∈ J, (block i).card ≠ 1 := by
  by_contra! e
  apply ne
  ext i
  constructor
  · intro hi
    obtain ⟨j,h⟩ := card_eq_one.mp (e i hi)
    have e : tick j = i := by apply inj_block; rw [tick_block,h]
    exact mem_image.mpr ⟨j,owner hj hi (by simp [h]),e⟩
  · intro hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,hk'⟩ := covers hj hk
    obtain ⟨l,h'⟩ := card_eq_one.mp (e j hj)
    rw [h',mem_singleton] at hk'
    have e : tick k = j := by apply inj_block; rw [tick_block,h',hk']
    exact e.symm ▸ hj

lemma map_val (f : X →ₗ[R] Y) (v : Pos R X) (A : Labels) :
    (liftB ((one R Y).comp f) v).val A =
      subst R X (fun i => (gen R Y i).comp f) (v.val A) := by
  rw [lift_val,sum_eq_single (A.image tick)]
  · rw [← v.property.2.1 A tick tick_inj.injOn]
    refine equal_at v ((plug ((one R Y).comp f)).comp (relab R X tick)) _ ?_
    intro i _ x
    rw [AlgHom.comp_apply,renamed,plug_on,LinearMap.comp_apply,tick_block,one_at,on_gen]
    rfl
  · intro J hj ne
    obtain ⟨i,hi,e⟩ := nonsingle hj ne
    refine test v J (plug ((one R Y).comp f)).toLinearMap 0 ?_
    intro x
    rw [LinearMap.zero_apply,AlgHom.toLinearMap_apply,map_prod]
    exact prod_eq_zero hi (by rw [plug_on,LinearMap.comp_apply,one_val,if_neg e])
  · exact fun h => (h (discrete A)).elim

lemma lift_one (v : Pos R X) : liftB (one R X) v = v := by
  apply Subtype.ext
  funext A
  have h : (one R X).comp (LinearMap.id : X →ₗ[R] X) = one R X := rfl
  rw [← h,map_val]
  refine equal_at v _ (AlgHom.id R (U R X)) ?_
  intro i _ x
  rw [on_gen]
  rfl

end
end Tensors503

/-! ## Associativity by the two factorizations of a tower -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

variable (f : X →ₗ[R] Pos R Y) (g : Y →ₗ[R] Pos R Z)

def branch (J : Labels) : X →ₗ[R] U R Z :=
  (plug g).toLinearMap.comp ((ev R Y J).comp f)

def tree {L : Labels} (p : Selection L) : U R X →ₐ[R] U R Z :=
  subst R X (fun i => branch f g (atBlock p i))

lemma branch_at {L : Labels} (p : Selection L) (i : ℕ) (x : X) :
    tree f g p (gen R X i x) = plug g ((f x).val (atBlock p i)) := on_gen _ _ _

lemma distribute (v : Pos R X) (L : Labels) :
    plug ((liftB g).comp f) (v.val L) =
      ∑ p ∈ choices L, tree f g p (v.val L) := by
  let s : U R X →ₗ[R] U R Z := ∑ p ∈ choices L, (tree f g p).toLinearMap
  have h : ∀ u, s u = ∑ p ∈ choices L, tree f g p u := by
    intro u
    unfold s
    rw [LinearMap.sum_apply]
    rfl
  rw [← h]
  refine test v L (plug ((liftB g).comp f)).toLinearMap s ?_
  intro x
  rw [h,AlgHom.toLinearMap_apply,map_prod]
  simp only [plug_on,LinearMap.comp_apply,lift_val]
  rw [prod_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_prod,← prod_attach L (fun i => tree f g p (gen R X i (x i)))]
  exact prod_congr rfl fun i _ => by rw [branch_at,atBlock,dif_pos i.property]

lemma flatten (v : Pos R X) {A L : Labels} (hl : L ∈ parts A)
    {p : Selection L} (hp : p ∈ choices L) :
    plug g (plug f (v.val (nested p))) = tree f g p (v.val L) := by
  have h := v.property.2.1 _ flat (flat_inj (nest_ok hl hp))
  rw [outer hp] at h
  rw [← h]
  refine equal_at v ((plug g).comp (plug f)) ((tree f g p).comp (relab R X flat)) ?_
  intro i hi x
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [AlgHom.comp_apply, AlgHom.comp_apply, renamed, branch_at,plug_on,
    flat_named hp hj,named_block hp hj]

lemma associative (v : Pos R X) :
    liftB g (liftB f v) = liftB ((liftB g).comp f) v := by
  apply Subtype.ext
  funext A
  rw [lift_val,lift_val]
  simp only [lift_val,map_sum]
  rw [← tower_sum A (fun K => plug g (plug f (v.val K))),grouping]
  refine sum_congr rfl fun L hl => ?_
  rw [distribute]
  exact sum_congr rfl fun p hp => flatten f g v hl hp

end
end Tensors503

/-! ## The full monad including degree zero -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

def K (R : Type) [CommRing R] : Positive R where
  one := one R _
  bind := liftB
  letter := fun _ => rfl
  formula := fun _ _ => rfl

def posMap (f : X →ₗ[R] T R Y) : X →ₗ[R] Pos R Y :=
  (LinearMap.snd R R _).comp f

lemma ext_def (f : X →ₗ[R] T R Y) (r : R) (v : Pos R X) :
    extend (K R) f (r,v) =
      (r + (f (linearPart R X v)).1,liftB (posMap f) v) := rfl

lemma unit_left (f : X →ₗ[R] T R Y) (x : X) :
    extend (K R) f (point (K R) x) = f x := by
  change extend (K R) f (0,one R X x) = f x
  rw [ext_def,first_one,zero_add,one_lift]
  rfl

lemma unit_right (v : T R X) : extend (K R) (point (K R)) v = v := by
  obtain ⟨r,v⟩ := v
  change (r + 0,liftB (one R X) v) = _
  rw [add_zero,lift_one]

lemma triple (f : X →ₗ[R] T R Y) (g : Y →ₗ[R] T R Z) (v : T R X) :
    extend (K R) g (extend (K R) f v) =
      extend (K R) ((extend (K R) g).comp f) v := by
  obtain ⟨r,v⟩ := v
  rw [ext_def,ext_def,ext_def,associative,first_lift,add_assoc]
  rfl

lemma given (f : X →ₗ[R] Y) (v : T R X) :
    let w := extend (K R) ((point (K R)).comp f) v
    w.1 = v.1 ∧ ∀ A, w.2.val A =
      subst R X (fun i => (gen R Y i).comp f) (v.2.val A) :=
  ⟨add_zero _,map_val f _⟩

end
end Tensors503

/-! ## Algebras, their distinguished point, and restriction to ordinary operations -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

variable (a : T R X →ₗ[R] X)

def evalPos := a.comp (LinearMap.inr R R (Pos R X))

def constPart := a.comp (LinearMap.inl R R (Pos R X))

lemma on_pair (r : R) (v : Pos R X) :
    a (r,v) = evalPos a v + constPart a r := by
  change _ = a (0,v) + a (r,0)
  rw [← map_add]
  simp

lemma split_map (f : Y →ₗ[R] T R X) :
    a.comp f = (evalPos a).comp (posMap f) + (constPart a).comp ((LinearMap.fst R R _).comp f) := by
  ext y
  exact on_pair a (f y).1 (f y).2

lemma necessary (ha : EM (K R) a) : tensorLaws (K R) a := by
  have hu : ∀ x, evalPos a (one R X x) = x := ha.1
  refine ⟨hu,?_,?_⟩
  · intro Y _ _ f v
    have e := ha.2 ((LinearMap.inr R R (Pos R X)).comp f) (0,v)
    change a (0+0,liftB f v) = a (0+0,liftB ((one R X).comp ((evalPos a).comp f)) v) at e
    rw [add_zero] at e
    exact e
  · intro Y _ _ g s v
    let f := s.prod ((one R X).comp g)
    have e := ha.2 f (0,v)
    change a (0+s (linearPart R Y v),liftB ((one R X).comp g) v) =
      a (0+0,liftB ((one R X).comp (a.comp f)) v) at e
    have ef : a.comp f = g + (constPart a).comp s := by
      rw [split_map]
      have e' : (evalPos a).comp (posMap f) = g := LinearMap.ext fun y => hu _
      rw [e']
      rfl
    rw [ef,zero_add,zero_add,on_pair] at e
    exact e.symm

lemma sufficient (ha : tensorLaws (K R) a) : EM (K R) a := by
  refine ⟨ha.1,?_⟩
  intro Y _ _ f v
  obtain ⟨r,v⟩ := v
  let u := (LinearMap.fst R R (Pos R X)).comp f
  change a (r+u (linearPart R Y v),liftB (posMap f) v) =
    a (r+0,liftB ((one R X).comp (a.comp f)) v)
  rw [add_zero,on_pair,on_pair,split_map,map_add]
  have h : evalPos a (liftB (posMap f) v) =
      evalPos a (liftB ((one R X).comp ((evalPos a).comp (posMap f))) v) :=
    ha.2.1 _ _
  have t : evalPos a (liftB ((one R X).comp
      ((evalPos a).comp (posMap f) + (constPart a).comp ((LinearMap.fst R R _).comp f))) v) =
      evalPos a (liftB ((one R X).comp ((evalPos a).comp (posMap f))) v) +
      constPart a (u (linearPart R Y v)) := ha.2.2 _ _ _
  rw [t,h]
  abel

lemma restrict (ha : EM (K R) a) : ordinary (K R) a := by
  have h := necessary a ha
  constructor
  · intro F _ _ _ _ g x
    change evalPos a (liftB ((one R X).comp g) (one R F x)) = _
    rw [one_lift]
    exact h.1 (g x)
  · intro F B _ _ _ _ _ _ _ _ g f v
    change evalPos a (liftB ((one R X).comp g) (liftB f v)) = _
    rw [associative]
    exact h.2.1 _ _

lemma torsion (n : ℕ) (hn : 0 < n) (x : X) :
    ∃ v : Pos R X, v.val = pureWord n x ∧ ∀ r : R, r • x = 0 → r • a (0,v) = 0 := by
  refine ⟨power R n hn x,rfl,?_⟩
  intro r h
  rw [← map_smul,Prod.smul_mk,smul_zero,annihilate _ _ _ _ h]
  exact map_zero a

end
end Tensors503

/-! ## Finite free test coverage and independence of block names -/

namespace Tensors503
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

lemma names (f : X →ₗ[R] Pos R Y) (v : Pos R X) (J : Labels) (h : ℕ → ℕ) (b : ℕ → Labels)
    (inj : Set.InjOn h J) (eq : ∀ i ∈ J, b (h i) = block i) :
    subst R X (fun i => (ev R Y (b i)).comp f) (v.val (J.image h)) = plug f (v.val J) := by
  rw [← v.property.2.1 J h inj]
  refine equal_at v ((subst R X (fun i => (ev R Y (b i)).comp f)).comp (relab R X h))
    (plug f) ?_
  intro i hi x
  rw [AlgHom.comp_apply,renamed,on_gen,eq i hi]
  exact (plug_on f i x).symm

lemma followed (g : Y →ₗ[R] Pos R Z) (f : X →ₗ[R] Y) :
    (liftB g).comp ((one R Y).comp f) = g.comp f :=
  LinearMap.ext fun x => one_lift g (f x)

variable (a : T R X →ₗ[R] X)

lemma compare (hc : covered (K R) X) (hz : ∀ r, a (r,0) = 0)
    (h : ordinary (K R) a) : EM (K R) a := by
  have test_all : ∀ z : Pos R (Pos R X),
      evalPos a (liftB LinearMap.id z) = evalPos a (liftB ((one R X).comp (evalPos a)) z) := by
    intro z
    obtain ⟨m,n,g,f,v,rfl⟩ := hc z
    change evalPos a (liftB LinearMap.id (liftB ((one R _).comp
      ((liftB ((one R _).comp g)).comp f)) v)) =
      evalPos a (liftB ((one R X).comp (evalPos a)) (liftB ((one R _).comp
        ((liftB ((one R _).comp g)).comp f)) v))
    rw [associative,associative,followed,followed]
    have eq := h.2 g f v
    change evalPos a (liftB ((one R _).comp g) (liftB f v)) = _ at eq
    rw [associative] at eq
    exact eq
  apply sufficient
  refine ⟨?_,?_,?_⟩
  · intro x
    let g := LinearMap.toSpanSingleton R X x
    have e := h.1 g 1
    change evalPos a (liftB ((one R X).comp g) (one R R 1)) = g 1 at e
    rw [one_lift,LinearMap.comp_apply] at e
    change evalPos a (one R X x) = x
    simpa [g] using e
  · intro Y _ _ f v
    have e := test_all (liftB ((one R _).comp f) v)
    rw [associative,associative,followed,followed] at e
    exact e
  · intro Y _ _ g s v
    have ec : constPart a = 0 := LinearMap.ext hz
    change evalPos a (liftB ((one R X).comp (g + (constPart a).comp s)) v) =
      evalPos a (liftB ((one R X).comp g) v) + constPart a (s (linearPart R Y v))
    simp [ec]

end
end Tensors503

open OMA.S_mo_503576 Tensors503

theorem OMA.solution : type_of% @OMA.S_mo_503576.main := by
  intro R _
  refine ⟨?_,?_,?_,K R,?_,?_,?_,?_,?_⟩
  · intro X _ _ A
    exact ⟨_,tensor_inj R X A,toSheet_range R X A,toSheet_pure R X A⟩
  · intro X _ _
    exact cost_equiv
  · intro X Y _ _ _ _
    exact names
  · intro X Y _ _ _ _
    exact unit_left
  · intro X _ _
    exact unit_right
  · intro X Y Z _ _ _ _ _ _
    exact triple
  · intro X Y _ _ _ _
    exact given
  intro X _ _ a
  exact ⟨⟨necessary a,sufficient a⟩,restrict a,Tensors503.compare a,torsion a⟩
