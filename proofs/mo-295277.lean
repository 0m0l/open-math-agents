import OMAStatements.S_mo_295277

namespace ProfiniteKernels

open OMA.S_mo_295277 Set Function
open scoped Classical

section Counting
variable {d : ℕ} {E Q : Type} [Group E] [Group Q] [Fintype E]

def spanTuple (x : Fin d → E) := Subgroup.closure (Set.range x)

omit [Fintype E] in
lemma spanLe (x : Fin d → E) (H : Subgroup E) : spanTuple x ≤ H ↔ ∀ i, x i ∈ H := by
  simp [spanTuple,Subgroup.closure_le,Set.range_subset_iff]

noncomputable def lifts (p : E →* Q) (y : Fin d → Q) : Finset (Fin d → E) :=
  Finset.univ.filter fun x ↦ ∀ i, p (x i)=y i

lemma liftsMem (p : E →* Q) (y : Fin d → Q) (x : Fin d → E) :
    x ∈ lifts p y ↔ ∀ i, p (x i)=y i := by simp [lifts]

lemma mapTop (p : E →* Q) {H : Subgroup E} {y : Fin d → Q} (hy : spanTuple y=⊤)
    {x : Fin d → E} (hx : x ∈ lifts p y) (hH : spanTuple x≤H) : H.map p=⊤ := by
  apply top_unique
  rw [← hy,spanLe]
  intro i
  exact ⟨x i,(spanLe ..).mp hH i,(liftsMem ..).mp hx i⟩

lemma lowerCount (p : E →* Q) (y z : Fin d → Q) (hy : spanTuple y=⊤) (hz : spanTuple z=⊤)
    (H : Subgroup E) :
    ((lifts p y).filter fun x ↦ spanTuple x ≤ H).card =
    ((lifts p z).filter fun x ↦ spanTuple x ≤ H).card := by
  classical
  by_cases hh : H.map p=⊤
  · have ex (i : Fin d) : ∃ w ∈ H, p w=z i*(y i)⁻¹ := by
      have : z i*(y i)⁻¹ ∈ H.map p := hh ▸ Subgroup.mem_top _
      exact this
    choose w hw wh using ex
    apply Finset.card_equiv (Equiv.mulLeft w)
    intro x
    simp only [Finset.mem_filter,liftsMem,spanLe,Equiv.coe_mulLeft,Pi.mul_apply,map_mul,wh]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨fun i ↦ by simp [a i], fun i ↦ H.mul_mem (hw i) (b i)⟩
    · rintro ⟨a,b⟩
      refine ⟨fun i ↦ ?_, fun i ↦ (H.mul_mem_cancel_left (hw i)).mp (b i)⟩
      have ht := a i
      have he : z i * (y i)⁻¹ * p (x i) = z i * (y i)⁻¹ * y i := by simpa [mul_assoc] using ht
      exact mul_left_cancel he
  · have emp (v : Fin d → Q) (hv : spanTuple v=⊤) :
        (lifts p v).filter (fun x ↦ spanTuple x ≤ H) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hl,hs⟩ := Finset.mem_filter.mp hx
      exact hh (mapTop p hv hl hs)
    rw [emp y hy,emp z hz]

noncomputable def count (p : E →* Q) (y : Fin d → Q) (H : Subgroup E) :=
  ((lifts p y).filter fun x ↦ spanTuple x=H).card

lemma equalCount (p : E →* Q) (y z : Fin d → Q) (hy : spanTuple y=⊤) (hz : spanTuple z=⊤)
    (H : Subgroup E) : count p y H = count p z H := by
  classical
  haveI := Fintype.ofFinite (Subgroup E)
  have allsum (v : Fin d → Q) (J : Subgroup E) :
      (∑ H ∈ Finset.univ.filter (·≤J), count p v H) =
        ((lifts p v).filter fun x ↦ spanTuple x ≤ J).card := by
    simpa only [count,Finset.mem_filter,Finset.mem_univ,true_and] using
      Finset.sum_card_fiberwise_eq_card_filter (lifts p v) (Finset.univ.filter (·≤J)) spanTuple
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    have h := (allsum y H).trans ((lowerCount p y z hy hz H).trans (allsum z H).symm)
    let t := Finset.univ.filter (fun J : Subgroup E ↦ J < H)
    have he : Finset.univ.filter (·≤H) = insert H t := by ext A; simp [t,le_iff_eq_or_lt]
    have hn : H ∉ t := by simp [t]
    have eq : ∑ J ∈ t, count p y J = ∑ J ∈ t, count p z J := by
      apply Finset.sum_congr rfl; intro J hJ; exact ih J (Finset.mem_filter.mp hJ).2
    rw [he,Finset.sum_insert hn,Finset.sum_insert hn,eq] at h
    omega

lemma gaschutz (p : E →* Q) (hp : Surjective p) (x : Fin d → E) (hx : spanTuple x=⊤)
    (z : Fin d → Q) (hz : spanTuple z=⊤) :
    ∃ t : Fin d → E, spanTuple t=⊤ ∧ ∀ i, p (t i)=z i := by
  classical
  let y (i : Fin d) := p (x i)
  have hy : spanTuple y=⊤ := by
    unfold spanTuple y
    rw [show Set.range (fun i ↦ p (x i)) = p '' Set.range x from (Set.range_comp p x),
      ← MonoidHom.map_closure,show Subgroup.closure (Set.range x)=⊤ from hx,Subgroup.map_top_of_surjective _ hp]
  have pos : 0<count p y ⊤ := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr
    ⟨(liftsMem ..).mpr fun _ ↦ rfl,hx⟩⟩
  rw [equalCount p y z hy hz] at pos
  obtain ⟨t,ht⟩ := Finset.card_pos.mp pos
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ht
  exact ⟨t,h2,(liftsMem ..).mp h1⟩

end Counting

open CategoryTheory ProfiniteGrp
variable {d : ℕ}
abbrev Idx (d : ℕ) := FiniteIndexNormalSubgroup (F d)
abbrev A {d : ℕ} (N : Idx d) := (ProfiniteCompletion.diagram (GrpCat.of (F d))).obj N

instance (N : Idx d) : DiscreteTopology (A N) := ⟨rfl⟩
instance (N : Idx d) : Finite (A N) := inferInstanceAs (Finite (F d ⧸ N.toSubgroup))

def quot (N : Idx d) : F d →* A N := QuotientGroup.mk' N.toSubgroup
lemma quotOnto (N : Idx d) : Surjective (quot N) := QuotientGroup.mk'_surjective _

noncomputable def proj (N : Idx d) : P d →ₜ* A N :=
  ((ProfiniteGrp.limitCone (ProfiniteCompletion.diagram (GrpCat.of (F d)))).π.app N).hom

lemma proj_unit (N : Idx d) (x : F d) : proj N (unitMap d x) = quot N x := rfl

def lower {M N : Idx d} (h : M ≤ N) : A M →* A N :=
  QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id _) h

lemma compat {M N : Idx d} (h : M ≤ N) (x : P d) :
    lower h (proj M x) = proj N x := x.property h.hom

lemma lower_quot {M N : Idx d} (h : M ≤ N) (x : F d) :
    lower h (quot M x) = quot N x := rfl

lemma lowerOnto {M N : Idx d} (h : M ≤ N) : Surjective (lower h) := by
  intro y
  obtain ⟨x,rfl⟩ := quotOnto N y
  exact ⟨quot M x,rfl⟩

lemma proj_ext {x y : P d} (h : ∀ N : Idx d, proj N x = proj N y) : x=y :=
  Subtype.ext (funext h)

lemma denseUnit : DenseRange (unitMap d) := ProfiniteCompletion.denseRange (GrpCat.of (F d))

lemma gen_comp {B : Type} [Group B] (f : F d →* B) (hf : Surjective f) :
    spanTuple (fun i ↦ f (FreeGroup.of i)) = ⊤ := by
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mp
  have he : FreeGroup.lift (fun i ↦ f (FreeGroup.of i)) = f :=
    FreeGroup.ext_hom _ _ (fun i ↦ by simp)
  rwa [he]

lemma gen_map {B C : Type} [Group B] [Group C] (f : B →* C) (hf : Surjective f)
    {t : Fin d → B} (ht : spanTuple t=⊤) : spanTuple (fun i ↦ f (t i))=⊤ := by
  change Subgroup.closure (range (f ∘ t))=⊤
  rw [range_comp,← MonoidHom.map_closure,show Subgroup.closure (range t)=⊤ from ht,
    Subgroup.map_top_of_surjective _ hf]

noncomputable def endo (t : Fin d → P d) : P d →ₜ* P d :=
  (ProfiniteCompletion.lift (P := P d) (GrpCat.ofHom (FreeGroup.lift t))).hom

lemma endo_unit (t : Fin d → P d) (x : F d) :
    endo t (unitMap d x) = FreeGroup.lift t x :=
  ConcreteCategory.congr_hom (ProfiniteCompletion.lift_eta (P := P d)
    (GrpCat.ofHom (FreeGroup.lift t))) x

lemma genProj (t : Fin d → P d) (N : Idx d)
    (ht : spanTuple (fun i ↦ proj N (t i))=⊤) :
    Surjective (fun x ↦ proj N (endo t x)) := by
  have h := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr ht
  have he : FreeGroup.lift (fun i ↦ proj N (t i)) = (proj N).toMonoidHom.comp (FreeGroup.lift t) :=
    FreeGroup.ext_hom _ _ (fun i ↦ by simp)
  intro y
  obtain ⟨x,hx⟩ := h y
  exact ⟨unitMap d x,by simpa [he,endo_unit] using hx⟩

lemma ontoOfGen (t : Fin d → P d) (ht : ∀ N : Idx d, spanTuple (fun i ↦ proj N (t i))=⊤) :
    Surjective (endo t) := by
  intro y
  let s (N : Idx d) := {x : P d | proj N (endo t x) = proj N y}
  have hc (N) : IsClosed (s N) := isClosed_eq ((proj N).continuous.comp (endo t).continuous) continuous_const
  have hm {M N : Idx d} (h : M≤N) : s M ⊆ s N := by
    intro x hx
    change proj M (endo t x)=proj M y at hx
    change proj N (endo t x)=proj N y
    simpa only [compat] using congrArg (lower h) hx
  letI : Nonempty (Idx d) := ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
    (fun M N ↦ ⟨M⊓N,hm inf_le_left,hm inf_le_right⟩)
    (fun N ↦ genProj t N (ht N) (proj N y)) (fun N ↦ (hc N).isCompact) hc
  exact ⟨x,proj_ext (mem_iInter.mp hx)⟩

lemma hopf {e : P d →ₜ* P d} (he : Surjective e) : Injective e := by
  have finHom (N : Idx d) : Finite (P d →ₜ* A N) := by
    apply Finite.of_injective (fun f : P d →ₜ* A N ↦ fun i : Fin d ↦ f (unitMap d (FreeGroup.of i)))
    intro f g h
    have eq : f.toMonoidHom.comp (unitMap d)=g.toMonoidHom.comp (unitMap d) :=
      FreeGroup.ext_hom _ _ (congrFun h)
    ext x
    exact congrFun (denseUnit.equalizer f.continuous g.continuous
      (funext fun z ↦ DFunLike.congr_fun eq z)) x
  intro x y hxy
  apply proj_ext
  intro N
  letI := finHom N
  have hi : Injective (fun q : P d →ₜ* A N ↦ q.comp e) := by
    intro f g h
    ext z
    obtain ⟨z,rfl⟩ := he z
    exact DFunLike.congr_fun h z
  obtain ⟨q,hq⟩ := (Finite.surjective_of_injective hi) (proj N)
  rw [← hq]
  exact congrArg q hxy

lemma prescribed (K : Idx d) (f : F d →* A K) (hf : Surjective f) :
    ∃ a : P d ≃ₜ* P d, ∀ z, proj K (a (unitMap d z)) = f z := by
  classical
  let s (N : Idx d) : Set (Fin d → P d) := {t |
    (∀ i, proj K (t i)=f (FreeGroup.of i)) ∧ spanTuple (fun i ↦ proj N (t i))=⊤}
  have hc (N : Idx d) : IsClosed (s N) := by
    change IsClosed ({t : Fin d → P d | ∀ i, proj K (t i)=f (FreeGroup.of i)} ∩ {t | spanTuple (fun i ↦ proj N (t i))=⊤})
    apply IsClosed.inter
    · rw [Set.setOf_forall]
      apply isClosed_iInter
      intro i
      exact isClosed_eq ((proj K).continuous.comp (continuous_apply i)) continuous_const
    · have hh : IsClosed ({u : Fin d → A N | spanTuple u=⊤}) := isClosed_discrete _
      exact hh.preimage (continuous_pi fun i ↦ (proj N).continuous.comp (continuous_apply i))
  have hm {M N : Idx d} (h : M≤N) : s M ⊆ s N := by
    intro t ht
    refine ⟨ht.1,?_⟩
    simpa only [compat] using gen_map (lower h) (lowerOnto h) ht.2
  have ne (N : Idx d) : (s N).Nonempty := by
    let M := K⊓N
    have hk : M≤K := inf_le_left
    have hn : M≤N := inf_le_right
    letI := Fintype.ofFinite (A M)
    obtain ⟨t,hgen,ht⟩ := gaschutz (lower hk) (lowerOnto hk) _
      (gen_comp (quot M) (quotOnto M)) _ (gen_comp f hf)
    choose z hz using fun i ↦ quotOnto M (t i)
    refine ⟨fun i ↦ unitMap d (z i),fun i ↦ ?_,?_⟩
    · rw [← ht i,← hz i]; rfl
    · have h := gen_map (lower hn) (lowerOnto hn) hgen
      simpa only [← hz,lower_quot,proj_unit] using h
  letI : Nonempty (Idx d) := ⟨K⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
    (fun M N ↦ ⟨M⊓N,hm inf_le_left,hm inf_le_right⟩) ne (fun N ↦ (hc N).isCompact) hc
  have hgt (N : Idx d) := (show t∈s N from mem_iInter.mp ht N).2
  have hq := (show t∈s K from mem_iInter.mp ht K).1
  have onto := ontoOfGen t hgt
  let e := MulEquiv.ofBijective (endo t).toMonoidHom ⟨hopf onto,onto⟩
  have he : Continuous e := (endo t).continuous
  let a : P d ≃ₜ* P d := {
    toMulEquiv := e
    continuous_toFun := he
    continuous_invFun := he.continuous_symm_of_equiv_compact_to_t2 }
  refine ⟨a,?_⟩
  have eq : (proj K).toMonoidHom.comp ((endo t).toMonoidHom.comp (unitMap d))=f :=
    FreeGroup.ext_hom _ _ (fun i ↦ by simpa [MonoidHom.comp_apply,endo_unit] using hq i)
  exact DFunLike.congr_fun eq

lemma closureKer (K : Idx d) :
    closure (unitMap d '' (K : Set (F d))) = {x : P d | proj K x=1} := by
  let s := {x : P d | proj K x=1}
  have hpre : unitMap d ⁻¹' s = (K : Set (F d)) := by
    ext x
    exact QuotientGroup.eq_one_iff x
  have hcl : IsClosed s := isClosed_eq (proj K).continuous continuous_const
  have hop : IsOpen s := (isOpen_discrete ({1} : Set (A K))).preimage (proj K).continuous
  apply subset_antisymm
  · apply closure_minimal _ hcl
    rintro _ ⟨z,hz,rfl⟩
    change z ∈ unitMap d ⁻¹' s
    rwa [hpre]
  · simpa only [hpre] using denseUnit.subset_closure_image_preimage_of_isOpen hop

lemma finiteOnto (K : Idx d) (a : P d ≃ₜ* P d) :
    Surjective (fun z ↦ proj K (a (unitMap d z))) := by
  intro y
  obtain ⟨z,hz⟩ := quotOnto K y
  let s := {x : P d | proj K (a x) = y}
  have ho : IsOpen s := (isOpen_discrete ({y} : Set (A K))).preimage
    ((proj K).continuous.comp a.continuous)
  have hn : s.Nonempty := ⟨a.symm (unitMap d z), by simpa [s,proj_unit] using hz⟩
  obtain ⟨w,hw⟩ := denseUnit.exists_mem_open ho hn
  exact ⟨w,hw⟩

lemma kernelEq {K : Idx d}
    (h : ∀ f : F d →* (F d ⧸ K.toSubgroup), Surjective f → f.ker=K.toSubgroup)
    (a : P d ≃ₜ* P d) : ∀ x : P d, proj K x=1 → proj K (a x)=1 := by
  let f : F d →* A K := (proj K).toMonoidHom.comp (a.toMonoidHom.comp (unitMap d))
  have hker := h f (finiteOnto K a)
  have hc : IsClosed {x : P d | proj K (a x)=1} :=
    isClosed_eq ((proj K).continuous.comp a.continuous) continuous_const
  have sub : closure (unitMap d '' (K : Set (F d))) ⊆ {x : P d | proj K (a x)=1} := by
    apply closure_minimal _ hc
    rintro _ ⟨z,hz,rfl⟩
    change z ∈ f.ker
    exact (SetLike.ext_iff.mp hker z).mpr hz
  rw [closureKer] at sub
  exact fun _ hx ↦ sub hx

end ProfiniteKernels

namespace ExampleKernels
open OMA.S_mo_295277 ProfiniteKernels Function Set
open scoped Classical commutatorElement
section Jets
variable {S R : Type} [CommRing S] [Ring R] [Algebra S R]

def Cong (t : S) (a b : R) : Prop := ∃ c : R, a=b+t • c
def Jet (t : S) (m : ℕ) (g : Rˣ) (a : R) : Prop :=
  ∃ A : R, Cong t A a ∧ (g:R)=1+t^m • A

lemma cr (t : S) (a : R) : Cong t a a := ⟨0,by simp⟩

lemma ca {t : S} {a b A B : R} (h : Cong t a A) (k : Cong t b B) : Cong t (a+b) (A+B) := by
  obtain ⟨c,rfl⟩ := h; obtain ⟨e,rfl⟩ := k
  exact ⟨c+e,by simp [smul_add]; abel⟩

lemma cn {t : S} {a A : R} (h : Cong t a A) : Cong t (-a) (-A) := by
  obtain ⟨c,rfl⟩ := h; exact ⟨-c,by simp [add_comm]⟩

lemma cm {t : S} {a b A B : R} (h : Cong t a A) (k : Cong t b B) : Cong t (a*b) (A*B) := by
  obtain ⟨c,rfl⟩ := h; obtain ⟨e,rfl⟩ := k
  exact ⟨A*e+c*B+t • (c*e),by
    simp [add_mul,mul_add,smul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]; abel⟩

lemma jcon {t : S} {m : ℕ} {g : Rˣ} {a : R} (h : Jet t (m+1) g a) : Cong t (g:R) 1 := by
  obtain ⟨A,_,hh⟩ := h
  exact ⟨t^m • A,by simpa [smul_smul,pow_succ,mul_comm t] using hh⟩

lemma invcon {t : S} {g : Rˣ} (h : Cong t (g:R) 1) : Cong t (↑g⁻¹ : R) 1 := by
  obtain ⟨c,hc⟩ := h
  refine ⟨-(c*↑g⁻¹),?_⟩
  have eq := g.mul_inv
  rw [hc,add_mul,one_mul,Algebra.smul_mul_assoc] at eq
  simp only [smul_neg]
  exact eq_sub_of_add_eq eq |>.trans (by abel)

lemma jm {t : S} {g h : Rˣ} {a b : R} (hg : Jet t 1 g a) (hh : Jet t 1 h b) :
    Jet t 1 (g*h) (a+b) := by
  obtain ⟨A,hA,ha⟩ := hg; obtain ⟨B,hB,hb⟩ := hh
  refine ⟨A+B+t • (A*B),?_,?_⟩
  · obtain ⟨c,hc⟩ := ca hA hB
    exact ⟨c+A*B,by rw [hc,smul_add]; abel⟩
  · rw [Units.val_mul,ha,hb]
    simp [pow_one,add_mul,mul_add,smul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
    abel

lemma ji {t : S} {g : Rˣ} {a : R} (hg : Jet t 1 g a) : Jet t 1 g⁻¹ (-a) := by
  have hh := invcon (jcon (m := 0) hg)
  obtain ⟨A,hA,ha⟩ := hg
  refine ⟨-(A*↑g⁻¹),by simpa using cn (cm hA hh),?_⟩
  have eq := g.mul_inv
  rw [ha,pow_one,add_mul,one_mul,Algebra.smul_mul_assoc] at eq
  simp only [pow_one,smul_neg]
  exact (eq_sub_of_add_eq eq).trans (by abel)

def br (a b : R) := a*b-b*a

lemma jc {t : S} {i j : ℕ} {g h : Rˣ} {a b : R}
    (hg : Jet t (i+1) g a) (hh : Jet t (j+1) h b) :
    Jet t ((i+1)+(j+1)) ⁅g,h⁆ (br a b) := by
  have ig := invcon (jcon hg)
  have ih := invcon (jcon hh)
  obtain ⟨A,hA,ha⟩ := hg; obtain ⟨B,hB,hb⟩ := hh
  have hBr : Cong t (br A B) (br a b) := by simpa [br,sub_eq_add_neg] using ca (cm hA hB) (cn (cm hB hA))
  refine ⟨br A B*↑g⁻¹*↑h⁻¹,by simpa using cm (cm hBr ig) ih,?_⟩
  have he : (g:R)*h-(h:R)*g=t^((i+1)+(j+1)) • br A B := by
    rw [ha,hb]
    simp [br,add_mul,mul_add,smul_sub,pow_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      smul_smul,mul_comm (t^(j+1)) (t^(i+1))]
    rw [mul_comm (t^j*t) (t^i*t)]
    abel
  have hghe : (↑⁅g,h⁆:R) = 1+((g:R)*h-(h:R)*g)*↑g⁻¹*↑h⁻¹ := by
    simp [commutatorElement_def,sub_mul,mul_assoc]
  rw [hghe,he,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc]

lemma exactJet {t : S} {n : ℕ} {g : Rˣ} {a : R} (h : Jet t n g a) (ht : t^(n+1)=0) :
    (g:R)=1+t^n • a := by
  obtain ⟨_,⟨e,rfl⟩,hg⟩ := h
  simpa [smul_add,smul_smul,← pow_succ,ht] using hg

lemma unitJet (t : S) (a : R) (ht : IsNilpotent t) : ∃ g : Rˣ, Jet t 1 g a := by
  obtain ⟨n,hn⟩ := ht
  have hi : IsNilpotent (t • a) := ⟨n,by rw [smul_pow,hn,zero_smul]⟩
  exact ⟨hi.isUnit_one_add.unit,a,cr ..,by simp⟩

end Jets
def exponentHom (i : Fin 2) : F 2 →* Multiplicative ℤ :=
  FreeGroup.lift (fun j ↦ Multiplicative.ofAdd (if j=i then 1 else 0))

def ex (i : Fin 2) (w : F 2) := (exponentHom i w).toAdd
lemma exOne (i : Fin 2) : ex i 1=0 := by simp [ex]
lemma exGen (i j : Fin 2) : ex i (FreeGroup.of j) = if j=i then 1 else 0 := by
  simp [ex,exponentHom]
lemma exMul (i : Fin 2) (x y : F 2) : ex i (x*y) = ex i x+ex i y := by simp [ex]
lemma exInv (i : Fin 2) (x : F 2) : ex i x⁻¹= -ex i x := by simp [ex]

def mat (f : F 2 →* F 2) : Matrix (Fin 2) (Fin 2) ℤ := fun i j ↦ ex i (f (FreeGroup.of j))

lemma exSubst (f : F 2 →* F 2) (i : Fin 2) (x : F 2) :
    ex i (f x)=mat f i 0*ex 0 x+mat f i 1*ex 1 x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [exOne]
  | of j => fin_cases j <;> simp [exGen,mat]
  | inv_of j ih => rw [map_inv,exInv,ih,exInv,exInv]; ring
  | mul a b ha hb => rw [map_mul,exMul,ha,hb,exMul,exMul]; ring

lemma detSign (a : F 2 ≃* F 2) : (mat a.toMonoidHom).det=1 ∨ (mat a.toMonoidHom).det= -1 := by
  have h : mat a.toMonoidHom * mat a.symm.toMonoidHom=1 := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change _ = _
    have eq := exSubst a.toMonoidHom i (a.symm (FreeGroup.of j))
    rw [MulEquiv.coe_toMonoidHom,a.apply_symm_apply,exGen] at eq
    simpa [mat,Matrix.one_apply,eq_comm] using eq.symm
  have eq := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at eq
  exact Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_,eq⟩)

section WordJets
variable {S R : Type} [CommRing S] [Ring R] [Algebra S R]

lemma wordJet {t : S} {x y : Rˣ} {A B : R} (hx : Jet t 1 x A) (hy : Jet t 1 y B) (w : F 2) :
    Jet t 1 (FreeGroup.lift ![x,y] w) (ex 0 w • A+ex 1 w • B) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp only [map_one,exOne,zero_smul,add_zero]; exact ⟨0,cr ..,by simp⟩
  | of j => fin_cases j <;> simp [exGen,FreeGroup.lift_apply_of,hx,hy]
  | inv_of i ih => simpa [exInv,neg_smul,add_comm] using ji ih
  | mul a b ha hb =>
    rw [map_mul,exMul,exMul,add_smul,add_smul]
    convert jm ha hb using 1 <;> abel

end WordJets

abbrev Mat (S : Type) := Matrix (Fin 2) (Fin 2) S
def mA (S : Type) [Ring S] : Mat S := !![0,1;0,0]
def mB (S : Type) [Ring S] : Mat S := !![0,0;1,0]
def mC (S : Type) [Ring S] : Mat S := !![1,0;0,-1]

def U {G : Type} [Group G] (a b : G) := ⁅a,b⁆^5
def Vw {G : Type} [Group G] (a b : G) := ⁅⁅a,⁅a,b⁆⁆,⁅b,⁅a,b⁆⁆⁆
def word : F 2 := U (FreeGroup.of 0) (FreeGroup.of 1) * Vw (FreeGroup.of 0) (FreeGroup.of 1)

lemma wordMap {G : Type} [Group G] (f : F 2 →* G) : f word =
    U (f (FreeGroup.of 0)) (f (FreeGroup.of 1)) * Vw (f (FreeGroup.of 0)) (f (FreeGroup.of 1)) := by
  simp [word,U,Vw,commutatorElement_def]

section MatJets
variable {S : Type} [CommRing S] {t : S} {x y : (Mat S)ˣ} {a b c d : ℤ}

lemma matCom
    (hx : Jet t 1 x (a • mA S+c • mB S)) (hy : Jet t 1 y (b • mA S+d • mB S)) :
    Jet t 2 ⁅x,y⁆ ((a*d-b*c) • mC S) := by
  convert jc (i := 0) (j := 0) hx hy using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [br,mA,mB,mC,Matrix.mul_apply,Fin.sum_univ_two,zsmul_eq_mul] <;> ring

lemma matDeep
    (hx : Jet t 1 x (a • mA S+c • mB S)) (hy : Jet t 1 y (b • mA S+d • mB S)) :
    Jet t 6 (Vw x y) ((-4*(a*d-b*c)^3:ℤ) • mC S) := by
  have hc := matCom hx hy
  have h := jc (i := 2) (j := 2) (jc (i := 0) (j := 1) hx hc) (jc (i := 0) (j := 1) hy hc)
  unfold Vw
  convert! h using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [br,mA,mB,mC,Matrix.mul_apply,Fin.sum_univ_two,zsmul_eq_mul] <;> ring

end MatJets

abbrev S1 := ZMod 625
abbrev K5 := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Nontrivial K5 := ⟨⟨0,1,by decide⟩⟩
noncomputable def poly7 : Polynomial K5 := Polynomial.X^7
abbrev S2 := AdjoinRoot poly7
noncomputable def t2 : S2 := AdjoinRoot.root poly7
lemma tz : t2^7=0 := by
  rw [t2,← AdjoinRoot.mk_X,← map_pow,AdjoinRoot.mk_eq_zero]
  exact dvd_refl _
lemma tne : t2^6 ≠ 0 := by
  have hh := AdjoinRoot.mk_ne_zero_of_natDegree_lt (f := poly7) (g := Polynomial.X^6)
    (by simp [poly7]) (pow_ne_zero _ Polynomial.X_ne_zero) (by rw [poly7,Polynomial.natDegree_X_pow,Polynomial.natDegree_X_pow]; decide)
  simpa [t2,AdjoinRoot.mk_X] using hh
local instance : Nontrivial S2 := ⟨⟨_,0,tne⟩⟩
local instance : CharP S2 5 := charP_of_injective_algebraMap (algebraMap K5 S2).injective 5
instance : Finite S2 := by
  have h := (AdjoinRoot.powerBasis' (show poly7.Monic by simp [poly7])).basis
  exact Finite.of_injective h.equivFun h.equivFun.injective

noncomputable def gx {S : Type} [CommRing S] (t : S) (ht : IsNilpotent t) (i : Fin 2) : (Mat S)ˣ :=
  (unitJet t (if i=0 then mA S else mB S) ht).choose
lemma gx_spec {S : Type} [CommRing S] (t : S) (ht : IsNilpotent t) (i : Fin 2) :
    Jet t 1 (gx t ht i) (if i=0 then mA S else mB S) := (unitJet t (if i=0 then mA S else mB S) ht).choose_spec

noncomputable def rho {S : Type} [CommRing S] (t : S) (ht : IsNilpotent t) : F 2 →* (Mat S)ˣ :=
  FreeGroup.lift (gx t ht)
lemma rhoJet {S : Type} [CommRing S] (t : S) (ht : IsNilpotent t) (w : F 2) :
    Jet t 1 (rho t ht w) (ex 0 w • mA S+ex 1 w • mB S) := by
  have hh : ![gx t ht 0,gx t ht 1]=gx t ht := by funext i; fin_cases i <;> rfl
  rw [rho,← hh]
  exact wordJet (by simpa using gx_spec t ht 0) (by simpa using gx_spec t ht 1) w

lemma nil1 : IsNilpotent (5:S1) := ⟨4,by decide⟩
noncomputable def r1 := rho (5:S1) nil1
noncomputable def r2 := rho t2 ⟨7,tz⟩

lemma squareZeroPow {R : Type} [Ring R] (a : R) (h : a*a=0) (n : ℕ) :
    (1+a)^n=1+n • a := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih,add_mul,mul_add,nsmul_eq_mul,mul_assoc,h,add_nsmul]; abel

noncomputable def b1 : Mat S1 := (125:S1) • mC S1
noncomputable def b2 : Mat S2 := t2^6 • ((-4:ℤ) • mC S2)

lemma detForm (f : F 2 →* F 2) : (mat f).det = ex 0 (f (FreeGroup.of 0))*ex 1 (f (FreeGroup.of 1))-ex 0 (f (FreeGroup.of 1))*ex 1 (f (FreeGroup.of 0)) := by rw [Matrix.det_fin_two]; rfl

set_option maxHeartbeats 900000 in
lemma firstEval (f : F 2 →* F 2) : (r1 (f word) : Mat S1)=1+(mat f).det • b1 := by
  let x := r1 (f (FreeGroup.of 0))
  let y := r1 (f (FreeGroup.of 1))
  have hx := rhoJet (5:S1) nil1 (f (FreeGroup.of 0))
  have hy := rhoJet (5:S1) nil1 (f (FreeGroup.of 1))
  have hc : Jet (5:S1) 2 ⁅x,y⁆ ((mat f).det • mC S1) := by rw [detForm]; exact matCom hx hy
  have hd : Jet (5:S1) 6 (Vw x y) ((-4*(mat f).det^3:ℤ) • mC S1) := by rw [detForm]; exact matDeep hx hy
  have vd : (↑(Vw x y) : Mat S1)=1 := by
    simpa [show (5:S1)^6=0 by decide] using exactJet hd (by decide)
  obtain ⟨C,⟨e,he⟩,hh⟩ := hc
  have hnil : ((5:S1)^2 • C)*((5:S1)^2 • C)=0 := by
    simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,
      show (5:S1)^2*5^2=0 by decide,zero_smul]
  have heq := wordMap (r1.comp f)
  change r1 (f word)=U x y*Vw x y at heq
  rw [heq,Units.val_mul,vd,mul_one,U,Units.val_pow_eq_pow_val,hh,squareZeroPow _ hnil,he]
  congr 1
  ext i j
  simp only [b1,Matrix.smul_apply,Matrix.add_apply]
  simp only [smul_eq_mul,zsmul_eq_mul,nsmul_eq_mul]
  ring_nf
  simp [show (625:S1)=0 by decide]

set_option maxHeartbeats 900000 in
lemma secondEval (f : F 2 →* F 2) : (r2 (f word) : Mat S2)=1+((mat f).det)^3 • b2 := by
  let x := r2 (f (FreeGroup.of 0))
  let y := r2 (f (FreeGroup.of 1))
  have hx := rhoJet t2 ⟨7,tz⟩ (f (FreeGroup.of 0))
  have hy := rhoJet t2 ⟨7,tz⟩ (f (FreeGroup.of 1))
  have hc : Jet t2 2 ⁅x,y⁆ ((mat f).det • mC S2) := by rw [detForm]; exact matCom hx hy
  have hd : Jet t2 6 (Vw x y) ((-4*(mat f).det^3:ℤ) • mC S2) := by rw [detForm]; exact matDeep hx hy
  obtain ⟨C,_,hh⟩ := hc
  have hnil : (t2^2 • C)^5=0 := by
    rw [smul_pow,← pow_mul,show 2*5=7+3 by decide,pow_add,tz,zero_mul,zero_smul]
  have hu : (↑(U x y) : Mat S2)=1 := by
    rw [U,Units.val_pow_eq_pow_val,hh,add_pow_char_of_commute 5 (Commute.one_left _),hnil]; simp
  have heq := wordMap (r2.comp f)
  change r2 (f word)=U x y*Vw x y at heq
  rw [heq,Units.val_mul,hu,one_mul,exactJet hd tz]
  congr 1
  ext i j
  simp only [b2,Matrix.smul_apply]
  push_cast
  simp only [zsmul_eq_mul,smul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
  ring

lemma lineMul {R : Type} [Ring R] (b : R) (hb : b*b=0) (j k : ℤ) :
    (1+j • b)*(1+k • b)=1+(j+k) • b := by
  simp only [add_mul,mul_add,one_mul,mul_one,add_smul,smul_mul_assoc,mul_smul_comm,hb,smul_zero]
  abel

lemma lineInv {R : Type} [Ring R] {u : Rˣ} {b : R} (hb : b*b=0) {k : ℤ} (h : (u:R)=1+k • b) :
    (↑u⁻¹:R)=1+(-k) • b := by
  have eq : (u:R)*(1+(-k) • b)=1 := by rw [h,lineMul b hb]; simp
  calc
    _ = (↑u⁻¹:R)*((u:R)*(1+(-k) • b)) := by rw [eq,mul_one]
    _ = _ := by simp [← mul_assoc]

lemma bz1 : b1*b1=0 := by
  simp only [b1,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,
    show (125:S1)*125=0 by decide,zero_smul]
lemma bz2 : b2*b2=0 := by
  rw [b2,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,← pow_add,
    show 6+6=7+5 by decide,pow_add,tz,zero_mul,zero_smul]

abbrev PairGroup := (Mat S1)ˣ × (Mat S2)ˣ
noncomputable def test : F 2 →* PairGroup := r1.prod r2
noncomputable def line : Subgroup PairGroup where
  carrier := {g | ∃ k : ℤ, (g.1:Mat S1)=1+k • b1 ∧ (g.2:Mat S2)=1+k • b2}
  one_mem' := ⟨0,by simp,by simp⟩
  mul_mem' := by
    rintro g h ⟨j,h1,h2⟩ ⟨k,k1,k2⟩
    exact ⟨j+k,by simpa only [Prod.fst_mul,Units.val_mul,h1,k1] using lineMul b1 bz1 j k,
      by simpa only [Prod.snd_mul,Units.val_mul,h2,k2] using lineMul b2 bz2 j k⟩
  inv_mem' := by
    rintro g ⟨k,h1,h2⟩
    exact ⟨-k,lineInv bz1 h1,lineInv bz2 h2⟩

noncomputable def subgroupK : Subgroup (F 2) :=
  ⨅ a : F 2 ≃* F 2, line.comap (test.comp a.toMonoidHom)

lemma kmem (g : F 2) : g ∈ subgroupK ↔ ∀ a : F 2 ≃* F 2, test (a g) ∈ line :=
  Subgroup.mem_iInf

instance charK : subgroupK.Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro a g hg
  exact (kmem _).mpr fun b ↦ (kmem g).mp hg (a.trans b)

instance finiteK : subgroupK.FiniteIndex := by
  letI : Finite (F 2 →* PairGroup) := Finite.of_injective
    (fun f : F 2 →* PairGroup ↦ fun i : Fin 2 ↦ f (FreeGroup.of i))
    (fun f g h ↦ FreeGroup.ext_hom _ _ (congrFun h))
  let e : F 2 →* ((F 2 →* PairGroup) → PairGroup) := {
    toFun := fun g f ↦ f g
    map_one' := funext fun f ↦ f.map_one
    map_mul' := fun x y ↦ funext fun f ↦ f.map_mul x y }
  apply Subgroup.finiteIndex_of_le (H := e.ker)
  intro g hg
  apply (kmem _).mpr
  intro a
  have hh : e g=1 := hg
  have hz := congrFun hh (test.comp a.toMonoidHom)
  rw [show test (a g)=1 from hz]
  exact line.one_mem

lemma wordIn : word∈subgroupK := by
  apply (kmem _).mpr
  intro a
  have he : (mat a.toMonoidHom).det^3=(mat a.toMonoidHom).det := by
    rcases detSign a with h|h <;> rw [h] <;> norm_num
  refine ⟨(mat a.toMonoidHom).det,firstEval a.toMonoidHom,?_⟩
  exact he ▸ secondEval a.toMonoidHom

noncomputable def stretch (m : ℕ) : F 2 →* F 2 :=
  FreeGroup.lift ![(FreeGroup.of 0)^m,FreeGroup.of 1]

lemma stretchDet (m : ℕ) : (mat (stretch m)).det = m := by
  simp [Matrix.det_fin_two,mat,stretch,ex,exponentHom]

lemma modOne (j k : ℤ) (h : j • b1=k • b1) : (j:K5)=k := by
  have he := congrArg (fun M : Mat S1 ↦ M 0 0) h
  simp [b1,mC,Matrix.smul_apply,smul_eq_mul,zsmul_eq_mul] at he
  have hh : (((j-k)*125:ℤ):ZMod 625)=0 := by push_cast; linear_combination he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hh
  have h5 : (5:ℤ) ∣ j-k := by obtain ⟨r,hr⟩ := hd; norm_num at hr; exact ⟨r,by linarith⟩
  exact sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h5)

lemma modTwo (j k : ℤ) (h : j • b2=k • b2) : (j:K5)=k := by
  have he := congrArg (fun M : Mat S2 ↦ M 0 0) h
  simp [b2,mC,Matrix.smul_apply,smul_eq_mul,zsmul_eq_mul] at he
  by_contra hn
  have hu : IsUnit (algebraMap K5 S2 ((j:K5)-k)) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map _
  have h4 : IsUnit (-4:S2) := by
    have hf : IsUnit (-4:K5) := isUnit_iff_ne_zero.mpr (by decide)
    simpa only [map_neg,map_ofNat] using hf.map (algebraMap K5 S2)
  apply tne
  apply (hu.mul h4).mul_right_inj.mp
  rw [mul_zero]
  simp only [map_sub,map_intCast]
  linear_combination -he

lemma badStretch {m : ℕ} (hm : (m:K5)=2) : stretch m word ∉ subgroupK := by
  intro h
  obtain ⟨j,h1,h2⟩ := (kmem _).mp h (MulEquiv.refl _)
  change (r1 (stretch m word):Mat S1)=1+j • b1 at h1
  change (r2 (stretch m word):Mat S2)=1+j • b2 at h2
  rw [firstEval,stretchDet] at h1
  rw [secondEval,stretchDet] at h2
  have ha := modOne _ _ (add_left_cancel h1)
  have hb := modTwo _ _ (add_left_cancel h2)
  push_cast at ha hb
  rw [hm] at ha hb
  exact (by decide : (2:K5)^3 ≠ 2) (hb.trans ha.symm)

lemma exponentChoice (n : ℕ) (hn : 0<n) : ∃ m : ℕ, (m:K5)=2 ∧ m.Coprime n := by
  letI : NeZero (5*n) := ⟨by positivity⟩
  have hd : 5 ∣ 5*n := dvd_mul_right .. 
  let b : K5ˣ := (isUnit_iff_ne_zero.mpr (by decide : (2:K5)≠0)).unit
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd b
  refine ⟨(u : ZMod (5*n)).val,?_,(ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_mul_left ..)⟩
  have hh := congrArg (fun v : K5ˣ ↦ (v:K5)) hu
  calc
    _ = ((u:ZMod (5*n)).cast : K5) := (ZMod.cast_eq_val _).symm
    _ = 2 := hh

lemma badQuotient : ∃ f : F 2 →* (F 2 ⧸ subgroupK), Surjective f ∧ f.ker ≠ subgroupK := by
  let q := QuotientGroup.mk' subgroupK
  let x := q (FreeGroup.of 0)
  obtain ⟨m,hm,hc⟩ := exponentChoice (orderOf x) (orderOf_pos x)
  let f := q.comp (stretch m)
  refine ⟨f,?_,?_⟩
  · rw [← MonoidHom.range_eq_top]
    have hg := gen_comp q (QuotientGroup.mk'_surjective subgroupK)
    apply top_unique
    rw [← hg,spanLe]
    intro i
    fin_cases i
    · obtain ⟨k,hk⟩ := exists_pow_eq_self_of_coprime hc
      exact ⟨(FreeGroup.of 0)^k,by simpa [f,stretch,x] using hk⟩
    · exact ⟨FreeGroup.of 1,by simp [f,stretch]⟩
  · intro he
    have h : word∈f.ker := (SetLike.ext_iff.mp he _).mpr wordIn
    exact badStretch hm ((QuotientGroup.eq_one_iff _).mp h)

end ExampleKernels

open OMA.S_mo_295277 ProfiniteKernels Function Set

namespace ProfiniteKernels

lemma criterion (d : ℕ) (K : FiniteIndexNormalSubgroup (F d)) : Invariant K ↔
    ∀ f : F d →* (F d ⧸ K.toSubgroup), Function.Surjective f → f.ker = K.toSubgroup := by
  rw [Invariant,closureKer]
  constructor
  · intro h f hf
    obtain ⟨a,ha⟩ := prescribed K f hf
    ext z
    change f z=1 ↔ z∈K.toSubgroup
    exact (congrArg (fun v : A K ↦ v=1) (ha z).symm).to_iff.trans ((h a (unitMap d z)).trans (QuotientGroup.eq_one_iff z))
  · intro h a x
    refine ⟨fun hx ↦ ?_,kernelEq h a x⟩
    simpa using kernelEq h a.symm (a x) hx

end ProfiniteKernels

theorem OMA.solution : type_of% @OMA.S_mo_295277.main := by
  refine ⟨fun d K _ ↦ criterion d K,?_⟩
  let K := FiniteIndexNormalSubgroup.ofSubgroup ExampleKernels.subgroupK
  refine ⟨K,ExampleKernels.charK,?_⟩
  intro h
  obtain ⟨f,hf,hn⟩ := ExampleKernels.badQuotient
  exact hn ((criterion 2 K).mp h f hf)

