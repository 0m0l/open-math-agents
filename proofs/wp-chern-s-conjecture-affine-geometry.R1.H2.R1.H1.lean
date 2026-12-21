-- Credit: @longvvy
import OMAReductions.R_wp_chern_s_conjecture_affine_geometry_R1_H2_R1
open scoped BigOperators
namespace ChernOdd
private lemma _sCM {α : Type*} {s t : Set α} (h : s ⊆ t) : tᶜ ⊆ sᶜ := Set.compl_subset_compl.mpr h
private lemma _sSM {α : Type*} {a : α} {s : Set α} (h : a ∈ s) : {a} ⊆ s := Set.singleton_subset_iff.mpr h
private lemma _sUL {α : Type*} {s t : Set α} : s ⊆ s ∪ t := Set.subset_union_left
private lemma _sUR {α : Type*} {s t : Set α} : t ⊆ s ∪ t := Set.subset_union_right
private lemma _iSL {α : Type*} {s t : Set α} : s ∩ t ⊆ s := Set.inter_subset_left
private lemma _iSR {α : Type*} {s t : Set α} : s ∩ t ⊆ t := Set.inter_subset_right
private lemma _iSI {α : Type*} {s₁ s₂ t₁ t₂ : Set α} (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) : s₁ ∩ s₂ ⊆ t₁ ∩ t₂ := Set.inter_subset_inter h₁ h₂
private lemma _fMS {α M : Type*} [Zero M] {f : α →₀ M} {a : α} (h : a ∈ f.support) : f a ≠ 0 := Finsupp.mem_support_iff.mp h
private lemma _lCF {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {f g : M →ₗ[R] N} (h : f = g) (x : M) : f x = g x := LinearMap.congr_fun h x
private lemma _sAM {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) {x y : M} (hx : x ∈ p) (hy : y ∈ p) : x + y ∈ p := p.add_mem hx hy
structure Cpx (R:Type) [CommRing R] where
 obj : ℕ → Type
 [add:∀ n,AddCommGroup (obj n)]
 [mod:∀ n,Module R (obj n)]
 d:∀ n,obj (n+1) →ₗ[R] obj n
 dd:∀ n,(d n).comp (d (n+1))=0
instance {R : Type} [CommRing R] (C : Cpx R) (n : ℕ) : AddCommGroup (C.obj n) := C.add n
instance {R : Type} [CommRing R] (C : Cpx R) (n : ℕ) : Module R (C.obj n) := C.mod n
namespace Cpx
variable {R : Type} [CommRing R]
lemma d_d (C:Cpx R) (n : ℕ) (x:C.obj (n+2)):C.d n (C.d (n+1) x)=0 :=
 _lCF (C.dd n) x
def Z (C:Cpx R):∀ n,Submodule R (C.obj n)
 | 0 => ⊤
 | k+1=>LinearMap.ker (C.d k)
def B (C:Cpx R) (n : ℕ):Submodule R (C.obj n) :=
 LinearMap.range (C.d n)
lemma B_le_Z (C:Cpx R):∀ n,C.B n ≤ C.Z n
 | 0=>le_top
 | k+1=>by
   rintro _ ⟨x,rfl⟩
   exact C.d_d k x
abbrev H (C:Cpx R) (n : ℕ):Type :=
 C.Z n ⧸ (C.B n).comap (C.Z n).subtype
instance (C:Cpx R) (n : ℕ):AddCommGroup (C.H n) :=
 Submodule.Quotient.addCommGroup _
instance (C:Cpx R) (n : ℕ):Module R (C.H n) :=
 Submodule.Quotient.module _
def mkH (C:Cpx R) (n : ℕ) (x:C.obj n) (hx:x ∈ C.Z n):C.H n :=
 Submodule.Quotient.mk ⟨x,hx⟩
lemma mkH_eq_zero_iff (C:Cpx R) (n : ℕ) (x:C.obj n) (hx:x ∈ C.Z n) :
   C.mkH n x hx=0 ↔ x ∈ C.B n:=by
 exact Submodule.Quotient.mk_eq_zero _
lemma mkH_add (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n (x+y) ((C.Z n).add_mem hx hy)=C.mkH n x hx+C.mkH n y hy:=rfl
lemma mkH_sub (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n (x - y) ((C.Z n).sub_mem hx hy)=C.mkH n x hx - C.mkH n y hy:=rfl
lemma mkH_smul (C:Cpx R) (n : ℕ) (r:R) (x:C.obj n) (hx:x ∈ C.Z n) :
   C.mkH n (r • x) ((C.Z n).smul_mem r hx)=r • C.mkH n x hx:=rfl
lemma _co (C:Cpx R) (n : ℕ) :
   C.mkH n 0 (C.Z n).zero_mem=0:=rfl
lemma mkH_eq_mkH_iff (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n x hx=C.mkH n y hy ↔ x - y ∈ C.B n:=by
 rw [← sub_eq_zero,← mkH_sub,mkH_eq_zero_iff]
lemma H_ind {C : Cpx R} {n : ℕ} {P : C.H n → Prop} (c : C.H n)
   (h:∀ x hx,P (C.mkH n x hx)):P c :=
 Quotient.inductionOn' c fun ⟨x,hx⟩=>h x hx
structure Hom (C D:Cpx R) where
 f:∀ n,C.obj n →ₗ[R] D.obj n
 comm:∀ n (x:C.obj (n+1)),f n (C.d n x)=D.d n (f (n+1) x)
lemma Hom.ext {C D : Cpx R} {g h : Hom C D} (hf : g.f = h.f) : g = h := by cases g; cases h; simp_all
namespace Hom
def id (C:Cpx R):Hom C C where
 f _:=LinearMap.id
 comm _ _:=rfl
def comp {C D E : Cpx R} (g : Hom D E) (f : Hom C D) : Hom C E where
 f n:=(g.f n).comp (f.f n)
 comm n x:=by simp [f.comm,g.comm]
def zero (C D:Cpx R):Hom C D where
 f _:=0
 comm _ _:=by simp
lemma map_Z {C D : Cpx R} (φ : Hom C D) : ∀ n {x}, x ∈ C.Z n → φ.f n x ∈ D.Z n
 | 0,_,_=>trivial
 | k+1,x,hx=>by
   change D.d k (φ.f (k+1) x)=0
   rw [← φ.comm k x,hx,map_zero]
lemma map_B {C D : Cpx R} (φ : Hom C D) (n : ℕ) {x} (hx : x ∈ C.B n) : φ.f n x ∈ D.B n := by
 rcases hx with ⟨y,rfl⟩
 exact ⟨φ.f (n+1) y,(φ.comm n y).symm⟩
def mapH {C D : Cpx R} (φ : Hom C D) (n : ℕ) : C.H n →ₗ[R] D.H n :=
 Submodule.mapQ _ _
   ((φ.f n).restrict fun _ hx => φ.map_Z n hx)
   (by rintro ⟨x,hx⟩ hx';exact φ.map_B n hx')
@[simp]
lemma mapH_mkH {C D : Cpx R} (φ : Hom C D) (n : ℕ) (x : C.obj n) (hx : x ∈ C.Z n) :
   φ.mapH n (C.mkH n x hx)=D.mkH n (φ.f n x) (φ.map_Z n hx):=rfl
@[simp]
lemma mapH_id (C:Cpx R) (n : ℕ):(id C).mapH n=LinearMap.id:=by
 apply LinearMap.ext;intro c;induction c using H_ind;rfl
lemma mapH_comp {C D E : Cpx R} (g : Hom D E) (f : Hom C D) (n : ℕ) :
   (comp g f).mapH n=(g.mapH n).comp (f.mapH n):=by
 apply LinearMap.ext;intro c;induction c using H_ind;rfl
end Hom
def QuasiIso {C D : Cpx R} (φ : Hom C D) : Prop :=
 ∀ n,Function.Bijective (φ.mapH n)
structure Homotopy {C D : Cpx R} (f g : Hom C D) where
 s:∀ n,C.obj n →ₗ[R] D.obj (n+1)
 zero:∀ x:C.obj 0,D.d 0 (s 0 x)=f.f 0 x - g.f 0 x
 succ:∀ (n : ℕ) (x:C.obj (n+1)),
   D.d (n+1) (s (n+1) x)+s n (C.d n x)=f.f (n+1) x - g.f (n+1) x
lemma Homotopy.mapH_eq {C D : Cpx R} {f g : Hom C D} (ht : Homotopy f g) (n : ℕ) :
   f.mapH n=g.mapH n:=by
 apply LinearMap.ext;intro c
 induction c using H_ind with
 | h x hx =>
   rw [Hom.mapH_mkH,Hom.mapH_mkH,mkH_eq_mkH_iff]
   cases n with
   | zero=>exact ⟨ht.s 0 x,ht.zero x⟩
   | succ k =>
     refine ⟨ht.s (k+1) x,?_⟩
     have h:=ht.succ k x
     rw [hx,map_zero,add_zero] at h
     exact h
structure HomotopyEquiv (C D:Cpx R) where
 toFun:Hom C D
 invFun:Hom D C
 left_inv:Homotopy (invFun.comp toFun) (Hom.id C)
 right_inv:Homotopy (toFun.comp invFun) (Hom.id D)
lemma HomotopyEquiv.quasiIso {C D : Cpx R} (e : HomotopyEquiv C D) : QuasiIso e.toFun := by
 intro n
 refine ⟨Function.HasLeftInverse.injective ⟨e.invFun.mapH n,fun c => ?_⟩,
   Function.HasRightInverse.surjective ⟨e.invFun.mapH n,fun c => ?_⟩⟩
 · have h:=_lCF (e.left_inv.mapH_eq n) c
   rwa [Hom.mapH_comp,Hom.mapH_id] at h
 · have h:=_lCF (e.right_inv.mapH_eq n) c
   rwa [Hom.mapH_comp,Hom.mapH_id] at h
structure SES (A B C:Cpx R) where
 i:Hom A B
 p:Hom B C
 i_inj:∀ n,Function.Injective (i.f n)
 p_surj:∀ n,Function.Surjective (p.f n)
 exact:∀ n,LinearMap.range (i.f n)=LinearMap.ker (p.f n)
namespace SES
variable {A B C : Cpx R} (S : SES A B C)
lemma p_comp_i (n : ℕ) (a:A.obj n):S.p.f n (S.i.f n a)=0:=by
 have:S.i.f n a ∈ LinearMap.range (S.i.f n):=⟨a,rfl⟩
 rw [S.exact n] at this
 exact this
lemma exists_lift_d (n : ℕ) (b:B.obj (n+1)) (hb:S.p.f (n+1) b ∈ C.Z (n+1)) :
   ∃ a:A.obj n,S.i.f n a=B.d n b:=by
 have hmem:B.d n b ∈ LinearMap.ker (S.p.f n):=by
   change S.p.f n (B.d n b)=0
   rw [S.p.comm n b]
   exact hb
 rw [← S.exact n] at hmem
 exact hmem
lemma lift_mem_Z (n : ℕ) (b:B.obj (n+1)) (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   a ∈ A.Z n:=by
 cases n with
 | zero=>trivial
 | succ k =>
   change A.d k a=0
   apply S.i_inj k
   rw [S.i.comm k a,ha,B.d_d k b,map_zero]
private noncomputable def deltaRawFun (n : ℕ) (z:C.Z (n+1)):A.H n :=
 let b:=(S.p_surj (n+1) z.1).choose
 let hb:S.p.f (n+1) b ∈ C.Z (n+1):=by
   rw [(S.p_surj (n+1) z.1).choose_spec];exact z.2
 let a:=(S.exists_lift_d n b hb).choose
 A.mkH n a (S.lift_mem_Z n b a (S.exists_lift_d n b hb).choose_spec)
private lemma deltaRawFun_eq (n : ℕ) (z:C.obj (n+1)) (hz:z ∈ C.Z (n+1))
   (b:B.obj (n+1)) (hb:S.p.f (n+1) b=z)
   (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   S.deltaRawFun n ⟨z,hz⟩=A.mkH n a (S.lift_mem_Z n b a ha):=by
 dsimp only [deltaRawFun]
 have hb':S.p.f (n+1) (S.p_surj (n+1) z).choose=z :=
   (S.p_surj (n+1) z).choose_spec
 have hbZ':S.p.f (n+1) (S.p_surj (n+1) z).choose ∈ C.Z (n+1):=by
   rw [hb'];exact hz
 have ha':S.i.f n (S.exists_lift_d n (S.p_surj (n+1) z).choose hbZ').choose =
     B.d n (S.p_surj (n+1) z).choose :=
   (S.exists_lift_d n (S.p_surj (n+1) z).choose hbZ').choose_spec
 rw [mkH_eq_mkH_iff]
 have hdiff:(S.p_surj (n+1) z).choose - b ∈ LinearMap.ker (S.p.f (n+1)):=by
   change S.p.f (n+1) ((S.p_surj (n+1) z).choose - b)=0
   rw [map_sub,hb',hb,sub_self]
 rw [← S.exact (n+1)] at hdiff
 rcases hdiff with ⟨u,hu⟩
 refine ⟨u,S.i_inj n ?_⟩
 rw [S.i.comm n u,hu,map_sub,map_sub,ha',ha]
noncomputable def delta (n : ℕ):C.H (n+1) →ₗ[R] A.H n :=
 let raw:C.Z (n+1) →ₗ[R] A.H n :=
   { toFun := S.deltaRawFun n
     map_add':=fun z₁ z₂ => by
       rcases S.p_surj (n+1) z₁.1 with ⟨b₁,h1⟩
       rcases S.p_surj (n+1) z₂.1 with ⟨b₂,h2⟩
       rcases S.exists_lift_d n b₁ (by rw [h1];exact z₁.2) with ⟨a₁,ha₁⟩
       rcases S.exists_lift_d n b₂ (by rw [h2];exact z₂.2) with ⟨a₂,ha₂⟩
       change S.deltaRawFun n ⟨z₁.1+z₂.1,_⟩=_
       rw [S.deltaRawFun_eq n z₁.1 z₁.2 b₁ h1 a₁ ha₁,
           S.deltaRawFun_eq n z₂.1 z₂.2 b₂ h2 a₂ ha₂,
           S.deltaRawFun_eq n (z₁.1+z₂.1) ((C.Z (n+1)).add_mem z₁.2 z₂.2)
             (b₁ + b₂) (by rw [map_add,h1,h2]) (a₁ + a₂) (by rw [map_add,map_add,ha₁,ha₂]),
           mkH_add]
     map_smul':=fun r z=>by
       rcases S.p_surj (n+1) z.1 with ⟨b,h⟩
       rcases S.exists_lift_d n b (by rw [h];exact z.2) with ⟨a,ha⟩
       change S.deltaRawFun n ⟨r • z.1,_⟩=r • S.deltaRawFun n z
       rw [S.deltaRawFun_eq n z.1 z.2 b h a ha,
           S.deltaRawFun_eq n (r • z.1) ((C.Z (n+1)).smul_mem r z.2)
             (r • b) (by rw [map_smul,h]) (r • a) (by rw [map_smul,map_smul,ha]),
           mkH_smul] }
 Submodule.liftQ _ raw (by
   rintro ⟨z,hz⟩ hz'
   rcases hz' with ⟨y,rfl⟩
   change S.deltaRawFun n ⟨C.d (n+1) y,hz⟩=0
   rcases S.p_surj (n+2) y with ⟨w,hw⟩
   rw [S.deltaRawFun_eq n (C.d (n+1) y) hz (B.d (n+1) w)
     (by rw [S.p.comm (n+1) w,hw]) 0 (by rw [map_zero,B.d_d n w])]
   rfl)
lemma delta_mkH (n : ℕ) (z:C.obj (n+1)) (hz:z ∈ C.Z (n+1))
   (b:B.obj (n+1)) (hb:S.p.f (n+1) b=z)
   (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   S.delta n (C.mkH (n+1) z hz)=A.mkH n a (S.lift_mem_Z n b a ha) :=
 S.deltaRawFun_eq n z hz b hb a ha
lemma exact_B (n : ℕ):LinearMap.range (S.i.mapH n)=LinearMap.ker (S.p.mapH n):=by
 ext c
 induction c using H_ind with
 | h b hb =>
   constructor
   · rintro ⟨a,ha⟩
     induction a using H_ind with
     | h x hx =>
       rw [LinearMap.mem_ker,← ha,Hom.mapH_mkH,Hom.mapH_mkH,mkH_eq_zero_iff,S.p_comp_i]
       exact (C.B n).zero_mem
   · intro hc
     rw [LinearMap.mem_ker,Hom.mapH_mkH,mkH_eq_zero_iff] at hc
     rcases hc with ⟨y,hy⟩
     rcases S.p_surj (n+1) y with ⟨w,hw⟩
     have hdiff:b - B.d n w ∈ LinearMap.ker (S.p.f n):=by
       change S.p.f n (b - B.d n w)=0
       rw [map_sub,S.p.comm n w,hw,hy,sub_self]
     rw [← S.exact n] at hdiff
     rcases hdiff with ⟨a,ha⟩
     have haZ:a ∈ A.Z n:=by
       cases n with
       | zero=>trivial
       | succ k =>
         change A.d k a=0
         apply S.i_inj k
         rw [S.i.comm k a,ha,map_sub,hb,B.d_d k w,sub_self,map_zero]
     refine ⟨A.mkH n a haZ,?_⟩
     rw [Hom.mapH_mkH,mkH_eq_mkH_iff,ha]
     exact ⟨-w,by simp [map_neg]⟩
lemma exact_C (n : ℕ):LinearMap.range (S.p.mapH (n+1))=LinearMap.ker (S.delta n):=by
 ext c
 induction c using H_ind with
 | h z hz =>
   constructor
   · rintro ⟨b,hb⟩
     induction b using H_ind with
     | h x hx =>
       rw [LinearMap.mem_ker,← hb,Hom.mapH_mkH,S.delta_mkH n _ _ x rfl 0 (by rw [map_zero,hx])]
       rfl
   · intro hc
     rw [LinearMap.mem_ker] at hc
     rcases S.p_surj (n+1) z with ⟨b,hb⟩
     rcases S.exists_lift_d n b (by rw [hb];exact hz) with ⟨a,ha⟩
     rw [S.delta_mkH n z hz b hb a ha,mkH_eq_zero_iff] at hc
     rcases hc with ⟨u,hu⟩
     have hbZ:b - S.i.f (n+1) u ∈ B.Z (n+1):=by
       change B.d n (b - S.i.f (n+1) u)=0
       rw [map_sub,← S.i.comm n u,hu,ha,sub_self]
     refine ⟨B.mkH (n+1) (b - S.i.f (n+1) u) hbZ,?_⟩
     rw [Hom.mapH_mkH,mkH_eq_mkH_iff]
     convert (C.B (n+1)).zero_mem using 1
     rw [map_sub,hb,S.p_comp_i,sub_zero,sub_self]
lemma exact_A (n : ℕ):LinearMap.range (S.delta n)=LinearMap.ker (S.i.mapH n):=by
 ext c
 induction c using H_ind with
 | h a ha =>
   constructor
   · rintro ⟨z,hz⟩
     induction z using H_ind with
     | h w hw =>
       rcases S.p_surj (n+1) w with ⟨b,hb⟩
       rcases S.exists_lift_d n b (by rw [hb];exact hw) with ⟨a',ha'⟩
       rw [S.delta_mkH n w hw b hb a' ha'] at hz
       rw [LinearMap.mem_ker,← hz,Hom.mapH_mkH,mkH_eq_zero_iff]
       exact ⟨b,ha'.symm⟩
   · intro hc
     rw [LinearMap.mem_ker,Hom.mapH_mkH,mkH_eq_zero_iff] at hc
     rcases hc with ⟨b,hb⟩
     have hz:S.p.f (n+1) b ∈ C.Z (n+1):=by
       change C.d n (S.p.f (n+1) b)=0
       rw [← S.p.comm n b,hb,S.p_comp_i]
     exact ⟨C.mkH (n+1) (S.p.f (n+1) b) hz,S.delta_mkH n _ hz b rfl a hb.symm⟩
lemma p_mapH_zero_surj:Function.Surjective (S.p.mapH 0):=by
 intro c
 induction c using H_ind with
 | h z _ =>
   rcases S.p_surj 0 z with ⟨b,hb⟩
   have hbZ:b ∈ B.Z 0:=trivial
   exact ⟨B.mkH 0 b hbZ,by rw [Hom.mapH_mkH];congr 1⟩
lemma delta_nat {A' B' C' : Cpx R} (S' : SES A' B' C')
   (fA:Hom A A') (fB:Hom B B') (fC:Hom C C')
   (hi:∀ n x,fB.f n (S.i.f n x)=S'.i.f n (fA.f n x))
   (hp:∀ n x,fC.f n (S.p.f n x)=S'.p.f n (fB.f n x))
   (n : ℕ) :
   (fA.mapH n).comp (S.delta n)=(S'.delta n).comp (fC.mapH (n+1)):=by
 apply LinearMap.ext;intro c
 induction c using H_ind with
 | h z hz =>
   rcases S.p_surj (n+1) z with ⟨b,hb⟩
   rcases S.exists_lift_d n b (by rw [hb];exact hz) with ⟨a,ha⟩
   simp only [LinearMap.comp_apply]
   rw [S.delta_mkH n z hz b hb a ha,Hom.mapH_mkH,Hom.mapH_mkH]
   symm
   exact S'.delta_mkH n (fC.f (n+1) z) (fC.map_Z (n+1) hz)
     (fB.f (n+1) b) (by rw [← hp (n+1) b,hb])
     (fA.f n a) (by rw [← hi n a,ha,fB.comm n b])
end SES
structure SubCpx (C:Cpx R) where
 sub:∀ n,Submodule R (C.obj n)
 d_mem : ∀ n {x}, x ∈ sub (n + 1) → C.d n x ∈ sub n
namespace SubCpx
variable {C : Cpx R} (S : SubCpx C)
def toCpx:Cpx R where
 obj n:=S.sub n
 d n:=(C.d n).restrict fun _ hx=>S.d_mem n hx
 dd n:=by ext x;exact C.d_d n x.1
def incl:Hom S.toCpx C where
 f n:=(S.sub n).subtype
 comm _ _:=rfl
def quotCpx:Cpx R where
 obj n:=C.obj n ⧸ S.sub n
 d n:=Submodule.mapQ (S.sub (n+1)) (S.sub n) (C.d n) (fun _ hx=>S.d_mem n hx)
 dd n:=by
   apply LinearMap.ext;intro x
   refine Quotient.inductionOn' x fun y => ?_
   change Submodule.Quotient.mk (C.d n (C.d (n+1) y))=0
   rw [C.d_d n y];rfl
def proj:Hom C S.quotCpx where
 f n:=(S.sub n).mkQ
 comm _ _:=rfl
def ses:SES S.toCpx C S.quotCpx where
 i:=S.incl
 p:=S.proj
 i_inj _:=Subtype.val_injective
 p_surj n:=Submodule.mkQ_surjective (S.sub n)
 exact n:=by
   ext x
   change (∃ y:S.sub n,y.1=x) ↔ (S.sub n).mkQ x=0
   rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
   exact ⟨fun ⟨y,hy⟩=>hy ▸ y.2,fun hx=>⟨⟨x,hx⟩,rfl⟩⟩
end SubCpx
section FieldLemmas
variable {k : Type} [Field k]
lemma finite_of_exact {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Module.Finite k V] [Module.Finite k U]:Module.Finite k W:=by
 have h1:Module.Finite k (LinearMap.ker g):=by
   rw [← hex];exact Module.Finite.range f
 have h2:Module.Finite k (W ⧸ LinearMap.ker g) :=
   Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
 exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
lemma subsingleton_of_exact {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Subsingleton V] [Subsingleton U]:Subsingleton W:=by
 refine subsingleton_iff.mpr fun x y => ?_
 have hxy:x - y ∈ LinearMap.ker g:=Subsingleton.elim _ _
 rw [← hex] at hxy
 rcases hxy with ⟨v,hv⟩
 rw [Subsingleton.elim v 0,map_zero] at hv
 exact sub_eq_zero.mp hv.symm
lemma _H {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Module.Finite k W] :
   (Module.finrank k W : ℤ) =
     (Module.finrank k (LinearMap.range f) : ℤ)+(Module.finrank k (LinearMap.range g) : ℤ):=by
 have h:=LinearMap.finrank_range_add_finrank_ker g
 rw [← hex] at h
 omega
lemma SES.euler_add {A B C : Cpx k} (S : SES A B C) (N : ℕ)
   (hAf:∀ i,Module.Finite k (A.H i))
   (hCf:∀ i,Module.Finite k (C.H i))
   (_hA0:∀ i,N < i → Subsingleton (A.H i))
   (hC0:∀ i,N < i → Subsingleton (C.H i)) :
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (B.H i) : ℤ)) =
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (A.H i) : ℤ)) +
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (C.H i) : ℤ)):=by
 have hBf:∀ i,Module.Finite k (B.H i):=fun i =>
   have:=hAf i;have:=hCf i
   finite_of_exact (S.i.mapH i) (S.p.mapH i) (S.exact_B i)
 have hdim_A:∀ i,(Module.finrank k (A.H i) : ℤ) =
     (Module.finrank k (LinearMap.range (S.delta i)) : ℤ) +
     (Module.finrank k (LinearMap.range (S.i.mapH i)) : ℤ):=fun i=>by
   have:=hAf i
   exact _H (S.delta i) (S.i.mapH i) (S.exact_A i)
 have hdim_B:∀ i,(Module.finrank k (B.H i) : ℤ) =
     (Module.finrank k (LinearMap.range (S.i.mapH i)) : ℤ) +
     (Module.finrank k (LinearMap.range (S.p.mapH i)) : ℤ):=fun i=>by
   have:=hBf i
   exact _H (S.i.mapH i) (S.p.mapH i) (S.exact_B i)
 have hdim_C_zero:(Module.finrank k (C.H 0) : ℤ) =
     (Module.finrank k (LinearMap.range (S.p.mapH 0)) : ℤ):=by
   rw [LinearMap.range_eq_top.mpr S.p_mapH_zero_surj,finrank_top]
 have hdim_C_succ:∀ i,(Module.finrank k (C.H (i+1)) : ℤ) =
     (Module.finrank k (LinearMap.range (S.p.mapH (i+1))) : ℤ) +
     (Module.finrank k (LinearMap.range (S.delta i)) : ℤ):=fun i=>by
   have:=hCf (i+1)
   exact _H (S.p.mapH (i+1)) (S.delta i) (S.exact_C i)
 have hδN:Module.finrank k (LinearMap.range (S.delta N))=0:=by
   have:=hC0 (N+1) (by omega)
   have:Subsingleton (LinearMap.range (S.delta N)) :=
     subsingleton_iff.mpr fun a b=>by
       apply Subtype.ext
       rcases a.2 with ⟨y,hy⟩;rcases b.2 with ⟨y',hy'⟩
       rw [← hy,← hy',Subsingleton.elim y y']
   exact Module.finrank_zero_of_subsingleton
 have htel:∀ m,(∑ i ∈ Finset.range (m+1),
     (-1 : ℤ) ^ i * ((Module.finrank k (A.H i) : ℤ) - (Module.finrank k (B.H i) : ℤ) +
       (Module.finrank k (C.H i) : ℤ))) =
     (-1 : ℤ) ^ m * (Module.finrank k (LinearMap.range (S.delta m)) : ℤ):=by
   intro m
   induction m with
   | zero =>
     simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul]
     linarith [hdim_A 0,hdim_B 0,hdim_C_zero]
   | succ m ih =>
     rw [Finset.sum_range_succ,ih]
     have hpow:(-1 : ℤ) ^ (m+1) = -((-1 : ℤ) ^ m):=by ring
     rw [hpow,hdim_A (m+1),hdim_B (m+1),hdim_C_succ m]
     ring
 have hN:=htel N
 rw [hδN,Nat.cast_zero,mul_zero] at hN
 have hsplit:(∑ i ∈ Finset.range (N+1),
     (-1 : ℤ) ^ i * ((Module.finrank k (A.H i) : ℤ) - (Module.finrank k (B.H i) : ℤ) +
       (Module.finrank k (C.H i) : ℤ))) =
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (A.H i) : ℤ)) -
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (B.H i) : ℤ)) +
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (C.H i) : ℤ)):=by
   simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 linarith
lemma five_lemma
   {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type}
   [AddCommGroup A1] [Module k A1] [AddCommGroup A2] [Module k A2]
   [AddCommGroup A3] [Module k A3] [AddCommGroup A4] [Module k A4]
   [AddCommGroup A5] [Module k A5]
   [AddCommGroup B1] [Module k B1] [AddCommGroup B2] [Module k B2]
   [AddCommGroup B3] [Module k B3] [AddCommGroup B4] [Module k B4]
   [AddCommGroup B5] [Module k B5]
   (a1:A1 →ₗ[k] A2) (a2:A2 →ₗ[k] A3) (a3:A3 →ₗ[k] A4) (a4:A4 →ₗ[k] A5)
   (b1:B1 →ₗ[k] B2) (b2:B2 →ₗ[k] B3) (b3:B3 →ₗ[k] B4) (b4:B4 →ₗ[k] B5)
   (f1:A1 →ₗ[k] B1) (f2:A2 →ₗ[k] B2) (f3:A3 →ₗ[k] B3)
   (f4:A4 →ₗ[k] B4) (f5:A5 →ₗ[k] B5)
   (ha2:LinearMap.range a1=LinearMap.ker a2)
   (ha3:LinearMap.range a2=LinearMap.ker a3)
   (ha4:LinearMap.range a3=LinearMap.ker a4)
   (hb2:LinearMap.range b1=LinearMap.ker b2)
   (hb3:LinearMap.range b2=LinearMap.ker b3)
   (hb4:LinearMap.range b3=LinearMap.ker b4)
   (hsq1:∀ x,f2 (a1 x)=b1 (f1 x))
   (hsq2:∀ x,f3 (a2 x)=b2 (f2 x))
   (hsq3:∀ x,f4 (a3 x)=b3 (f3 x))
   (hsq4:∀ x,f5 (a4 x)=b4 (f4 x))
   (hf1:Function.Surjective f1)
   (hf2:Function.Bijective f2)
   (hf4:Function.Bijective f4)
   (hf5:Function.Injective f5) :
   Function.Bijective f3:=by
 constructor
 · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro x hx
   have h4:f4 (a3 x)=0:=by rw [hsq3,hx,map_zero]
   have ha3x:a3 x=0:=hf4.1 (by simpa using h4)
   have hx':x ∈ LinearMap.range a2:=by rw [ha3];exact ha3x
   rcases hx' with ⟨y,rfl⟩
   have h2:f2 y ∈ LinearMap.ker b2:=by
     change b2 (f2 y)=0;rw [← hsq2];exact hx
   rw [← hb2] at h2
   rcases h2 with ⟨z,hz⟩
   rcases hf1 z with ⟨w,rfl⟩
   have hw:a1 w=y:=hf2.1 (by rw [hsq1];exact hz)
   rw [← hw]
   have:a1 w ∈ LinearMap.ker a2:=by rw [← ha2];exact ⟨w,rfl⟩
   exact this
 · intro y
   have hy4:b3 y ∈ LinearMap.ker b4:=by
     change b4 (b3 y)=0;have:b3 y ∈ LinearMap.range b3:=⟨y,rfl⟩;rw [hb4] at this;exact this
   rcases hf4.2 (b3 y) with ⟨x4,hx4⟩
   have hx4_ker:a4 x4 ∈ LinearMap.ker f5:=by
     change f5 (a4 x4)=0;rw [hsq4,hx4];exact hy4
   have:a4 x4=0:=hf5 (by simpa using hx4_ker)
   have hx4_range:x4 ∈ LinearMap.range a3:=by rw [ha4];exact this
   rcases hx4_range with ⟨x3,rfl⟩
   have hdiff:y - f3 x3 ∈ LinearMap.ker b3:=by
     change b3 (y - f3 x3)=0;rw [map_sub,← hsq3,hx4,sub_self]
   rw [← hb3] at hdiff
   rcases hdiff with ⟨z2,hz2⟩
   rcases hf2.2 z2 with ⟨x2,rfl⟩
   refine ⟨x3+a2 x2,?_⟩
   rw [map_add,hsq2,hz2,add_sub_cancel]
end FieldLemmas
end Cpx
abbrev _cW (p : ℕ):=stdSimplex ℝ (Fin (p+1))
abbrev Sing (p : ℕ) (X:Type) [TopologicalSpace X]:=C(_cW p,X)
noncomputable def _cA {p q : ℕ} (f : Fin (p + 1) → Fin (q + 1)) : C(_cW p, _cW q) :=
 ⟨stdSimplex.map f,stdSimplex.continuous_map f⟩
@[simp]
lemma _bC {p q r : ℕ} (g : Fin (q + 1) → Fin (r + 1)) (f : Fin (p + 1) → Fin (q + 1)) :
   (_cA g).comp (_cA f)=_cA (g ∘ f):=by
 ext s j;exact congr_fun (congr_arg DFunLike.coe (stdSimplex.map_comp_apply f g s)) j
@[simp]
lemma _bW (p : ℕ):_cA (id:Fin (p+1) → Fin (p+1))=ContinuousMap.id _:=by
 ext s j;exact congr_fun (congr_arg DFunLike.coe (stdSimplex.map_id_apply s)) j
noncomputable def _cn (p : ℕ) (i:Fin (p+2)):C(_cW p,_cW (p+1)) :=
 _cA i.succAbove
lemma _bj (p : ℕ) (i:Fin (p+2)) (j:Fin (p+2)) (h:i ≤ j) :
   (_cn (p+1) j.succ).comp (_cn p i) =
   (_cn (p+1) i.castSucc).comp (_cn p j):=by
 dsimp [_cn]
 rw [_bC,_bC]
 congr 1
 funext k
 rw [Function.comp_apply,Function.comp_apply]
 simp only [Fin.succAbove]
 split_ifs with ha hb hc hd he hf hg hh
 all_goals first | rfl | (exfalso;simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.le_def] at *;omega)
def Sing.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
   {p : ℕ} (σ : Sing p X) : Sing p Y := f.comp σ
noncomputable def Sing.face {X : Type} [TopologicalSpace X] {p : ℕ}
   (σ : Sing (p+1) X) (i:Fin (p+2)):Sing p X :=
 σ.comp (_cn p i)
noncomputable def _cU (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ) :
   (Sing (p+1) X →₀ R) →ₗ[R] (Sing p X →₀ R) :=
 Finsupp.linearCombination R fun σ : Sing (p+1) X =>
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (σ.face i) 1
lemma _bF (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ)
   (σ : Sing (p+1) X) :
   _cU R X p (Finsupp.single σ 1) =
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (σ.face i) 1:=by
 simp [_cU]
lemma _aN (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ) :
   (_cU R X p).comp (_cU R X (p+1))=0:=by
 apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
 simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.zero_apply]
 have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul,map_smul]
 suffices h0:_cU R X p (_cU R X (p+1) (Finsupp.single σ 1))=0 by rw [h0,smul_zero]
 rw [_bF,map_sum]
 simp_rw [map_smul,_bF,Finset.smul_sum,smul_smul,← pow_add]
 let S:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.2.castSucc < x.1
 let T:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.1 ≤ x.2.castSucc
 have hpart:(∑ j:Fin (p+3),∑ i:Fin (p+2),
     (-1:R) ^ (j.val+i.val) • Finsupp.single ((σ.face j).face i) (1:R)) =
     (∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R)) +
     (∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R)):=by
   rw [← Fintype.sum_prod_type',← Finset.sum_union]
   · congr 1;ext ⟨j,i⟩;simp only [S,T,Finset.mem_union,Finset.mem_filter,
       Finset.mem_univ,true_and];exact iff_of_true trivial (lt_or_ge i.castSucc j)
   · rw [Finset.disjoint_left];intro ⟨j,i⟩ hS hT
     simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hS hT
     exact not_le_of_gt hS hT
 rw [hpart]
 have hbij:∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R) =
     -∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R):=by
   rw [← Finset.sum_neg_distrib]
   refine Finset.sum_bij (fun x hx=>(x.2.castSucc,x.1.pred (by
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
     intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx))) ?_ ?_ ?_ ?_
   · intro ⟨j,i⟩ hx
     simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
     have hlt:i.val < j.val:=hx
     change i.val ≤ j.val - 1;omega
   · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
     simp only [Prod.mk.injEq] at heq
     exact Prod.ext (by simpa using congrArg Fin.succ heq.2) (Fin.castSucc_injective _ heq.1)
   · intro ⟨j,i⟩ hy
     simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at hy
     have hne:j ≠ Fin.last (p+2):=by
       intro h;have hj:j.val=p+2:=congrArg Fin.val h
       have hi:i.val < p+2:=i.isLt
       have:j.val ≤ i.val:=hy;omega
     refine ⟨(i.succ,j.castPred hne),?_,by ext <;> simp⟩
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
     simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.coe_castPred]
     exact Nat.lt_succ_of_le hy
   · intro ⟨j,i⟩ hx
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
     set j':Fin (p+2):=j.pred (by intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx)
     have hjj:j=j'.succ:=(Fin.succ_pred j _).symm
     have hlt:i.val < j.val:=hx
     have hle:i ≤ j':=by
       change i.val ≤ j.val - 1;omega
     have hface:(σ.face j).face i=(σ.face i.castSucc).face j':=by
       dsimp [Sing.face]
       rw [hjj]
       change σ.comp ((_cn (p+1) j'.succ).comp (_cn p i)) =
              σ.comp ((_cn (p+1) i.castSucc).comp (_cn p j'))
       rw [_bj p i j' hle]
     have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.castSucc.val+j'.val)):=by
       have hjv:j.val=j'.val+1:=by rw [hjj];rfl
       rw [hjv,Fin.val_castSucc,show j'.val+1+i.val=(i.val+j'.val)+1 by omega,
         pow_succ,mul_neg_one]
     rw [hface,hsign,neg_smul]
 rw [hbij,neg_add_cancel]
noncomputable abbrev SingCpx (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]:Cpx R where
 obj p:=Sing p X →₀ R
 add _:=inferInstance
 mod _:=inferInstance
 d p:=_cU R X p
 dd p:=_aN R X p
noncomputable def SingCpx.map (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) :
   Cpx.Hom (SingCpx R X) (SingCpx R Y) where
 f p:=Finsupp.lmapDomain R R (Sing.map f)
 comm p x:=by
   have:(Finsupp.lmapDomain R R (Sing.map f)).comp (_cU R X p) =
       (_cU R Y p).comp (Finsupp.lmapDomain R R (Sing.map f)):=by
     apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
     simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single]
     have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     have hsm':Finsupp.single (Sing.map f σ) r=r • Finsupp.single (Sing.map f σ) (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [hsm,hsm',map_smul,_bF,Finsupp.mapDomain_smul,map_smul,_bF,
         Finsupp.mapDomain_finsetSum]
     congr 1
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [Finsupp.mapDomain_smul,Finsupp.mapDomain_single]
     rfl
   exact _lCF this x
@[simp]
lemma SingCpx.map_id (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   SingCpx.map R (ContinuousMap.id X)=Cpx.Hom.id (SingCpx R X):=by
 apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
 simp [SingCpx.map,Sing.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
lemma SingCpx.map_comp (R : Type) [CommRing R] {X Y Z : Type}
   [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
   (g:C(Y,Z)) (f:C(X,Y)) :
   SingCpx.map R (g.comp f)=Cpx.Hom.comp (SingCpx.map R g) (SingCpx.map R f):=by
 apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
 simp [SingCpx.map,Sing.map,Cpx.Hom.comp,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
   ContinuousMap.comp_assoc]
abbrev SingH (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X]:Type :=
 (SingCpx R X).H n
noncomputable def SingH.map (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) :
   SingH R n X →ₗ[R] SingH R n Y :=
 (SingCpx.map R f).mapH n
@[simp]
lemma SingH.map_id (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X] :
   SingH.map R n (ContinuousMap.id X)=LinearMap.id:=by
 change (SingCpx.map R (ContinuousMap.id X)).mapH n=LinearMap.id
 rw [SingCpx.map_id,Cpx.Hom.mapH_id]
lemma SingH.map_comp (R : Type) [CommRing R] (n : ℕ) {X Y Z : Type}
   [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
   (g:C(Y,Z)) (f:C(X,Y)) :
   SingH.map R n (g.comp f)=(SingH.map R n g).comp (SingH.map R n f):=by
 change (SingCpx.map R (g.comp f)).mapH n=_
 rw [SingCpx.map_comp,Cpx.Hom.mapH_comp];rfl
noncomputable def SingH.congr (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (e:X ≃ₜ Y) :
   SingH R n X ≃ₗ[R] SingH R n Y :=
 LinearEquiv.ofLinearMap (SingH.map R n ⟨e,e.continuous⟩)
   (SingH.map R n ⟨e.symm,e.symm.continuous⟩)
   (by rw [← SingH.map_comp];convert SingH.map_id R n Y;ext x;simp)
   (by rw [← SingH.map_comp];convert SingH.map_id R n X;ext x;simp)
def _ch (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ):Submodule R (Sing p X →₀ R) where
 carrier := {c | ∀ σ, c σ ≠ 0 → Set.range σ ⊆ A}
 zero_mem':=by simp
 add_mem' := fun {x y} hx hy σ hσ => by
   by_cases h1:x σ = 0
   · exact hy σ (by simpa [h1] using hσ)
   · exact hx σ h1
 smul_mem':=fun r x hx σ hσ =>
   hx σ fun h0=>hσ (by simp [h0])
@[simp]
lemma _bm (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ) (c:Sing p X →₀ R) :
   c ∈ _ch R A p ↔ ∀ σ,c σ ≠ 0 → Set.range σ ⊆ A:=Iff.rfl
noncomputable def _bI (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X):Cpx.SubCpx (SingCpx R X) where
 sub p:=_ch R A p
 d_mem p {x} hx := by
   classical
   let x':Sing (p+1) X →₀ R:=x
   intro τ hτ
   have hτs : τ ∈ (_cU R X p x').support:=Finsupp.mem_support_iff.mpr hτ
   have hxsum:x'=∑ σ ∈ x'.support,Finsupp.single σ (x' σ):=(Finsupp.sum_single x').symm
   rw [hxsum,map_sum] at hτs
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτs) with ⟨σ,hσ,hτ'⟩
   have hsm:Finsupp.single σ (x' σ)=x' σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF] at hτ'
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hτ')) with ⟨i,_,hi⟩
   have hτeq : τ = σ.face i:=by
     by_contra h
     have:=Finsupp.support_smul hi
     simp [Finsupp.mem_support_iff,h] at this
   subst hτeq
   rintro _ ⟨t,rfl⟩
   exact hx σ (_fMS hσ) ⟨_cn p i t,rfl⟩
def _bR {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
 ⟨Subtype.val,continuous_subtype_val⟩
noncomputable def _bG (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X):Cpx.Hom (SingCpx R A) (_bI R A).toCpx where
 f p :=
   { toFun := fun c => ⟨Finsupp.lmapDomain R R (Sing.map (_bR A)) c, by
       classical
       intro τ hτ
       have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR A)) (c:Sing p A →₀ R)).support :=
         Finsupp.mem_support_iff.mpr hτ
       rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,_,rfl⟩
       rintro _ ⟨t,rfl⟩;exact (σ t).2⟩
     map_add':=fun x y=>Subtype.ext (map_add _ x y)
     map_smul':=fun r x=>Subtype.ext (map_smul _ r x) }
 comm p x:=Subtype.ext ((SingCpx.map R (_bR A)).comm p x)
lemma _Q (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ):Function.Bijective ((_bG R A).f p):=by
 classical
 constructor
 · intro x y h
   have hv:Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) x =
             Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) y :=
     congrArg Subtype.val h
   have hinj:Function.Injective (Sing.map (_bR A) (p:=p)):=by
     intro σ τ hst;ext t;exact congrArg (fun f:Sing p X=>f t) hst
   exact Finsupp.mapDomain_injective hinj hv
 · rintro ⟨c,hc⟩
   let c':Sing p X →₀ R:=c
   have:∃ x:Sing p A →₀ R,
       Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) x=c':=by
     let lift (σ : Sing p X) (hσ : σ ∈ c'.support):Sing p A :=
       ⟨fun t=>⟨σ t,hc σ (_fMS hσ) ⟨t,rfl⟩⟩,
        σ.continuous.subtype_mk _⟩
     refine ⟨∑ σ ∈ c'.support.attach,
       Finsupp.single (lift σ.1 σ.2) (c' σ.1),?_⟩
     rw [map_sum]
     conv_rhs=>rw [← Finsupp.sum_single c']
     change (∑ σ ∈ c'.support.attach,Finsupp.mapDomain (Sing.map (_bR A))
         (Finsupp.single (lift σ.1 σ.2) (c' σ.1))) =
       ∑ σ ∈ c'.support,Finsupp.single σ (c' σ)
     rw [← Finset.sum_attach c'.support (fun σ => Finsupp.single σ (c' σ))]
     refine Finset.sum_congr rfl fun σ _ => ?_
     rw [Finsupp.mapDomain_single];rfl
   rcases this with ⟨x,hx⟩
   exact ⟨x,Subtype.ext hx⟩
noncomputable def RelCpx (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (A:Set X) :
   Cpx R :=
 (_bI R A).quotCpx
abbrev RelH (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X] (A:Set X):Type :=
 (RelCpx R X A).H n
noncomputable def RelCpx.map (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
   (f:C(X,Y)) (hf:Set.MapsTo f A B):Cpx.Hom (RelCpx R X A) (RelCpx R Y B) where
 f p:=Submodule.mapQ _ _ (Finsupp.lmapDomain R R (Sing.map f)) (by
   classical
   intro c hc
   change ∀ τ,(Finsupp.mapDomain (Sing.map f) c) τ ≠ 0 → Set.range τ ⊆ B
   intro τ hτ
   have hτs : τ ∈ (Finsupp.mapDomain (Sing.map f) c).support:=Finsupp.mem_support_iff.mpr hτ
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
   rintro _ ⟨t,rfl⟩
   exact hf (hc σ (_fMS hσ) ⟨t,rfl⟩))
 comm p x:=by
   refine Quotient.inductionOn' x fun c => ?_
   change Submodule.Quotient.mk ((SingCpx.map R f).f p ((SingCpx R X).d p c)) =
          Submodule.Quotient.mk ((SingCpx R Y).d p ((SingCpx.map R f).f (p+1) c))
   rw [(SingCpx.map R f).comm p c]
noncomputable def RelH.map (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
   (f:C(X,Y)) (hf:Set.MapsTo f A B):RelH R n X A →ₗ[R] RelH R n Y B :=
 (RelCpx.map R f hf).mapH n
def _cq (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ):Submodule R (Sing p X →₀ R) where
 carrier := {c | ∀ σ, c σ ≠ 0 → ∃ i : ι, Set.range σ ⊆ 𝒰 i}
 zero_mem':=by simp
 add_mem' := fun {x y} hx hy σ hσ => by
   by_cases h1:x σ = 0
   · exact hy σ (by simpa [h1] using hσ)
   · exact hx σ h1
 smul_mem':=fun r x hx σ hσ =>
   hx σ fun h0=>hσ (by simp [h0])
@[simp]
lemma _bD (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) (c:Sing p X →₀ R) :
   c ∈ _cq R 𝒰 p ↔ ∀ σ,c σ ≠ 0 → ∃ i : ι,Set.range σ ⊆ 𝒰 i:=Iff.rfl
noncomputable def _bQ (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X):Cpx.SubCpx (SingCpx R X) where
 sub p:=_cq R 𝒰 p
 d_mem p {x} hx := by
   classical
   let x':Sing (p+1) X →₀ R:=x
   intro τ hτ
   have hτs : τ ∈ (_cU R X p x').support:=Finsupp.mem_support_iff.mpr hτ
   have hxsum:x'=∑ σ ∈ x'.support,Finsupp.single σ (x' σ):=(Finsupp.sum_single x').symm
   rw [hxsum,map_sum] at hτs
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτs) with ⟨σ,hσ,hτ'⟩
   have hsm:Finsupp.single σ (x' σ)=x' σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF] at hτ'
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hτ')) with ⟨j,_,hj⟩
   have hτeq : τ = σ.face j:=by
     by_contra h
     have:=Finsupp.support_smul hj
     simp [Finsupp.mem_support_iff,h] at this
   subst hτeq
   rcases hx σ (_fMS hσ) with ⟨i,hi⟩
   refine ⟨i,?_⟩
   rintro _ ⟨t,rfl⟩
   exact hi ⟨_cn p j t,rfl⟩
lemma _aI (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (p : ℕ) :
   _cq R (fun b:Bool=>if b then A else B) p =
   _ch R A p ⊔ _ch R B p:=by
 classical
 ext c
 constructor
 · intro hc
   rw [← Finsupp.sum_single c]
   change (∑ σ ∈ c.support,Finsupp.single σ (c σ)) ∈ _ch R A p ⊔ _ch R B p
   refine Submodule.sum_mem _ fun σ hσ => ?_
   rcases hc σ (_fMS hσ) with ⟨b,hb⟩
   cases b with
   | true =>
     exact Submodule.mem_sup_left fun τ hτ => by
       have : τ = σ := by by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
       subst this;exact hb
   | false =>
     exact Submodule.mem_sup_right fun τ hτ => by
       have : τ = σ := by by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
       subst this;exact hb
 · intro hc
   rw [Submodule.mem_sup] at hc
   rcases hc with ⟨a,ha,b,hb,rfl⟩
   intro σ hσ
   by_cases h1:a σ = 0
   · exact ⟨false,hb σ (by simpa [h1] using hσ)⟩
   · exact ⟨true,ha σ h1⟩
lemma _b5 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (p : ℕ) :
   _ch R A p ⊓ _ch R B p=_ch R (A ∩ B) p:=by
 ext c
 simp only [Submodule.mem_inf,_bm,Set.subset_inter_iff]
 exact ⟨fun ⟨ha,hb⟩ σ hσ => ⟨ha σ hσ,hb σ hσ⟩,fun h=>⟨fun σ hσ => (h σ hσ).1,fun σ hσ => (h σ hσ).2⟩⟩
noncomputable def _cB (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R where
 obj p:=_ch R A p × _ch R B p
 d p:=LinearMap.prodMap ((_bI R A).toCpx.d p) ((_bI R B).toCpx.d p)
 dd p:=by
   apply LinearMap.ext;rintro ⟨a,b⟩
   exact Prod.ext (Subtype.ext (_lCF (_aN R X p) a.1))
                  (Subtype.ext (_lCF (_aN R X p) b.1))
noncomputable def _cC (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) :
   Cpx.SES (_bI R (A ∩ B)).toCpx (_cB R A B)
     (_bQ R (fun b:Bool=>if b then A else B)).toCpx where
 i :=
   { f := fun p =>
       { toFun := fun z =>
           (⟨z.1,fun σ hσ _ ha=>(z.2 σ hσ ha).1⟩,
            ⟨z.1,fun σ hσ _ ha=>(z.2 σ hσ ha).2⟩)
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 p :=
   { f := fun p =>
       { toFun := fun x =>
           ⟨x.1.1 - x.2.1,fun σ hσ => by
             by_cases h1:x.1.1 σ = 0
             · exact ⟨false,x.2.2 σ (by simpa [h1] using hσ)⟩
             · exact ⟨true,x.1.2 σ h1⟩⟩
         map_add':=fun x y=>Subtype.ext (by
           change (x.1.1+y.1.1) - (x.2.1+y.2.1)=(x.1.1 - x.2.1)+(y.1.1 - y.2.1);abel)
         map_smul':=fun r x=>Subtype.ext (by
           change (r • x.1.1) - (r • x.2.1)=r • (x.1.1 - x.2.1);rw [smul_sub]) }
     comm:=fun p x=>Subtype.ext (by
       change _cU R X p x.1.1 - _cU R X p x.2.1=_cU R X p (x.1.1 - x.2.1)
       rw [map_sub]) }
 i_inj p z1 z2 h:=Subtype.ext (congrArg (fun x=>x.1.1) h)
 p_surj p c:=by
   have hc:(c.1:Sing p X →₀ R) ∈ _ch R A p ⊔ _ch R B p:=by
     have h2:(c.1:Sing p X →₀ R) ∈ _cq R (fun b:Bool=>if b then A else B) p:=c.2
     rwa [_aI] at h2
   obtain ⟨a,ha,b,hb,hab⟩:=(Submodule.mem_sup (p:=_ch R A p) (p':=_ch R B p)).mp hc
   refine ⟨(⟨a,ha⟩,⟨-b,Submodule.neg_mem _ hb⟩),?_⟩
   exact Subtype.ext (by change a - (-b) = c.1; rw [sub_neg_eq_add]; exact hab)
 exact p:=by
   ext ⟨a,b⟩
   constructor
   · rintro ⟨z,hz⟩
     refine Subtype.ext ?_
     change a.1 - b.1=0
     have h1:(z.1:Sing p X →₀ R)=a.1:=congrArg (fun x=>x.1.1) hz
     have h2:(z.1:Sing p X →₀ R)=b.1:=congrArg (fun x=>x.2.1) hz
     rw [← h1,← h2];exact sub_self _
   · intro hab
     have hab':a.1 - b.1=0:=congrArg Subtype.val hab
     have heq:a.1=b.1:=sub_eq_zero.mp hab'
     refine ⟨⟨a.1,fun σ hσ _ hx=>⟨a.2 σ hσ hx,b.2 σ (by rwa [← heq]) hx⟩⟩,?_⟩
     exact Prod.ext (Subtype.ext rfl) (Subtype.ext heq)
lemma _E (R:Type) [CommRing R] (n : ℕ) (X:Type)
   [TopologicalSpace X] [IsEmpty X]:Subsingleton (SingH R n X):=by
 have hne:IsEmpty (Sing n X) :=
   ⟨fun σ => IsEmpty.false (σ ⟨Pi.single (0:Fin (n+1)) (1 : ℝ),
     ⟨fun i=>by simp [Pi.single_apply];split_ifs <;> norm_num,by simp⟩⟩)⟩
 have hsub:Subsingleton (Sing n X →₀ R) :=
   subsingleton_iff.mpr fun f g=>by ext σ;exact IsEmpty.elim hne σ
 refine subsingleton_iff.mpr fun a b => ?_
 induction a using Cpx.H_ind with | h x hx =>
 induction b using Cpx.H_ind with | h y hy =>
 congr 1;exact hsub.elim x y
noncomputable def aug (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   (Sing 0 X →₀ R) →ₗ[R] R :=
 Finsupp.linearCombination R (fun _:Sing 0 X=>(1:R))
lemma _bS (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   (x:Sing 1 X →₀ R):aug R X (_cU R X 0 x)=0:=by
 have:(aug R X).comp (_cU R X 0)=0:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp [aug,_cU,Fin.sum_univ_two]
 exact _lCF this x
noncomputable def _cZ (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   SingH R 0 X →ₗ[R] R :=
 Submodule.liftQ _ ((aug R X).comp ((SingCpx R X).Z 0).subtype) (by
   rintro ⟨x,hx⟩ hx'
   rcases hx' with ⟨y,rfl⟩
   exact _bS R X y)
@[simp]
lemma _ci (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   (x:Sing 0 X →₀ R) (hx:x ∈ (SingCpx R X).Z 0) :
   _cZ R X ((SingCpx R X).mkH 0 x hx)=aug R X x:=rfl
lemma _bw (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) (c:SingH R 0 X) :
   _cZ R Y (SingH.map R 0 f c)=_cZ R X c:=by
 induction c using Cpx.H_ind with | h x hx =>
 change aug R Y (Finsupp.lmapDomain R R (Sing.map f) x)=aug R X x
 have:(aug R Y).comp (Finsupp.lmapDomain R R (Sing.map f))=aug R X:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp [aug,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
 exact _lCF this x
noncomputable def _b6 (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   [PathConnectedSpace X]:SingH R 0 X ≃ₗ[R] R:=by
 let x₀ : X:=Classical.arbitrary X
 let σ₀ : Sing 0 X:=ContinuousMap.const _ x₀
 have hbij:Function.Bijective (_cZ R X):=by
   constructor
   · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
     intro c hc
     induction c using Cpx.H_ind with | h x hx =>
     rw [LinearMap.mem_ker] at hc
     change aug R X x=0 at hc
     rw [Cpx.mkH_eq_zero_iff]
     have hconn:∀ σ : Sing 0 X,
         Finsupp.single σ (1:R) - Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0:=by
       intro σ
       let e0:_cW 0:=⟨fun _=>1,by simp [stdSimplex]⟩
       obtain ⟨γ⟩:=PathConnectedSpace.joined x₀ (σ e0)
       let τ : Sing 1 X :=
         γ.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,stdSimplexHomeomorphUnitInterval.continuous⟩
       refine ⟨Finsupp.single τ 1,?_⟩
       change _cU R X 0 (Finsupp.single τ 1)=_
       rw [_bF,Fin.sum_univ_two]
       simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul]
       have hf0 : τ.face 0 = σ := by
         ext s
         have hs:s=e0:=by
           ext i;fin_cases i
           have:=s.2.2;simp [e0] at this ⊢
         subst hs
         change γ (stdSimplexHomeomorphUnitInterval (_cn 0 0 e0)) = σ e0
         have:stdSimplexHomeomorphUnitInterval (_cn 0 0 e0)=1:=by
           apply Subtype.ext;change (_cn 0 0 e0) 1=1
           simp [_cn,_cA,stdSimplex.map_coe,e0,FunOnFinite.linearMap_apply_apply]
           have : ({x ∈ ({0} : Finset (Fin 1)) | x.succ = 1} : Finset (Fin 1)) = {0} := by decide
           rw [this];simp
         rw [this,γ.target]
       have hf1 : τ.face 1 = σ₀ := by
         ext s
         change γ (stdSimplexHomeomorphUnitInterval (_cn 0 1 s))=x₀
         have:stdSimplexHomeomorphUnitInterval (_cn 0 1 s)=0:=by
           apply Subtype.ext;change (_cn 0 1 s) 1=0
           simp [_cn,_cA,stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
         rw [this,γ.source]
       rw [hf0,hf1,← sub_eq_add_neg]
     let x':Sing 0 X →₀ R:=x
     have hsub:x' - aug R X x' • Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0:=by
       have hxsum:x'=∑ σ ∈ x'.support,x' σ • Finsupp.single σ (1:R):=by
         conv_lhs=>rw [← Finsupp.sum_single x']
         change (∑ σ ∈ x'.support,Finsupp.single σ (x' σ))=_
         refine Finset.sum_congr rfl fun σ _=>by
           rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       have haug:aug R X x'=∑ σ ∈ x'.support,x' σ := by
         conv_lhs=>rw [hxsum,map_sum]
         refine Finset.sum_congr rfl fun σ _=>by simp [aug]
       change x' - aug R X x' • Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0
       have heq_sub:x' - aug R X x' • Finsupp.single σ₀ (1:R) =
           ∑ σ ∈ x'.support,x' σ • (Finsupp.single σ (1:R) - Finsupp.single σ₀ (1:R)):=by
         rw [haug,Finset.sum_smul]
         calc x' - ∑ σ ∈ x'.support,x' σ • Finsupp.single σ₀ (1:R)
             = (∑ σ ∈ x'.support,x' σ • Finsupp.single σ (1:R)) -
               ∑ σ ∈ x'.support,x' σ • Finsupp.single σ₀ (1:R):=congrArg (· - _) hxsum
           _=∑ σ ∈ x'.support,(x' σ • Finsupp.single σ (1:R) -
                 x' σ • Finsupp.single σ₀ (1:R)):=(Finset.sum_sub_distrib _ _).symm
           _=_:=Finset.sum_congr rfl fun σ _=>(smul_sub _ _ _).symm
       rw [heq_sub]
       exact Submodule.sum_mem _ fun σ _=>Submodule.smul_mem _ _ (hconn σ)
     have hc':aug R X x'=0:=hc
     rwa [hc',zero_smul,sub_zero] at hsub
   · intro r
     exact ⟨(SingCpx R X).mkH 0 (r • Finsupp.single σ₀ 1) trivial,by
       change aug R X (r • Finsupp.single σ₀ 1)=r
       simp [aug]⟩
 exact LinearEquiv.ofBijective (_cZ R X) hbij
private lemma _bB {R α M : Type} [CommRing R] [AddCommGroup M] [Module R M]
   {f g : (α →₀ R) →ₗ[R] M} (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
 Finsupp.lhom_ext' fun a=>LinearMap.ext_ring (h a)
def _cb (p : ℕ) (j:Fin (p+1)) (k:Fin (p+2)):Fin (p+1) :=
 if h:k.val ≤ j.val then ⟨k.val,Nat.lt_succ_of_le (le_trans h (Nat.le_of_lt_succ j.isLt))⟩
 else ⟨k.val - 1,by omega⟩
noncomputable def _cd (p : ℕ) (j:Fin (p+1)):C(_cW (p+1),unitInterval) where
 toFun t:=⟨∑ k:Fin (p+2),if j.val < k.val then t k else 0,by
   constructor
   · exact Finset.sum_nonneg fun k _=>by split_ifs;exact t.2.1 k;exact le_rfl
   · calc ∑ k:Fin (p+2),(if j.val < k.val then t k else 0)
         ≤ ∑ k:Fin (p+2),t k:=Finset.sum_le_sum fun k _=>by
           split_ifs;exact le_rfl;exact t.2.1 k
       _=1:=t.2.2⟩
 continuous_toFun:=Continuous.subtype_mk (continuous_finsetSum _ fun k _=>by
   split_ifs
   · exact (continuous_apply k).comp continuous_subtype_val
   · exact continuous_const) _
noncomputable def _cc (p : ℕ) (j:Fin (p+1)):C(_cW (p+1),unitInterval × _cW p) :=
 (_cd p j).prodMk (_cA (_cb p j))
lemma _P {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
   (P:Fin (b+1) → Prop) [DecidablePred P] (t:_cW a) :
   (∑ k:Fin (b+1),if P k then (stdSimplex.map f t) k else 0) =
   ∑ m:Fin (a+1),if P (f m) then t m else 0:=by
 have hcoord:∀ k:Fin (b+1),(stdSimplex.map f t) k =
     ∑ m:Fin (a+1),if f m=k then t m else 0:=by
   intro k
   change (FunOnFinite.linearMap ℝ ℝ f) t k=_
   simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
 simp_rw [hcoord]
 trans ∑ m:Fin (a+1),∑ k:Fin (b+1),if P k then (if f m=k then t m else 0) else 0
 · trans ∑ k:Fin (b+1),∑ m:Fin (a+1),if P k then (if f m=k then t m else 0) else 0
   · refine Finset.sum_congr rfl fun k _=>by split_ifs <;> simp
   · exact Finset.sum_comm
 · refine Finset.sum_congr rfl fun m _=>by
     trans ∑ k:Fin (b+1),if f m=k then (if P k then t m else 0) else 0
     · refine Finset.sum_congr rfl fun k _=>by split_ifs <;> rfl
     · simp [Finset.sum_ite_eq]
lemma _i {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:i.val < j.val) :
   _cb (p+1) j ∘ i.succAbove =
   (⟨i.val,by omega⟩:Fin (p+2)).succAbove ∘ _cb p (⟨j.val - 1,by omega⟩:Fin (p+1)):=by
 funext k;apply Fin.ext
 have hv1:(i.succAbove k).val=if k.val < i.val then k.val else k.val+1:=by
   dsimp [Fin.succAbove];by_cases hk:k.castSucc < i
   · have:k.val < i.val:=hk;simp [hk,this]
   · have:¬ k.val < i.val:=hk;simp [hk,this]
 have hv2:∀ m:Fin (p+1),
     ((⟨i.val,by omega⟩:Fin (p+2)).succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   intro m;dsimp [Fin.succAbove];by_cases hm:m.castSucc < ⟨i.val,by omega⟩
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 dsimp [Function.comp_apply,_cb]
 rw [hv2]
 by_cases h1:(i.succAbove k).val ≤ j.val <;> by_cases h2:k.val ≤ j.val - 1
 · simp only [h2,↓reduceDIte,hv1]
   split_ifs <;> dsimp only <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · simp only [h2,↓reduceDIte,hv1]
   by_cases hki:k.val < i.val
   · rw [hv1,if_pos hki] at h1;exfalso;omega
   · rw [hv1,if_neg hki] at h1
     simp only [hki,↓reduceIte,show ¬ k.val+1 ≤ j.val by omega,↓reduceDIte,
       show ¬ k.val - 1 < i.val by omega];omega
lemma _h {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:j.val+1 < i.val) :
   _cb (p+1) j ∘ i.succAbove =
   (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove ∘ _cb p (⟨j.val,by omega⟩:Fin (p+1)):=by
 funext k;apply Fin.ext
 have hv1:(i.succAbove k).val=if k.val < i.val then k.val else k.val+1:=by
   dsimp [Fin.succAbove];by_cases hk:k.castSucc < i
   · have:k.val < i.val:=hk;simp [hk,this]
   · have:¬ k.val < i.val:=hk;simp [hk,this]
 have hv2:∀ m:Fin (p+1),
     ((⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove m).val=if m.val < i.val - 1 then m.val else m.val+1:=by
   intro m;dsimp [Fin.succAbove];by_cases hm:m.castSucc < ⟨i.val - 1,by omega⟩
   · have:m.val < i.val - 1:=hm;simp [hm,this]
   · have:¬ m.val < i.val - 1:=hm;simp [hm,this]
 dsimp [Function.comp_apply,_cb]
 rw [hv2]
 by_cases h1:(i.succAbove k).val ≤ j.val <;> by_cases h2:k.val ≤ j.val
 · simp only [h1,h2,↓reduceDIte];rw [hv1];split_ifs <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · simp only [h1,h2,↓reduceDIte];rw [hv1];split_ifs <;> omega
lemma _x {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:i.val < j.val) :
   (_cd (p+1) j).comp (_cn (p+1) i) =
   _cd p (⟨j.val - 1,by omega⟩:Fin (p+1)):=by
 ext t
 change (∑ k:Fin (p+3),if j.val < k.val then (stdSimplex.map i.succAbove t) k else 0) =
        (∑ m:Fin (p+2),if j.val - 1 < m.val then t m else 0)
 rw [_P]
 refine Finset.sum_congr rfl fun m _ => ?_
 have hv:(i.succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   dsimp [Fin.succAbove];by_cases hm:m.castSucc < i
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 have:(j.val < (i.succAbove m).val) ↔ (j.val - 1 < m.val):=by rw [hv];split_ifs <;> omega
 simp [this]
lemma _w {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:j.val+1 < i.val) :
   (_cd (p+1) j).comp (_cn (p+1) i) =
   _cd p (⟨j.val,by omega⟩:Fin (p+1)):=by
 ext t
 change (∑ k:Fin (p+3),if j.val < k.val then (stdSimplex.map i.succAbove t) k else 0) =
        (∑ m:Fin (p+2),if j.val < m.val then t m else 0)
 rw [_P]
 refine Finset.sum_congr rfl fun m _ => ?_
 have hv:(i.succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   dsimp [Fin.succAbove];by_cases hm:m.castSucc < i
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 have:(j.val < (i.succAbove m).val) ↔ (j.val < m.val):=by rw [hv];split_ifs <;> omega
 simp [this]
lemma _aa {p : ℕ} :
   (_cc p 0).comp (_cn p 0) =
   (ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id _):=by
 ext t k
 · change (∑ r:Fin (p+2),if 0 < r.val then (stdSimplex.map (0:Fin (p+2)).succAbove t) r else 0)=1
   rw [_P]
   have h1:∀ m:Fin (p+1),0 < ((0:Fin (p+2)).succAbove m).val:=fun m=>by
     simp
   simp_rw [if_pos (h1 _)]
   exact t.2.2
 · change ((_cA (_cb p 0)).comp (_cA (0:Fin (p+2)).succAbove) t) k=t k
   rw [_bC]
   have hid:_cb p 0 ∘ (0:Fin (p+2)).succAbove=id:=by
     funext m;ext;simp [_cb]
   rw [hid,_bW];rfl
lemma _9 {p : ℕ} :
   (_cc p (Fin.last p)).comp (_cn p (Fin.last (p+1))) =
   (ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id _):=by
 ext t k
 · change (∑ r:Fin (p+2),if p < r.val then (stdSimplex.map (Fin.last (p+1)).succAbove t) r else 0)=0
   rw [_P]
   refine Finset.sum_eq_zero fun m _ => ?_
   have hm:¬ p < ((Fin.last (p+1)).succAbove m).val:=by simp [Fin.succAbove_last];omega
   exact if_neg hm
 · change ((_cA (_cb p (Fin.last p))).comp (_cA (Fin.last (p+1)).succAbove) t) k=t k
   rw [_bC]
   have hid:_cb p (Fin.last p) ∘ (Fin.last (p+1)).succAbove=id:=by
     funext m;ext;simp [_cb,Fin.succAbove_last,Nat.le_of_lt_succ m.isLt]
   rw [hid,_bW];rfl
lemma _al {p : ℕ} (j : Fin p) :
   (_cc p j.castSucc).comp (_cn p j.succ.castSucc) =
   (_cc p j.succ).comp (_cn p j.succ.castSucc):=by
 ext t k
 · change (∑ r:Fin (p+2),if j.val < r.val then (stdSimplex.map j.succ.castSucc.succAbove t) r else 0) =
          (∑ r:Fin (p+2),if j.val+1 < r.val then (stdSimplex.map j.succ.castSucc.succAbove t) r else 0)
   rw [_P,_P]
   refine Finset.sum_congr rfl fun m _ => ?_
   have hne:(j.succ.castSucc.succAbove m).val ≠ j.val+1 :=
     fun h=>Fin.succAbove_ne j.succ.castSucc m (Fin.ext h)
   have hiff:(j.val < (j.succ.castSucc.succAbove m).val) ↔ (j.val+1 < (j.succ.castSucc.succAbove m).val):=by omega
   by_cases hc:j.val < (j.succ.castSucc.succAbove m).val
   · rw [if_pos hc,if_pos (hiff.mp hc)]
   · rw [if_neg hc,if_neg (mt hiff.mpr hc)]
 · change ((_cA (_cb p j.castSucc)).comp (_cA j.succ.castSucc.succAbove) t) k =
          ((_cA (_cb p j.succ)).comp (_cA j.succ.castSucc.succAbove) t) k
   rw [_bC,_bC]
   have hfun:_cb p j.castSucc ∘ j.succ.castSucc.succAbove =
       _cb p j.succ ∘ j.succ.castSucc.succAbove:=by
     funext m;apply Fin.ext
     dsimp [_cb]
     have hne:(j.succ.castSucc.succAbove m).val ≠ j.val+1 :=
       fun h=>Fin.succAbove_ne j.succ.castSucc m (Fin.ext h)
     split_ifs <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
   rw [hfun]
noncomputable def _bn (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (H:C(unitInterval × X,Y)) :
   Cpx.Homotopy
     (SingCpx.map R (H.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id X))))
     (SingCpx.map R (H.comp ((ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id X)))) where
 s p:=Finsupp.linearCombination R fun σ : Sing p X =>
   ∑ j:Fin (p+1),(-1:R) ^ j.val •
     Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc p j))) 1
 zero x:=by
   have:((SingCpx R Y).d 0).comp (Finsupp.linearCombination R fun σ : Sing 0 X =>
     ∑ j:Fin 1,(-1:R) ^ j.val •
       Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 j))) 1) =
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f 0 -
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f 0:=by
     apply _bB;intro σ
     have h0:Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 0))) 0 =
         Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ := by
       dsimp [Sing.face,Sing.map]
       have hp:=_aa (p:=0)
       ext t;exact congrArg H (congrArg (fun f=>((ContinuousMap.id unitInterval).prodMap σ) (f t)) hp)
     have h1:Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 0))) 1 =
         Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ := by
       dsimp [Sing.face,Sing.map]
       have hp:=_9 (p:=0)
       ext t;exact congrArg H (congrArg (fun f=>((ContinuousMap.id unitInterval).prodMap σ) (f t)) hp)
     change _cU R Y 0 (Finsupp.linearCombination R _ (Finsupp.single σ 1)) =
       (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f 0 (Finsupp.single σ 1) -
       (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f 0 (Finsupp.single σ 1)
     rw [Finsupp.linearCombination_single,one_smul,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,
       _bF,Fin.sum_univ_two,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,
       h0,h1,← sub_eq_add_neg]
     simp only [one_smul,SingCpx.map,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
   exact _lCF this x
 succ p x:=by
   let P (q : ℕ):(Sing q X →₀ R) →ₗ[R] (Sing (q+1) Y →₀ R) :=
     Finsupp.linearCombination R fun σ : Sing q X =>
       ∑ j:Fin (q+1),(-1:R) ^ j.val •
         Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc q j))) 1
   have hmain:(_cU R Y (p+1)).comp (P (p+1))+(P p).comp (_cU R X p) =
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f (p+1) -
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f (p+1):=by
     apply _bB;intro σ
     let f (j:Fin (p+2)) (i:Fin (p+3)):Sing (p+1) Y :=
       Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc (p+1) j))) i
     let g (i:Fin (p+2)) (j:Fin (p+1)):Sing (p+1) Y :=
       H.comp (((ContinuousMap.id unitInterval).prodMap (σ.face i)).comp (_cc p j))
     let A1:=∑ j:Fin (p+2),∑ i:Fin (p+3),
       (-1:R) ^ (j.val+i.val) • Finsupp.single (f j i) (1:R)
     let A2:=∑ i:Fin (p+2),∑ j:Fin (p+1),
       (-1:R) ^ (i.val+j.val) • Finsupp.single (g i j) (1:R)
     have hA1:(∑ j:Fin (p+2),(-1:R) ^ j.val •
         ∑ i:Fin (p+3),(-1:R) ^ i.val • Finsupp.single (f j i) (1:R))=A1:=by
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun i _ => ?_;rw [smul_smul,pow_add]
     have hA2:(∑ i:Fin (p+2),(-1:R) ^ i.val •
         ∑ j:Fin (p+1),(-1:R) ^ j.val • Finsupp.single (g i j) (1:R))=A2:=by
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun j _ => ?_;rw [smul_smul,pow_add]
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       P,Finsupp.linearCombination_single,one_smul,map_sum,map_smul,
       _bF,SingCpx.map,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
     change (∑ j:Fin (p+2),(-1:R) ^ j.val •
         ∑ i:Fin (p+3),(-1:R) ^ i.val • Finsupp.single (f j i) (1:R)) +
       (∑ i:Fin (p+2),(-1:R) ^ i.val •
         ∑ j:Fin (p+1),(-1:R) ^ j.val • Finsupp.single (g i j) (1:R))=_
     rw [hA1,hA2]
     let S_lt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+3)=>x.2.val < x.1.val
     let S_gt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+3)=>x.1.val+1 < x.2.val
     let T_lt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+1)=>x.1.val ≤ x.2.val
     let T_gt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+1)=>x.2.val < x.1.val
     let term1 (x:Fin (p+2) × Fin (p+3)) :=
       (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (f x.1 x.2) (1:R)
     let term2 (x:Fin (p+2) × Fin (p+1)) :=
       (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (g x.1 x.2) (1:R)
     have hA1_split:A1=(∑ j:Fin (p+2),term1 (j,j.castSucc)) +
         (∑ j:Fin (p+2),term1 (j,j.succ)) +
         (∑ x ∈ S_lt,term1 x)+(∑ x ∈ S_gt,term1 x):=by
       dsimp only [A1];rw [← Fintype.sum_prod_type']
       let D1:=Finset.univ.image fun j:Fin (p+2)=>(j,j.castSucc)
       let D2:=Finset.univ.image fun j:Fin (p+2)=>(j,j.succ)
       have hD1:∑ x ∈ D1,term1 x=∑ j:Fin (p+2),term1 (j,j.castSucc) :=
         Finset.sum_image fun _ _ _ _ h=>(Prod.mk.inj h).1
       have hD2:∑ x ∈ D2,term1 x=∑ j:Fin (p+2),term1 (j,j.succ) :=
         Finset.sum_image fun _ _ _ _ h=>(Prod.mk.inj h).1
       rw [← hD1,← hD2,← Finset.sum_union,← Finset.sum_union,← Finset.sum_union]
       · congr 1;ext ⟨j,i⟩
         simp only [Finset.mem_union,D1,D2,S_lt,S_gt,Finset.mem_image,Finset.mem_univ,
           Finset.mem_filter,true_and,Prod.mk.injEq]
         constructor
         · intro _
           by_cases h1:i.val < j.val
           · exact Or.inl (Or.inr h1)
           · by_cases h2:i.val=j.val
             · exact Or.inl (Or.inl (Or.inl ⟨j,rfl,Fin.ext h2.symm⟩))
             · by_cases h3:i.val=j.val+1
               · exact Or.inl (Or.inl (Or.inr ⟨j,rfl,Fin.ext h3.symm⟩))
               · exact Or.inr (by omega)
         · intro _;trivial
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [Finset.mem_union,D1,D2,S_lt,S_gt,Finset.mem_image,Finset.mem_filter,
           Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with (⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) | hlt <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [Finset.mem_union,D1,D2,S_lt,Finset.mem_image,Finset.mem_filter,
           Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [D1,D2,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with ⟨j1,rfl,rfl⟩;rcases h2 with ⟨j2,rfl,he⟩
         have:=congrArg Fin.val he;simp [Fin.val_castSucc,Fin.val_succ] at this
     have hA2_split:A2=(∑ x ∈ T_lt,term2 x)+(∑ x ∈ T_gt,term2 x):=by
       dsimp only [A2];rw [← Fintype.sum_prod_type',← Finset.sum_union]
       · congr 1;ext ⟨i,j⟩
         simp only [T_lt,T_gt,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
         exact ⟨fun _=>le_or_gt i.val j.val,fun _=>trivial⟩
       · rw [Finset.disjoint_left];intro ⟨i,j⟩ h1 h2
         simp only [T_lt,T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         omega
     have hcanc_lt:∑ x ∈ S_lt,term1 x = -∑ x ∈ T_lt,term2 x:=by
       rw [← Finset.sum_neg_distrib]
       refine Finset.sum_bij (fun x hx =>
         (⟨x.2.val,by simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;have:=x.1.isLt;omega⟩,
          ⟨x.1.val - 1,by simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;have:=x.1.isLt;omega⟩))
         ?_ ?_ ?_ ?_
       · intro ⟨j,i⟩ hx
         simp only [S_lt,T_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
         change i.val ≤ j.val - 1;have:=j.isLt;omega
       · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
         simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         simp only [Prod.mk.injEq,Fin.mk.injEq] at heq
         have h2:j1.val - 1=j2.val - 1:=heq.2
         have hj1:j1.val=(j1.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         have hj2:j2.val=(j2.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         exact Prod.ext (Fin.ext (by rw [hj1,hj2,h2])) (Fin.ext heq.1)
       · intro ⟨i,j⟩ hy
         simp only [T_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hy
         refine ⟨(j.succ,i.castSucc),?_,?_⟩
         · simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,Fin.val_succ];omega
         · ext <;> simp
       · intro ⟨j,i⟩ hx
         simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx
         dsimp only [term1,term2]
         have hfg:f j i=g ⟨i.val,by omega⟩ ⟨j.val - 1,by omega⟩:=by
           dsimp [f,g,Sing.face]
           ext t;apply congrArg H;apply Prod.ext
           · exact congrArg (fun φ => φ t) (_x j i hx)
           · apply congrArg σ
             have hp:=_i j i hx
             change (_cA (_cb (p+1) j)) (_cA i.succAbove t) =
                    (_cA (⟨i.val,by omega⟩:Fin (p+2)).succAbove) (_cA (_cb p ⟨j.val - 1,by omega⟩) t)
             rw [show _cA (_cb (p+1) j) (_cA i.succAbove t) =
               _cA (_cb (p+1) j ∘ i.succAbove) t from by rw [← _bC];rfl,
               show _cA (⟨i.val,by omega⟩:Fin (p+2)).succAbove (_cA (_cb p ⟨j.val - 1,by omega⟩) t) =
               _cA ((⟨i.val,by omega⟩:Fin (p+2)).succAbove ∘ _cb p ⟨j.val - 1,by omega⟩) t from by
                 rw [← _bC];rfl,hp]
         have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.val+(j.val - 1))):=by
           have:j.val+i.val=(i.val+(j.val - 1))+1:=by omega
           rw [this,pow_succ,mul_neg_one]
         rw [hfg,hsign,neg_smul]
     have hcanc_gt:∑ x ∈ S_gt,term1 x = -∑ x ∈ T_gt,term2 x:=by
       rw [← Finset.sum_neg_distrib]
       refine Finset.sum_bij (fun x hx =>
         (⟨x.2.val - 1,by simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;omega⟩,
          ⟨x.1.val,by simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;omega⟩))
         ?_ ?_ ?_ ?_
       · intro ⟨j,i⟩ hx
         simp only [S_gt,T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
         change j.val < i.val - 1;omega
       · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
         simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         simp only [Prod.mk.injEq,Fin.mk.injEq] at heq
         have h1:i1.val - 1=i2.val - 1:=heq.1
         have hi1:i1.val=(i1.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         have hi2:i2.val=(i2.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         exact Prod.ext (Fin.ext heq.2) (Fin.ext (by rw [hi1,hi2,h1]))
       · intro ⟨i,j⟩ hy
         simp only [T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hy
         refine ⟨(j.castSucc,i.succ),?_,?_⟩
         · simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,Fin.val_succ];omega
         · ext <;> simp
       · intro ⟨j,i⟩ hx
         simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx
         dsimp only [term1,term2]
         have hfg:f j i=g ⟨i.val - 1,by omega⟩ ⟨j.val,by omega⟩:=by
           dsimp [f,g,Sing.face]
           ext t;apply congrArg H;apply Prod.ext
           · exact congrArg (fun φ => φ t) (_w j i hx)
           · apply congrArg σ
             have hp:=_h j i hx
             change (_cA (_cb (p+1) j)) (_cA i.succAbove t) =
                    (_cA (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove) (_cA (_cb p ⟨j.val,by omega⟩) t)
             rw [show _cA (_cb (p+1) j) (_cA i.succAbove t) =
               _cA (_cb (p+1) j ∘ i.succAbove) t from by rw [← _bC];rfl,
               show _cA (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove (_cA (_cb p ⟨j.val,by omega⟩) t) =
               _cA ((⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove ∘ _cb p ⟨j.val,by omega⟩) t from by
                 rw [← _bC];rfl,hp]
         have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.val - 1+j.val)):=by
           have:j.val+i.val=(i.val - 1+j.val)+1:=by omega
           rw [this,pow_succ,mul_neg_one]
         rw [hfg,hsign,neg_smul]
     have hdiag:(∑ j:Fin (p+2),term1 (j,j.castSucc)) +
         (∑ j:Fin (p+2),term1 (j,j.succ)) =
         Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) -
         Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R):=by
       have ht1:∀ j:Fin (p+2),term1 (j,j.castSucc)=Finsupp.single (f j j.castSucc) (1:R):=fun j=>by
         change (-1:R) ^ (j.val+j.val) • _=_
         rw [← two_mul,pow_mul,neg_one_sq,one_pow,one_smul]
       have ht2:∀ j:Fin (p+2),term1 (j,j.succ) = -Finsupp.single (f j j.succ) (1:R):=fun j=>by
         change (-1:R) ^ (j.val+(j.val+1)) • _=_
         rw [show j.val+(j.val+1)=2 * j.val+1 by omega,
           pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_smul]
       simp_rw [ht1,ht2]
       rw [Fin.sum_univ_succ (fun j=>Finsupp.single (f j j.castSucc) (1:R)),
           Fin.sum_univ_castSucc (fun j => -Finsupp.single (f j j.succ) (1:R))]
       have hmid:(∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
           (∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R))=0:=by
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_eq_zero fun j _ => ?_
         have heq:f j.succ j.succ.castSucc=f j.castSucc j.castSucc.succ:=by
           dsimp [f,Sing.face];ext t
           have hm:=congrArg (fun φ => φ t) (_al j)
           exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hm.symm)
         rw [heq,add_neg_cancel]
       have hf0:f 0 (0:Fin (p+2)).castSucc =
           Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ := by
         dsimp [f,Sing.face,Sing.map];ext t
         have hp:=congrArg (fun φ => φ t) (_aa (p:=p+1))
         exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hp)
       have hfl:f (Fin.last (p+1)) (Fin.last (p+1)).succ =
           Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ := by
         dsimp [f,Sing.face,Sing.map];ext t
         have hp:=congrArg (fun φ => φ t) (_9 (p:=p+1))
         exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hp)
       rw [hf0,hfl]
       rw [show (Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) +
             ∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
             ((∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R)) +
              -Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R)) =
           Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) +
             ((∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
              (∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R))) +
             -Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R) by abel,
           hmid,add_zero,sub_eq_add_neg]
     rw [hA1_split,hA2_split,hcanc_lt,hcanc_gt]
     calc (∑ j:Fin (p+2),term1 (j,j.castSucc))+(∑ j:Fin (p+2),term1 (j,j.succ)) +
           -∑ x ∈ T_lt,term2 x + -∑ x ∈ T_gt,term2 x +
           ((∑ x ∈ T_lt,term2 x)+(∑ x ∈ T_gt,term2 x))
         = (∑ j:Fin (p+2),term1 (j,j.castSucc))+(∑ j:Fin (p+2),term1 (j,j.succ)):=by abel
       _=_:=hdiag
   exact _lCF hmain x
lemma SingH.map_eq_of_homotopic (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) :
   SingH.map R n f=SingH.map R n g:=by
 obtain ⟨H⟩:=h
 have ht:=_bn R H.toContinuousMap
 have h1:H.toContinuousMap.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id X))=g:=by
   ext x;exact H.apply_one x
 have h0:H.toContinuousMap.comp ((ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id X))=f:=by
   ext x;exact H.apply_zero x
 have heq:=ht.mapH_eq n
 rw [h1,h0] at heq
 exact heq.symm
noncomputable def SingH.ofHomotopyEquiv (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (e:ContinuousMap.HomotopyEquiv X Y) :
   SingH R n X ≃ₗ[R] SingH R n Y :=
 LinearEquiv.ofLinear (SingH.map R n e.toFun) (SingH.map R n e.invFun)
   (by rw [← SingH.map_comp,SingH.map_eq_of_homotopic R n e.right_inv,SingH.map_id])
   (by rw [← SingH.map_comp,SingH.map_eq_of_homotopic R n e.left_inv,SingH.map_id])
lemma _b (R:Type) [CommRing R] (n : ℕ) (X:Type)
   [TopologicalSpace X] [ContractibleSpace X] (hn:0 < n) :
   Subsingleton (SingH R n X):=by
 let e:SingH R n X ≃ₗ[R] SingH R n PUnit :=
   SingH.ofHomotopyEquiv R n (Classical.choice (ContractibleSpace.hequiv_unit X))
 refine e.toEquiv.subsingleton_congr.mpr ?_
 let σ (m : ℕ):Sing m PUnit:=ContinuousMap.const _ PUnit.unit
 have huniq:∀ m (τ : Sing m PUnit),τ = σ m:=fun _ _=>by ext
 have:∀ k,(SingCpx R PUnit).Z (k+1) ≤ (SingCpx R PUnit).B (k+1):=by
   intro k c hc
   have hd:∀ m (r:R),_cU R PUnit m (Finsupp.single (σ (m+1)) r) =
       (∑ i:Fin (m+2),(-1:R) ^ i.val) • Finsupp.single (σ m) r:=by
     intro m r
     have hsm:Finsupp.single (σ (m+1)) r=r • Finsupp.single (σ (m+1)) (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [hsm,map_smul,_bF,Finset.smul_sum]
     have hface:∀ i:Fin (m+2),(σ (m+1)).face i = σ m:=fun _=>by ext
     have hface_smul:∀ i:Fin (m+2),r • (-1:R) ^ i.val • Finsupp.single ((σ (m+1)).face i) (1:R)=(-1:R) ^ i.val • Finsupp.single (σ m) r:=fun i=>by rw [hface i,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [Finset.sum_congr rfl fun i _=>hface_smul i,← Finset.sum_smul]
   have hc_eq:(c:Sing (k+1) PUnit →₀ R)=Finsupp.single (σ (k+1)) (c (σ (k+1))):=by
     change (c:Sing (k+1) PUnit →₀ R)=_
     ext τ;rw [huniq (k+1) τ];simp
   have hsum_even:∀ m : ℕ,∑ i:Fin (2 * m+3),(-1:R) ^ i.val=1:=by
     intro m;induction m with
     | zero=>simp [Fin.sum_univ_three]
     | succ m ih =>
       rw [show 2 * (m+1)+3=(2 * m+3)+2 by omega,Fin.sum_univ_castSucc,
         Fin.sum_univ_castSucc]
       have hsum_eq:(∑ i:Fin (2 * m+3),(-1:R) ^ i.castSucc.castSucc.val)=1:=ih
       have h1:(-1:R) ^ (Fin.last (2 * m+3)).castSucc.val = -1:=by
         change (-1:R) ^ (2 * m+3) = -1
         rw [show 2 * m+3=2 * (m+1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
       have h2:(-1:R) ^ (Fin.last (2 * m+4)).val=1:=by
         change (-1:R) ^ (2 * m+4)=1
         rw [show 2 * m+4=2 * (m+2) by omega,pow_mul,neg_one_sq,one_pow]
       rw [hsum_eq,h1,h2];ring
   by_cases hev:Even k
   · have hsum:∑ i:Fin (k+3),(-1:R) ^ i.val=1:=by
       rcases hev with ⟨m,rfl⟩
       rw [show m+m+3=2 * m+3 by omega];exact hsum_even m
     refine ⟨Finsupp.single (σ (k+2)) ((c:Sing (k+1) PUnit →₀ R) (σ (k+1))),?_⟩
     change _cU R PUnit (k+1) _=(c:Sing (k+1) PUnit →₀ R)
     rw [hd (k+1),hsum,one_smul,← hc_eq]
   · have hodd:Odd k:=Nat.not_even_iff_odd.mp hev
     have hsum:∑ i:Fin (k+2),(-1:R) ^ i.val=1:=by
       rcases hodd with ⟨m,rfl⟩
       rw [show 2 * m+1+2=2 * m+3 by omega];exact hsum_even m
     have hck:_cU R PUnit k (c:Sing (k+1) PUnit →₀ R)=0:=hc
     rw [hc_eq,hd k,hsum,one_smul] at hck
     have hr:(c:Sing (k+1) PUnit →₀ R) (σ (k+1))=0:=by
       simpa using congrArg (fun f:Sing k PUnit →₀ R=>f (σ k)) hck
     have hc0:(c:Sing (k+1) PUnit →₀ R)=0:=by rw [hc_eq,hr,Finsupp.single_zero]
     exact ⟨0, by change _cU R PUnit (k + 1) 0 = (c : Sing (k + 1) PUnit →₀ R); rw [map_zero, hc0]⟩
 cases n with
 | zero=>omega
 | succ k =>
   refine subsingleton_iff.mpr fun a b => ?_
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   rw [Cpx.mkH_eq_mkH_iff]
   exact this k ((SingCpx R PUnit).Z (k+1) |>.sub_mem hx hy)
noncomputable def _c0 {p q : ℕ} (w : Fin (p + 1) → _cW q) : _cW q :=
 ⟨fun j=>((p+1 : ℝ)⁻¹) * ∑ i:Fin (p+1),w i j,by
   constructor
   · intro j;exact mul_nonneg (inv_nonneg.mpr (by positivity))
       (Finset.sum_nonneg fun i _=>(w i).2.1 j)
   · rw [← Finset.mul_sum,Finset.sum_comm]
     have h1:∀ i:Fin (p+1),(∑ j:Fin (q+1),(w i:Fin (q+1) → ℝ) j)=1:=fun i=>(w i).2.2
     simp_rw [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
     have hp:(p+1 : ℝ) ≠ 0:=by positivity
     rw [Nat.cast_add,Nat.cast_one];exact inv_mul_cancel₀ hp⟩
noncomputable def _ct {p q : ℕ} (w : Fin (p + 1) → _cW q) : Sing p (_cW q) where
 toFun t:=⟨fun j=>∑ i:Fin (p+1),t i * w i j,by
   constructor
   · intro j;exact Finset.sum_nonneg fun i _=>mul_nonneg (t.2.1 i) ((w i).2.1 j)
   · rw [Finset.sum_comm]
     have h1:∀ i:Fin (p+1),(∑ j:Fin (q+1),t i * w i j)=t i:=fun i=>by
       rw [← Finset.mul_sum,show (∑ j:Fin (q+1),w i j)=1 from (w i).2.2,mul_one]
     simp_rw [h1]
     exact t.2.2⟩
 continuous_toFun:=Continuous.subtype_mk (continuous_pi fun j =>
   continuous_finsetSum _ fun i _ =>
     ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _
noncomputable def _cz (p : ℕ):Fin (p+1) → _cW p :=
 fun i=>⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩
lemma _aQ (p : ℕ):_ct (_cz p)=ContinuousMap.id (_cW p):=by
 ext t j
 change (∑ i:Fin (p+1),t.1 i * Pi.single (M:=fun _ => ℝ) i 1 j)=t.1 j
 simp [Pi.single_apply]
lemma _bv {p q : ℕ} (w : Fin (p + 2) → _cW q) (i : Fin (p + 2)) :
   (_ct w).face i=_ct (w ∘ i.succAbove):=by
 ext t j
 change (∑ k:Fin (p+2),(stdSimplex.map i.succAbove t).1 k * (w k).1 j) =
        (∑ m:Fin (p+1),t.1 m * (w (i.succAbove m)).1 j)
 have hcoord:∀ k:Fin (p+2),(stdSimplex.map i.succAbove t).1 k =
     ∑ m:Fin (p+1),if i.succAbove m=k then t.1 m else 0:=fun k=>by
   change (FunOnFinite.linearMap ℝ ℝ i.succAbove) t.1 k=_
   simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
 simp_rw [hcoord,Finset.sum_mul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun m _=>by simp [ite_mul]
noncomputable def _cV {p q : ℕ} (w : Fin (p + 1) → _cW q) : ℝ :=
 (Finset.univ.sup' ⟨(0,0),Finset.mem_univ _⟩ fun ij:Fin (p+1) × Fin (p+1) =>
   ‖(w ij.1:Fin (q+1) → ℝ) - (w ij.2:Fin (q+1) → ℝ)‖)
lemma _bf {p q : ℕ} (w : Fin (p + 1) → _cW q) (i j : Fin (p + 1)) :
   ‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ ≤ _cV w :=
 Finset.le_sup' (f:=fun ij:Fin (p+1) × Fin (p+1) =>
   ‖(w ij.1:Fin (q+1) → ℝ) - (w ij.2:Fin (q+1) → ℝ)‖) (Finset.mem_univ (i,j))
lemma _bJ {p q : ℕ} (w : Fin (p + 1) → _cW q) : 0 ≤ _cV w :=
 le_trans (norm_nonneg _) (_bf w 0 0)
lemma _bt {p q : ℕ} (w : Fin (p + 2) → _cW q) (i : Fin (p + 2)) :
   _cV (w ∘ i.succAbove) ≤ _cV w :=
 Finset.sup'_le _ _ fun ⟨a,b⟩ _=>_bf w (i.succAbove a) (i.succAbove b)
lemma _aH {p q : ℕ} (w : Fin (p + 1) → _cW q) (x : _cW q)
   (hx:∃ t:_cW p,_ct w t=x) :
   ‖(_c0 w:Fin (q+1) → ℝ) - (x:Fin (q+1) → ℝ)‖ ≤
   ((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
 have hvert:∀ j:Fin (p+1),
     ‖(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ ≤
     ((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
   intro j
   have hp:(p+1 : ℝ) ≠ 0:=by positivity
   have hdiff:(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ) =
       ((p+1 : ℝ)⁻¹) • ∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
     ext m
     simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
     change ((p+1 : ℝ)⁻¹) * (∑ i,(w i).1 m) - (w j).1 m =
            ((p+1 : ℝ)⁻¹) * ∑ i,((w i).1 m - (w j).1 m)
     rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
       nsmul_eq_mul,mul_sub,Nat.cast_add,Nat.cast_one,inv_mul_cancel_left₀ hp]
   rw [hdiff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
   have hsum : ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ ≤
       ∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by
     calc ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
         ≤ ∑ i:Fin (p+1),‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := norm_sum_le _ _
       _ = ‖(w j:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ +
           ∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ :=
             (Finset.add_sum_erase Finset.univ (fun i => ‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖)
               (Finset.mem_univ j)).symm
       _=∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by simp
   calc ((p+1 : ℝ)⁻¹) * ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
       ≤ ((p+1 : ℝ)⁻¹) * ∑ i ∈ Finset.univ.erase j,_cV w:=by
         gcongr;exact le_trans hsum (Finset.sum_le_sum fun i _=>_bf w i j)
     _=((p+1 : ℝ)⁻¹) * ((p : ℝ) * _cV w):=by
         rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
           Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
     _=((p : ℝ) / (p+1 : ℝ)) * _cV w:=by ring
 rcases hx with ⟨t,rfl⟩
 have hdiff:(_c0 w:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ) =
     ∑ j:Fin (p+1),t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
   ext m
   simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (_c0 w).1 m - ∑ j,t.1 j * (w j).1 m=∑ j,t.1 j * ((_c0 w).1 m - (w j).1 m)
   simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,t.2.2,one_mul]
 rw [hdiff]
 calc ‖∑ j:Fin (p+1),t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
     ≤ ∑ j:Fin (p+1),‖t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ := norm_sum_le _ _
   _=∑ j:Fin (p+1),t.1 j * ‖(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by
       refine Finset.sum_congr rfl fun j _=>by
         rw [norm_smul,show ‖t j‖ = t.1 j from Real.norm_of_nonneg (t.2.1 j)]
   _ ≤ ∑ j:Fin (p+1),t.1 j * (((p : ℝ) / (p+1 : ℝ)) * _cV w) :=
       Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hvert j) (t.2.1 j)
   _=((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
       rw [← Finset.sum_mul,show (∑ j:Fin (p+1),t.1 j)=1 from t.2.2,one_mul]
lemma _T {p q : ℕ} (w : Fin (p + 1) → _cW q) (s t : _cW p) :
   dist (_ct w s) (_ct w t) ≤ _cV w:=by
 change ‖(_ct w s:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ)‖ ≤ _cV w
 have hdiff:(_ct w s:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ) =
     ∑ i:Fin (p+1),∑ j:Fin (p+1),
       (s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
   ext m
   simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (∑ i,s.1 i * (w i).1 m) - (∑ j,t.1 j * (w j).1 m) =
          ∑ i,∑ j,s.1 i * t.1 j * ((w i).1 m - (w j).1 m)
   have hs1:(∑ i:Fin (p+1),s.1 i)=1:=s.2.2
   have ht1:(∑ j:Fin (p+1),t.1 j)=1:=t.2.2
   have hL:(∑ i:Fin (p+1),∑ j:Fin (p+1),s.1 i * t.1 j * (w i).1 m) =
       ∑ i:Fin (p+1),s.1 i * (w i).1 m:=Finset.sum_congr rfl fun i _=>by
     rw [← Finset.sum_mul,← Finset.mul_sum,ht1,mul_one]
   have hR:(∑ i:Fin (p+1),∑ j:Fin (p+1),s.1 i * t.1 j * (w j).1 m) =
       ∑ j:Fin (p+1),t.1 j * (w j).1 m:=by
     rw [Finset.sum_comm];refine Finset.sum_congr rfl fun j _ => ?_
     rw [← Finset.sum_mul,← Finset.sum_mul,hs1,one_mul]
   simp_rw [mul_sub,Finset.sum_sub_distrib,hL,hR]
 rw [hdiff]
 calc ‖∑ i,∑ j,(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
     ≤ ∑ i,‖∑ j,(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ := norm_sum_le _ _
   _ ≤ ∑ i,∑ j,‖(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ :=
       Finset.sum_le_sum fun i _=>norm_sum_le _ _
   _ ≤ ∑ i,∑ j,(s.1 i * t.1 j) * _cV w :=
       Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by
         rw [norm_smul,show ‖s i * t j‖ = s.1 i * t.1 j from Real.norm_of_nonneg (mul_nonneg (s.2.1 i) (t.2.1 j))]
         exact mul_le_mul_of_nonneg_left (_bf w i j) (mul_nonneg (s.2.1 i) (t.2.1 j))
   _=_cV w:=by
       have ht1:(∑ j:Fin (p+1),t.1 j)=1:=t.2.2
       have hs1:(∑ i:Fin (p+1),s.1 i)=1:=s.2.2
       have:∀ i:Fin (p+1),(∑ j:Fin (p+1),s.1 i * t.1 j * _cV w)=s.1 i * _cV w:=fun i=>by
         rw [← Finset.sum_mul,← Finset.mul_sum,ht1,mul_one]
       simp_rw [this];rw [← Finset.sum_mul,hs1,one_mul]
noncomputable def _cw (R : Type) [CommRing R] {p q : ℕ} (v : _cW q) :
   ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+2) → _cW q) →₀ R) :=
 Finsupp.lmapDomain R R (fun w:Fin (p+1) → _cW q=>Fin.cons v w)
noncomputable def _c1 (R : Type) [CommRing R] {p q : ℕ} :
   ((Fin (p+2) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R) :=
 Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ i.succAbove) 1
noncomputable def _cx (R : Type) [CommRing R] {p q : ℕ} :
   ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] (Sing p (_cW q) →₀ R) :=
 Finsupp.lmapDomain R R _ct
lemma _bA (R : Type) [CommRing R] {p q : ℕ} (c : (Fin (p + 2) → _cW q) →₀ R) :
   _cx R (_c1 R c)=(SingCpx R (_cW q)).d p (_cx R c):=by
 have:(_cx R (p:=p) (q:=q)).comp (_c1 R) =
     (_cU R (_cW q) p).comp (_cx R):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_c1,_cx,
     Finsupp.linearCombination_single,one_smul,map_sum,map_smul,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_bF]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [_bv]
 exact _lCF this c
lemma _ar (R : Type) [CommRing R] {q : ℕ} (v : _cW q)
   (c:(Fin 1 → _cW q) →₀ R) :
   _c1 R (_cw R v c)=c - (Finsupp.linearCombination R (fun _=>(1:R)) c) •
     Finsupp.single (fun _:Fin 1=>v) 1:=by
 have:(_c1 R (p:=0) (q:=q)).comp (_cw R v) =
     LinearMap.id - (Finsupp.linearCombination R (fun _=>(1:R))).smulRight
       (Finsupp.single (fun _:Fin 1=>v) 1):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_cw,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_c1,Finsupp.linearCombination_single,one_smul,
     Fin.sum_univ_two,Fin.val_zero,pow_zero,Fin.val_one,pow_one,neg_smul,
     LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply]
   have h0:Fin.cons v w ∘ (0:Fin 2).succAbove=w:=by funext i;fin_cases i;rfl
   have h1:Fin.cons v w ∘ (1:Fin 2).succAbove=fun _=>v:=by funext i;fin_cases i;rfl
   rw [Fin.sum_univ_two,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,one_smul,h0,h1,← sub_eq_add_neg]
 exact _lCF this c
lemma _aq (R : Type) [CommRing R] {p q : ℕ} (v : _cW q)
   (c:(Fin (p+2) → _cW q) →₀ R) :
   _c1 R (_cw R v c)=c - _cw R v (_c1 R c):=by
 have:(_c1 R (p:=p+1) (q:=q)).comp (_cw R v) =
     LinearMap.id - (_cw R v).comp (_c1 R):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_cw,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_c1,Finsupp.linearCombination_single,one_smul,
     LinearMap.sub_apply,LinearMap.id_apply,map_sum,map_smul]
   have h0:Fin.cons v w ∘ (0:Fin (p+3)).succAbove=w:=by
     funext i;simp [Fin.succAbove_zero]
   rw [Fin.sum_univ_succ,h0,Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg,← Finset.sum_neg_distrib]
   congr 1
   refine Finset.sum_congr rfl fun i _ => ?_
   have hi:Fin.cons v w ∘ i.succ.succAbove=Fin.cons v (w ∘ i.succAbove):=by
     funext k
     refine Fin.cases ?_ ?_ k
     · simp [Fin.succAbove_ne_zero_zero]
     · intro m
       change Fin.cons (α := fun _=>_cW q) v w (i.succ.succAbove m.succ)=w (i.succAbove m)
       rw [show i.succ.succAbove m.succ=(i.succAbove m).succ from by simp [Fin.succAbove];split_ifs <;> rfl];rfl
   rw [hi,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
 exact _lCF this c
lemma _b7 (R : Type) [CommRing R] {p q : ℕ} (c : (Fin (p + 3) → _cW q) →₀ R) :
   _c1 R (_c1 R c)=0:=by
 have:(_c1 R (p:=p) (q:=q)).comp (_c1 R (p:=p+1))=0:=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,LinearMap.zero_apply,Finsupp.lsingle_apply,
     _c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
   let S:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.2.castSucc < x.1
   let T:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.1 ≤ x.2.castSucc
   have hrew:(∑ j:Fin (p+3),(-1:R) ^ j.val •
       ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ j.succAbove ∘ i.succAbove) (1:R)) =
     (∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)) +
     (∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)):=by
     trans ∑ x:Fin (p+3) × Fin (p+2),
         (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)
     · rw [Fintype.sum_prod_type]
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun i _ => ?_;rw [smul_smul,pow_add]
     · rw [← Finset.sum_union]
       · congr 1;ext ⟨j,i⟩;simp only [S,T,Finset.mem_union,Finset.mem_filter,
           Finset.mem_univ,true_and]
         exact ⟨fun _=>lt_or_ge i.castSucc j,fun _=>trivial⟩
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ hS hT
         simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hS hT
         exact not_le_of_gt hS hT
   change (∑ j:Fin (p+3),(-1:R) ^ j.val • ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ j.succAbove ∘ i.succAbove) (1:R))=0
   rw [hrew]
   have hbij:∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) •
         Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R) =
       -∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) •
         Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R):=by
     rw [← Finset.sum_neg_distrib]
     refine Finset.sum_bij (fun x hx=>(x.2.castSucc,x.1.pred (by
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
       intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx))) ?_ ?_ ?_ ?_
     · intro ⟨j,i⟩ hx
       simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
       change i.val ≤ j.val - 1;rw [Fin.lt_def] at hx;change i.val < j.val at hx;omega
     · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
       simp only [Prod.mk.injEq] at heq
       exact Prod.ext (by simpa using congrArg Fin.succ heq.2) (Fin.castSucc_injective _ heq.1)
     · intro ⟨j,i⟩ hy
       simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at hy
       refine ⟨(i.succ,j.castPred (by
         intro h;have:j.val=p+2:=congrArg Fin.val h;have:=i.isLt
         exact absurd hy (by change ¬ j.val ≤ i.val; omega))),
         ?_,by ext <;> simp⟩
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
       change (j.castPred _).castSucc < i.succ;rw [Fin.castSucc_castPred]
       exact Fin.lt_def.mpr (Nat.lt_succ_of_le hy)
     · intro ⟨j,i⟩ hx
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
       set j':=j.pred (by intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx)
       have hjj:j=j'.succ:=(Fin.succ_pred j _).symm
       have hle:i.val ≤ j'.val:=by
         have:i.val < j.val:=hx
         have:j.val=j'.val+1:=by rw [hjj];rfl
         omega
       have hcomp:j.succAbove ∘ i.succAbove=i.castSucc.succAbove ∘ j'.succAbove:=by
         funext k;apply Fin.ext
         rw [hjj]
         dsimp [Function.comp_apply,Fin.succAbove]
         split_ifs <;> simp_all [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega
       have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.castSucc.val+j'.val)):=by
         have:j.val+i.val=(i.castSucc.val+j'.val)+1:=by
           have:j.val=j'.val+1:=by rw [hjj];rfl
           rw [this,Fin.val_castSucc];omega
         rw [this,pow_succ,mul_neg_one]
       rw [show w ∘ j.succAbove ∘ i.succAbove=w ∘ (j.succAbove ∘ i.succAbove) from rfl,
         hcomp,hsign,neg_smul]
   rw [hbij,neg_add_cancel]
 exact _lCF this c
noncomputable def _cS (R : Type) [CommRing R] {q : ℕ} :
   ∀ p : ℕ,((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R)
 | 0=>LinearMap.id
 | p+1=>Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
     _cw R (_c0 w) (_cS R p (_c1 R (Finsupp.single w 1)))
lemma _b2 (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (c:(Fin (p+2) → _cW q) →₀ R),
     _c1 R (_cS R (p+1) c)=_cS R p (_c1 R c)
 | 0,c=>by
   have:(_c1 R (p:=0) (q:=q)).comp (_cS R 1)=(_cS R 0).comp (_c1 R):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,
       one_smul,LinearMap.id_apply]
     rw [_ar (R:=R) (q:=q)]
     have hε : Finsupp.linearCombination R (fun _=>(1:R)) (_c1 R (Finsupp.single w 1))=0:=by
       simp [_c1,Fin.sum_univ_two]
     rw [hε,zero_smul,sub_zero]
   exact _lCF this c
 | p+1,c=>by
   have:(_c1 R (p:=p+1) (q:=q)).comp (_cS R (p+2)) =
       (_cS R (p+1)).comp (_c1 R):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,
       one_smul]
     change _c1 R (_cw R (_c0 w) (_cS R (p+1) (_c1 R (Finsupp.single w 1)))) =
       _cS R (p+1) (_c1 R (Finsupp.single w 1))
     rw [_aq,_b2 R p,_b7,map_zero,map_zero,sub_zero]
   exact _lCF this c
noncomputable def _cX (R : Type) [CommRing R] {q : ℕ} :
   ∀ p : ℕ,((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+2) → _cW q) →₀ R)
 | 0=>0
 | p+1=>Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
     _cw R (_c0 w)
       (Finsupp.single w 1 - _cS R (p+1) (Finsupp.single w 1) -
         _cX R p (_c1 R (Finsupp.single w 1)))
lemma _a5 (R : Type) [CommRing R] {q : ℕ} (c : (Fin 1 → _cW q) →₀ R) :
   _c1 R (_cX R 0 c)=c - _cS R 0 c:=by
 simp [_cX,_cS]
lemma _a4 (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (c:(Fin (p+2) → _cW q) →₀ R),
     _c1 R (_cX R (p+1) c)+_cX R p (_c1 R c)=c - _cS R (p+1) c
 | 0,c=>by
   have:(_c1 R (p:=1) (q:=q)).comp (_cX R 1)+(_cX R 0).comp (_c1 R) =
       LinearMap.id - _cS R 1:=by
     apply _bB;intro w
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,_cX,Finsupp.linearCombination_single,
       one_smul,LinearMap.zero_apply,add_zero]
     have hsd:_c1 R (_cS R (0+1) (Finsupp.single w 1))=_cS R 0 (_c1 R (Finsupp.single w 1)) :=
       _b2 R 0 (Finsupp.single w 1)
     rw [_aq,sub_zero,
       map_sub,hsd,show _cS R 0=LinearMap.id from rfl,LinearMap.id_apply,sub_self,map_zero,sub_zero]
   exact _lCF this c
 | p+1,c=>by
   have:(_c1 R (p:=p+2) (q:=q)).comp (_cX R (p+2))+(_cX R (p+1)).comp (_c1 R) =
       LinearMap.id - _cS R (p+2):=by
     apply _bB;intro w
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,_cX,Finsupp.linearCombination_single,
       one_smul]
     change _c1 R (_cw R (_c0 w) (Finsupp.single w 1 - _cS R (p+2) (Finsupp.single w 1) - _cX R (p+1) (_c1 R (Finsupp.single w 1)))) +
         _cX R (p+1) (_c1 R (Finsupp.single w 1))=Finsupp.single w 1 - _cS R (p+2) (Finsupp.single w 1)
     have hsd:_c1 R (_cS R (p+2) (Finsupp.single w 1))=_cS R (p+1) (_c1 R (Finsupp.single w 1)) :=
       _b2 R (p+1) (Finsupp.single w 1)
     rw [_aq,map_sub,map_sub,map_sub,hsd]
     have hih:=_a4 R p (_c1 R (Finsupp.single w 1))
     rw [_b7,map_zero,add_zero] at hih
     have hT:_c1 R (_cX R (p+1) (_c1 R (Finsupp.single w 1))) =
         _c1 R (Finsupp.single w 1) - _cS R (p+1) (_c1 R (Finsupp.single w 1)):=hih
     rw [hT];simp only [map_sub,sub_self,zero_sub,map_neg,neg_neg];abel
   exact _lCF this c
lemma _ab (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (w:Fin (p+1) → _cW q) (u:Fin (p+1) → _cW q),
     u ∈ (_cS R p (Finsupp.single w 1)).support →
     (∀ i,∃ t:_cW p,_ct w t=u i) ∧
     _cV u ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV w
 | 0,w,u,hu=>by
   simp only [_cS,LinearMap.id_apply] at hu
   have heq:u=w:=by
     by_contra h;simp [Finsupp.mem_support_iff,h] at hu
   subst heq
   refine ⟨fun i=>⟨⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩,?_⟩,?_⟩
   · ext m;change (∑ j:Fin 1,Pi.single (M:=fun _ => ℝ) i 1 j * (u j).1 m)=(u i).1 m
     rw [Fin.sum_univ_one,Fin.eq_zero i];simp
   · have:_cV u=0:=le_antisymm
       (Finset.sup'_le _ _ fun ⟨a,b⟩ _=>by rw [Fin.eq_zero a,Fin.eq_zero b,sub_self,norm_zero])
       (_bJ u)
     simp [this]
 | p+1,w,u,hu=>by
   simp only [_cS,Finsupp.linearCombination_single,one_smul,_cw,
     Finsupp.lmapDomain_apply] at hu
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨u',hu',rfl⟩
   have hd_mem:∃ i:Fin (p+2),u' ∈ (_cS R p (Finsupp.single (w ∘ i.succAbove) 1)).support:=by
     simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul] at hu'
     rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu') with ⟨i,_,hi⟩
     exact ⟨i,Finsupp.support_smul hi⟩
   rcases hd_mem with ⟨i,hi⟩
   have ⟨hin_face,hdiam_face⟩:=_ab R p (w ∘ i.succAbove) u' hi
   have hin_w:∀ k:Fin (p+1),∃ t:_cW (p+1),_ct w t=u' k:=fun k=>by
     rcases hin_face k with ⟨t,ht⟩
     refine ⟨_cn p i t,?_⟩
     change (_ct w).face i t=u' k
     rw [_bv];exact ht
   have hcoeff_mono:((p : ℝ) / (p+1 : ℝ)) ≤ (((p+1 : ℕ) : ℝ) / (((p+1 : ℕ) : ℝ)+1)):=by
     push_cast;rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
   refine ⟨fun k => ?_,?_⟩
   · refine Fin.cases ?_ (fun m=>hin_w m) k
     refine ⟨⟨fun _=>((p+2 : ℝ)⁻¹),by
       constructor
       · intro _;exact inv_nonneg.mpr (by positivity)
       · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
         have:(p+2 : ℝ) ≠ 0:=by positivity
         rw [show (↑(p+2) : ℝ)=(p+2 : ℝ) by push_cast;ring];exact mul_inv_cancel₀ this⟩,?_⟩
     ext m;change (∑ r:Fin (p+2),((p+2 : ℝ)⁻¹) * (w r).1 m) =
       ((↑(p+1)+1 : ℝ)⁻¹) * ∑ r:Fin (p+2),(w r).1 m
     rw [← Finset.mul_sum];congr 2;push_cast;ring
   · refine Finset.sup'_le _ _ fun ⟨a,b⟩ _ => ?_
     refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
     · change ‖(_c0 w:Fin (q+1) → ℝ) - (_c0 w:Fin (q+1) → ℝ)‖ ≤ _
       rw [sub_self,norm_zero]
       exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (_bJ w)
     · exact _aH w (u' b') (hin_w b')
     · rw [norm_sub_rev]
       exact _aH w (u' a') (hin_w a')
     · calc ‖(u' a':Fin (q+1) → ℝ) - (u' b':Fin (q+1) → ℝ)‖
           ≤ _cV u':=_bf u' a' b'
         _ ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV (w ∘ i.succAbove):=hdiam_face
         _ ≤ (((p+1 : ℕ) : ℝ) / (((p+1 : ℕ) : ℝ)+1)) * _cV w :=
             mul_le_mul hcoeff_mono (_bt w i) (_bJ _)
               (div_nonneg (by positivity) (by positivity))
noncomputable def _cf (R : Type) [CommRing R] {p q : ℕ} :
   ℕ → ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R)
 | 0=>LinearMap.id
 | m+1=>(_cS R p).comp (_cf R m)
lemma _V (R : Type) [CommRing R] {p q : ℕ} (m : ℕ)
   (w:Fin (p+1) → _cW q) (u:Fin (p+1) → _cW q)
   (hu:u ∈ (_cf R m (Finsupp.single w 1)).support) :
   _cV u ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV w:=by
 induction m generalizing u with
 | zero =>
   simp only [_cf,LinearMap.id_apply,pow_zero,one_mul] at hu ⊢
   have:u=w:=by by_contra h;simp [Finsupp.mem_support_iff,h] at hu
   rw [this]
 | succ m ih =>
   simp only [_cf,LinearMap.comp_apply] at hu
   set c:=_cf R m (Finsupp.single w 1)
   have hc:c=∑ v ∈ c.support,c v • Finsupp.single v (1:R):=by
     conv_lhs=>rw [← Finsupp.sum_single c,Finsupp.sum]
     refine Finset.sum_congr rfl fun v _=>by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hc,map_sum] at hu
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨v,hv,huv⟩
   rw [map_smul] at huv
   have hvu:=(_ab R p w |> fun _=>_ab R p v u
     (Finsupp.support_smul huv)).2
   have hvw:=ih v hv
   calc _cV u ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV v:=hvu
     _ ≤ ((p : ℝ) / (p+1 : ℝ)) * ((((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV w) :=
         mul_le_mul_of_nonneg_left hvw (div_nonneg (by positivity) (by positivity))
     _=(((p : ℝ) / (p+1 : ℝ)) ^ (m+1)) * _cV w:=by rw [pow_succ'];ring
private lemma _bx {q k r : ℕ} (φ : Fin (q + 1) → _cW r) (w : Fin (k + 1) → _cW q) :
   _c0 (_ct φ ∘ w)=_ct φ (_c0 w):=by
 ext j
 change ((k+1 : ℝ)⁻¹) * (∑ i,∑ l,(w i).1 l * (φ l).1 j) =
        ∑ l,(((k+1 : ℝ)⁻¹) * ∑ i,(w i).1 l) * (φ l).1 j
 rw [Finset.sum_comm,Finset.mul_sum]
 refine Finset.sum_congr rfl fun l _=>by rw [← Finset.sum_mul,mul_assoc]
private lemma _bu {q k r : ℕ} (φ : Fin (q + 1) → _cW r) (w : Fin (k + 1) → _cW q) :
   _ct (_ct φ ∘ w)=(_ct φ).comp (_ct w):=by
 ext t j
 change (∑ i,t.1 i * ∑ l,(w i).1 l * (φ l).1 j)=∑ l,(∑ i,t.1 i * (w i).1 l) * (φ l).1 j
 simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc];exact Finset.sum_comm
private lemma _aw (R : Type) [CommRing R] {q k r : ℕ}
   (φ : Fin (q+1) → _cW r) (v:_cW q) (a:(Fin (k+1) → _cW q) →₀ R) :
   Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (_cw R v a) =
   _cw R (_ct φ v)
     (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a):=by
 have:(Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)).comp (_cw R v) =
     (_cw R (_ct φ v)).comp
       (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u)):=by
   apply _bB;intro u
   simp only [LinearMap.comp_apply,_cw,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
   congr 1;funext i;refine Fin.cases rfl (fun _=>rfl) i
 exact _lCF this a
private lemma _a8 (R : Type) [CommRing R] {q k r : ℕ}
   (φ : Fin (q+1) → _cW r) (a:(Fin (k+2) → _cW q) →₀ R) :
   Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) (_c1 R a) =
   _c1 R (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) a):=by
 have:(Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u)).comp (_c1 R) =
     (_c1 R).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
   apply _bB;intro u
   simp only [LinearMap.comp_apply,_c1,
     Finsupp.linearCombination_single,one_smul,map_sum,map_smul,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single];rfl
 exact _lCF this a
private lemma _aU (R : Type) [CommRing R] {q r : ℕ} (φ : Fin (q + 1) → _cW r) :
   ∀ (k : ℕ) (a:(Fin (k+1) → _cW q) →₀ R),
     Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) (_cS R k a) =
     _cS R k (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a)
 | 0,_=>rfl
 | k+1,a=>by
   have:(Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)).comp (_cS R (k+1)) =
       (_cS R (k+1)).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,one_smul]
     rw [show Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1) =
       Finsupp.single (_ct φ ∘ w) 1 by simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]]
     rw [_aw,← _bx,_aU R φ k,_a8]
     simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cS,
       Finsupp.linearCombination_single,one_smul]
   exact _lCF this a
private lemma _a7 (R : Type) [CommRing R] {q r : ℕ} (φ : Fin (q + 1) → _cW r) :
   ∀ (k : ℕ) (a:(Fin (k+1) → _cW q) →₀ R),
     Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (_cX R k a) =
     _cX R k (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a)
 | 0,_=>by simp [_cX]
 | k+1,a=>by
   have:(Finsupp.lmapDomain R R (fun u:Fin (k+3) → _cW q=>_ct φ ∘ u)).comp (_cX R (k+1)) =
       (_cX R (k+1)).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cX,Finsupp.linearCombination_single,one_smul]
     rw [show Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1) =
       Finsupp.single (_ct φ ∘ w) 1 by simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]]
     rw [_aw,← _bx,map_sub,map_sub,
       map_sub (Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u)),
       show Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u) (_cS R (k+1) (Finsupp.single w 1)) =
         _cS R (k+1) (Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1)) from
         _aU R φ (k+1) _,
       _a7 R φ k,_a8]
     simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cX,
       Finsupp.linearCombination_single,one_smul,map_sub]
   exact _lCF this a
private lemma _bP (R : Type) [CommRing R] {q k r : ℕ} (φ : Fin (q + 1) → _cW r)
   (a:(Fin (k+1) → _cW q) →₀ R) :
   (SingCpx.map R (_ct φ)).f k (_cx R a) =
   _cx R (Finsupp.lmapDomain R R (fun w:Fin (k+1) → _cW q=>_ct φ ∘ w) a):=by
 have:((SingCpx.map R (_ct φ)).f k).comp (_cx R) =
     (_cx R).comp (Finsupp.lmapDomain R R (fun w:Fin (k+1) → _cW q=>_ct φ ∘ w)):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,SingCpx.map,_cx,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Sing.map,_bu]
 exact _lCF this a
private lemma _Z {p q : ℕ} (w : Fin (p + 1) → _cW q) :
   _ct w ∘ _cz p=w:=by
 funext i;ext j
 change (∑ k:Fin (p+1),Pi.single (M:=fun _ => ℝ) i 1 k * (w k).1 j)=(w i).1 j
 simp [Pi.single_apply]
noncomputable def _cT (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   Cpx.Hom (SingCpx R X) (SingCpx R X) where
 f p:=Finsupp.linearCombination R fun σ : Sing p X =>
   (SingCpx.map R σ).f p (_cx R (_cS R p (Finsupp.single (_cz p) 1)))
 comm p x:=by
   have:(Finsupp.linearCombination R fun τ : Sing p X =>
       (SingCpx.map R τ).f p (_cx R (_cS R p (Finsupp.single (_cz p) 1)))).comp
         (_cU R X p) =
     (_cU R X p).comp (Finsupp.linearCombination R fun σ : Sing (p+1) X =>
       (SingCpx.map R σ).f (p+1) (_cx R (_cS R (p+1) (Finsupp.single (_cz (p+1)) 1)))):=by
     apply _bB;intro σ
     simp only [LinearMap.comp_apply,_bF,
       Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
     rw [← (SingCpx.map R σ).comm p,← _bA,_b2 R p]
     simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
     refine Finset.sum_congr rfl fun i _ => ?_
     congr 1
     have hfa:_ct (_cz (p+1) ∘ i.succAbove)=_cn p i:=by
       rw [← _bv,_aQ];rfl
     have hn:(SingCpx.map R (_ct (_cz (p+1) ∘ i.succAbove))).f p
           (_cx R (_cS R p (Finsupp.single (_cz p) 1))) =
         _cx R (_cS R p (Finsupp.single (_ct (_cz (p+1) ∘ i.succAbove) ∘ _cz p) 1)):=by
       rw [_bP,_aU];simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
     rw [_Z] at hn
     rw [← hn,hfa]
     change (SingCpx.map R (σ.comp (_cn p i))).f p _=_
     rw [SingCpx.map_comp];rfl
   exact _lCF this x
noncomputable def _cY (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   Cpx.Homotopy (Cpx.Hom.id (SingCpx R X)) (_cT R X) where
 s p:=Finsupp.linearCombination R fun σ : Sing p X =>
   (SingCpx.map R σ).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))
 zero x:=by
   have:(_cU R X 0).comp (Finsupp.linearCombination R fun σ : Sing 0 X =>
     (SingCpx.map R σ).f 1 (_cx R (_cX R 0 (Finsupp.single (_cz 0) 1)))) =
     (Cpx.Hom.id (SingCpx R X)).f 0 - (_cT R X).f 0:=by
     apply _bB;intro σ
     simp [_cX,_cT,_cS,_aQ,SingCpx.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single,_cx,Sing.map]
   exact _lCF this x
 succ p x:=by
   have:(_cU R X (p+1)).comp (Finsupp.linearCombination R fun σ : Sing (p+1) X =>
         (SingCpx.map R σ).f (p+2) (_cx R (_cX R (p+1) (Finsupp.single (_cz (p+1)) 1)))) +
       (Finsupp.linearCombination R fun τ : Sing p X =>
         (SingCpx.map R τ).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))).comp
         (_cU R X p) =
     (Cpx.Hom.id (SingCpx R X)).f (p+1) - (_cT R X).f (p+1):=by
     apply _bB;intro σ
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,Finsupp.linearCombination_single,one_smul,
       _bF,map_sum,map_smul,_cT]
     rw [← (SingCpx.map R σ).comm (p+1),← _bA]
     have hTface:(∑ i:Fin (p+2),(-1:R) ^ i.val •
         (SingCpx.map R (σ.face i)).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))) =
       (SingCpx.map R σ).f (p+1) (_cx R (_cX R p (_c1 R (Finsupp.single (_cz (p+1)) 1)))):=by
       simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
       refine Finset.sum_congr rfl fun i _ => ?_
       congr 1
       have hfa:_ct (_cz (p+1) ∘ i.succAbove)=_cn p i:=by
         rw [← _bv,_aQ];rfl
       have hn:(SingCpx.map R (_ct (_cz (p+1) ∘ i.succAbove))).f (p+1)
             (_cx R (_cX R p (Finsupp.single (_cz p) 1))) =
           _cx R (_cX R p (Finsupp.single (_ct (_cz (p+1) ∘ i.succAbove) ∘ _cz p) 1)):=by
         rw [_bP,_a7];simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
       rw [_Z] at hn
       rw [← hn,hfa]
       change (SingCpx.map R (σ.comp (_cn p i))).f (p+1) _=_
       rw [SingCpx.map_comp];rfl
     rw [hTface,← map_add,← map_add,_a4 R p,map_sub,map_sub]
     simp [_cx,_aQ,SingCpx.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single,Sing.map]
   exact _lCF this x
lemma _aZ (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cT R X).f p c ∈ _cq R 𝒰 p:=by
 classical
 change ((_cT R X).f p:(Sing p X →₀ R) →ₗ[R] (Sing p X →₀ R)) c ∈ _cq R 𝒰 p
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Submodule.sum_mem _ fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
 obtain ⟨i,hi⟩:=hc σ (_fMS hσ)
 intro τ hτ
 have hτs : τ ∈ ((_cT R X).f p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 simp only [_cT,Finsupp.linearCombination_single,one_smul,SingCpx.map,
   Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',_,rfl⟩
 exact ⟨i,by rintro _ ⟨t,rfl⟩;exact hi ⟨τ' t,rfl⟩⟩
lemma _a1 (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cY R X).s p c ∈ _cq R 𝒰 (p+1):=by
 classical
 change ((_cY R X).s p:(Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R)) c ∈ _cq R 𝒰 (p+1)
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Submodule.sum_mem _ fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
 obtain ⟨i,hi⟩:=hc σ (_fMS hσ)
 intro τ hτ
 have hτs : τ ∈ ((_cY R X).s p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 simp only [_cY,Finsupp.linearCombination_single,one_smul,SingCpx.map,
   Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',_,rfl⟩
 exact ⟨i,by rintro _ ⟨t,rfl⟩;exact hi ⟨τ' t,rfl⟩⟩
noncomputable def _cK (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   ℕ → Cpx.Hom (SingCpx R X) (SingCpx R X)
 | 0=>Cpx.Hom.id _
 | m+1=>Cpx.Hom.comp (_cT R X) (_cK R X m)
lemma _I (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (m p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cK R X m).f p c ∈ _cq R 𝒰 p:=by
 induction m with
 | zero=>exact hc
 | succ m ih=>exact _aZ R 𝒰 p ih
lemma _ac (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i)
   (p : ℕ) (σ : Sing p X) :
   ∃ m : ℕ,(_cK R X m).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
 classical
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric (isCompact_univ (X:=_cW p))
   (fun i=>(hopen i).preimage σ.continuous)
   (fun t _=>let ⟨i,hi⟩:=hcov (σ t);Set.mem_iUnion.mpr ⟨i,hi⟩)
 have hlt1:(p : ℝ) / (p+1 : ℝ) < 1:=by
   rw [div_lt_one (by positivity)];linarith
 have hnn:0 ≤ (p : ℝ) / (p+1 : ℝ):=div_nonneg (by positivity) (by positivity)
 obtain ⟨m,hm⟩:=exists_pow_lt_of_lt_one hδ hlt1
 refine ⟨m,?_⟩
 have hiter_eq:∀ (k : ℕ) (c:(Fin (p+1) → _cW p) →₀ R),
     (_cK R X k).f p ((SingCpx.map R σ).f p (_cx R c)) =
     (SingCpx.map R σ).f p (_cx R (_cf R k c)):=by
   intro k;induction k with
   | zero=>intro c;rfl
   | succ k ih =>
     intro c
     change (_cT R X).f p ((_cK R X k).f p ((SingCpx.map R σ).f p (_cx R c))) =
            (SingCpx.map R σ).f p (_cx R (_cS R p (_cf R k c)))
     rw [ih c]
     have:((_cT R X).f p).comp (((SingCpx.map R σ).f p).comp (_cx R)) =
         ((SingCpx.map R σ).f p).comp ((_cx R).comp (_cS R p)):=by
       apply _bB;intro w
       simp only [LinearMap.comp_apply,SingCpx.map,_cx,
         Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cT,
         Finsupp.linearCombination_single,one_smul,Sing.map]
       have hcomp:Finsupp.mapDomain (Sing.map (σ.comp (_ct w)))
             (Finsupp.mapDomain _ct (_cS R p (Finsupp.single (_cz p) 1))) =
           Finsupp.mapDomain (Sing.map σ) (Finsupp.mapDomain (Sing.map (_ct w))
             (Finsupp.mapDomain _ct (_cS R p (Finsupp.single (_cz p) 1)))):=by
         rw [← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp];rfl
       rw [hcomp]
       congr 1
       have hm:=_bP R w (_cS R p (Finsupp.single (_cz p) 1))
       simp only [SingCpx.map,_cx,Finsupp.lmapDomain_apply] at hm
       rw [hm]
       congr 1
       have hsd:=_aU R w p (Finsupp.single (_cz p) 1)
       simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_Z] at hsd
       exact hsd
     exact _lCF this (_cf R k c)
 have h1:=hiter_eq m (Finsupp.single (_cz p) 1)
 have hlhs:(SingCpx.map R σ).f p (_cx R (Finsupp.single (_cz p) 1))=Finsupp.single σ 1:=by
   simp [_cx,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_aQ,
     SingCpx.map,Sing.map]
 rw [hlhs] at h1
 intro τ hτ
 have hτs : τ ∈ ((_cK R X m).f p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 rw [h1] at hτs
 simp only [SingCpx.map,_cx,Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',hτ',rfl⟩
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ') with ⟨u,hu,rfl⟩
 have hdiam_u:_cV u < δ := by
   calc _cV u ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV (_cz p) :=
         _V R m (_cz p) u hu
     _ ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * 1:=by
         refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hnn m)
         refine Finset.sup'_le _ _ fun ⟨a,b⟩ _ => ?_
         refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
         change |Pi.single (M:=fun _ => ℝ) a 1 k - Pi.single (M:=fun _ => ℝ) b 1 k| ≤ 1
         simp only [Pi.single_apply]
         split_ifs <;> norm_num
     _ < δ := by linarith
 let t0:_cW p:=⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩
 obtain ⟨i,hi⟩:=hleb (_ct u t0) (Set.mem_univ _)
 exact ⟨i,by
   rintro _ ⟨t,rfl⟩
   exact hi (Metric.mem_ball.mpr (lt_of_le_of_lt (_T u t t0) hdiam_u))⟩
noncomputable def _cL (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m : ℕ) (p : ℕ) :
   (Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R) :=
 ∑ r ∈ Finset.range m,((_cY R X).s p).comp ((_cK R X r).f p)
lemma _bd (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m : ℕ)
   (x:Sing 0 X →₀ R) :
   _cU R X 0 (_cL R X m 0 x)=x - (_cK R X m).f 0 x:=by
 induction m with
 | zero=>simp [_cL,_cK,Cpx.Hom.id]
 | succ m ih =>
   have hstep:_cL R X (m+1) 0 x=_cL R X m 0 x+(_cY R X).s 0 ((_cK R X m).f 0 x):=by
     simp [_cL,Finset.sum_range_succ]
   have htc:_cU R X 0 ((_cY R X).s 0 ((_cK R X m).f 0 x)) =
       (_cK R X m).f 0 x - (_cT R X).f 0 ((_cK R X m).f 0 x) :=
     (_cY R X).zero ((_cK R X m).f 0 x)
   rw [hstep,map_add,ih,htc]
   change x - (_cK R X m).f 0 x+((_cK R X m).f 0 x - (_cT R X).f 0 ((_cK R X m).f 0 x)) =
          x - (_cT R X).f 0 ((_cK R X m).f 0 x)
   abel
lemma _bc (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m p : ℕ)
   (x:Sing (p+1) X →₀ R) :
   _cU R X (p+1) (_cL R X m (p+1) x)+_cL R X m p (_cU R X p x) =
   x - (_cK R X m).f (p+1) x:=by
 induction m with
 | zero=>simp [_cL,_cK,Cpx.Hom.id]
 | succ m ih =>
   have hstep1:_cL R X (m+1) (p+1) x =
       _cL R X m (p+1) x+(_cY R X).s (p+1) ((_cK R X m).f (p+1) x):=by
     simp [_cL,Finset.sum_range_succ]
   have hstep2:_cL R X (m+1) p (_cU R X p x) =
       _cL R X m p (_cU R X p x)+(_cY R X).s p ((_cK R X m).f p (_cU R X p x)):=by
     simp [_cL,Finset.sum_range_succ]
   rw [hstep1,hstep2,map_add,(_cK R X m).comm p x]
   have htc:_cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
       (_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x)) =
       (_cK R X m).f (p+1) x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x) :=
     (_cY R X).succ p ((_cK R X m).f (p+1) x)
   calc _cU R X (p+1) (_cL R X m (p+1) x) +
         _cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
         (_cL R X m p (_cU R X p x)+(_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x)))
       = (_cU R X (p+1) (_cL R X m (p+1) x)+_cL R X m p (_cU R X p x)) +
         (_cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
           (_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x))):=by abel
     _=(x - (_cK R X m).f (p+1) x) +
         ((_cK R X m).f (p+1) x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x)):=by
           rw [ih,htc]
     _=x - (_cK R X (m+1)).f (p+1) x:=by
           change _=x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x);abel
theorem _v (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 𝒱 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i)
   (hle:∀ i,𝒰 i ⊆ 𝒱 i) :
   Cpx.QuasiIso (_bQ R 𝒱).incl:=by
 classical
 have hmOf_def : ∀ (p : ℕ), {m : Sing p X → ℕ // True} := fun _ => ⟨fun _ => 0, trivial⟩
 let mOf:(p : ℕ) → Sing p X → ℕ :=
   Nat.rec
     (fun σ => Nat.find (_ac R 𝒰 hopen hcov 0 σ))
     (fun p prev σ =>
       max (Nat.find (_ac R 𝒰 hopen hcov (p+1) σ))
         (Finset.univ.sup fun i:Fin (p+2)=>prev (σ.face i)))
 have hU_le_V:∀ p,_cq R 𝒰 p ≤ _cq R 𝒱 p:=fun p c hc σ hσ =>
   let ⟨i,hi⟩:=hc σ hσ;⟨i,le_trans hi (hle i)⟩
 have hmOf_spec:∀ p σ,(_cK R X (mOf p σ)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
   intro p σ
   have hle':Nat.find (_ac R 𝒰 hopen hcov p σ) ≤ mOf p σ := by
     cases p with | zero=>exact le_rfl | succ k=>exact le_max_left _ _
   set k:=Nat.find (_ac R 𝒰 hopen hcov p σ)
   have hk:(_cK R X k).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p :=
     Nat.find_spec (_ac R 𝒰 hopen hcov p σ)
   have hsplit:∀ d,(_cK R X (k+d)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
     intro d;induction d with | zero=>exact hk | succ d ih=>exact _aZ R 𝒰 p ih
   simpa [Nat.add_sub_of_le hle'] using hsplit (mOf p σ - k)
 have hmOf_face_le:∀ p (σ : Sing (p+1) X) (i:Fin (p+2)),
     mOf p (σ.face i) ≤ mOf (p+1) σ := fun p σ i=>by
   change mOf p (σ.face i) ≤ max (Nat.find (_ac R 𝒰 hopen hcov (p+1) σ))
     (Finset.univ.sup fun j:Fin (p+2)=>mOf p (σ.face j))
   exact le_trans (Finset.le_sup (f:=fun j:Fin (p+2)=>mOf p (σ.face j)) (Finset.mem_univ i))
     (le_max_right _ _)
 let D (p : ℕ):(Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R) :=
   Finsupp.linearCombination R fun σ : Sing p X=>_cL R X (mOf p σ) p (Finsupp.single σ 1)
 have hD_V : ∀ p {c}, c ∈ _cq R 𝒱 p → D p c ∈ _cq R 𝒱 (p + 1) := by
   intro p c hc
   rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
   refine Submodule.sum_mem _ fun σ hσ => ?_
   have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul]
   refine Submodule.smul_mem _ _ ?_
   simp only [D,Finsupp.linearCombination_single,one_smul,_cL,LinearMap.sum_apply,
     LinearMap.comp_apply]
   refine Submodule.sum_mem _ fun r _ => ?_
   apply _a1 R 𝒱 p
   apply _I R 𝒱 r p
   exact fun τ hτ => by
     have hτσ : τ = σ := by by_contra h;simp [h] at hτ
     rw [hτσ];exact hc σ (Finsupp.mem_support_iff.mp hσ)
 let ρ_fun (p : ℕ):(Sing p X →₀ R) →ₗ[R] (Sing p X →₀ R) :=
   match p with
   | 0=>LinearMap.id - (_cU R X 0).comp (D 0)
   | p+1=>LinearMap.id - (_cU R X (p+1)).comp (D (p+1)) - (D p).comp (_cU R X p)
 have hρ_comm:∀ p x,ρ_fun p (_cU R X p x)=_cU R X p (ρ_fun (p+1) x):=by
   intro p x;cases p with
   | zero =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
     rw [show _cU R X 0 (_cU R X (0+1) (D (0+1) x))=0 from LinearMap.congr_fun (_aN R X 0) (D 1 x),sub_zero]
   | succ k =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
     rw [show _cU R X k (_cU R X (k+1) x)=0 from LinearMap.congr_fun (_aN R X k) x,
         show _cU R X (k+1) (_cU R X (k+2) (D (k+2) x))=0 from _lCF (_aN R X (k+1)) (D (k+2) x),
         map_zero,sub_zero,sub_zero]
 have hDIter_diff_small:∀ (p k m : ℕ) (σ : Sing p X),k ≤ m →
     (_cK R X k).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p →
     _cL R X m p (Finsupp.single σ 1) - _cL R X k p (Finsupp.single σ 1) ∈ _cq R 𝒰 (p+1):=by
   intro p k m σ hkm hk
   have hsplit:∀ d,_cL R X (k+d) p (Finsupp.single σ 1) -
       _cL R X k p (Finsupp.single σ 1) ∈ _cq R 𝒰 (p+1):=by
     intro d;induction d with
     | zero=>simp
     | succ d ih =>
       have hstep:_cL R X (k+(d+1)) p (Finsupp.single σ 1) =
           _cL R X (k+d) p (Finsupp.single σ 1) +
           (_cY R X).s p ((_cK R X (k+d)).f p (Finsupp.single σ 1)):=by
         dsimp [_cL];rw [show k+(d+1)=(k+d)+1 by omega,Finset.sum_range_succ];rfl
       rw [hstep,add_sub_right_comm]
       refine _sAM _ ih (_a1 R 𝒰 p ?_)
       have:∀ e,(_cK R X (k+e)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
         intro e;induction e with | zero=>exact hk | succ e ihe=>exact _aZ R 𝒰 p ihe
       exact this d
   simpa [Nat.add_sub_of_le hkm] using hsplit (m - k)
 have hρ_mem:∀ p c,ρ_fun p c ∈ _cq R 𝒱 p:=fun p c=>by
   apply hU_le_V p
   rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
   refine Submodule.sum_mem _ fun σ _ => ?_
   have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
   cases p with
   | zero =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
       D,Finsupp.linearCombination_single,one_smul]
     rw [_bd,sub_sub_cancel];exact hmOf_spec 0 σ
   | succ k =>
     set m:=mOf (k+1) σ
     have h1 : ρ_fun (k+1) (Finsupp.single σ 1) =
         (_cK R X m).f (k+1) (Finsupp.single σ 1) +
         (_cL R X m k (_cU R X k (Finsupp.single σ 1)) -
           D k (_cU R X k (Finsupp.single σ 1))):=by
       simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
       have hDσ : D (k+1) (Finsupp.single σ 1)=_cL R X m (k+1) (Finsupp.single σ 1):=by
         simp [D,m]
       rw [hDσ]
       have hiter:=_bc R X m k (Finsupp.single σ 1)
       change _cU R X (k+1) _+_cL R X m k (_cU R X k _)=_ at hiter
       have hsub:Finsupp.single σ 1 - _cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)) =
           (_cK R X m).f (k+1) (Finsupp.single σ 1) +
           _cL R X m k (_cU R X k (Finsupp.single σ 1)):=by
         calc _=(_cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)) +
                   _cL R X m k (_cU R X k (Finsupp.single σ 1)) +
                   (_cK R X m).f (k+1) (Finsupp.single σ 1)) -
                   _cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)):=by rw [hiter];abel
           _=_:=by abel
       rw [hsub];abel
     rw [h1]
     refine _sAM _ (hmOf_spec (k+1) σ) ?_
     rw [_bF,map_sum,map_sum,← Finset.sum_sub_distrib]
     refine Submodule.sum_mem _ fun i _ => ?_
     rw [map_smul,map_smul,← smul_sub]
     refine Submodule.smul_mem _ _ ?_
     have hDi:D k (Finsupp.single (σ.face i) 1) =
         _cL R X (mOf k (σ.face i)) k (Finsupp.single (σ.face i) 1):=by simp [D]
     rw [hDi]
     exact hDIter_diff_small k (mOf k (σ.face i)) m (σ.face i)
       (hmOf_face_le k σ i) (hmOf_spec k (σ.face i))
 let ρ : Cpx.Hom (SingCpx R X) (_bQ R 𝒱).toCpx :=
   { f := fun p => (ρ_fun p).codRestrict (_cq R 𝒱 p) (hρ_mem p)
     comm:=fun p x=>Subtype.ext (hρ_comm p x) }
 let e:Cpx.HomotopyEquiv (_bQ R 𝒱).toCpx (SingCpx R X) :=
   { toFun := (_bQ R 𝒱).incl
     invFun := ρ
     left_inv := {
       s:=fun p=>(-(D p).comp (_cq R 𝒱 p).subtype).codRestrict (_cq R 𝒱 (p+1))
         (fun x=>Submodule.neg_mem _ (hD_V p x.2))
       zero:=fun x=>Subtype.ext (by
         change _cU R X 0 (-D 0 x.1) = ρ_fun 0 x.1 - x.1
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel)
       succ:=fun p x=>Subtype.ext (by
         change _cU R X (p+1) (-D (p+1) x.1)+(-D p (_cU R X p x.1)) = ρ_fun (p+1) x.1 - x.1
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel) }
     right_inv := {
       s:=fun p => -D p
       zero:=fun x=>by
         change _cU R X 0 (-D 0 x) = ρ_fun 0 x - x
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel
       succ:=fun p x=>by
         change _cU R X (p+1) (-D (p+1) x)+(-D p (_cU R X p x)) = ρ_fun (p+1) x - x
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel } }
 exact e.quasiIso
lemma _4 (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i) :
   Cpx.QuasiIso (_bQ R 𝒰).incl :=
 _v R 𝒰 𝒰 hopen hcov (fun _=>le_rfl)
lemma Cpx.SES.five_lemma_hom {k : Type} [Field k]
   {A B C A' B' C' : Cpx k} (S : Cpx.SES A B C) (S' : Cpx.SES A' B' C')
   (fA:Cpx.Hom A A') (fB:Cpx.Hom B B') (fC:Cpx.Hom C C')
   (hi:∀ n x,fB.f n (S.i.f n x)=S'.i.f n (fA.f n x))
   (hp:∀ n x,fC.f n (S.p.f n x)=S'.p.f n (fB.f n x))
   (hA:Cpx.QuasiIso fA) (hB:Cpx.QuasiIso fB) :
   Cpx.QuasiIso fC:=by
 intro n
 cases n with
 | zero =>
   exact Cpx.five_lemma
     (S.i.mapH 0) (S.p.mapH 0) (0:C.H 0 →ₗ[k] PUnit) (0:PUnit →ₗ[k] PUnit)
     (S'.i.mapH 0) (S'.p.mapH 0) (0:C'.H 0 →ₗ[k] PUnit) (0:PUnit →ₗ[k] PUnit)
     (fA.mapH 0) (fB.mapH 0) (fC.mapH 0) (LinearMap.id) (LinearMap.id)
     (S.exact_B 0)
     (by rw [LinearMap.range_eq_top.mpr S.p_mapH_zero_surj,LinearMap.ker_zero])
     (by ext x;simp)
     (S'.exact_B 0)
     (by rw [LinearMap.range_eq_top.mpr S'.p_mapH_zero_surj,LinearMap.ker_zero])
     (by ext x;simp)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (fun x=>by induction x using Cpx.H_ind with | h b hb=>simp [hp])
     (fun _=>rfl) (fun _=>rfl)
     (hA 0).2 (hB 0) Function.bijective_id Function.injective_id
 | succ m =>
   exact Cpx.five_lemma
     (S.i.mapH (m+1)) (S.p.mapH (m+1)) (S.delta m) (S.i.mapH m)
     (S'.i.mapH (m+1)) (S'.p.mapH (m+1)) (S'.delta m) (S'.i.mapH m)
     (fA.mapH (m+1)) (fB.mapH (m+1)) (fC.mapH (m+1)) (fA.mapH m) (fB.mapH m)
     (S.exact_B (m+1)) (S.exact_C m) (S.exact_A m)
     (S'.exact_B (m+1)) (S'.exact_C m) (S'.exact_A m)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (fun x=>by induction x using Cpx.H_ind with | h b hb=>simp [hp])
     (fun x=>_lCF (S.delta_nat S' fA fB fC hi hp m) x)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (hA (m+1)).2 (hB (m+1)) (hA m) (hB m).1
theorem _ai {k : Type} [Field k] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hcov:∀ x:X,x ∈ interior A ∨ x ∈ interior B) (n : ℕ) :
   Function.Bijective (RelH.map k n (_bR B)
     (A := {x : B | (x : X) ∈ A}) (B := A) (fun _ hx => hx)) := by
 let 𝒰 : Bool → Set X:=fun b=>if b then interior A else interior B
 let 𝒱 : Bool → Set X:=fun b=>if b then A else B
 have hq:Cpx.QuasiIso (_bQ k 𝒱).incl :=
   _v k 𝒰 𝒱 (fun b=>by cases b <;> exact isOpen_interior)
     (fun x=>by rcases hcov x with h | h;exact ⟨true,h⟩;exact ⟨false,h⟩)
     (fun b=>by cases b <;> exact interior_subset)
 let A_in_V:Cpx.SubCpx (_bQ k 𝒱).toCpx :=
   { sub := fun p => (_ch k A p).comap (_cq k 𝒱 p).subtype
     d_mem:=fun p x hx=>(_bI k A).d_mem p hx }
 let fA:Cpx.Hom A_in_V.toCpx (_bI k A).toCpx :=
   { f := fun p =>
       { toFun := fun x => ⟨x.1.1, x.2⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 have hfA_q:Cpx.QuasiIso fA:=fun m=>by
   have hbij:∀ p,Function.Bijective (fA.f p):=fun p =>
     ⟨fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun z:_ch k A p=>z.1) h)),
      fun ⟨c,hc⟩=>⟨⟨⟨c,fun σ hσ => ⟨true,hc σ hσ⟩⟩,hc⟩,Subtype.ext rfl⟩⟩
   exact (LinearEquiv.ofBijective (fA.mapH m) (by
     constructor
     · intro a b hab;induction a using Cpx.H_ind with | h x hx =>
       induction b using Cpx.H_ind with | h y hy =>
       rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff] at hab
       rw [Cpx.mkH_eq_mkH_iff]
       rcases hab with ⟨w,hw⟩
       exact ⟨(hbij (m+1)).2 w |>.choose,(hbij m).1 (by
         change (fA.f m) ((A_in_V.toCpx.d m) _)=(fA.f m) (x - y)
         rw [fA.comm m,((hbij (m+1)).2 w).choose_spec,hw];rfl)⟩
     · intro c;induction c using Cpx.H_ind with | h x hx =>
       rcases (hbij m).2 x with ⟨y,hy⟩
       have hyZ:y ∈ A_in_V.toCpx.Z m:=by
         cases m with
         | zero=>trivial
         | succ r=>exact (hbij r).1 (by rw [fA.comm r,hy,hx,map_zero])
       exact ⟨A_in_V.toCpx.mkH m y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩)).bijective
 let fC:Cpx.Hom A_in_V.quotCpx (RelCpx k X A) :=
   { f := fun p => Submodule.mapQ _ _ (_cq k 𝒱 p).subtype (fun _ hx => hx)
     comm:=fun p x=>by refine Quotient.inductionOn' x fun c=>rfl }
 have hfC_q:Cpx.QuasiIso fC :=
   Cpx.SES.five_lemma_hom A_in_V.ses (_bI k A).ses fA (_bQ k 𝒱).incl fC
     (fun _ _=>rfl) (fun _ _=>rfl) hfA_q hq
 let g : Cpx.Hom (RelCpx k B {x : B | (x : X) ∈ A}) A_in_V.quotCpx :=
   { f := fun p => Submodule.mapQ _ _
       ((Finsupp.lmapDomain k k (Sing.map (_bR B))).codRestrict (_cq k 𝒱 p) (fun c τ hτ => by
         classical
         have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR B)) c).support :=
           Finsupp.mem_support_iff.mpr hτ
         rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,_,rfl⟩
         exact ⟨false,by rintro _ ⟨t,rfl⟩;exact (σ t).2⟩))
       (fun c hc τ hτ => by
         classical
         have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR B)) c).support :=
           Finsupp.mem_support_iff.mpr hτ
         rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
         rintro _ ⟨t,rfl⟩;exact hc σ (_fMS hσ) ⟨t,rfl⟩)
     comm:=fun p x=>by
       refine Quotient.inductionOn' x fun c => ?_
       exact congrArg (Submodule.Quotient.mk (p:=A_in_V.sub p))
         (Subtype.ext ((SingCpx.map k (_bR B)).comm p c)) }
 have hg_bij:∀ p,Function.Bijective (g.f p):=fun p=>by
   classical
   constructor
   · intro x y h
     refine Quotient.inductionOn' x (fun c₁ h => ?_) h
     refine Quotient.inductionOn' y (fun c₂ h => ?_) h
     change (Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) c₁,_⟩ :
         A_in_V.quotCpx.obj p) =
            Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) c₂,_⟩ at h
     have hsub:Finsupp.lmapDomain k k (Sing.map (_bR B)) (c₁ - c₂) ∈ _ch k A p:=by
       have h0:g.f p (Submodule.Quotient.mk (c₁ - c₂))=0 :=
         (map_sub (g.f p)
           (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) c₁)
           (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) c₂)).trans
           (sub_eq_zero.mpr h)
       exact (Submodule.Quotient.mk_eq_zero (A_in_V.sub p)).mp h0
     apply sub_eq_zero.mp
     change (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) (c₁ - c₂)) = 0
     rw [Submodule.Quotient.mk_eq_zero]
     intro σ hσ
     have hinj:Function.Injective (Sing.map (_bR B) (p:=p)):=by
       intro s1 s2 hs;ext t;exact congrArg (fun f:Sing p X=>f t) hs
     have hmem:(Finsupp.lmapDomain k k (Sing.map (_bR B)) (c₁ - c₂))
         (Sing.map (_bR B) σ) ≠ 0:=by
       rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj]
       exact hσ
     rintro _ ⟨t,rfl⟩
     exact hsub _ hmem ⟨t,rfl⟩
   · intro y
     refine Quotient.inductionOn' y fun ⟨c,hc⟩ => ?_
     have hc':(c:Sing p X →₀ k) ∈ _ch k A p ⊔ _ch k B p:=by
       have h2:(c:Sing p X →₀ k) ∈ _cq k 𝒱 p:=hc
       rwa [_aI] at h2
     obtain ⟨a,ha,b,hb,hab⟩:=(Submodule.mem_sup (p:=_ch k A p) (p':=_ch k B p)).mp hc'
     rcases (_Q k B p).2 ⟨b,hb⟩ with ⟨b',hb'⟩
     refine ⟨Submodule.Quotient.mk b',?_⟩
     change (Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) b',_⟩ :
         A_in_V.quotCpx.obj p) =
            Submodule.Quotient.mk ⟨c,hc⟩
     rw [← sub_eq_zero]
     have heq:Finsupp.lmapDomain k k (Sing.map (_bR B)) b' - c = -a:=by
       have hbv:Finsupp.lmapDomain k k (Sing.map (_bR B)) b'=b:=congrArg Subtype.val hb'
       rw [hbv];rw [show (c:Sing p X →₀ k)=a+b from hab.symm];abel
     exact (Submodule.Quotient.mk_eq_zero _).mpr (by
       change Finsupp.lmapDomain k k (Sing.map (_bR B)) b' - c ∈ _ch k A p
       rw [heq];exact Submodule.neg_mem _ ha)
 have hcomp : RelCpx.map k (_bR B) (A := {x : B | (x : X) ∈ A}) (B := A) (fun _ hx => hx) =
     Cpx.Hom.comp fC g:=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x
   refine Quotient.inductionOn' x fun c=>rfl
 change Function.Bijective ((RelCpx.map k (_bR B) _).mapH n)
 rw [hcomp,Cpx.Hom.mapH_comp]
 have hg_q:Function.Bijective (g.mapH n):=by
   constructor
   · intro a b hab;induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff] at hab
     rw [Cpx.mkH_eq_mkH_iff]
     rcases hab with ⟨w,hw⟩
     rcases (hg_bij (n+1)).2 w with ⟨v,hv⟩
     refine ⟨v,(hg_bij n).1 (by rw [g.comm n,hv,hw,map_sub])⟩
   · intro c;induction c using Cpx.H_ind with | h x hx =>
     rcases (hg_bij n).2 x with ⟨y,hy⟩
     have hyZ : y ∈ (RelCpx k B {x : B | (x : X) ∈ A}).Z n := by
       cases n with
       | zero=>trivial
       | succ r=>exact (hg_bij r).1 (by rw [g.comm r,hy,hx,map_zero])
     exact ⟨(RelCpx k B {x : B | (x : X) ∈ A}).mkH n y hyZ, by rw [Cpx.Hom.mapH_mkH]; congr 1⟩
 exact (hfC_q n).comp hg_q
noncomputable def _cJ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (U V : Set X) :
   Cpx.Hom (SingCpx R (U ∩ V:Set X)) (_cB R U V) :=
 Cpx.Hom.comp (_cC R U V).i (_bG R (U ∩ V))
noncomputable def _cR (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (U V:Set X) :
   Cpx.SES (_bI R (U ∩ V)).toCpx (_cB R U V)
     (_bQ R (fun b:Bool=>if b then U else V)).toCpx :=
 _cC R U V
noncomputable def _b0 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R where
 obj p:=((Sing p X →₀ R) ⧸ _ch R A p) × ((Sing p X →₀ R) ⧸ _ch R B p)
 add _:=inferInstance
 mod _:=inferInstance
 d p:=LinearMap.prodMap ((RelCpx R X A).d p) ((RelCpx R X B).d p)
 dd p:=by
   apply LinearMap.ext;rintro ⟨a,b⟩
   exact Prod.ext (_lCF ((RelCpx R X A).dd p) a)
                  (_lCF ((RelCpx R X B).dd p) b)
noncomputable def _aX (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R :=
 (_bQ R (fun b:Bool=>if b then A else B)).quotCpx
noncomputable def _b1 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) :
   Cpx.SES (RelCpx R X (A ∩ B)) (_b0 R A B) (_aX R A B) where
 i :=
   { f := fun p =>
       { toFun := fun z =>
           (Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ _ hx=>(hc σ hσ hx).1) z,
            Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ _ hx=>(hc σ hσ hx).2) z)
         map_add':=fun x y=>Prod.ext (map_add _ x y) (map_add _ x y)
         map_smul':=fun r x=>Prod.ext (map_smul _ r x) (map_smul _ r x) }
     comm:=fun p x=>by
       refine Quotient.inductionOn' x fun c=>rfl }
 p :=
   { f := fun p =>
       let pA:((Sing p X →₀ R) ⧸ _ch R A p) →ₗ[R]
           ((Sing p X →₀ R) ⧸ _cq R (fun b:Bool=>if b then A else B) p) :=
         Submodule.mapQ _ _ LinearMap.id (fun _ hc=>by
           rw [_aI];exact Submodule.mem_sup_left hc)
       let pB:((Sing p X →₀ R) ⧸ _ch R B p) →ₗ[R]
           ((Sing p X →₀ R) ⧸ _cq R (fun b:Bool=>if b then A else B) p) :=
         Submodule.mapQ _ _ LinearMap.id (fun _ hc=>by
           rw [_aI];exact Submodule.mem_sup_right hc)
       pA.coprod (-pB)
     comm:=fun p ⟨x,y⟩=>by
       refine Quotient.inductionOn' x fun a=>Quotient.inductionOn' y fun b => ?_
       have hdm:_cq R (fun b:Bool=>if b then A else B) (p+1) ≤
           Submodule.comap (_cU R X p) (_cq R (fun b:Bool=>if b then A else B) p) :=
         fun _ hx=>(_bQ R (fun b:Bool=>if b then A else B)).d_mem p hx
       change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) (_cU R X p a) +
              -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) (_cU R X p b)) =
              (Submodule.mapQ _ _ (_cU R X p) hdm)
                (Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) (p+1)) a +
                -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) (p+1)) b))
       rw [map_add,map_neg];rfl }
 i_inj p z1 z2 h:=by
   refine Quotient.inductionOn' z1 (fun a h => ?_) h
   refine Quotient.inductionOn' z2 (fun b h => ?_) h
   have h1:a - b ∈ _ch R A p :=
     (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.fst h))
   have h2:a - b ∈ _ch R B p :=
     (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.snd h))
   exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr fun σ hσ y hy=>⟨h1 σ hσ hy,h2 σ hσ hy⟩)
 p_surj p z:=by
   refine Quotient.inductionOn' z fun c => ?_
   exact ⟨(Submodule.Quotient.mk c,0),by
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) c +
       -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) 0)=_
     simp;rfl⟩
 exact p:=by
   ext ⟨x,y⟩
   refine Quotient.inductionOn' x fun a=>Quotient.inductionOn' y fun b => ?_
   constructor
   · rintro ⟨z,hz⟩
     refine Quotient.inductionOn' z (fun (c:Sing p X →₀ R) hz => ?_) hz
     have h1:c - a ∈ _ch R A p :=
       (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.fst hz))
     have h2:c - b ∈ _ch R B p :=
       (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.snd hz))
     have hsub_eq:a - b=(c - b) + -(c - a):=by abel
     have hmem:a - b ∈ _cq R (fun b:Bool=>if b then A else B) p:=by
       rw [hsub_eq,_aI,Submodule.mem_sup]
       exact ⟨-(c - a),Submodule.neg_mem _ h1,c - b,h2,by abel⟩
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) a +
            -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) b)=0
     rw [← sub_eq_add_neg,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
     exact hmem
   · intro hab
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) a +
            -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) b)=0 at hab
     rw [← sub_eq_add_neg,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero,
         _aI,Submodule.mem_sup] at hab
     rcases hab with ⟨u,hu,v,hv,huv⟩
     refine ⟨Submodule.Quotient.mk (a - u),?_⟩
     refine Prod.ext ?_ ?_
     · change Submodule.Quotient.mk (a - u)=Submodule.Quotient.mk a
       rw [← sub_eq_zero]
       change Submodule.Quotient.mk (a - u - a)=0
       rw [Submodule.Quotient.mk_eq_zero]
       have:a - u - a = -u:=by abel
       rw [this];exact Submodule.neg_mem _ hu
     · change Submodule.Quotient.mk (a - u)=Submodule.Quotient.mk b
       rw [← sub_eq_zero]
       change Submodule.Quotient.mk (a - u - b)=0
       rw [Submodule.Quotient.mk_eq_zero]
       have:a - u - b=v:=by
         have:a - b=u+v:=huv.symm
         calc a - u - b=(a - b) - u:=by abel
           _=(u+v) - u:=by rw [this]
           _=v:=by abel
       rw [this];exact hv
abbrev _cH (d : ℕ):=Metric.sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1
noncomputable def _ca (d : ℕ):EuclideanSpace ℝ (Fin (d+2)) :=
 EuclideanSpace.single (Fin.last (d+1)) (1 : ℝ)
noncomputable def _cg (d : ℕ):EuclideanSpace ℝ (Fin (d+2)) :=
 EuclideanSpace.single (Fin.last (d+1)) (-1 : ℝ)
def _b4 (d : ℕ):Set (_cH (d+1)) :=
 {x | x.1 ≠ _cg d}
def _b3 (d : ℕ):Set (_cH (d+1)) :=
 {x | x.1 ≠ _ca d}
lemma _av (d : ℕ):IsOpen (_b4 d) :=
 isOpen_ne.preimage continuous_subtype_val
lemma _au (d : ℕ):IsOpen (_b3 d) :=
 isOpen_ne.preimage continuous_subtype_val
lemma _o (d : ℕ):_b4 d ∪ _b3 d=Set.univ:=by
 ext x;simp only [_b4,_b3,Set.mem_union,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
 by_contra h;push Not at h
 have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) (h.1.symm.trans h.2)
 simp [_cg,_ca] at this;norm_num at this
lemma _G (d : ℕ):ContractibleSpace (_b4 d):=by
 let np:_b4 d:=⟨⟨_ca d,by simp [_ca]⟩,by
   intro h
   have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
   simp [_ca,_cg] at this;norm_num at this⟩
 have hne:∀ (t:unitInterval) (x:_b4 d),
     (1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d ≠ 0:=by
   intro t x h0
   by_cases ht1:(t : ℝ)=1
   · rw [ht1,sub_self,zero_smul,zero_add,one_smul] at h0
     have:=congrArg norm h0;simp [_ca] at this
   · by_cases ht0:(t : ℝ)=0
     · rw [ht0,sub_zero,one_smul,zero_smul,add_zero] at h0
       have:=x.1.2;rw [Metric.mem_sphere,dist_zero_right,h0,norm_zero] at this;norm_num at this
     · have h1:0 < 1 - (t : ℝ):=by linarith [t.2.2,lt_of_le_of_ne t.2.2 ht1]
       have hx:x.1.1 = -(((t : ℝ) / (1 - (t : ℝ))) • _ca d):=by
         have:=eq_neg_of_add_eq_zero_left h0
         have:=congrArg (fun v=>(1 - (t : ℝ))⁻¹ • v) this
         simpa [smul_smul,inv_mul_cancel₀ h1.ne',div_eq_inv_mul] using this
       have hnx : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       have hnn : ‖_ca d‖ = 1:=by simp [_ca]
       rw [hx,norm_neg,norm_smul,hnn,mul_one,
         Real.norm_of_nonneg (div_nonneg t.2.1 h1.le)] at hnx
       have heq:(t : ℝ)=1 - (t : ℝ):=(div_eq_one_iff_eq h1.ne').mp hnx
       rw [show (t : ℝ) / (1 - (t : ℝ))=1 from hnx,one_smul] at hx
       have hsp : -_ca d=_cg d:=by
         ext i;simp [_ca,_cg,EuclideanSpace.single_apply];split_ifs <;> ring
       exact x.2 (hx.trans hsp)
 have hns:∀ (t:unitInterval) (x:_b4 d),
     ‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d) ≠ _cg d:=by
   intro t x h0
   set v:=(1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d
   have hvn:0 < ‖v‖ := norm_pos_iff.mpr (hne t x)
   have hv:v = ‖v‖ • _cg d:=by
     have:=congrArg (fun w => ‖v‖ • w) h0
     simpa [smul_smul,mul_inv_cancel₀ hvn.ne'] using this
   by_cases ht1:(t : ℝ)=1
   · have:_ca d = ‖v‖ • _cg d:=by simpa [v,ht1] using hv
     have hc:=congrArg (fun w:EuclideanSpace ℝ (Fin (d+2))=>w (Fin.last (d+1))) this
     simp [_ca,_cg] at hc;linarith
   · have h1:0 < 1 - (t : ℝ):=lt_of_le_of_ne (by linarith [t.2.2]) (fun h=>ht1 (by linarith))
     have hsp:_ca d = -_cg d:=by
       ext i;simp [_ca,_cg,EuclideanSpace.single_apply];split_ifs <;> ring
     have hx:(1 - (t : ℝ)) • x.1.1=(‖v‖ + (t : ℝ)) • _cg d:=by
       change (1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d = ‖v‖ • _cg d at hv
       rw [hsp,smul_neg] at hv
       calc (1 - (t : ℝ)) • x.1.1 = ‖v‖ • _cg d+(t : ℝ) • _cg d :=
             eq_add_of_sub_eq hv
         _=(‖v‖ + (t : ℝ)) • _cg d:=(add_smul _ _ _).symm
     have hnx : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
     have hns1 : ‖_cg d‖ = 1:=by simp [_cg]
     have hnrm:=congrArg norm hx
     rw [norm_smul,norm_smul,hnx,hns1,mul_one,mul_one,
         Real.norm_of_nonneg h1.le,Real.norm_of_nonneg (by linarith [hvn,t.2.1])] at hnrm
     have hx':x.1.1=_cg d:=by
       rw [← hnrm] at hx
       exact smul_right_injective _ h1.ne' hx
     exact x.2 hx'
 let invT (t:unitInterval):unitInterval :=
   ⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩
 have hne':∀ (t:unitInterval) (x:_b4 d),(t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d ≠ 0:=by
   intro t x
   have:=hne (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 have hns':∀ (t:unitInterval) (x:_b4 d),
     ‖(t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d‖⁻¹ •
       ((t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d) ≠ _cg d:=by
   intro t x
   have:=hns (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 refine ⟨⟨{
   toFun:=ContinuousMap.const _ ()
   invFun:=ContinuousMap.const _ np
   left_inv := ⟨{
     toFun:=fun tx =>
       ⟨⟨‖(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d‖⁻¹ •
           ((tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d),by
         rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne' tx.1 tx.2))⟩,
         hns' tx.1 tx.2⟩
     continuous_toFun:=by
       have hc:Continuous fun tx:unitInterval × _b4 d =>
           (tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d :=
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
       exact ((hc.norm.inv₀ fun tx=>norm_ne_zero_iff.mpr (hne' tx.1 tx.2)).smul hc).subtype_mk _
         |>.subtype_mk _
     map_zero_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hn1 : ‖_ca d‖ = 1:=by simp [_ca]
       simp [hn1,np]
     map_one_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hx1 : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       simp [hx1] }⟩
   right_inv:=ContinuousMap.Homotopic.refl _ }⟩⟩
lemma _F (d : ℕ):ContractibleSpace (_b3 d):=by
 have:=_G d
 let e:_b4 d ≃ₜ _b3 d :=
   { toFun := fun x => ⟨⟨-x.1.1, by simp [Metric.mem_sphere.mp x.1.2]⟩, fun h => by
       apply x.2
       have hsp : -_ca d=_cg d:=by
         ext i;simp [_ca,_cg];split_ifs <;> ring
       calc x.1.1 = -(-x.1.1):=(neg_neg _).symm
         _ = -_ca d:=congrArg Neg.neg h
         _=_cg d:=hsp⟩
     invFun:=fun x=>⟨⟨-x.1.1,by simp [Metric.mem_sphere.mp x.1.2]⟩,fun h=>by
       apply x.2
       have hnp : -_cg d=_ca d:=by
         ext i;simp [_ca,_cg];split_ifs <;> ring
       calc x.1.1 = -(-x.1.1):=(neg_neg _).symm
         _ = -_cg d:=congrArg Neg.neg h
         _=_ca d:=hnp⟩
     left_inv:=fun x=>by ext;simp
     right_inv:=fun x=>by ext;simp
     continuous_toFun:=((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk
       (fun x=>by simp [Metric.mem_sphere.mp x.1.2])).subtype_mk _
     continuous_invFun:=((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk
       (fun x=>by simp [Metric.mem_sphere.mp x.1.2])).subtype_mk _ }
 exact e.contractibleSpace_iff.mp this
noncomputable def _bi (d : ℕ) :
   ContinuousMap.HomotopyEquiv (_b4 d ∩ _b3 d:Set (_cH (d+1))) (_cH d):=by
 let drop (v:EuclideanSpace ℝ (Fin (d+2))):EuclideanSpace ℝ (Fin (d+1)) :=
   (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm (fun i=>v i.castSucc)
 let lift (u:EuclideanSpace ℝ (Fin (d+1))):EuclideanSpace ℝ (Fin (d+2)) :=
   (EuclideanSpace.equiv (Fin (d+2)) ℝ).symm (Fin.snoc u 0)
 have hdrop_ne:∀ x:(_b4 d ∩ _b3 d:Set (_cH (d+1))),drop x.1.1 ≠ 0:=by
   intro x h0
   have hall:∀ i:Fin (d+1),x.1.1 i.castSucc=0:=fun i =>
     congrArg (fun v:EuclideanSpace ℝ (Fin (d+1))=>v i) h0
   have hnorm : ‖x.1.1‖ ^ 2=(x.1.1 (Fin.last (d+1))) ^ 2:=by
     rw [EuclideanSpace.norm_sq_eq]
     trans ‖x.1.1 (Fin.last (d+1))‖ ^ 2
     · refine Finset.sum_eq_single (Fin.last (d+1)) (fun i _ hi => ?_)
         (fun h=>absurd (Finset.mem_univ _) h)
       have:i=(⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h=>hi (Fin.ext h))⟩:Fin (d+1)).castSucc:=rfl
       rw [this,hall];simp
     · rw [Real.norm_eq_abs,sq_abs]
   have hx1 : ‖x.1.1‖ = 1:=by simp [Metric.mem_sphere.mp x.1.2]
   rw [hx1,one_pow] at hnorm
   rcases sq_eq_one_iff.mp hnorm.symm with hpos | hneg
   · exact x.2.2 (by
       ext i;refine Fin.lastCases ?_ ?_ i
       · simp [_ca,hpos]
       · intro j;simp [_ca,Fin.castSucc_ne_last,hall j])
   · exact x.2.1 (by
       ext i;refine Fin.lastCases ?_ ?_ i
       · simp [_cg,hneg]
       · intro j;simp [_cg,Fin.castSucc_ne_last,hall j])
 have hlift_drop:∀ x,(lift (drop x)) (Fin.last (d+1))=0:=by
   intro x;simp [lift]
 have hlift_mem:∀ u:_cH d,lift u.1 ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin (d+2))) 1 ∧
     lift u.1 ≠ _cg d ∧ lift u.1 ≠ _ca d:=by
   intro u
   refine ⟨?_,?_,?_⟩
   · rw [Metric.mem_sphere,dist_zero_right]
     have hsq : ‖lift u.1‖ ^ 2 = ‖u.1‖ ^ 2:=by
       rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc]
       simp [lift,Fin.snoc_castSucc,Fin.snoc_last]
     have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
     rw [hu1,one_pow] at hsq
     nlinarith [norm_nonneg (lift u.1)]
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
     simp [lift,_cg] at this
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
     simp [lift,_ca] at this
 have hdrop_cont:Continuous drop :=
   (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp
     (continuous_pi fun i=>(EuclideanSpace.proj i.castSucc).continuous)
 have hlift_cont:Continuous lift :=
   (EuclideanSpace.equiv (Fin (d+2)) ℝ).symm.continuous.comp
     (continuous_pi fun i=>Fin.lastCases (by simp [Fin.snoc_last];exact continuous_const)
       (fun j=>by simp [Fin.snoc_castSucc];exact (EuclideanSpace.proj j).continuous) i)
 have hdrop_norm_pos:∀ x:(_b4 d ∩ _b3 d:Set (_cH (d+1))),
     0 < ‖drop x.1.1‖ := fun x=>norm_pos_iff.mpr (hdrop_ne x)
 let r:C((_b4 d ∩ _b3 d:Set (_cH (d+1))),_cH d) :=
   ⟨fun x=>⟨‖drop x.1.1‖⁻¹ • drop x.1.1,by
     rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
     exact inv_mul_cancel₀ (hdrop_norm_pos x).ne'⟩,
     (((hdrop_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).norm.inv₀
       (fun x=>(hdrop_norm_pos x).ne')).smul
       (hdrop_cont.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
       (fun x=>by
         rw [Metric.mem_sphere,dist_zero_right]
         change ‖‖drop x.1.1‖⁻¹ • drop x.1.1‖ = 1
         rw [norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (hdrop_norm_pos x).ne')⟩
 let j:C(_cH d,(_b4 d ∩ _b3 d:Set (_cH (d+1)))) :=
   ⟨fun u=>⟨⟨lift u.1,(hlift_mem u).1⟩,(hlift_mem u).2.1,(hlift_mem u).2.2⟩,
     (hlift_cont.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _⟩
 have hpath_ne:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     (1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1) ≠ 0:=by
   intro t x h0
   have hlast:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h0
   have hdrop_eq:∀ i:Fin (d+1),
       ((1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹) * x.1.1 i.castSucc=0:=by
     intro i
     have hc:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v i.castSucc) h0
     have hl:lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc = ‖drop x.1.1‖⁻¹ * x.1.1 i.castSucc:=by
       simp [lift,drop,Fin.snoc_castSucc]
     simpa [hl,add_mul,mul_assoc] using hc
   have hpos_coeff:0 < (1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹ := by
     by_cases ht:(t : ℝ)=0
     · simp [ht]
     · have:0 < (t : ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht)
       have h1:0 ≤ 1 - (t : ℝ):=by linarith [t.2.2]
       have h2:0 < (t : ℝ) * ‖drop x.1.1‖⁻¹ := mul_pos this (inv_pos.mpr (hdrop_norm_pos x))
       linarith
   apply hdrop_ne x
   ext i;exact (mul_eq_zero.mp (hdrop_eq i)).resolve_left hpos_coeff.ne'
 have hpath_drop_ne:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     drop (‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))) ≠ 0:=by
   intro t x h0
   set v:=(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)
   have hvn:0 < ‖v‖ := norm_pos_iff.mpr (hpath_ne t x)
   have hpos_coeff:0 < (1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹ := by
     by_cases ht:(t : ℝ)=0
     · simp [ht]
     · have:0 < (t : ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht)
       have h1:0 ≤ 1 - (t : ℝ):=by linarith [t.2.2]
       linarith [mul_pos this (inv_pos.mpr (hdrop_norm_pos x))]
   apply hdrop_ne x;ext i
   have hc:=congrArg (fun w:EuclideanSpace ℝ (Fin (d+1))=>w i) h0
   have hl:lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc = ‖drop x.1.1‖⁻¹ * x.1.1 i.castSucc:=by
     simp [lift,drop,Fin.snoc_castSucc]
   have hc' : ‖v‖⁻¹ * (((1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹) * x.1.1 i.castSucc)=0:=by
     have hc1 : ‖v‖⁻¹ * ((1 - (t : ℝ)) * x.1.1 i.castSucc +
         (t : ℝ) * lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc)=0:=hc
     rw [hl] at hc1
     linarith [hc1]
   exact ((mul_eq_zero.mp hc').resolve_left (inv_ne_zero hvn.ne') |> mul_eq_zero.mp).resolve_left hpos_coeff.ne'
 have hnot_poles:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     let w := ‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))
     w ≠ _cg d ∧ w ≠ _ca d:=by
   intro t x
   constructor
   · intro h;apply hpath_drop_ne t x;rw [h];ext i;simp [drop,_cg,Fin.castSucc_ne_last]
   · intro h;apply hpath_drop_ne t x;rw [h];ext i;simp [drop,_ca,Fin.castSucc_ne_last]
 let invT (t:unitInterval):unitInterval :=
   ⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩
 have hpath_ne':∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     (t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1) ≠ 0:=by
   intro t x
   have:=hpath_ne (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 have hnot_poles':∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     let w := ‖(t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))
     w ≠ _cg d ∧ w ≠ _ca d:=by
   intro t x
   have:=hnot_poles (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 exact {
   toFun:=r
   invFun:=j
   left_inv := ⟨{
     toFun:=fun tx =>
       let v:=(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • lift (‖drop tx.2.1.1‖⁻¹ • drop tx.2.1.1)
       ⟨⟨‖v‖⁻¹ • v,by
         rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpath_ne' tx.1 tx.2))⟩,
         hnot_poles' tx.1 tx.2⟩
     continuous_toFun:=by
       let vfun:unitInterval × (_b4 d ∩ _b3 d:Set (_cH (d+1))) →
           EuclideanSpace ℝ (Fin (d+2)) :=
         fun tx=>(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • lift (‖drop tx.2.1.1‖⁻¹ • drop tx.2.1.1)
       have hvc:Continuous vfun :=
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
             (hlift_cont.comp (continuous_subtype_val.comp (r.continuous.comp continuous_snd))))
       exact ((hvc.norm.inv₀ fun tx=>norm_ne_zero_iff.mpr (hpath_ne' tx.1 tx.2)).smul hvc).subtype_mk _
         |>.subtype_mk _
     map_zero_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hl1 : ‖lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖ = 1:=by
         have h:=(hlift_mem (r x)).1
         rw [Metric.mem_sphere,dist_zero_right] at h
         exact h
       simp [j,r,hl1]
     map_one_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hx1 : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       simp [hx1] }⟩
   right_inv:=by
     have:r.comp j=ContinuousMap.id _:=by
       ext u i
       have hdl:drop (lift u.1)=u.1:=by ext k;simp [drop,lift,Fin.snoc_castSucc]
       have hu1 : ‖u.1‖ = 1:=by simp [Metric.mem_sphere.mp u.2]
       simp [r,j,hdl,hu1]
     exact this ▸ ContinuousMap.Homotopic.refl _ }
section LocalHomologyThm
lemma _k {R : Type} [CommRing R] {C D : Cpx R}
   (φ : Cpx.Hom C D) (hbij:∀ p,Function.Bijective (φ.f p)) (n : ℕ) :
   Function.Bijective (φ.mapH n):=by
 constructor
 · intro a b hab
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH] at hab
   rw [Cpx.mkH_eq_mkH_iff] at hab ⊢
   rcases hab with ⟨w,hw⟩
   rcases (hbij (n+1)).2 w with ⟨v,hv⟩
   exact ⟨v,(hbij n).1 (by rw [φ.comm n,hv,hw,map_sub])⟩
 · intro c
   induction c using Cpx.H_ind with | h x hx =>
   rcases (hbij n).2 x with ⟨y,hy⟩
   have hyZ:y ∈ C.Z n:=by
     cases n with
     | zero=>trivial
     | succ r=>exact (hbij r).1 (by rw [φ.comm r,hy,hx,map_zero])
   exact ⟨C.mkH n y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩
lemma _aL {k : Type} [CommRing k] {A B C A' B' C' : Cpx k}
   (S:Cpx.SES A B C) (S':Cpx.SES A' B' C')
   (fA:Cpx.Hom A A') (fB:Cpx.Hom B B') (fC:Cpx.Hom C C')
   (h1:∀ p x,fB.f p (S.i.f p x)=S'.i.f p (fA.f p x))
   (h2:∀ p x,fC.f p (S.p.f p x)=S'.p.f p (fB.f p x))
   (hfA:Cpx.QuasiIso fA) (hfB:Cpx.QuasiIso fB) :
   Cpx.QuasiIso fC:=by
 intro n
 have hsqI:∀ m x,fB.mapH m (S.i.mapH m x)=S'.i.mapH m (fA.mapH m x):=fun m x=>by
   induction x using Cpx.H_ind with | h a ha =>
   simp only [Cpx.Hom.mapH_mkH];congr 1;exact h1 m a
 have hsqP:∀ m x,fC.mapH m (S.p.mapH m x)=S'.p.mapH m (fB.mapH m x):=fun m x=>by
   induction x using Cpx.H_ind with | h b hb =>
   simp only [Cpx.Hom.mapH_mkH];congr 1;exact h2 m b
 have hsqD:∀ m x,fA.mapH m (S.delta m x)=S'.delta m (fC.mapH (m+1) x):=fun m x =>
   _lCF (S.delta_nat S' fA fB fC h1 h2 m) x
 cases n with
 | zero =>
   constructor
   · intro x y hxy
     suffices h:∀ z,fC.mapH 0 z=0 → z=0 from sub_eq_zero.mp (h (x - y) (by rw [map_sub,hxy,sub_self]))
     intro z hz
     rcases S.p_mapH_zero_surj z with ⟨b,rfl⟩
     have hb':fB.mapH 0 b ∈ LinearMap.ker (S'.p.mapH 0):=by
       rw [LinearMap.mem_ker,← hsqP 0];exact hz
     rw [← S'.exact_B 0] at hb'
     rcases hb' with ⟨a',ha'⟩
     rcases (hfA 0).2 a' with ⟨a,rfl⟩
     have hba:S.i.mapH 0 a=b:=(hfB 0).1 (by rw [hsqI 0];exact ha')
     rw [← hba]
     have:S.i.mapH 0 a ∈ LinearMap.ker (S.p.mapH 0):=by rw [← S.exact_B 0];exact ⟨a,rfl⟩
     exact this
   · intro y
     rcases S'.p_mapH_zero_surj y with ⟨b',rfl⟩
     rcases (hfB 0).2 b' with ⟨b,rfl⟩
     exact ⟨S.p.mapH 0 b,hsqP 0 b⟩
 | succ m =>
   constructor
   · intro x y hxy
     suffices h:∀ z,fC.mapH (m+1) z=0 → z=0 from sub_eq_zero.mp (h (x - y) (by rw [map_sub,hxy,sub_self]))
     intro z hz
     have h4:fA.mapH m (S.delta m z)=0:=by rw [hsqD m,hz,map_zero]
     have hd0:S.delta m z=0:=(hfA m).1 (by rw [h4,map_zero])
     have hz':z ∈ LinearMap.range (S.p.mapH (m+1)):=by rw [S.exact_C m];exact hd0
     rcases hz' with ⟨b,rfl⟩
     have h2:fB.mapH (m+1) b ∈ LinearMap.ker (S'.p.mapH (m+1)):=by
       rw [LinearMap.mem_ker,← hsqP (m+1)];exact hz
     rw [← S'.exact_B (m+1)] at h2
     rcases h2 with ⟨a',ha'⟩
     rcases (hfA (m+1)).2 a' with ⟨a,rfl⟩
     have hba:S.i.mapH (m+1) a=b:=(hfB (m+1)).1 (by rw [hsqI (m+1)];exact ha')
     rw [← hba]
     have:S.i.mapH (m+1) a ∈ LinearMap.ker (S.p.mapH (m+1)):=by rw [← S.exact_B (m+1)];exact ⟨a,rfl⟩
     exact this
   · intro y
     have hy4:S'.delta m y ∈ LinearMap.ker (S'.i.mapH m):=by
       rw [← S'.exact_A m];exact ⟨y,rfl⟩
     rcases (hfA m).2 (S'.delta m y) with ⟨x4,hx4⟩
     have hx4k:S.i.mapH m x4=0:=(hfB m).1 (by rw [hsqI m,hx4,map_zero];exact hy4)
     have hx4r:x4 ∈ LinearMap.range (S.delta m):=by rw [S.exact_A m];exact hx4k
     rcases hx4r with ⟨x3,rfl⟩
     have hdiff:y - fC.mapH (m+1) x3 ∈ LinearMap.ker (S'.delta m):=by
       rw [LinearMap.mem_ker,map_sub,← hsqD m,hx4,sub_self]
     rw [← S'.exact_C m] at hdiff
     rcases hdiff with ⟨z2,hz2⟩
     rcases (hfB (m+1)).2 z2 with ⟨x2,rfl⟩
     refine ⟨x3+S.p.mapH (m+1) x2,?_⟩
     rw [map_add,hsqP (m+1),hz2,add_sub_cancel]
lemma _g (e : ℕ):PathConnectedSpace (_cH (e+1)):=by
 haveI:=_G e
 haveI:=_F e
 have h1:IsPathConnected (_b4 e):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
 have h2:IsPathConnected (_b3 e):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
 have hne_i:(_b4 e ∩ _b3 e).Nonempty:=by
   let w:EuclideanSpace ℝ (Fin (e+2)):=EuclideanSpace.single ⟨0,by omega⟩ 1
   refine ⟨⟨w,by simp [w]⟩,?_,?_⟩
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) h
     simp [w,_cg,show (⟨0,by omega⟩:Fin (e+2)) ≠ Fin.last (e+1) by
       intro he;have:=congrArg Fin.val he;simp at this] at this
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) h
     simp [w,_ca,show (⟨0,by omega⟩:Fin (e+2)) ≠ Fin.last (e+1) by
       intro he;have:=congrArg Fin.val he;simp at this] at this
 have hunion:_b4 e ∪ _b3 e=Set.univ:=by
   ext x;constructor
   · intro _;trivial
   · intro _;by_cases h:x.1=_cg e
     · right;intro hn
       have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) (h.symm.trans hn)
       simp [_cg,_ca] at this;norm_num at this
     · left;exact h
 have hpc:IsPathConnected (Set.univ:Set (_cH (e+1))):=by
   rw [← hunion];exact h1.union h2 hne_i
 exact { nonempty := ⟨⟨_ca e, by simp [_ca]⟩⟩
         joined:=fun x y=>by
           rcases hpc.joinedIn x trivial y trivial with ⟨γ,_⟩;exact ⟨γ⟩ }
lemma _r (e : ℕ):ConnectedSpace (_cH (e+1)) :=
 haveI:=_g e;inferInstance
lemma _p (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (i : ℕ):Function.Bijective ((_bG R W).mapH i) :=
 _k (_bG R W) (_Q R W) i
lemma _bL (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
   (f:C(X,Y)) (c:Sing 0 X →₀ R):aug R Y ((SingCpx.map R f).f 0 c)=aug R X c:=by
 have:(aug R Y).comp ((SingCpx.map R f).f 0)=aug R X:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
   simp [aug,SingCpx.map,Finsupp.lmapDomain_apply]
 exact _lCF this c
lemma _aB (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (c:Sing 0 W →₀ R) :
   aug R W c=aug R X ((_bG R W).f 0 c).1 :=
 (_bL R (_bR W) c).symm
lemma _S (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (c:(_bI R W).toCpx.obj 0) :
   aug R W ((LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)).symm c) =
   aug R X c.1:=by
 let e:=LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)
 rw [_aB R W (e.symm c)]
 have h:(_bG R W).f 0 (e.symm c)=c:=e.apply_symm_apply c
 rw [h]
lemma _J (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (x:(_bI R W).toCpx.obj 0) (hx:x ∈ (_bI R W).toCpx.Z 0) :
   _cZ R W ((LinearEquiv.ofBijective ((_bG R W).mapH 0)
     (_p R W 0)).symm ((_bI R W).toCpx.mkH 0 x hx))=aug R X x.1:=by
 let e:=LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)
 have h1:(_bG R W).mapH 0 ((SingCpx R W).mkH 0 (e.symm x) trivial) =
     (_bI R W).toCpx.mkH 0 x hx :=
   congrArg (fun z=>(_bI R W).toCpx.mkH 0 z trivial) (e.apply_symm_apply x)
 have h2:(LinearEquiv.ofBijective ((_bG R W).mapH 0)
     (_p R W 0)).symm ((_bI R W).toCpx.mkH 0 x hx) =
     (SingCpx R W).mkH 0 (e.symm x) trivial:=by
   apply (LinearEquiv.ofBijective _ (_p R W 0)).injective
   exact (LinearEquiv.apply_symm_apply _ _).trans h1.symm
 exact (congrArg (_cZ R W) h2).trans ((_ci R W _ trivial).trans (_S R W x))
noncomputable def _a3 (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (x₀ : EuclideanSpace ℝ (Fin (d+1))) (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) :
   C(_cH d,(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1))))) :=
 ⟨fun u=>⟨x₀ + R • u.1,fun hmem=>by
   have hlt:=Metric.mem_ball.mp (hKR hmem)
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le] at hlt
   have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
   rw [hu1,mul_one] at hlt;exact lt_irrefl R hlt⟩,
   Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.const_smul R)) _⟩
noncomputable def _ap (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (_hKc:IsCompact K) (hKconv:Convex ℝ K) (x₀ : EuclideanSpace ℝ (Fin (d+1))) (hx₀ : x₀ ∈ K)
   (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) :
   ContinuousMap.HomotopyEquiv (Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))) (_cH d):=by
 have hne:∀ y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),y.1 - x₀ ≠ 0:=by
   intro y h0;exact y.2 (sub_eq_zero.mp h0 ▸ hx₀)
 have hnp:∀ y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),0 < ‖y.1 - x₀‖ :=
   fun y=>norm_pos_iff.mpr (hne y)
 let r:C((Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),_cH d) :=
   ⟨fun y=>⟨‖y.1 - x₀‖⁻¹ • (y.1 - x₀),by
     rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
     exact inv_mul_cancel₀ (hnp y).ne'⟩,
     (((continuous_subtype_val.sub continuous_const).norm.inv₀ (fun y=>(hnp y).ne')).smul
       (continuous_subtype_val.sub continuous_const)).subtype_mk
       (fun y=>by
         rw [Metric.mem_sphere,dist_zero_right]
         change ‖‖y.1 - x₀‖⁻¹ • (y.1 - x₀)‖ = 1
         rw [norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (hnp y).ne')⟩
 let j:=_a3 d K x₀ R hR hKR
 have hmem_compl:∀ (t:unitInterval) (y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1))))),
     x₀ + ((t : ℝ)+(1 - (t : ℝ)) * (R / ‖y.1 - x₀‖)) • (y.1 - x₀) ∈ Kᶜ := by
   intro t y hmem
   set s:=(t : ℝ)+(1 - (t : ℝ)) * (R / ‖y.1 - x₀‖)
   by_cases hge:R ≤ ‖y.1 - x₀‖
   · have hlt:=Metric.mem_ball.mp (hKR hmem)
     rw [dist_eq_norm,add_sub_cancel_left,norm_smul] at hlt
     have hs_pos:0 ≤ s:=by
       dsimp [s];have:=t.2.1;have:=t.2.2;positivity
     rw [Real.norm_of_nonneg hs_pos] at hlt
     have hs_mul:s * ‖y.1 - x₀‖ = (t : ℝ) * ‖y.1 - x₀‖ + (1 - (t : ℝ)) * R:=by
       dsimp [s];rw [add_mul,mul_assoc,div_mul_cancel₀ _ (hnp y).ne']
     rw [hs_mul] at hlt
     nlinarith [t.2.1,t.2.2]
   · push Not at hge
     have hs_ge1:1 ≤ s:=by
       dsimp [s]
       have hratio:1 < R / ‖y.1 - x₀‖ := (one_lt_div (hnp y)).mpr hge
       nlinarith [t.2.1,t.2.2]
     have hs_pos:0 < s:=lt_of_lt_of_le zero_lt_one hs_ge1
     have hinv_le1:s⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hs_ge1
     have hcomb:(1 - s⁻¹) • x₀ + s⁻¹ • (x₀ + s • (y.1 - x₀)) ∈ K :=
       hKconv hx₀ hmem (by linarith) (inv_nonneg.mpr hs_pos.le) (by ring)
     have heq:(1 - s⁻¹) • x₀ + s⁻¹ • (x₀ + s • (y.1 - x₀))=y.1:=by
       rw [smul_add,smul_smul,inv_mul_cancel₀ hs_pos.ne',one_smul,
           ← add_assoc,← add_smul,sub_add_cancel,one_smul,add_sub_cancel]
     exact y.2 (heq ▸ hcomb)
 exact {
   toFun:=r
   invFun:=j
   left_inv := ⟨{
     toFun:=fun ty =>
       ⟨x₀ + ((ty.1 : ℝ)+(1 - (ty.1 : ℝ)) * (R / ‖ty.2.1 - x₀‖)) • (ty.2.1 - x₀),
        hmem_compl ty.1 ty.2⟩
     continuous_toFun :=
       (continuous_const.add
         (((continuous_subtype_val.comp continuous_fst).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             (continuous_const.div
               ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
               (fun ty=>(hnp ty.2).ne')))).smul
           ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).subtype_mk _
     map_zero_left:=fun y=>Subtype.ext (by
       simp [j,_a3,r,div_eq_mul_inv,smul_smul])
     map_one_left:=fun y=>Subtype.ext (by simp) }⟩
   right_inv:=by
     have:r.comp j=ContinuousMap.id _:=by
       ext u i
       change (‖(x₀ + R • u.1) - x₀‖⁻¹ • ((x₀ + R • u.1) - x₀)) i=u.1 i
       have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
       rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hu1,mul_one,
           smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
     exact this ▸ ContinuousMap.Homotopic.refl _ }
lemma _l (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (hKc:IsCompact K) (hKconv:Convex ℝ K) (x₀ : EuclideanSpace ℝ (Fin (d+1))) (hx₀ : x₀ ∈ K)
   (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) (u:_cH d) :
   ((_ap d K hKc hKconv x₀ hx₀ R hR hKR).invFun u).1=x₀ + R • u.1:=rfl
lemma _j (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) :
   let 𝒰 : Bool → Set X:=fun b=>if b then A else B
   let f:Cpx.Hom (_bQ R 𝒰).toCpx (_bI R (A ∪ B)).toCpx :=
     { f := fun p =>
         { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => by
             rcases hc σ hσ with ⟨b,hb⟩
             cases b
             · exact le_trans hb _sUR
             · exact le_trans hb _sUL⟩
           map_add':=fun _ _=>rfl
           map_smul':=fun _ _=>rfl }
       comm:=fun _ _=>rfl }
   Cpx.QuasiIso f:=by
 intro 𝒰 f m
 let 𝒱 : Bool → Set (A ∪ B:Set X):=fun b =>
   if b then {x | (x : X) ∈ A} else {x | (x : X) ∈ B}
 have hopen:∀ b,IsOpen (𝒱 b):=fun b=>by
   cases b
   · exact hB.preimage continuous_subtype_val
   · exact hA.preimage continuous_subtype_val
 have hcov:∀ x:(A ∪ B:Set X),∃ b,x ∈ 𝒱 b:=fun x=>by
   rcases x.2 with hx | hx
   · exact ⟨true,hx⟩
   · exact ⟨false,hx⟩
 have hq:Cpx.QuasiIso (_bQ R 𝒱).incl :=
   _4 R 𝒱 hopen hcov
 let e1:Cpx.Hom (_bQ R 𝒱).toCpx (_bQ R 𝒰).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ =>
           ⟨Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) c,fun τ hτ => by
             classical
             have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR (A ∪ B))) c).support :=
               Finsupp.mem_support_iff.mpr hτ
             rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
             rcases hc σ (_fMS hσ) with ⟨b,hb⟩
             refine ⟨b,?_⟩
             rintro _ ⟨t,rfl⟩
             cases b <;> exact hb ⟨t,rfl⟩⟩
         map_add':=fun x y=>Subtype.ext (map_add _ x.1 y.1)
         map_smul':=fun r x=>Subtype.ext (map_smul _ r x.1) }
     comm:=fun p x=>Subtype.ext ((SingCpx.map R (_bR (A ∪ B))).comm p x.1) }
 have he1_bij:∀ p,Function.Bijective (e1.f p):=fun p=>by
   classical
   have hinj:Function.Injective (Sing.map (_bR (A ∪ B)) (p:=p)):=fun s1 s2 hs=>by
     ext t;exact congrArg (fun g:Sing p X=>g t) hs
   constructor
   · intro x y h
     have hv:Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) (x.1 - y.1)=0:=by
       rw [map_sub];exact sub_eq_zero.mpr (congrArg Subtype.val h)
     refine Subtype.ext (sub_eq_zero.mp (by
       ext σ;have:=congrArg (fun f:Sing p X →₀ R=>f (Sing.map (_bR (A ∪ B)) σ)) hv
       simpa [Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj] using this))
   · intro ⟨c,hc⟩
     have hc':c ∈ _ch R (A ∪ B) p:=fun σ hσ => by
       rcases hc σ hσ with ⟨b,hb⟩
       cases b
       · exact le_trans hb _sUR
       · exact le_trans hb _sUL
     rcases (_Q R (A ∪ B) p).2 ⟨c,hc'⟩ with ⟨c',hc'_eq⟩
     have hc'_val:Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) c'=c :=
       congrArg Subtype.val hc'_eq
     have hc'_small:c' ∈ _cq R 𝒱 p:=fun σ hσ => by
       have hmem:c (Sing.map (_bR (A ∪ B)) σ) ≠ 0:=by
         rw [← hc'_val,Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj];exact hσ
       rcases hc _ hmem with ⟨b,hb⟩
       exact ⟨b,by rintro _ ⟨t,rfl⟩;cases b <;> exact hb ⟨t,rfl⟩⟩
     exact ⟨⟨c',hc'_small⟩,Subtype.ext hc'_val⟩
 have he1_q:Cpx.QuasiIso e1:=_k e1 he1_bij
 have hcomp_eq:Cpx.Hom.comp f e1=Cpx.Hom.comp (_bG R (A ∪ B)) (_bQ R 𝒱).incl:=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;rfl
 have hcomp_q:Cpx.QuasiIso (Cpx.Hom.comp f e1):=by
   rw [hcomp_eq];intro n
   rw [Cpx.Hom.mapH_comp]
   exact (_p R (A ∪ B) n).comp (hq n)
 have hfe1:Function.Bijective (f.mapH m ∘ e1.mapH m):=by
   change Function.Bijective ((f.mapH m).comp (e1.mapH m))
   rw [← Cpx.Hom.mapH_comp];exact hcomp_q m
 exact ⟨fun a b hab=>by
     rcases (he1_q m).2 a with ⟨a',rfl⟩
     rcases (he1_q m).2 b with ⟨b',rfl⟩
     exact congrArg (e1.mapH m) (hfe1.1 hab),
   fun c=>let ⟨x,hx⟩:=hfe1.2 c;⟨e1.mapH m x,hx⟩⟩
noncomputable def _aY (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx.Hom (_aX R A B) (RelCpx R X (A ∪ B)) where
 f p:=Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => by
   rcases hc σ hσ with ⟨b,hb⟩
   cases b
   · exact le_trans hb _sUR
   · exact le_trans hb _sUL)
 comm p x:=by refine Quotient.inductionOn' x fun _=>rfl
lemma _D (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) :
   Cpx.QuasiIso (_aY R A B):=by
 let 𝒰 : Bool → Set X:=fun b=>if b then A else B
 let f:Cpx.Hom (_bQ R 𝒰).toCpx (_bI R (A ∪ B)).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => by
           rcases hc σ hσ with ⟨b,hb⟩
           cases b
           · exact le_trans hb _sUR
           · exact le_trans hb _sUL⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 exact _aL (_bQ R 𝒰).ses (_bI R (A ∪ B)).ses
   f (Cpx.Hom.id _) (_aY R A B)
   (fun _ _=>rfl)
   (fun _ _=>rfl)
   (_j R A B hA hB)
   (fun n=>by rw [Cpx.Hom.mapH_id];exact Function.bijective_id)
lemma _f {k : Type} [Field k] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) (i : ℕ)
   [Subsingleton (RelH k i X A)] [Subsingleton (RelH k i X B)]
   [Subsingleton (RelH k (i+1) X (A ∪ B))] :
   Subsingleton (RelH k i X (A ∩ B)):=by
 let S:=_b1 k A B
 have hC:Subsingleton ((_aX k A B).H (i+1)) :=
   (LinearEquiv.ofBijective _ (_D k A B hA hB (i+1))).toEquiv.subsingleton_congr.mpr
     inferInstance
 have hB_sub:Subsingleton ((_b0 k A B).H i):=by
   refine subsingleton_iff.mpr fun a b => ?_
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   have hx1:x.1 ∈ (RelCpx k X A).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hx]
   have hx2:x.2 ∈ (RelCpx k X B).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hx]
   have hy1:y.1 ∈ (RelCpx k X A).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hy]
   have hy2:y.2 ∈ (RelCpx k X B).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hy]
   have h1:(RelCpx k X A).mkH i x.1 hx1=(RelCpx k X A).mkH i y.1 hy1:=Subsingleton.elim _ _
   have h2:(RelCpx k X B).mkH i x.2 hx2=(RelCpx k X B).mkH i y.2 hy2:=Subsingleton.elim _ _
   have h1':x.1 - y.1 ∈ (RelCpx k X A).B i:=(Cpx.mkH_eq_mkH_iff (RelCpx k X A) i x.1 y.1 hx1 hy1).mp h1
   have h2':x.2 - y.2 ∈ (RelCpx k X B).B i:=(Cpx.mkH_eq_mkH_iff (RelCpx k X B) i x.2 y.2 hx2 hy2).mp h2
   rw [Cpx.mkH_eq_mkH_iff]
   rcases h1' with ⟨w1,hw1⟩;rcases h2' with ⟨w2,hw2⟩
   exact ⟨(w1,w2),Prod.ext hw1 hw2⟩
 exact Cpx.subsingleton_of_exact (S.delta i) (S.i.mapH i) (S.exact_A i)
noncomputable def _cp (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   {A B : Set X} (hAB : A ⊆ B) (i : ℕ) : RelH R i X A →ₗ[R] RelH R i X B :=
 (show Cpx.Hom (RelCpx R X A) (RelCpx R X B) from
   { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => le_trans (hc σ hσ) hAB)
     comm:=fun _ x=>by refine Quotient.inductionOn' x fun _=>rfl }).mapH i
lemma _bp (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (i : ℕ) :
   (_cp R hBC i).comp (_cp R hAB i)=_cp R (le_trans hAB hBC) i:=by
 dsimp [_cp];rw [← Cpx.Hom.mapH_comp];congr 1;apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x
 refine Quotient.inductionOn' x fun _=>rfl
lemma _5 (k:Type) [Field k] :
   Nonempty (SingH k 0 (_cH 0) ≃ₗ[k] (k × k)) ∧
   ∀ i : ℕ,0 < i → Subsingleton (SingH k i (_cH 0)):=by
 let pPos:_cH 0:=⟨EuclideanSpace.single 0 1,by simp⟩
 let pNeg:_cH 0:=⟨EuclideanSpace.single 0 (-1),by simp⟩
 have hdisj:∀ (x:_cH 0),x=pPos ∨ x=pNeg:=by
   intro x
   have hx1 : ‖x.1‖ = 1:=by simpa [Metric.mem_sphere] using x.2
   have hsq:(x.1 0) ^ 2=1:=by
     have:=congrArg (· ^ 2) hx1
     rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_one,one_pow] at this
     simpa using this
   rcases sq_eq_one_iff.mp hsq with h | h
   · left;ext j;fin_cases j;simp [pPos,h]
   · right;ext j;fin_cases j;simp [pNeg,h]
 have hne:pPos ≠ pNeg:=by
   intro h;have:=congrArg (fun x:_cH 0=>x.1 0) h;simp [pPos,pNeg] at this;norm_num at this
 have hconst:∀ (p : ℕ) (σ : Sing p (_cH 0)),
     σ = ContinuousMap.const _ pPos ∨ σ = ContinuousMap.const _ pNeg:=by
   intro p σ
   let t0:_cW p:=⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩
   have hconn:IsPreconnected (Set.range σ):=by
     rw [← Set.image_univ];exact isPreconnected_univ.image σ σ.continuous.continuousOn
   have hEq:∀ t,σ t = σ t0:=fun t=>by
     by_contra hne_t
     have hU : IsOpen {x : _cH 0 | 0 < x.1 0} :=
       isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)
     have hV : IsOpen {x : _cH 0 | x.1 0 < 0} :=
       isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val) continuous_const
     have hcov : Set.range σ ⊆ {x : _cH 0 | 0 < x.1 0} ∪ {x : _cH 0 | x.1 0 < 0} := by
       intro x _;rcases hdisj x with rfl | rfl
       · exact Or.inl (by simp [pPos])
       · exact Or.inr (by simp [pNeg])
     rcases hdisj (σ t) with ht | ht <;> rcases hdisj (σ t0) with ht0 | ht0
     · exact hne_t (ht.trans ht0.symm)
     · rcases hconn _ _ hU hV hcov ⟨σ t,⟨t,rfl⟩,by rw [ht];simp [pPos]⟩
         ⟨σ t0,⟨t0,rfl⟩,by rw [ht0];simp [pNeg]⟩ with ⟨z,_,hz1,hz2⟩
       exact lt_irrefl (0 : ℝ) (lt_trans (Set.mem_setOf.mp hz1) (Set.mem_setOf.mp hz2))
     · rcases hconn _ _ hU hV hcov ⟨σ t0,⟨t0,rfl⟩,by rw [ht0];simp [pPos]⟩
         ⟨σ t,⟨t,rfl⟩,by rw [ht];simp [pNeg]⟩ with ⟨z,_,hz1,hz2⟩
       exact lt_irrefl (0 : ℝ) (lt_trans (Set.mem_setOf.mp hz1) (Set.mem_setOf.mp hz2))
     · exact hne_t (ht.trans ht0.symm)
   rcases hdisj (σ t0) with h | h
   · left;ext t j;exact congrArg (fun x:_cH 0=>x.1 j) ((hEq t).trans h)
   · right;ext t j;exact congrArg (fun x:_cH 0=>x.1 j) ((hEq t).trans h)
 let σPos (p : ℕ):Sing p (_cH 0):=ContinuousMap.const _ pPos
 let σNeg (p : ℕ):Sing p (_cH 0):=ContinuousMap.const _ pNeg
 have hface_pos:∀ p i,(σPos (p+1)).face i = σPos p:=fun _ _=>by ext;rfl
 have hface_neg:∀ p i,(σNeg (p+1)).face i = σNeg p:=fun _ _=>by ext;rfl
 have hd_pos:∀ p (r:k),_cU k (_cH 0) p (Finsupp.single (σPos (p+1)) r) =
     (∑ i:Fin (p+2),(-1:k) ^ i.val) • Finsupp.single (σPos p) r:=by
   intro p r
   have hsm:Finsupp.single (σPos (p+1)) r=r • Finsupp.single (σPos (p+1)) (1:k):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF]
   simp_rw [hface_pos]
   rw [← Finset.sum_smul,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hd_neg:∀ p (r:k),_cU k (_cH 0) p (Finsupp.single (σNeg (p+1)) r) =
     (∑ i:Fin (p+2),(-1:k) ^ i.val) • Finsupp.single (σNeg p) r:=by
   intro p r
   have hsm:Finsupp.single (σNeg (p+1)) r=r • Finsupp.single (σNeg (p+1)) (1:k):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF]
   simp_rw [hface_neg]
   rw [← Finset.sum_smul,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hpn:∀ p,σPos p ≠ σNeg p:=fun p h =>
   hne (congrArg (fun f:Sing p (_cH 0)=>f ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩) h)
 have hsplit:∀ p (c:Sing p (_cH 0) →₀ k),
     c=Finsupp.single (σPos p) (c (σPos p))+Finsupp.single (σNeg p) (c (σNeg p)):=by
   intro p c
   classical
   ext τ
   rcases hconst p τ with rfl | rfl
   · change c (σPos p)=Finsupp.single (σPos p) (c (σPos p)) (σPos p) +
       Finsupp.single (σNeg p) (c (σNeg p)) (σPos p)
     rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn p),add_zero]
   · change c (σNeg p)=Finsupp.single (σPos p) (c (σPos p)) (σNeg p) +
       Finsupp.single (σNeg p) (c (σNeg p)) (σNeg p)
     exact (zero_add (c (σNeg p))).symm.trans
       (congrArg₂ (· + ·) (Finsupp.single_eq_of_ne (hpn p).symm).symm Finsupp.single_eq_same.symm)
 have hsum_even:∀ m : ℕ,∑ i:Fin (2 * m+3),(-1:k) ^ i.val=1:=by
   intro m;induction m with
   | zero=>simp [Fin.sum_univ_three]
   | succ m ih =>
     rw [show 2 * (m+1)+3=(2 * m+3)+2 by omega,Fin.sum_univ_castSucc,
       Fin.sum_univ_castSucc]
     simp only [Fin.val_castSucc]
     have h1:(-1:k) ^ (Fin.last (2 * m+3)).val = -1:=by
       simp only [Fin.val_last]
       rw [show 2 * m+3=2 * (m+1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
     have h2:(-1:k) ^ (Fin.last (2 * m+4)).val=1:=by
       simp only [Fin.val_last]
       rw [show 2 * m+4=2 * (m+2) by omega,pow_mul,neg_one_sq,one_pow]
     rw [ih,h1,h2];ring
 constructor
 ·
   let eval:SingH k 0 (_cH 0) →ₗ[k] (k × k) :=
     Submodule.liftQ _
       { toFun := fun c => (c.1 (σPos 0), c.1 (σNeg 0))
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
       (by
         rintro ⟨c,_⟩ ⟨w,hw⟩
         have h0:∑ i:Fin 2,(-1:k) ^ i.val=0:=by rw [Fin.sum_univ_two];norm_num
         have hd0:_cU k (_cH 0) 0 w=0:=by
           rw [hsplit 1 w,map_add,hd_pos,hd_neg,h0,zero_smul,zero_smul,add_zero]
         have hc0:c=0:=hw.symm.trans hd0
         exact Prod.ext (by change c (σPos 0) = 0; rw [hc0]; rfl) (by change c (σNeg 0) = 0; rw [hc0]; rfl))
   refine ⟨LinearEquiv.ofBijective eval ⟨?_,?_⟩⟩
   · intro a b hab
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.mkH_eq_mkH_iff]
     have h1:x (σPos 0)=y (σPos 0):=congrArg Prod.fst hab
     have h2:x (σNeg 0)=y (σNeg 0):=congrArg Prod.snd hab
     have hxy:x=y:=by rw [hsplit 0 x,hsplit 0 y,h1,h2]
     exact ⟨0, by change _cU k (_cH 0) 0 0 = x - y; rw [map_zero, hxy, sub_self]⟩
   · rintro ⟨a,b⟩
     exact ⟨(SingCpx k (_cH 0)).mkH 0 (Finsupp.single (σPos 0) a+Finsupp.single (σNeg 0) b) trivial,
       Prod.ext
         (by change (Finsupp.single (σPos 0) a + Finsupp.single (σNeg 0) b) (σPos 0) = a
             rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn 0),add_zero])
         (by change (Finsupp.single (σPos 0) a + Finsupp.single (σNeg 0) b) (σNeg 0) = b
             rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn 0).symm,zero_add])⟩
 ·
   intro i hi;cases i with
   | zero=>omega
   | succ m =>
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.mkH_eq_mkH_iff]
     set c:Sing (m+1) (_cH 0) →₀ k:=x - y
     have hcZ:_cU k (_cH 0) m c=0:=(SingCpx k (_cH 0)).Z (m+1) |>.sub_mem hx hy
     by_cases hev:Even m
     · have hsum:∑ i:Fin (m+3),(-1:k) ^ i.val=1:=by
         rcases hev with ⟨r,rfl⟩;rw [← two_mul];exact hsum_even r
       refine ⟨Finsupp.single (σPos (m+2)) (c (σPos (m+1))) +
               Finsupp.single (σNeg (m+2)) (c (σNeg (m+1))),?_⟩
       change _cU k (_cH 0) (m+1) _=c
       rw [map_add,hd_pos,hd_neg,hsum,one_smul,one_smul,← hsplit (m+1) c]
     · have hodd:Odd m:=Nat.not_even_iff_odd.mp hev
       have hsum:∑ i:Fin (m+2),(-1:k) ^ i.val=1:=by
         rcases hodd with ⟨r,rfl⟩
         simpa [show 2 * r+1+2=2 * r+3 by omega] using hsum_even r
       rw [hsplit (m+1) c,map_add,hd_pos,hd_neg,hsum,one_smul,one_smul] at hcZ
       have hr1:c (σPos (m+1))=0:=by
         simpa [hpn m] using congrArg (fun f:Sing m (_cH 0) →₀ k=>f (σPos m)) hcZ
       have hr2:c (σNeg (m+1))=0:=by
         simpa [(hpn m).symm] using congrArg (fun f:Sing m (_cH 0) →₀ k=>f (σNeg m)) hcZ
       have hc0:c=0:=by rw [hsplit (m+1) c,hr1,hr2];simp
       exact ⟨0, by change _cU k (_cH 0) (m + 1) 0 = c; rw [map_zero, hc0]⟩
lemma _ak (k : Type) [Field k] {X : Type} [TopologicalSpace X]
   (U V:Set X) (hU:IsOpen U) (hV:IsOpen V) (hUV:U ∪ V=Set.univ) :
   let incl:Cpx.Hom (_bQ k (fun b:Bool=>if b then U else V)).toCpx (SingCpx k X) :=
     (_bQ k (fun b:Bool=>if b then U else V)).incl
   Cpx.QuasiIso incl :=
 _4 k (fun b:Bool=>if b then U else V)
   (fun b=>by cases b <;> assumption)
   (fun x=>by
     have:x ∈ U ∪ V:=by rw [hUV];trivial
     rcases this with hx | hx
     · exact ⟨true,hx⟩
     · exact ⟨false,hx⟩)
theorem _ae (k:Type) [Field k] :
   ∀ d : ℕ,
     (∀ i : ℕ,0 < i → i ≠ d → Subsingleton (SingH k i (_cH d))) ∧
     (1 ≤ d → Nonempty (SingH k d (_cH d) ≃ₗ[k] k))
 | 0=>⟨fun i hi _=>(_5 k).2 i hi,fun h=>by omega⟩
 | d+1=>by
   let U:Set (_cH (d+1)):=_b4 d
   let V:Set (_cH (d+1)):=_b3 d
   have hUo:IsOpen U:=isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
   have hVo:IsOpen V:=isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
   have hUV:U ∪ V=Set.univ:=by
     ext x;constructor
     · intro _;trivial
     · intro _;by_cases h:x.1=_cg d
       · right;intro hn
         have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) (h.symm.trans hn)
         simp [_cg,_ca] at this;norm_num at this
       · left;exact h
   haveI:=_G d
   haveI:=_F d
   have hq_small:=_ak k U V hUo hVo hUV
   let S:=_cR k U V
   have eUV:SingH k (d) (U ∩ V:Set (_cH (d+1))) ≃ₗ[k] SingH k d (_cH d) :=
     SingH.ofHomotopyEquiv k d (_bi d)
   have hSub_prod:∀ i,0 < i → Subsingleton ((_cB k U V).H i):=fun i hi=>by
     haveI h1:Subsingleton (SingH k i U):=_b k i U hi
     haveI h2:Subsingleton (SingH k i V):=_b k i V hi
     haveI h1':Subsingleton ((_bI k U).toCpx.H i) :=
       (LinearEquiv.ofBijective _ (_p k U i)).symm.toEquiv.subsingleton_congr.mpr h1
     haveI h2':Subsingleton ((_bI k V).toCpx.H i) :=
       (LinearEquiv.ofBijective _ (_p k V i)).symm.toEquiv.subsingleton_congr.mpr h2
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     have hx1:x.1 ∈ (_bI k U).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hx]
     have hx2:x.2 ∈ (_bI k V).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hx]
     have hy1:y.1 ∈ (_bI k U).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hy]
     have hy2:y.2 ∈ (_bI k V).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hy]
     have h1e:=(Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (Subsingleton.elim ((_bI k U).toCpx.mkH i x.1 hx1) ((_bI k U).toCpx.mkH i y.1 hy1))
     have h2e:=(Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (Subsingleton.elim ((_bI k V).toCpx.mkH i x.2 hx2) ((_bI k V).toCpx.mkH i y.2 hy2))
     rw [Cpx.mkH_eq_mkH_iff];rcases h1e with ⟨w1,hw1⟩;rcases h2e with ⟨w2,hw2⟩
     exact ⟨(w1,w2),Prod.ext hw1 hw2⟩
   let iso_sub:∀ (W:Set (_cH (d+1))) (i : ℕ),
       (_bI k W).toCpx.H i ≃ₗ[k] SingH k i W:=fun W i =>
     (LinearEquiv.ofBijective _ (_p k W i)).symm
   have hIso_sub:∀ (W:Set (_cH (d+1))) (i : ℕ),
       Nonempty ((_bI k W).toCpx.H i ≃ₗ[k] SingH k i W):=fun W i=>⟨iso_sub W i⟩
   have hsmall_equiv:∀ i,(_bQ k (fun b:Bool=>if b then U else V)).toCpx.H i ≃ₗ[k]
       SingH k i (_cH (d+1)):=fun i=>LinearEquiv.ofBijective _ (hq_small i)
   have hIH:=_ae k d
   constructor
   · intro i hi hne
     haveI hB:=hSub_prod i hi
     cases i with
     | zero=>omega
     | succ m =>
       have hm_ne:m ≠ d:=by omega
       cases m with
       | zero =>
         have hd1:1 ≤ d:=by omega
         haveI:PathConnectedSpace (_cH d):=by
           cases d with | zero=>omega | succ e=>exact _g e
         have hbij_UV:Function.Bijective (_cZ k (_cH d)):=(_b6 k (_cH d)).bijective
         have haug_inj:∀ a:(_bI k (U ∩ V)).toCpx.H 0,
             S.i.mapH 0 a=0 → a=0:=by
           intro a ha
           induction a using Cpx.H_ind with | h x hx =>
           rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff] at ha
           rcases ha with ⟨w,hw⟩
           have h1:(_bI k U).toCpx.d 0 w.1 =
               ⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩:=congrArg Prod.fst hw
           have haug0:aug k (_cH (d+1)) x.1=0:=by
             have:=congrArg (fun c:(_bI k U).toCpx.obj 0=>aug k (_cH (d+1)) c.1) h1
             rw [show aug k (_cH (d+1)) ((_bI k U).toCpx.d 0 w.1).1=0 from _bS k _ w.1.1] at this
             exact this.symm
           have hS_aug:_cZ k (_cH d) (SingH.ofHomotopyEquiv k 0 (_bi d)
               (iso_sub (U ∩ V) 0 ((_bI k (U ∩ V)).toCpx.mkH 0 x hx)))=0:=by
             change _cZ k (_cH d) (SingH.map k 0 (_bi d).toFun _)=0
             exact (_bw k (_bi d).toFun _).trans
               ((_J k (U ∩ V) x hx).trans haug0)
           have hzero:=hbij_UV.1 (hS_aug.trans (map_zero (_cZ k (_cH d))).symm)
           have hzero':iso_sub (U ∩ V) 0 ((_bI k (U ∩ V)).toCpx.mkH 0 x hx)=0 :=
             (SingH.ofHomotopyEquiv k 0 (_bi d)).injective (hzero.trans (map_zero _).symm)
           exact (iso_sub (U ∩ V) 0).injective (hzero'.trans (map_zero _).symm)
         refine (hsmall_equiv 1).symm.toEquiv.subsingleton_congr.mpr (subsingleton_iff.mpr fun a b => ?_)
         have hz:∀ z:(_bQ k (fun b:Bool=>if b then U else V)).toCpx.H 1,z=0:=fun z=>by
           have hdz:S.delta 0 z=0:=haug_inj _ (by
             change S.delta 0 z ∈ LinearMap.ker (S.i.mapH 0)
             rw [← S.exact_A 0];exact ⟨z,rfl⟩)
           have hzr:z ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hdz
           rcases hzr with ⟨w,rfl⟩
           rw [Subsingleton.elim w 0,map_zero]
         rw [hz a,hz b]
       | succ r =>
         haveI hs:Subsingleton (SingH k (r+1) (_cH d)):=hIH.1 (r+1) (by omega) hm_ne
         haveI hA:Subsingleton ((_bI k (U ∩ V)).toCpx.H (r+1)) :=
           (hIso_sub (U ∩ V) (r+1)).some.toEquiv.subsingleton_congr.mpr
             ((SingH.ofHomotopyEquiv k (r+1) (_bi d)).toEquiv.subsingleton_congr.mpr hs)
         exact (hsmall_equiv (r+2)).symm.toEquiv.subsingleton_congr.mpr
           (Cpx.subsingleton_of_exact (S.p.mapH (r+2)) (S.delta (r+1)) (S.exact_C (r+1)))
   · intro _
     cases d with
     | zero =>
       haveI hB1:Subsingleton ((_cB k U V).H 1):=hSub_prod 1 (by omega)
       have hδ_inj:Function.Injective (S.delta 0):=by
         rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
         intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       have hS0:=(_5 k).1.some
       have haug_S0:∃ φ : (_bI k (U ∩ V)).toCpx.H 0 →ₗ[k] k,
           LinearMap.ker φ = LinearMap.ker (S.i.mapH 0) ∧ Function.Surjective φ := by
         let φ := (_cZ k (_cH 0)).comp ((SingH.ofHomotopyEquiv k 0 (_bi 0)).toLinearMap.comp
           (iso_sub (U ∩ V) 0).toLinearMap)
         refine ⟨φ,?_,?_⟩
         · ext z
           simp only [LinearMap.mem_ker]
           constructor
           · intro hφ
             induction z using Cpx.H_ind with | h x hx =>
             have hx_aug:aug k (_cH (0+1)) x.1=0:=by
               have h1 : φ ((_bI k (U ∩ V)).toCpx.mkH 0 x hx) =
                   aug k (_cH (0+1)) x.1:=by
                 change _cZ k (_cH 0) (SingH.map k 0 (_bi 0).toFun _)=_
                 exact (_bw k (_bi 0).toFun _).trans
                   (_J k (U ∩ V) x hx)
               exact h1.symm.trans hφ
             rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff]
             let eU:=LinearEquiv.ofBijective ((_bG k U).f 0) (_Q k U 0)
             let eV:=LinearEquiv.ofBijective ((_bG k V).f 0) (_Q k V 0)
             let xU:(_bI k U).toCpx.obj 0:=⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩
             let xV:(_bI k V).toCpx.obj 0:=⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSR⟩
             have hU0:_cZ k U ((SingCpx k U).mkH 0 (eU.symm xU) trivial)=0 :=
               (_ci k U (eU.symm xU) trivial).trans ((_S k U xU).trans hx_aug)
             have hV0:_cZ k V ((SingCpx k V).mkH 0 (eV.symm xV) trivial)=0 :=
               (_ci k V (eV.symm xV) trivial).trans ((_S k V xV).trans hx_aug)
             have hzU:(SingCpx k U).mkH 0 (eU.symm xU) trivial=0 :=
               (_b6 k U).injective (hU0.trans (map_zero (_cZ k U)).symm)
             have hzV:(SingCpx k V).mkH 0 (eV.symm xV) trivial=0 :=
               (_b6 k V).injective (hV0.trans (map_zero (_cZ k V)).symm)
             have hzU':eU.symm xU ∈ (SingCpx k U).B 0 :=
               (Cpx.mkH_eq_zero_iff (SingCpx k U) 0 (eU.symm xU) trivial).mp hzU
             have hzV':eV.symm xV ∈ (SingCpx k V).B 0 :=
               (Cpx.mkH_eq_zero_iff (SingCpx k V) 0 (eV.symm xV) trivial).mp hzV
             rcases hzU' with ⟨wU,hwU⟩;rcases hzV' with ⟨wV,hwV⟩
             refine ⟨((_bG k U).f 1 wU,(_bG k V).f 1 wV),?_⟩
             refine Prod.ext ?_ ?_
             · exact Subtype.ext (by
                 change _cU k (_cH (0+1)) 0 ((SingCpx.map k (_bR U)).f 1 wU)=x.1
                 rw [← (SingCpx.map k (_bR U)).comm 0 wU,hwU]
                 exact congrArg Subtype.val (eU.apply_symm_apply xU))
             · exact Subtype.ext (by
                 change _cU k (_cH (0+1)) 0 ((SingCpx.map k (_bR V)).f 1 wV)=x.1
                 rw [← (SingCpx.map k (_bR V)).comm 0 wV,hwV]
                 exact congrArg Subtype.val (eV.apply_symm_apply xV))
           · intro hi
             induction z using Cpx.H_ind with | h x hx =>
             rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff] at hi
             rcases hi with ⟨w,hw⟩
             have h1:(_bI k U).toCpx.d 0 w.1 =
                 ⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩:=congrArg Prod.fst hw
             have haug0:aug k (_cH (0+1)) x.1=0:=by
               have:=congrArg (fun c:(_bI k U).toCpx.obj 0=>aug k (_cH (0+1)) c.1) h1
               rw [show aug k (_cH (0+1)) ((_bI k U).toCpx.d 0 w.1).1=0 from _bS k _ w.1.1] at this
               exact this.symm
             change _cZ k (_cH 0) (SingH.map k 0 (_bi 0).toFun _)=0
             exact (_bw k (_bi 0).toFun _).trans
               ((_J k (U ∩ V) x hx).trans haug0)
         · intro r
           let p0:_cH 0:=⟨EuclideanSpace.single 0 1,by simp⟩
           let w:SingH k 0 (_cH 0):=(SingCpx k (_cH 0)).mkH 0 (Finsupp.single (ContinuousMap.const _ p0) r) trivial
           have hw:_cZ k (_cH 0) w=r :=
             (_ci k (_cH 0) _ trivial).trans (by
               change (Finsupp.linearCombination k (fun _:Sing 0 (_cH 0)=>(1:k)))
                 (Finsupp.single (ContinuousMap.const _ p0) r)=r
               rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one])
           exact ⟨((iso_sub (U ∩ V) 0).trans (SingH.ofHomotopyEquiv k 0 (_bi 0))).symm w,by
             have h1:=((iso_sub (U ∩ V) 0).trans (SingH.ofHomotopyEquiv k 0 (_bi 0))).apply_symm_apply w
             exact (congrArg (_cZ k (_cH 0)) h1).trans hw⟩
       rcases haug_S0 with ⟨φ,hker,hsurj⟩
       haveI:Module.Finite k ((_bI k (U ∩ V)).toCpx.H 0) :=
         Module.Finite.equiv ((hIso_sub (U ∩ V) 0).some.trans
           ((SingH.ofHomotopyEquiv k 0 (_bi 0)).trans hS0)).symm
       have hfin_UV:Module.finrank k ((_bI k (U ∩ V)).toCpx.H 0)=2:=by
         rw [LinearEquiv.finrank_eq ((hIso_sub (U ∩ V) 0).some.trans
           ((SingH.ofHomotopyEquiv k 0 (_bi 0)).trans hS0)),Module.finrank_prod,
           Module.finrank_self]
       have hfin_ker:Module.finrank k (LinearMap.ker φ)=1:=by
         have hrn:=LinearMap.finrank_range_add_finrank_ker φ
         have hrg:LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
         rw [hrg,finrank_top,Module.finrank_self,hfin_UV] at hrn
         omega
       have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0) :=
         S.exact_A 0
       haveI:Module.Finite k ((_bQ k (fun b:Bool=>if b then U else V)).toCpx.H 1) :=
         Module.Finite.of_injective (S.delta 0) hδ_inj
       haveI:Module.Finite k (SingH k 1 (_cH 1)) :=
         Module.Finite.equiv (hsmall_equiv 1)
       have hfin_S1:Module.finrank k (SingH k 1 (_cH 1))=1:=by
         rw [← LinearEquiv.finrank_eq (hsmall_equiv 1)]
         exact (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
           ((congrArg (fun M:Submodule k _=>Module.finrank k M) (hrange_eq.trans hker.symm)).trans hfin_ker)
       exact ⟨LinearEquiv.ofFinrankEq (SingH k 1 (_cH 1)) k (by rw [hfin_S1,Module.finrank_self])⟩
     | succ e =>
       haveI hB1:Subsingleton ((_cB k U V).H (e+2)):=hSub_prod (e+2) (by omega)
       haveI hB0:Subsingleton ((_cB k U V).H (e+1)):=hSub_prod (e+1) (by omega)
       have hbij:Function.Bijective (S.delta (e+1)):=by
         constructor
         · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
           have hc':c ∈ LinearMap.range (S.p.mapH (e+2)):=by rw [S.exact_C (e+1)];exact hc
           rcases hc' with ⟨b,hb⟩
           rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
         · intro a
           have ha:S.i.mapH (e+1) a=0:=Subsingleton.elim _ _
           exact by change a ∈ LinearMap.range (S.delta (e + 1)); rw [S.exact_A (e + 1)]; exact ha
       have hIH_e:=(_ae k (e+1)).2 (by omega)
       exact ⟨(hsmall_equiv (e+2)).symm.trans
         ((LinearEquiv.ofBijective (S.delta (e+1)) hbij).trans
         ((hIso_sub (U ∩ V) (e+1)).some.trans
         ((SingH.ofHomotopyEquiv k (e+1) (_bi (e+1))).trans hIH_e.some)))⟩
theorem _aS (k:Type) [Field k] (d : ℕ)
   (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (hKc:IsCompact K) (hKconv:Convex ℝ K) (hKne:K.Nonempty) :
   (∀ i : ℕ,i ≠ d+1 → Subsingleton (RelH k i (EuclideanSpace ℝ (Fin (d+1))) Kᶜ)) ∧
   Nonempty (RelH k (d+1) (EuclideanSpace ℝ (Fin (d+1))) Kᶜ ≃ₗ[k] k):=by
 let E:=EuclideanSpace ℝ (Fin (d+1))
 rcases hKne with ⟨x₀,hx₀⟩
 obtain ⟨R₀,hR₀⟩:=hKc.isBounded.subset_ball x₀
 let R:=max R₀ 1
 have hR:0 < R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 have hKR:K ⊆ Metric.ball x₀ R:=le_trans hR₀ (Metric.ball_subset_ball (le_max_left _ _))
 have eCompl:=_ap d K hKc hKconv x₀ hx₀ R hR hKR
 haveI:ContractibleSpace E:=inferInstance
 let S:=(_bI k (Kᶜ : Set E)).ses
 have hIsoSub:∀ i,Nonempty ((_bI k (Kᶜ : Set E)).toCpx.H i ≃ₗ[k] SingH k i (_cH d)):=fun i =>
   ⟨(LinearEquiv.ofBijective _ (_p k (Kᶜ : Set E) i)).symm.trans
     (SingH.ofHomotopyEquiv k i eCompl)⟩
 have hE_van:∀ i,0 < i → Subsingleton (SingH k i E):=fun i hi =>
   _b k i E hi
 have hne_compl:Nonempty (Kᶜ : Set E) :=
   ⟨eCompl.invFun ⟨EuclideanSpace.single (0:Fin (d+1)) 1,by simp⟩⟩
 have hE0_surj:Function.Surjective (S.i.mapH 0):=by
   intro c
   let haugE:=_b6 k E
   rcases haugE.surjective (haugE c) with ⟨_,_⟩
   have hne_c:(Kᶜ : Set E).Nonempty:=⟨hne_compl.some.1,hne_compl.some.2⟩
   rcases hne_c with ⟨y,hy⟩
   let σ0:Sing 0 E:=ContinuousMap.const _ y
   have hσ0:Finsupp.single σ0 (haugE c) ∈ _ch k (Kᶜ : Set E) 0:=fun τ hτ => by
     have : τ = σ0:=by
       by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
     subst this;rintro _ ⟨_,rfl⟩;exact hy
   refine ⟨(_bI k (Kᶜ : Set E)).toCpx.mkH 0 ⟨Finsupp.single σ0 (haugE c),hσ0⟩ trivial,?_⟩
   apply haugE.injective
   have h1:S.i.mapH 0 ((_bI k (Kᶜ : Set E)).toCpx.mkH 0 ⟨Finsupp.single σ0 (haugE c),hσ0⟩ trivial) =
       (SingCpx k E).mkH 0 (Finsupp.single σ0 (haugE c)) trivial:=rfl
   rw [h1]
   change _cZ k E ((SingCpx k E).mkH 0 (Finsupp.single σ0 (haugE c)) trivial)=haugE c
   exact (_ci k E (Finsupp.single σ0 (haugE c)) trivial).trans (by
     change (Finsupp.linearCombination k (fun _:Sing 0 E=>(1:k))) (Finsupp.single σ0 (haugE c))=haugE c
     rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one])
 constructor
 · intro i hi
   cases i with
   | zero =>
     refine subsingleton_iff.mpr fun a b => ?_
     have h1:∀ z:RelH k 0 E Kᶜ,z=0:=fun z=>by
       rcases S.p_mapH_zero_surj z with ⟨c,rfl⟩
       rcases hE0_surj c with ⟨a',rfl⟩
       have:S.i.mapH 0 a' ∈ LinearMap.ker (S.p.mapH 0):=by rw [← S.exact_B 0];exact ⟨a',rfl⟩
       exact this
     rw [h1 a,h1 b]
   | succ m =>
     haveI hEm:Subsingleton (SingH k (m+1) E):=hE_van (m+1) (by omega)
     cases m with
     | zero =>
       have hd1:1 ≤ d:=by omega
       have hS0:Nonempty (SingH k 0 (_cH d) ≃ₗ[k] k):=by
         haveI:PathConnectedSpace (_cH d):=by
           cases d with | zero=>omega | succ e=>exact _g e
         exact ⟨_b6 k (_cH d)⟩
       haveI:Module.Finite k ((_bI k (Kᶜ : Set E)).toCpx.H 0) :=
         Module.Finite.equiv ((hIsoSub 0).some.trans hS0.some).symm
       have hfin_dom:Module.finrank k ((_bI k (Kᶜ : Set E)).toCpx.H 0)=1:=by
         rw [LinearEquiv.finrank_eq ((hIsoSub 0).some.trans hS0.some),Module.finrank_self]
       have hfin_cod:Module.finrank k (SingH k 0 E)=1:=by
         rw [LinearEquiv.finrank_eq (_b6 k E),Module.finrank_self]
       have hfin_ker:Module.finrank k (LinearMap.ker (S.i.mapH 0))=0:=by
         have hrn:=LinearMap.finrank_range_add_finrank_ker (S.i.mapH 0)
         rw [LinearMap.range_eq_top.mpr hE0_surj,finrank_top,hfin_cod,hfin_dom] at hrn
         omega
       have hδ_inj:Function.Injective (S.delta 0):=by
         rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0):=by
         exact S.exact_A 0
       have hfin_rel:Module.finrank k (RelH k 1 E Kᶜ)=0 :=
         (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
           ((congrArg (fun M:Submodule k _=>Module.finrank k M) hrange_eq).trans hfin_ker)
       haveI:Module.Finite k (RelH k 1 E Kᶜ):=by
         refine Module.Finite.of_injective (S.delta 0) hδ_inj
       exact Module.finrank_zero_iff.mp hfin_rel
     | succ r =>
       haveI hS_van:Subsingleton (SingH k (r+1) (_cH d)) :=
         (_ae k d).1 (r+1) (by omega) (by omega)
       haveI hSub_van:Subsingleton ((_bI k (Kᶜ : Set E)).toCpx.H (r+1)) :=
         (hIsoSub (r+1)).some.toEquiv.subsingleton_congr.mpr hS_van
       exact Cpx.subsingleton_of_exact (S.p.mapH (r+2)) (S.delta (r+1)) (S.exact_C (r+1))
 ·
   cases d with
   | zero =>
     haveI hE1:Subsingleton (SingH k 1 E):=hE_van 1 (by omega)
     have hδ_inj:Function.Injective (S.delta 0):=by
       rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
       have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
       rcases hc' with ⟨b,hb⟩
       rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
     haveI:Module.Finite k ((_bI k (Kᶜ : Set E)).toCpx.H 0) :=
       Module.Finite.equiv ((hIsoSub 0).some.trans (_5 k).1.some).symm
     haveI:Module.Finite k (RelH k 1 E Kᶜ):=Module.Finite.of_injective (S.delta 0) hδ_inj
     have hfin_dom:Module.finrank k ((_bI k (Kᶜ : Set E)).toCpx.H 0)=2:=by
       rw [LinearEquiv.finrank_eq ((hIsoSub 0).some.trans (_5 k).1.some)];simp
     have hfin_cod:Module.finrank k (SingH k 0 E)=1:=by
       rw [LinearEquiv.finrank_eq (_b6 k E),Module.finrank_self]
     have hfin_ker:Module.finrank k (LinearMap.ker (S.i.mapH 0))=1:=by
       have hrn:=LinearMap.finrank_range_add_finrank_ker (S.i.mapH 0)
       rw [LinearMap.range_eq_top.mpr hE0_surj,finrank_top,hfin_cod,hfin_dom] at hrn
       omega
     have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0):=by
       exact S.exact_A 0
     have hfin_rel:Module.finrank k (RelH k 1 E Kᶜ)=1 :=
       (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
         ((congrArg (fun M:Submodule k _=>Module.finrank k M) hrange_eq).trans hfin_ker)
     exact ⟨LinearEquiv.ofFinrankEq _ k (by
       dsimp only [E] at hfin_rel;rw [hfin_rel,Module.finrank_self])⟩
   | succ e =>
     haveI hE1:Subsingleton (SingH k (e+2) E):=hE_van (e+2) (by omega)
     haveI hE0:Subsingleton (SingH k (e+1) E):=hE_van (e+1) (by omega)
     have hbij:Function.Bijective (S.delta (e+1)):=by
       constructor
       · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH (e+2)):=by rw [S.exact_C (e+1)];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       · intro a;have:a ∈ LinearMap.range (S.delta (e+1)):=by rw [S.exact_A (e+1)];exact Subsingleton.elim _ _
         exact this
     exact ⟨(LinearEquiv.ofBijective (S.delta (e+1)) hbij).trans
       ((hIsoSub (e+1)).some.trans ((_ae k (e+1)).2 (by omega)).some)⟩
theorem _t (k:Type) [Field k] (d : ℕ)
   {K₁ K₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))}
   (hK₁c:IsCompact K₁) (hK₁conv:Convex ℝ K₁) (hK₁ne:K₁.Nonempty)
   (hK₂c:IsCompact K₂) (hK₂conv:Convex ℝ K₂) (hsub:K₁ ⊆ K₂) :
   Function.Bijective (_cp k (_sCM hsub) (d+1)):=by
 let E:=EuclideanSpace ℝ (Fin (d+1))
 rcases hK₁ne with ⟨x₀,hx₀⟩
 obtain ⟨R₀,hR₀⟩:=hK₂c.isBounded.subset_ball x₀
 let R:=max R₀ 1
 have hR:0 < R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 have hK₂R:K₂ ⊆ Metric.ball x₀ R:=le_trans hR₀ (Metric.ball_subset_ball (le_max_left _ _))
 have hK₁R:K₁ ⊆ Metric.ball x₀ R:=le_trans hsub hK₂R
 let e₂ := _ap d K₂ hK₂c hK₂conv x₀ (hsub hx₀) R hR hK₂R
 let e₁ := _ap d K₁ hK₁c hK₁conv x₀ hx₀ R hR hK₁R
 let inc:C((K₂ᶜ : Set E),(K₁ᶜ : Set E)) :=
   ⟨fun x=>⟨x.1,fun h=>x.2 (hsub h)⟩,continuous_subtype_val.subtype_mk _⟩
 have hcomm_j:inc.comp e₂.invFun=e₁.invFun:=by
   apply ContinuousMap.ext;intro u;apply Subtype.ext
   exact (_l d K₂ hK₂c hK₂conv x₀ (hsub hx₀) R hR hK₂R u).trans
     (_l d K₁ hK₁c hK₁conv x₀ hx₀ R hR hK₁R u).symm
 have hinc_bij:Function.Bijective (SingH.map k d inc):=by
   have hcomp_eq:SingH.map k d inc ∘ SingH.map k d e₂.invFun=SingH.map k d e₁.invFun:=by
     rw [← LinearMap.coe_comp,← SingH.map_comp,hcomm_j]
   have h1:=(SingH.ofHomotopyEquiv k d e₁).symm.bijective
   have h2:=(SingH.ofHomotopyEquiv k d e₂).symm.bijective
   refine ⟨fun a b hab => ?_,fun c => ?_⟩
   · rcases h2.2 a with ⟨a',rfl⟩
     rcases h2.2 b with ⟨b',rfl⟩
     have h1e:SingH.map k d e₁.invFun a'=SingH.map k d e₁.invFun b':=by
       have:=congrFun hcomp_eq;exact (this a').symm.trans (hab.trans (this b'))
     exact congrArg (SingH.map k d e₂.invFun) (h1.1 h1e)
   · rcases h1.2 c with ⟨x,hx⟩
     exact ⟨SingH.map k d e₂.invFun x,(congrFun hcomp_eq x).trans hx⟩
 let S₂ := (_bI k (K₂ᶜ : Set E)).ses
 let S₁ := (_bI k (K₁ᶜ : Set E)).ses
 let fA:Cpx.Hom (_bI k (K₂ᶜ : Set E)).toCpx (_bI k (K₁ᶜ : Set E)).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => (hc σ hσ).trans (_sCM hsub)⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 let fC:Cpx.Hom (RelCpx k E K₂ᶜ) (RelCpx k E K₁ᶜ) :=
   { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans (_sCM hsub))
     comm:=fun _ x=>by refine Quotient.inductionOn' x fun _=>rfl }
 have hnat:=Cpx.SES.delta_nat S₂ S₁ fA (Cpx.Hom.id _) fC (fun _ _=>rfl)
   (fun _ x=>rfl) d
 have hfA_bij:Function.Bijective (fA.mapH d):=by
   have h1:Cpx.Hom.comp (_bG k (K₁ᶜ : Set E)) (SingCpx.map k inc) =
       Cpx.Hom.comp fA (_bG k (K₂ᶜ : Set E)):=by
     apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro x;apply LinearMap.ext_ring;apply Subtype.ext
     apply Finsupp.ext;intro τ
     have:(Finsupp.lmapDomain k k (Sing.map (_bR K₁ᶜ) (p:=p))).comp
         (Finsupp.lmapDomain k k (Sing.map inc (p:=p))) =
       Finsupp.lmapDomain k k (Sing.map (_bR K₂ᶜ) (p:=p)):=by
       apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
       simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.lmapDomain_apply,
         Finsupp.mapDomain_single]
       rfl
     exact congrArg (fun f:Sing p E →₀ k=>f τ) (_lCF this (Finsupp.single x 1))
   have heq:=congrArg (fun φ => Cpx.Hom.mapH φ d) h1
   rw [Cpx.Hom.mapH_comp,Cpx.Hom.mapH_comp] at heq
   have hiso₁ : Function.Bijective ((_bG k (K₁ᶜ : Set E)).mapH d) :=
     _p k (K₁ᶜ : Set E) d
   have hiso₂ : Function.Bijective ((_bG k (K₂ᶜ : Set E)).mapH d) :=
     _p k (K₂ᶜ : Set E) d
   have hcomp_bij:Function.Bijective (fA.mapH d ∘ (_bG k (K₂ᶜ : Set E)).mapH d):=by
     change Function.Bijective ((fA.mapH d).comp ((_bG k (K₂ᶜ : Set E)).mapH d))
     rw [← heq];exact hiso₁.comp hinc_bij
   exact ⟨fun a b hab=>by
       rcases hiso₂.2 a with ⟨a',rfl⟩;rcases hiso₂.2 b with ⟨b',rfl⟩
       exact congrArg _ (hcomp_bij.1 hab),
     fun c=>let ⟨x,hx⟩:=hcomp_bij.2 c;⟨_,hx⟩⟩
 haveI:Subsingleton (SingH k (d+1) E):=_b k (d+1) E (by omega)
 have hδ₂_inj:Function.Injective (S₂.delta d):=by
   rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
   have hc':c ∈ LinearMap.range (S₂.p.mapH (d+1)):=by rw [S₂.exact_C d];exact hc
   rcases hc' with ⟨b,hb⟩
   rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
 have hδ₁_inj:Function.Injective (S₁.delta d):=by
   rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
   have hc':c ∈ LinearMap.range (S₁.p.mapH (d+1)):=by rw [S₁.exact_C d];exact hc
   rcases hc' with ⟨b,hb⟩
   rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
 have hcomm_fn:∀ x,S₁.delta d (fC.mapH (d+1) x)=fA.mapH d (S₂.delta d x) :=
   fun x=>(_lCF hnat x).symm
 change Function.Bijective (fC.mapH (d+1))
 constructor
 · intro a b hab
   exact hδ₂_inj (hfA_bij.1 (by rw [← hcomm_fn a,← hcomm_fn b,hab]))
 · intro y
   have h1 : S₁.i.mapH d (S₁.delta d y) = 0 := by change S₁.delta d y ∈ LinearMap.ker (S₁.i.mapH d); rw [← S₁.exact_A d]; exact ⟨y, rfl⟩
   rcases hfA_bij.2 (S₁.delta d y) with ⟨z,hz⟩
   have hz_ker:S₂.i.mapH d z=0:=by
     cases d with
     | succ e =>
       haveI:=_b k (e+1) E (by omega)
       exact Subsingleton.elim _ _
     | zero =>
       let haugE:=_b6 k E
       apply haugE.injective
       rw [map_zero]
       have heq_aug:haugE (S₂.i.mapH 0 z)=haugE (S₁.i.mapH 0 (fA.mapH 0 z)):=by
         have:S₁.i.mapH 0 (fA.mapH 0 z)=S₂.i.mapH 0 z:=by
           induction z using Cpx.H_ind with | h x hx=>rfl
         rw [this]
       rw [heq_aug,hz,h1,map_zero]
   have hz':z ∈ LinearMap.range (S₂.delta d):=by rw [S₂.exact_A d];exact hz_ker
   rcases hz' with ⟨x,hx⟩
   exact ⟨x,hδ₁_inj ((hcomm_fn x).trans ((congrArg (fA.mapH d) hx).trans hz))⟩
theorem _s (k:Type) [Field k] (d : ℕ) :
   ∀ (L:List (Set (EuclideanSpace ℝ (Fin (d+1))))),
     (∀ K ∈ L,IsCompact K ∧ Convex ℝ K) →
     let S := ⋃ K ∈ L,K
     (∀ i : ℕ,d+1 < i → Subsingleton (RelH k i (EuclideanSpace ℝ (Fin (d+1))) Sᶜ)) ∧
     (∀ α : RelH k (d+1) (EuclideanSpace ℝ (Fin (d+1))) Sᶜ,
       (∀ x (hx:x ∈ S),
         _cp k (_sCM (_sSM hx)) (d+1) α = 0) →
       α = 0)
 | [],_=>by
   have hS:(⋃ K ∈ ([]:List (Set (EuclideanSpace ℝ (Fin (d+1))))),K)ᶜ = Set.univ:=by simp
   have hsub:∀ i,Subsingleton (RelH k i (EuclideanSpace ℝ (Fin (d+1))) Set.univ):=fun i=>by
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     have hx0:x=0:=Quotient.inductionOn' x fun c =>
       (Submodule.Quotient.mk_eq_zero _).mpr fun σ _=>Set.subset_univ _
     have hy0:y=0:=Quotient.inductionOn' y fun c =>
       (Submodule.Quotient.mk_eq_zero _).mpr fun σ _=>Set.subset_univ _
     rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
   refine ⟨fun i _ => ?_,fun α _ => ?_⟩
   · have:=hsub i;rwa [hS]
   · have:Subsingleton (RelH k (d+1) (EuclideanSpace ℝ (Fin (d+1))) (⋃ K ∈ ([]:List (Set (EuclideanSpace ℝ (Fin (d+1))))),K)ᶜ):=by
       rw [hS];exact hsub (d+1)
     exact this.elim α 0
 | K :: L,hL=>by
   let E:=EuclideanSpace ℝ (Fin (d+1))
   have ⟨hKc,hKconv⟩:=hL K (by simp)
   have hL':∀ C ∈ L,IsCompact C ∧ Convex ℝ C:=fun C hC=>hL C (by simp [hC])
   have ⟨hIH_van,hIH_inj⟩:=_s k d L hL'
   have hLI_prop:∀ C ∈ L.map (K ∩ ·),IsCompact C ∧ Convex ℝ C:=by
     intro C hC;rcases List.mem_map.mp hC with ⟨C',hC',rfl⟩
     exact ⟨hKc.inter_right (hL' C' hC').1.isClosed,hKconv.inter (hL' C' hC').2⟩
   have ⟨hInt_van,_⟩:=_s k d (L.map (K ∩ ·)) hLI_prop
   let SL:Set E := ⋃ C ∈ L,C
   let SI:Set E := ⋃ C ∈ L.map (K ∩ ·),C
   let S:Set E := ⋃ C ∈ (K :: L),C
   have hSL_comp:IsCompact SL:=by
     have:SL = ⋃ C ∈ L.toFinset,C:=by ext x;simp [SL]
     rw [this];exact L.toFinset.isCompact_biUnion fun C hC=>(hL' C (List.mem_toFinset.mp hC)).1
   have hS_eq:S=K ∪ SL:=by ext x;simp [S,SL]
   have hSI_eq:SI=K ∩ SL:=by
     ext x;simp only [SI,SL,Set.mem_iUnion,Set.mem_inter_iff,List.mem_map]
     constructor
     · rintro ⟨_,⟨C,hC,rfl⟩,hxK,hxC⟩;exact ⟨hxK,C,hC,hxC⟩
     · rintro ⟨hxK,C,hC,hxC⟩;exact ⟨K ∩ C,⟨C,hC,rfl⟩,hxK,hxC⟩
   have hA_open:IsOpen Kᶜ := hKc.isClosed.isOpen_compl
   have hB_open:IsOpen SLᶜ := hSL_comp.isClosed.isOpen_compl
   have hAB_inter:Kᶜ ∩ SLᶜ = Sᶜ := by rw [hS_eq,Set.compl_union]
   have hAB_union:Kᶜ ∪ SLᶜ = SIᶜ := by rw [hSI_eq,Set.compl_inter]
   have hK_van:∀ i,d+1 < i → Subsingleton (RelH k i E Kᶜ):=fun i hi=>by
     by_cases hKne:K.Nonempty
     · exact (_aS k d K hKc hKconv hKne).1 i (by omega)
     · rw [Set.not_nonempty_iff_eq_empty.mp hKne,Set.compl_empty]
       refine subsingleton_iff.mpr fun a b => ?_
       induction a using Cpx.H_ind with | h x _ =>
       induction b using Cpx.H_ind with | h y _ =>
       have hx0:x=0:=Quotient.inductionOn' x fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       have hy0:y=0:=Quotient.inductionOn' y fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
   constructor
   · intro i hi
     haveI:=hK_van i hi
     haveI:=hIH_van i hi
     haveI hInt_sub:Subsingleton (RelH k (i+1) E (Kᶜ ∪ SLᶜ)):=by
       rw [hAB_union];exact hInt_van (i+1) (by omega)
     rw [← hAB_inter]
     exact _f Kᶜ SLᶜ hA_open hB_open i
   · intro α hα
     let hK_sub:Sᶜ ⊆ Kᶜ := _sCM (fun x hx=>by
       show x ∈ ⋃ C ∈ (K :: L),C;exact Set.mem_biUnion (List.mem_cons_self ..) hx)
     let hL_sub:Sᶜ ⊆ SLᶜ := _sCM (fun x hx=>by
       show x ∈ ⋃ C ∈ (K :: L),C
       rcases Set.mem_iUnion₂.mp hx with ⟨C,hC,hxC⟩
       exact Set.mem_biUnion (List.mem_cons_of_mem _ hC) hxC)
     let αK:RelH k (d+1) E Kᶜ := _cp k hK_sub (d+1) α
     let αL:RelH k (d+1) E SLᶜ := _cp k hL_sub (d+1) α
     have hαK_zero : αK=0:=by
       by_cases hKne:K.Nonempty
       · rcases hKne with ⟨x,hx⟩
         have hbij:=_t k d isCompact_singleton (convex_singleton x)
           ⟨x,rfl⟩ hKc hKconv (_sSM hx)
         apply hbij.1
         rw [map_zero]
         have hcomp:=_lCF (_bp k hK_sub
           (_sCM (_sSM hx)) (d+1)) α
         exact hcomp.trans (hα x (Set.mem_biUnion (List.mem_cons_self ..) hx))
       · have hsubK:Subsingleton (RelH k (d+1) E Kᶜ):=by
           rw [Set.not_nonempty_iff_eq_empty.mp hKne,Set.compl_empty]
           refine subsingleton_iff.mpr fun a b => ?_
           induction a using Cpx.H_ind with | h x _ =>
           induction b using Cpx.H_ind with | h y _ =>
           have hx0:x=0:=Quotient.inductionOn' x fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
           have hy0:y=0:=Quotient.inductionOn' y fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
           rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
         exact hsubK.elim αK 0
     have hαL_zero : αL=0:=hIH_inj αL fun x hx=>by
       have hcomp:=_lCF (_bp k hL_sub
         (_sCM (_sSM hx)) (d+1)) α
       rcases Set.mem_iUnion₂.mp hx with ⟨C,hC,hxC⟩
       exact hcomp.trans (hα x (Set.mem_biUnion (List.mem_cons_of_mem _ hC) hxC))
     let Srel:=_b1 k Kᶜ SLᶜ
     haveI hInt_top:Subsingleton ((_aX k Kᶜ SLᶜ).H (d+2)):=by
       have hq:=_D k Kᶜ SLᶜ hA_open hB_open (d+2)
       haveI:Subsingleton (RelH k (d+2) E (Kᶜ ∪ SLᶜ)):=by
         rw [hAB_union];exact hInt_van (d+2) (by omega)
       exact (LinearEquiv.ofBijective _ hq).toEquiv.subsingleton_congr.mpr inferInstance
     let α':RelH k (d+1) E (Kᶜ ∩ SLᶜ) :=
       _cp k (by rw [hAB_inter]) (d+1) α
     have hα'_ker:Srel.i.mapH (d+1) α'=0:=by
       induction α using Cpx.H_ind with | h x hx =>
       let mK:Cpx.Hom (RelCpx k E Sᶜ) (RelCpx k E Kᶜ) :=
         { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hK_sub)
           comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }
       let mL:Cpx.Hom (RelCpx k E Sᶜ) (RelCpx k E SLᶜ) :=
         { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hL_sub)
           comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }
       have h1:(RelCpx k E Kᶜ).mkH (d+1) (mK.f (d+1) x) (mK.map_Z (d+1) hx)=0:=hαK_zero
       have h2:(RelCpx k E SLᶜ).mkH (d+1) (mL.f (d+1) x) (mL.map_Z (d+1) hx)=0:=hαL_zero
       rw [Cpx.mkH_eq_zero_iff] at h1 h2
       rcases h1 with ⟨w1,hw1⟩;rcases h2 with ⟨w2,hw2⟩
       change Srel.i.mapH (d+1) (_cp k (by rw [hAB_inter]) (d+1) ((RelCpx k E Sᶜ).mkH (d+1) x hx))=0
       rw [_cp,Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff]
       refine ⟨(w1,w2),Prod.ext ?_ ?_⟩
       · exact hw1.trans (Quotient.inductionOn' x fun _=>rfl)
       · exact hw2.trans (Quotient.inductionOn' x fun _=>rfl)
     have hα'r : α' ∈ LinearMap.range (Srel.delta (d+1)):=by rw [Srel.exact_A (d+1)];exact hα'_ker
     rcases hα'r with ⟨c,hc⟩
     rw [Subsingleton.elim c 0,map_zero] at hc
     have hα'_eq : α'=0:=hc.symm
     have hback:=LinearMap.congr_fun (_bp k (by rw [hAB_inter]:Sᶜ ⊆ Kᶜ ∩ SLᶜ)
       (by rw [hAB_inter]:Kᶜ ∩ SLᶜ ⊆ Sᶜ) (d+1)) α
     have hid:_cp k (le_rfl:Sᶜ ⊆ Sᶜ) (d+1)=LinearMap.id:=by
       apply LinearMap.ext;intro z;induction z using Cpx.H_ind with | h y hy =>
       change (RelCpx k E Sᶜ).mkH (d+1)
         (Submodule.mapQ (_ch k Sᶜ (d+1)) (_ch k Sᶜ (d+1)) LinearMap.id le_rfl y) _ =
         (RelCpx k E Sᶜ).mkH (d+1) y hy
       congr 1;refine Quotient.inductionOn' y fun c => ?_
       exact (Submodule.mapQ_apply (_ch k Sᶜ (d+1)) (_ch k Sᶜ (d+1)) LinearMap.id _).trans rfl
     rw [hid,LinearMap.id_apply] at hback
     rw [← hback,LinearMap.comp_apply,show _cp k (by rw [hAB_inter]:Sᶜ ⊆ Kᶜ ∩ SLᶜ) (d+1) α = α' from rfl,
         hα'_eq,map_zero]
termination_by L _=>L.length
end LocalHomologyThm
abbrev _cE (n : ℕ):=EuclideanSpace ℝ (Fin n)
def IsAffineManifold (n : ℕ) (M:Type) [TopologicalSpace M] [ChartedSpace (_cE n) M]:Prop :=
 ∀ p q:M,
   let e:=(chartAt (_cE n) p).symm.trans (chartAt (_cE n) q)
   ∀ x ∈ e.source,
     ∃ U:Set (_cE n),IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
       ∃ a:_cE n ≃ᵃ[ℝ] _cE n,Set.EqOn e a U
structure GoodCover (n : ℕ) (M:Type) [TopologicalSpace M] [ChartedSpace (_cE n) M] where
 m : ℕ
 base:Fin m → M
 center:Fin m → _cE n
 radius:Fin m → ℝ
 innerRadius:Fin m → ℝ
 radius_pos:∀ i,0 < radius i
 innerRadius_pos:∀ i,0 < innerRadius i
 innerRadius_lt:∀ i,innerRadius i < radius i
 ball_subset_target:∀ i,Metric.ball (center i) (radius i) ⊆ (chartAt (_cE n) (base i)).target
 cover_closed:∀ x:M,∃ i,x ∈ (chartAt (_cE n) (base i)).symm ''
   Metric.closedBall (center i) (innerRadius i)
 aff_transition:∀ i j:Fin m,∃ a:_cE n ≃ᵃ[ℝ] _cE n,
   ∀ x ∈ ((chartAt (_cE n) (base i)).symm '' Metric.ball (center i) (radius i)) ∩
         ((chartAt (_cE n) (base j)).symm '' Metric.ball (center j) (radius j)),
     chartAt (_cE n) (base j) x=a (chartAt (_cE n) (base i) x)
namespace GoodCover
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (_cE n) M]
variable (G:GoodCover n M)
def U (i:Fin G.m):Set M :=
 (chartAt (_cE n) (G.base i)).symm '' Metric.ball (G.center i) (G.radius i)
def K (i:Fin G.m):Set M :=
 (chartAt (_cE n) (G.base i)).symm '' Metric.closedBall (G.center i) (G.innerRadius i)
lemma U_eq_preimage (i:Fin G.m) :
   G.U i=(chartAt (_cE n) (G.base i)).source ∩
     (chartAt (_cE n) (G.base i)) ⁻¹' Metric.ball (G.center i) (G.radius i):=by
 ext x;constructor
 · rintro ⟨y,hy,rfl⟩
   have hyt:y ∈ (chartAt (_cE n) (G.base i)).target:=G.ball_subset_target i hy
   refine ⟨(chartAt (_cE n) (G.base i)).map_target hyt,?_⟩
   simpa [(chartAt (_cE n) (G.base i)).right_inv hyt] using hy
 · rintro ⟨hxs,hxy⟩
   exact ⟨chartAt (_cE n) (G.base i) x,hxy,(chartAt (_cE n) (G.base i)).left_inv hxs⟩
lemma isOpen_U (i:Fin G.m):IsOpen (G.U i):=by
 rw [G.U_eq_preimage]
 exact (chartAt (_cE n) (G.base i)).continuousOn.isOpen_inter_preimage
   (chartAt (_cE n) (G.base i)).open_source Metric.isOpen_ball
lemma K_subset_U (i:Fin G.m):G.K i ⊆ G.U i:=by
 rintro _ ⟨y,hy,rfl⟩
 exact ⟨y,Metric.closedBall_subset_ball (G.innerRadius_lt i) hy,rfl⟩
lemma isCompact_K (i:Fin G.m):IsCompact (G.K i):=by
 have hcb:Metric.closedBall (G.center i) (G.innerRadius i) ⊆ (chartAt (_cE n) (G.base i)).target :=
   le_trans (Metric.closedBall_subset_ball (G.innerRadius_lt i)) (G.ball_subset_target i)
 exact (isCompact_closedBall (G.center i) (G.innerRadius i)).image_of_continuousOn
   ((chartAt (_cE n) (G.base i)).symm.continuousOn.mono hcb)
lemma cover_U:∀ x:M,∃ i,x ∈ G.U i:=fun x =>
 let ⟨i,hi⟩:=G.cover_closed x;⟨i,G.K_subset_U i hi⟩
lemma U_subset_source (i:Fin G.m):G.U i ⊆ (chartAt (_cE n) (G.base i)).source:=by
 rw [G.U_eq_preimage];exact Set.inter_subset_left
lemma chart_image_inter_U_convex_open [T2Space M] (I:Finset (Fin G.m)) (i₀ : Fin G.m) (hi₀ : i₀ ∈ I) :
   let W:=chartAt (_cE n) (G.base i₀) '' (⋂ i ∈ I,G.U i)
   IsOpen W ∧ Convex ℝ W ∧ W ⊆ Metric.ball (G.center i₀) (G.radius i₀):=by
 have hinter_open:IsOpen (⋂ i ∈ I,G.U i) :=
   isOpen_biInter_finset fun i _=>G.isOpen_U i
 have hinter_sub:(⋂ i ∈ I,G.U i) ⊆ (chartAt (_cE n) (G.base i₀)).source :=
   le_trans (Set.biInter_subset_of_mem hi₀) (G.U_subset_source i₀)
 refine ⟨(chartAt (_cE n) (G.base i₀)).isOpen_image_of_subset_source hinter_open hinter_sub,?_,?_⟩
 ·
   have hpair_aux:∀ (i:Fin G.m) (a:_cE n ≃ᵃ[ℝ] _cE n),
       (∀ x ∈ G.U i₀ ∩ G.U i,chartAt (_cE n) (G.base i) x=a (chartAt (_cE n) (G.base i₀) x)) →
       (G.U i₀ ∩ G.U i).Nonempty →
       ∀ y ∈ Metric.ball (G.center i₀) (G.radius i₀),
         a y ∈ Metric.ball (G.center i) (G.radius i) →
         (chartAt (_cE n) (G.base i₀)).symm y ∈ G.U i:=by
     intro i a ha_eq hne_pair
     set C:Set (_cE n) :=
       Metric.ball (G.center i₀) (G.radius i₀) ∩ a ⁻¹' Metric.ball (G.center i) (G.radius i)
     set S:Set (_cE n):=C ∩ (chartAt (_cE n) (G.base i₀)).symm ⁻¹' G.U i
     have hC_conv:Convex ℝ C :=
       (convex_ball _ _).inter ((convex_ball _ _).affine_preimage a.toAffineMap)
     have ha_cont:Continuous a:=a.toAffineMap.continuous_of_finiteDimensional
     have hS_ne:S.Nonempty:=by
       rcases hne_pair with ⟨x,hxi₀,hxi⟩
       have hxs₀ : x ∈ (chartAt (_cE n) (G.base i₀)).source:=G.U_subset_source i₀ hxi₀
       refine ⟨chartAt (_cE n) (G.base i₀) x,⟨?_,?_⟩,?_⟩
       · rw [G.U_eq_preimage] at hxi₀;exact hxi₀.2
       · change a (chartAt (_cE n) (G.base i₀) x) ∈ Metric.ball (G.center i) (G.radius i)
         rw [← ha_eq x ⟨hxi₀,hxi⟩];rw [G.U_eq_preimage] at hxi;exact hxi.2
       · change (chartAt (_cE n) (G.base i₀)).symm (chartAt (_cE n) (G.base i₀) x) ∈ G.U i
         rwa [(chartAt (_cE n) (G.base i₀)).left_inv hxs₀]
     have hS_open:IsOpen S :=
       ((chartAt (_cE n) (G.base i₀)).symm.continuousOn.mono
         (le_trans _iSL (G.ball_subset_target i₀))).isOpen_inter_preimage
         (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage ha_cont)) (G.isOpen_U i)
     have hS_closed_in_C:IsClosed ((Subtype.val:C → _cE n) ⁻¹' S):=by
       rw [← isSeqClosed_iff_isClosed]
       intro ys y hys hy
       have hconv_x:Filter.Tendsto (fun k=>(chartAt (_cE n) (G.base i₀)).symm (ys k).1)
           Filter.atTop (nhds ((chartAt (_cE n) (G.base i₀)).symm y.1)) :=
         ((chartAt (_cE n) (G.base i₀)).symm.continuousAt
           (G.ball_subset_target i₀ y.2.1)).tendsto.comp (continuous_subtype_val.tendsto y |>.comp hy)
       have hconv_a:Filter.Tendsto (fun k=>a (ys k).1) Filter.atTop (nhds (a y.1)) :=
         (ha_cont.tendsto y.1).comp (continuous_subtype_val.tendsto y |>.comp hy)
       have hconv_x':Filter.Tendsto (fun k=>(chartAt (_cE n) (G.base i)).symm (a (ys k).1))
           Filter.atTop (nhds ((chartAt (_cE n) (G.base i)).symm (a y.1))) :=
         ((chartAt (_cE n) (G.base i)).symm.continuousAt
           (G.ball_subset_target i y.2.2)).tendsto.comp hconv_a
       have heq_seq:∀ k,(chartAt (_cE n) (G.base i)).symm (a (ys k).1) =
           (chartAt (_cE n) (G.base i₀)).symm (ys k).1:=by
         intro k
         have hk_U₀ : (chartAt (_cE n) (G.base i₀)).symm (ys k).1 ∈ G.U i₀ :=
           ⟨(ys k).1,(ys k).2.1,rfl⟩
         have hk_Ui:(chartAt (_cE n) (G.base i₀)).symm (ys k).1 ∈ G.U i:=(hys k).2
         have hval:=ha_eq _ ⟨hk_U₀,hk_Ui⟩
         rw [(chartAt (_cE n) (G.base i₀)).right_inv (G.ball_subset_target i₀ (ys k).2.1)] at hval
         rw [← hval,(chartAt (_cE n) (G.base i)).left_inv (G.U_subset_source i hk_Ui)]
       simp_rw [heq_seq] at hconv_x'
       have hlim_eq:=tendsto_nhds_unique hconv_x hconv_x'
       refine ⟨y.2,?_⟩
       change (chartAt (_cE n) (G.base i₀)).symm y.1 ∈ G.U i
       rw [hlim_eq];exact ⟨a y.1,y.2.2,rfl⟩
     have:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp hC_conv.isPreconnected
     have huniv:(Subtype.val:C → _cE n) ⁻¹' S=Set.univ :=
       IsClopen.eq_univ ⟨hS_closed_in_C,hS_open.preimage continuous_subtype_val⟩
         (let ⟨y,hy⟩:=hS_ne;⟨⟨y,hy.1⟩,hy⟩)
     intro y hy0 hyi
     have hmem:(⟨y,⟨hy0,hyi⟩⟩:C) ∈ (Subtype.val:C → _cE n) ⁻¹' S:=by
       rw [huniv];trivial
     exact hmem.2
   by_cases hne:(⋂ i ∈ I,G.U i).Nonempty
   · have heq:chartAt (_cE n) (G.base i₀) '' (⋂ i ∈ I,G.U i) =
         Metric.ball (G.center i₀) (G.radius i₀) ∩
         ⋂ i ∈ I,((G.aff_transition i₀ i).choose) ⁻¹' Metric.ball (G.center i) (G.radius i):=by
       ext y;constructor
       · rintro ⟨x,hx,rfl⟩
         have hxi₀ : x ∈ G.U i₀ := Set.mem_iInter₂.mp hx i₀ hi₀
         refine ⟨?_,Set.mem_iInter₂.mpr fun i hi => ?_⟩
         · rw [G.U_eq_preimage] at hxi₀;exact hxi₀.2
         · have hxi:x ∈ G.U i:=Set.mem_iInter₂.mp hx i hi
           have ha:=(G.aff_transition i₀ i).choose_spec x ⟨hxi₀,hxi⟩
           change (G.aff_transition i₀ i).choose (chartAt (_cE n) (G.base i₀) x) ∈
             Metric.ball (G.center i) (G.radius i)
           rw [← ha];rw [G.U_eq_preimage] at hxi;exact hxi.2
       · rintro ⟨hy0,hyI⟩
         have hyt:y ∈ (chartAt (_cE n) (G.base i₀)).target:=G.ball_subset_target i₀ hy0
         refine ⟨(chartAt (_cE n) (G.base i₀)).symm y,Set.mem_iInter₂.mpr fun i hi => ?_,
           (chartAt (_cE n) (G.base i₀)).right_inv hyt⟩
         have hne_pair:(G.U i₀ ∩ G.U i).Nonempty :=
           let ⟨x,hx⟩:=hne;⟨x,Set.mem_iInter₂.mp hx i₀ hi₀,Set.mem_iInter₂.mp hx i hi⟩
         exact hpair_aux i (G.aff_transition i₀ i).choose (G.aff_transition i₀ i).choose_spec
           hne_pair y hy0 (Set.mem_iInter₂.mp hyI i hi)
     rw [heq]
     exact (convex_ball _ _).inter (convex_iInter fun i=>convex_iInter fun _ =>
       (convex_ball _ _).affine_preimage (G.aff_transition i₀ i).choose.toAffineMap)
   · rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.image_empty]
     exact convex_empty
 · rintro _ ⟨x,hx,rfl⟩
   have:=Set.mem_iInter₂.mp hx i₀ hi₀
   rw [G.U_eq_preimage] at this;exact this.2
end GoodCover
theorem _aF (n : ℕ) (M:Type) [TopologicalSpace M] [T2Space M]
   [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (_cE n) M]
   (haff:IsAffineManifold n M) :
   Nonempty (GoodCover n M):=by
 classical
 haveI:TopologicalSpace.MetrizableSpace M :=
   TopologicalSpace.metrizableSpace_of_t3_secondCountable M
 letI:MetricSpace M:=TopologicalSpace.metrizableSpaceMetric M
 have hchart_ball:∀ p:M,∃ ρ : ℝ,0 < ρ ∧
     Metric.closedBall (chartAt (_cE n) p p) ρ ⊆ (chartAt (_cE n) p).target:=by
   intro p
   have hmem:chartAt (_cE n) p p ∈ (chartAt (_cE n) p).target :=
     (chartAt (_cE n) p).map_source (mem_chart_source _ p)
   obtain ⟨ρ,hρ,hsub⟩:=Metric.isOpen_iff.mp (chartAt (_cE n) p).open_target _ hmem
   refine ⟨ρ / 2,half_pos hρ,le_trans (Metric.closedBall_subset_ball (half_lt_self hρ)) hsub⟩
 let ρOf (p:M) : ℝ := (hchart_ball p).choose
 have hρ_pos:∀ p,0 < ρOf p:=fun p=>(hchart_ball p).choose_spec.1
 have hρ_sub:∀ p,Metric.closedBall (chartAt (_cE n) p p) (ρOf p) ⊆
     (chartAt (_cE n) p).target:=fun p=>(hchart_ball p).choose_spec.2
 let openBallOf (p:M):Set M :=
   (chartAt (_cE n) p).source ∩
     chartAt (_cE n) p ⁻¹' Metric.ball (chartAt (_cE n) p p) (ρOf p)
 have hopen_ball:∀ p,IsOpen (openBallOf p):=fun p =>
   (chartAt (_cE n) p).continuousOn.isOpen_inter_preimage
     (chartAt (_cE n) p).open_source Metric.isOpen_ball
 have hmem_ball:∀ p,p ∈ openBallOf p:=fun p =>
   ⟨mem_chart_source _ p,Metric.mem_ball_self (hρ_pos p)⟩
 obtain ⟨pts,hpts⟩:=isCompact_univ.elim_finite_subcover openBallOf hopen_ball
   (fun p _=>Set.mem_iUnion.mpr ⟨p,hmem_ball p⟩)
 let closedBallOf (p:M):Set M :=
   (chartAt (_cE n) p).symm '' Metric.closedBall (chartAt (_cE n) p p) (ρOf p)
 have hopen_sub_closed:∀ p,openBallOf p ⊆ closedBallOf p:=by
   intro p x ⟨hxs,hx⟩
   exact ⟨chartAt (_cE n) p x,Metric.ball_subset_closedBall hx,
     (chartAt (_cE n) p).left_inv hxs⟩
 have hclosed_compact:∀ p,IsCompact (closedBallOf p):=fun p =>
   (isCompact_closedBall _ _).image_of_continuousOn
     ((chartAt (_cE n) p).symm.continuousOn.mono (hρ_sub p))
 have hclosed_sub_src:∀ p,closedBallOf p ⊆ (chartAt (_cE n) p).source:=by
   rintro p _ ⟨y,hy,rfl⟩
   exact (chartAt (_cE n) p).map_target (hρ_sub p hy)
 have hpair_leb:∀ p q:M,∃ δ : ℝ,0 < δ ∧
     ∀ z ∈ closedBallOf p ∩ closedBallOf q,
       ∃ a:_cE n ≃ᵃ[ℝ] _cE n,
         ∀ y ∈ Metric.ball z δ,y ∈ (chartAt (_cE n) p).source →
           y ∈ (chartAt (_cE n) q).source →
           chartAt (_cE n) q y=a (chartAt (_cE n) p y):=by
   intro p q
   have hcomp:IsCompact (closedBallOf p ∩ closedBallOf q) :=
     (hclosed_compact p).inter_right (hclosed_compact q).isClosed
   have hloc:∀ x ∈ closedBallOf p ∩ closedBallOf q,
       ∃ W:Set M,IsOpen W ∧ x ∈ W ∧
         ∃ a:_cE n ≃ᵃ[ℝ] _cE n,
           ∀ y ∈ W,chartAt (_cE n) q y=a (chartAt (_cE n) p y):=by
     intro x ⟨hxp,hxq⟩
     have hxs_p:x ∈ (chartAt (_cE n) p).source:=hclosed_sub_src p hxp
     have hxs_q:x ∈ (chartAt (_cE n) q).source:=hclosed_sub_src q hxq
     let e:=(chartAt (_cE n) p).symm.trans (chartAt (_cE n) q)
     have hmem_e:chartAt (_cE n) p x ∈ e.source:=by
       refine ⟨(chartAt (_cE n) p).map_source hxs_p,?_⟩
       change (chartAt (_cE n) p).symm (chartAt (_cE n) p x) ∈ (chartAt (_cE n) q).source
       rw [(chartAt (_cE n) p).left_inv hxs_p];exact hxs_q
     obtain ⟨V,hVo,hxV,hVsub,a,ha⟩:=haff p q (chartAt (_cE n) p x) hmem_e
     refine ⟨(chartAt (_cE n) p).source ∩ chartAt (_cE n) p ⁻¹' V,
       (chartAt (_cE n) p).continuousOn.isOpen_inter_preimage
         (chartAt (_cE n) p).open_source hVo,
       ⟨hxs_p,hxV⟩,a,fun y ⟨hys_p,hyV⟩ => ?_⟩
     have hval:=ha hyV
     change chartAt (_cE n) q ((chartAt (_cE n) p).symm (chartAt (_cE n) p y)) =
       a (chartAt (_cE n) p y) at hval
     rwa [(chartAt (_cE n) p).left_inv hys_p] at hval
   let W (x:(closedBallOf p ∩ closedBallOf q:Set M)):Set M:=(hloc x.1 x.2).choose
   have hWo:∀ x,IsOpen (W x):=fun x=>(hloc x.1 x.2).choose_spec.1
   have hWm:∀ x,x.1 ∈ W x:=fun x=>(hloc x.1 x.2).choose_spec.2.1
   obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric hcomp hWo
     (fun x hx=>Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hWm ⟨x,hx⟩⟩)
   refine ⟨δ,hδ,fun z hz => ?_⟩
   obtain ⟨x,hx⟩:=hleb z hz
   obtain ⟨a,ha⟩:=(hloc x.1 x.2).choose_spec.2.2
   exact ⟨a,fun y hy _ _=>ha y (hx hy)⟩
 let δPair (pq:M × M) : ℝ := (hpair_leb pq.1 pq.2).choose
 have hδPair_pos:∀ pq,0 < δPair pq:=fun pq=>(hpair_leb pq.1 pq.2).choose_spec.1
 let δ : ℝ :=
   if hne:(pts ×ˢ pts).Nonempty then
     (pts ×ˢ pts).inf' hne δPair
   else 1
 have hδ_pos:0 < δ := by
   dsimp [δ];split_ifs with hne
   · exact (Finset.lt_inf'_iff hne).mpr fun pq _=>hδPair_pos pq
   · norm_num
 have hδ_le:∀ p ∈ pts,∀ q ∈ pts,δ ≤ δPair (p,q):=by
   intro p hp q hq
   have hmem:(p,q) ∈ pts ×ˢ pts:=Finset.mem_product.mpr ⟨hp,hq⟩
   dsimp [δ];rw [dif_pos ⟨(p,q),hmem⟩]
   exact Finset.inf'_le δPair hmem
 have hsmall:∀ x:M,∃ (p:M) (r : ℝ),p ∈ pts ∧ 0 < r ∧ x ∈ openBallOf p ∧
     Metric.ball (chartAt (_cE n) p x) r ⊆ (chartAt (_cE n) p).target ∧
     (chartAt (_cE n) p).symm '' Metric.ball (chartAt (_cE n) p x) r ⊆
       openBallOf p ∩ Metric.ball x (δ / 3):=by
   intro x
   have hxmem:x ∈ ⋃ p ∈ pts,openBallOf p:=hpts (Set.mem_univ x)
   rcases Set.mem_iUnion₂.mp hxmem with ⟨p,hp,hxp⟩
   have hxs:x ∈ (chartAt (_cE n) p).source:=hxp.1
   have hyt:chartAt (_cE n) p x ∈ (chartAt (_cE n) p).target :=
     (chartAt (_cE n) p).map_source hxs
   let Gset:Set M:=openBallOf p ∩ Metric.ball x (δ / 3)
   have hGo:IsOpen Gset:=(hopen_ball p).inter Metric.isOpen_ball
   have hxG:x ∈ Gset:=⟨hxp,Metric.mem_ball_self (by linarith)⟩
   have hpre_open:IsOpen ((chartAt (_cE n) p).target ∩
       (chartAt (_cE n) p).symm ⁻¹' Gset) :=
     (chartAt (_cE n) p).symm.continuousOn.isOpen_inter_preimage
       (chartAt (_cE n) p).open_target hGo
   have hmem_pre:chartAt (_cE n) p x ∈ (chartAt (_cE n) p).target ∩
       (chartAt (_cE n) p).symm ⁻¹' Gset :=
     ⟨hyt, by change (chartAt (_cE n) p).symm (chartAt (_cE n) p x) ∈ Gset
              rw [(chartAt (_cE n) p).left_inv hxs];exact hxG⟩
   obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.mp hpre_open _ hmem_pre
   exact ⟨p,r,hp,hr,hxp,fun y hy=>(hsub hy).1,by rintro _ ⟨y,hy,rfl⟩;exact (hsub hy).2⟩
 let pOf (x:M):M:=(hsmall x).choose
 let rOf (x:M) : ℝ := (hsmall x).choose_spec.choose
 have hpOf_mem:∀ x,pOf x ∈ pts:=fun x=>(hsmall x).choose_spec.choose_spec.1
 have hrOf_pos:∀ x,0 < rOf x:=fun x=>(hsmall x).choose_spec.choose_spec.2.1
 have hx_open:∀ x,x ∈ openBallOf (pOf x):=fun x=>(hsmall x).choose_spec.choose_spec.2.2.1
 have hrOf_tgt:∀ x,Metric.ball (chartAt (_cE n) (pOf x) x) (rOf x) ⊆
     (chartAt (_cE n) (pOf x)).target:=fun x=>(hsmall x).choose_spec.choose_spec.2.2.2.1
 have hrOf_sub:∀ x,(chartAt (_cE n) (pOf x)).symm ''
     Metric.ball (chartAt (_cE n) (pOf x) x) (rOf x) ⊆
     openBallOf (pOf x) ∩ Metric.ball x (δ / 3):=fun x=>(hsmall x).choose_spec.choose_spec.2.2.2.2
 let innerOpen (x:M):Set M :=
   (chartAt (_cE n) (pOf x)).source ∩
     chartAt (_cE n) (pOf x) ⁻¹' Metric.ball (chartAt (_cE n) (pOf x) x) (rOf x / 2)
 have hio_open:∀ x,IsOpen (innerOpen x):=fun x =>
   (chartAt (_cE n) (pOf x)).continuousOn.isOpen_inter_preimage
     (chartAt (_cE n) (pOf x)).open_source Metric.isOpen_ball
 have hio_mem:∀ x,x ∈ innerOpen x:=fun x =>
   ⟨(hx_open x).1,Metric.mem_ball_self (half_pos (hrOf_pos x))⟩
 obtain ⟨S,hS⟩:=isCompact_univ.elim_finite_subcover innerOpen hio_open
   (fun x _=>Set.mem_iUnion.mpr ⟨x,hio_mem x⟩)
 let eFin:=S.equivFin
 refine ⟨{
   m:=S.card
   base:=fun i=>pOf (eFin.symm i).1
   center:=fun i=>chartAt (_cE n) (pOf (eFin.symm i).1) (eFin.symm i).1
   radius:=fun i=>rOf (eFin.symm i).1
   innerRadius:=fun i=>rOf (eFin.symm i).1 / 2
   radius_pos:=fun i=>hrOf_pos _
   innerRadius_pos:=fun i=>half_pos (hrOf_pos _)
   innerRadius_lt:=fun i=>half_lt_self (hrOf_pos _)
   ball_subset_target:=fun i=>hrOf_tgt _
   cover_closed:=fun x=>by
     rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ x)) with ⟨y,hy,hxy⟩
     refine ⟨eFin ⟨y,hy⟩,?_⟩
     simp only [Equiv.symm_apply_apply]
     exact ⟨chartAt (_cE n) (pOf y) x,Metric.ball_subset_closedBall hxy.2,
       (chartAt (_cE n) (pOf y)).left_inv hxy.1⟩
   aff_transition:=fun i j=>by
     set xi:=(eFin.symm i).1
     set xj:=(eFin.symm j).1
     set Ui:=(chartAt (_cE n) (pOf xi)).symm ''
       Metric.ball (chartAt (_cE n) (pOf xi) xi) (rOf xi)
     set Uj:=(chartAt (_cE n) (pOf xj)).symm ''
       Metric.ball (chartAt (_cE n) (pOf xj) xj) (rOf xj)
     by_cases hne:(Ui ∩ Uj).Nonempty
     · rcases hne with ⟨z,hzi,hzj⟩
       have hz_open_i:z ∈ openBallOf (pOf xi):=(hrOf_sub xi hzi).1
       have hz_open_j:z ∈ openBallOf (pOf xj):=(hrOf_sub xj hzj).1
       have hz_closed:z ∈ closedBallOf (pOf xi) ∩ closedBallOf (pOf xj) :=
         ⟨hopen_sub_closed _ hz_open_i,hopen_sub_closed _ hz_open_j⟩
       obtain ⟨a,ha⟩:=(hpair_leb (pOf xi) (pOf xj)).choose_spec.2 z hz_closed
       refine ⟨a,fun y ⟨hyi,hyj⟩ => ?_⟩
       have hy_dist:y ∈ Metric.ball z (δPair (pOf xi,pOf xj)):=by
         rw [Metric.mem_ball]
         have h1:dist y xi < δ / 3:=Metric.mem_ball.mp (hrOf_sub xi hyi).2
         have h2:dist z xi < δ / 3:=Metric.mem_ball.mp (hrOf_sub xi hzi).2
         have h3 : δ ≤ δPair (pOf xi,pOf xj):=hδ_le _ (hpOf_mem xi) _ (hpOf_mem xj)
         calc dist y z ≤ dist y xi+dist xi z:=dist_triangle y xi z
           _=dist y xi+dist z xi:=by rw [dist_comm xi z]
           _ < δ / 3 + δ / 3:=by linarith
           _ < δ := by linarith
           _ ≤ δPair (pOf xi,pOf xj):=h3
       exact ha y hy_dist (hrOf_sub xi hyi).1.1 (hrOf_sub xj hyj).1.1
     · exact ⟨AffineEquiv.refl ℝ (_cE n),fun y hy=>absurd ⟨y,hy⟩ hne⟩ }⟩
section Bridge
open AlgebraicTopology CategoryTheory Limits Simplicial
noncomputable def _aO (M:Type) [TopologicalSpace M] (p : ℕ) :
   ((TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)) ≃ Sing p M where
 toFun σ := ⟨fun s => σ.down.hom (ULift.up s),σ.down.hom.continuous.comp continuous_uliftUp⟩
 invFun τ := ⟨TopCat.ofHom ⟨fun s => τ s.down,τ.continuous.comp continuous_uliftDown⟩⟩
 left_inv σ := ULift.ext _ _ (TopCat.ext fun ⟨s⟩=>rfl)
 right_inv τ := by ext s;rfl
noncomputable def _br (k:Type) [Field k] (M:Type) [TopologicalSpace M] (p : ℕ) :
   ((∐ fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)=>ModuleCat.of k k):ModuleCat k) ≅
   ModuleCat.of k (Sing p M →₀ k) :=
 let I:=(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)
 let e:=_aO M p
 let c:Cofan (fun _:I=>ModuleCat.of k k) :=
   Cofan.mk (ModuleCat.of k (Sing p M →₀ k))
     (fun σ => ModuleCat.ofHom (Finsupp.lsingle (e σ)))
 have hc:IsColimit c :=
   Cofan.IsColimit.mk c
     (fun s=>ModuleCat.ofHom (Finsupp.linearCombination k fun τ => s.inj (e.symm τ) (1:k)))
     (fun s σ => by
       apply ModuleCat.hom_ext;apply LinearMap.ext;intro r
       change Finsupp.linearCombination k (fun τ => s.inj (e.symm τ) (1:k))
         (Finsupp.single (e σ) r)=s.inj σ r
       have hsm:Finsupp.single (e σ) r=r • Finsupp.single (e σ) (1:k):=by
         rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       rw [hsm,map_smul,Finsupp.linearCombination_single,one_smul,e.symm_apply_apply,
           ← map_smul,smul_eq_mul,mul_one])
     (fun s m hm=>by
       apply ModuleCat.hom_ext;apply Finsupp.lhom_ext';intro τ
       apply LinearMap.ext;intro r
       have h1:=_lCF (congrArg ModuleCat.Hom.hom (hm (e.symm τ))) r
       change m (Finsupp.single (e (e.symm τ)) r)=s.inj (e.symm τ) r at h1
       rw [e.apply_symm_apply] at h1
       change m (Finsupp.single τ r) =
         Finsupp.linearCombination k (fun τ'=>s.inj (e.symm τ') (1:k)) (Finsupp.single τ r)
       have hsm:Finsupp.single τ r=r • Finsupp.single τ (1:k):=by
         rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       rw [h1,hsm,map_smul,Finsupp.linearCombination_single,one_smul,← map_smul,
           smul_eq_mul,mul_one])
 IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc
lemma _adι (k:Type) [Field k] (M:Type) [TopologicalSpace M] (q : ℕ)
   (τ : (TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋q⦌)) :
   Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋q⦌)=>ModuleCat.of k k) τ ≫
     (_br k M q).hom =
     ModuleCat.ofHom (Finsupp.lsingle (_aO M q τ)):=by
 dsimp [_br,Sigma.ι]
 exact IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) _ (Discrete.mk τ)
lemma _3 (k:Type) [Field k] (M:Type) [TopologicalSpace M] (p : ℕ) :
   (_br k M (p+1)).hom ≫ ModuleCat.ofHom (_cU k M p) =
   (((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p ≫
     (_br k M p).hom:=by
 refine colimit.hom_ext fun ⟨σ⟩ => ?_
 apply ModuleCat.hom_ext;apply LinearMap.ext;intro (r:k)
 have hsm:Finsupp.single (_aO M (p+1) σ) r =
     r • Finsupp.single (_aO M (p+1) σ) (1:k):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 have hL:(_cU k M p) (Finsupp.single (_aO M (p+1) σ) r) =
     ∑ i:Fin (p+2),((-1:k) ^ i.val) •
       Finsupp.single ((_aO M (p+1) σ).face i) r:=by
   rw [hsm,map_smul,_bF,Finset.smul_sum]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hL_val:((Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ ≫
     (_br k M (p+1)).hom) ≫ ModuleCat.ofHom (_cU k M p)) r =
     ∑ i:Fin (p+2),((-1:k) ^ i.val) •
       Finsupp.single ((_aO M (p+1) σ).face i) r:=by
   rw [_adι];exact hL
 have hR_val:(Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ ≫
     (((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p ≫
     (_br k M p).hom) r =
     ∑ i:Fin (p+2),((-1:k) ^ i.val) •
       Finsupp.single ((_aO M (p+1) σ).face i) r:=by
   let X_ss:=((SimplicialObject.whiskering Type (ModuleCat k)).obj (sigmaConst.obj (ModuleCat.of k k))).obj
     (TopCat.toSSet.obj (TopCat.of M))
   let ισ : ModuleCat.of k k ⟶ X_ss.obj (.op ⦋p+1⦌) :=
     Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ
   let gφ : X_ss.obj (.op ⦋p⦌) ⟶ ModuleCat.of k (Sing p M →₀ k):=(_br k M p).hom
   have hmorph : ισ ≫ (AlternatingFaceMapComplex.objD X_ss p) ≫ gφ =
       ∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) •
         ModuleCat.ofHom (Finsupp.lsingle ((_aO M (p+1) σ).face i)):=by
     have h1 : ισ ≫ (∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) • X_ss.δ i) ≫ gφ =
         ∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) • (ισ ≫ X_ss.δ i ≫ gφ):=by
       rw [Preadditive.sum_comp,Preadditive.comp_sum]
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul]
     change ισ ≫ (∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) • X_ss.δ i) ≫ gφ = _
     rw [h1]
     refine Finset.sum_congr rfl fun i _ => ?_
     congr 1
     rw [← Category.assoc]
     have hσ_δ : ισ ≫ X_ss.δ i =
         Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)=>ModuleCat.of k k)
           ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) :=
       colimit.ι_desc _ _
     rw [hσ_δ]
     exact (_adι k M p ((TopCat.toSSet.obj (TopCat.of M)).δ i σ)).trans
       (by congr 2)
   have hval:=congrArg (fun m:ModuleCat.of k k ⟶ ModuleCat.of k (Sing p M →₀ k)=>m.hom r) hmorph
   change (ισ ≫ (AlternatingFaceMapComplex.objD X_ss p) ≫ gφ).hom r=_ at hval
   have hstep:(((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p =
       AlternatingFaceMapComplex.objD X_ss p :=
     ChainComplex.of_d (fun n=>X_ss.obj (.op ⦋n⦌)) (fun n=>AlternatingFaceMapComplex.objD X_ss n) p
   rw [show (Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ ≫
       (((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p ≫
       (_br k M p).hom) r =
       (ισ ≫ (AlternatingFaceMapComplex.objD X_ss p) ≫ gφ).hom r from
     congrArg (fun m=>m.hom r) (congrArg (fun d => ισ ≫ d ≫ gφ) hstep)]
   rw [hval,ModuleCat.hom_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [ModuleCat.hom_zsmul,LinearMap.smul_apply]
   ext τ;simp [zsmul_eq_mul,smul_eq_mul]
 exact hL_val.trans hR_val.symm
noncomputable def _ax (k:Type) [Field k] (i : ℕ) (M:Type) [TopologicalSpace M] :
   ((((singularHomologyFunctor (ModuleCat k) i).obj (ModuleCat.of k k)).obj (TopCat.of M)):Type) ≃ₗ[k]
   SingH k i M:=by
 let K:=((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)
 let L:ChainComplex (ModuleCat k) ℕ := ChainComplex.of
   (fun p=>ModuleCat.of k (Sing p M →₀ k))
   (fun p=>ModuleCat.ofHom (_cU k M p))
   (fun p=>ModuleCat.hom_ext (_aN k M p))
 have eKL:K ≅ L:=HomologicalComplex.Hom.isoOfComponents
   (fun p=>_br k M p)
   (fun p q hpq=>by
     have hqp:q+1=p:=hpq
     subst hqp
     dsimp only [L]
     rw [ChainComplex.of_d]
     exact _3 k M q)
 have eH:K.homology i ≅ L.homology i :=
   (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) i).mapIso eKL
 let e1:(K.homology i:Type) ≃ₗ[k] (L.homology i:Type):=eH.toLinearEquiv
 let eRest:∀ j,(L.homology j:Type) ≃ₗ[k] SingH k j M:=fun j =>
   match j with
   | 0 =>
     let S:=L.sc' 1 0 0
     let eIso:L.homology 0 ≅ S.homology :=
       L.isoSc' 1 0 0 (by simp) (by simp)
         |> fun e=>ShortComplex.homologyMapIso e
     let eS:(S.homology:Type) ≃ₗ[k]
         (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
       S.moduleCatHomologyIso.toLinearEquiv
     have hker:LinearMap.ker S.g.hom=(SingCpx k M).Z 0:=by
       have hg0:S.g=0:=L.shape 0 0 (by simp)
       rw [hg0];simp [SingCpx,Cpx.Z];rfl
     let eQ:(LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[k] SingH k 0 M :=
       Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) (by
         ext ⟨x,hx⟩
         simp only [Submodule.mem_map,LinearMap.mem_range,Submodule.mem_comap,
           Submodule.coe_subtype]
         constructor
         · rintro ⟨⟨a,ha⟩,⟨y,hy⟩,heq⟩
           exact ⟨y,by
             have h1:=congrArg Subtype.val hy
             have h2:a=x:=congrArg Subtype.val heq
             rw [h2] at h1
             exact h1⟩
         · rintro ⟨y,hy⟩
           have hmem:x ∈ LinearMap.ker S.g.hom:=by rw [hker];exact hx
           exact ⟨⟨x,hmem⟩,⟨y,Subtype.ext hy⟩,rfl⟩)
     eIso.toLinearEquiv.trans (eS.trans eQ)
   | m+1 =>
     let S:=L.sc' (m+2) (m+1) m
     let eIso:L.homology (m+1) ≅ S.homology :=
       L.isoSc' (m+2) (m+1) m (by simp) (by simp)
         |> fun e=>ShortComplex.homologyMapIso e
     let eS:(S.homology:Type) ≃ₗ[k]
         (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
       S.moduleCatHomologyIso.toLinearEquiv
     have hker:LinearMap.ker S.g.hom=(SingCpx k M).Z (m+1):=by
       change LinearMap.ker (L.d (m+1) m).hom=LinearMap.ker (_cU k M m)
       dsimp only [L];rw [ChainComplex.of_d];rfl
     have hfd:∀ z,(S.moduleCatToCycles z).1=(SingCpx k M).d (m+1) z:=fun z=>by
       change (L.d (m+2) (m+1)).hom z=_cU k M (m+1) z
       rw [show L.d (m+2) (m+1)=ModuleCat.ofHom (_cU k M (m+1)) from by dsimp only [L];exact ChainComplex.of_d _ _ _];rfl
     let eQ:(LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[k] SingH k (m+1) M :=
       Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) (by
         ext ⟨x,hx⟩
         simp only [Submodule.mem_map,LinearMap.mem_range,Submodule.mem_comap,
           Submodule.coe_subtype]
         constructor
         · rintro ⟨⟨a,ha⟩,⟨y,hy⟩,heq⟩
           exact ⟨y,(hfd y).symm.trans ((congrArg Subtype.val hy).trans (congrArg Subtype.val heq))⟩
         · rintro ⟨y,hy⟩
           have hmem:x ∈ LinearMap.ker S.g.hom:=by rw [hker];exact hx
           exact ⟨⟨x,hmem⟩,⟨y,Subtype.ext ((hfd y).trans hy)⟩,rfl⟩)
     eIso.toLinearEquiv.trans (eS.trans eQ)
 exact e1.trans (eRest i)
lemma _z (k:Type) [Field k] (i : ℕ) (M:Type) [TopologicalSpace M] :
   Module.finrank k (((singularHomologyFunctor (ModuleCat k) i).obj (ModuleCat.of k k)).obj
     (TopCat.of M)) =
   Module.finrank k (SingH k i M) :=
 LinearEquiv.finrank_eq (_ax k i M)
end Bridge
abbrev F2:Type:=ZMod 2
@[simp] lemma neg_one_F2:(-1:F2)=1:=by decide
@[simp] lemma neg_F2 (x:F2) : -x=x:=by
 have : -x=(-1:F2) * x:=by ring
 rw [this,neg_one_F2,one_mul]
@[simp] lemma sub_eq_add_F2 (x y:F2):x - y=x+y:=by
 rw [sub_eq_add_neg,neg_F2]
@[simp] lemma neg_one_pow_F2 (k : ℕ):(-1:F2) ^ k=1:=by simp
lemma _bK {V : Type} [AddCommGroup V] [Module F2 V] (x : V) : x + x = 0 := by
 have h:(2:F2) • x=0:=by rw [show (2:F2)=0 by decide,zero_smul]
 simpa [two_smul] using h
lemma _a9 {V : Type} [AddCommGroup V] [Module F2 V] (x : V) : -x = x :=
 (eq_neg_of_add_eq_zero_left (_bK x)).symm
lemma _aA {V : Type} [AddCommGroup V] [Module F2 V] (x y : V) : x - y = x + y := by
 rw [sub_eq_add_neg,_a9]
noncomputable def _b8 (p q : ℕ):C(stdSimplex ℝ (Fin (p+1)),stdSimplex ℝ (Fin (p+q+1))) :=
 ⟨stdSimplex.map (fun i:Fin (p+1)=>⟨i.val,by omega⟩),
  stdSimplex.continuous_map _⟩
noncomputable def _cj (p q : ℕ):C(stdSimplex ℝ (Fin (q+1)),stdSimplex ℝ (Fin (p+q+1))) :=
 ⟨stdSimplex.map (fun j:Fin (q+1)=>⟨p+j.val,by omega⟩),
  stdSimplex.continuous_map _⟩
noncomputable def _cD (X:Type) [TopologicalSpace X] (p : ℕ) :
   (C(stdSimplex ℝ (Fin (p+2)),X) →₀ F2) →ₗ[F2]
   (C(stdSimplex ℝ (Fin (p+1)),X) →₀ F2) :=
 Finsupp.linearCombination F2 fun σ =>
   ∑ i:Fin (p+2),Finsupp.single (σ.comp ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩) (1:F2)
noncomputable def _cM (X:Type) [TopologicalSpace X] (p q : ℕ) :
   (C(stdSimplex ℝ (Fin (p+q+1)),X) →₀ F2) →ₗ[F2]
   ((C(stdSimplex ℝ (Fin (q+1)),X) →₀ F2) →ₗ[F2] F2) →ₗ[F2]
   (C(stdSimplex ℝ (Fin (p+1)),X) →₀ F2) :=
 Finsupp.linearCombination F2 fun σ =>
   { toFun := fun α =>
       α (Finsupp.single (σ.comp (_cj p q)) (1:F2)) •
         Finsupp.single (σ.comp (_b8 p q)) (1:F2)
     map_add':=fun α β => by simp [add_smul]
     map_smul':=fun r α => by simp [mul_smul] }
lemma _by (X:Type) [TopologicalSpace X] (p q : ℕ)
   (σ : C(stdSimplex ℝ (Fin (p+q+1)),X))
   (α : (C(stdSimplex ℝ (Fin (q+1)),X) →₀ F2) →ₗ[F2] F2) :
   _cM X p q (Finsupp.single σ (1:F2)) α =
   α (Finsupp.single (σ.comp (_cj p q)) (1:F2)) •
     Finsupp.single (σ.comp (_b8 p q)) (1:F2):=by
 simp [_cM]
lemma _a2 (X:Type) [TopologicalSpace X] (n : ℕ)
   (c:C(stdSimplex ℝ (Fin (0+n+1)),X) →₀ F2)
   (α : (C(stdSimplex ℝ (Fin (n+1)),X) →₀ F2) →ₗ[F2] F2) :
   Finsupp.linearCombination F2 (fun _=>(1:F2)) (_cM X 0 n c α) =
   α (Finsupp.lmapDomain F2 F2 (fun σ => σ.comp (_cj 0 n)) c):=by
 have hL:(Finsupp.linearCombination F2 (fun _=>(1:F2))).comp
     ((LinearMap.flip (_cM X 0 n)) α) =
     α.comp (Finsupp.lmapDomain F2 F2 (fun σ => σ.comp (_cj 0 n))):=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp only [LinearMap.comp_apply,LinearMap.flip_apply,Finsupp.lsingle_apply,
     Finsupp.lmapDomain_apply]
   have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:F2):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,LinearMap.smul_apply,_by,map_smul,
       Finsupp.mapDomain_smul,Finsupp.mapDomain_single,map_smul]
   simp [Finsupp.linearCombination_single,smul_eq_mul]
   rw [show Finsupp.single (σ.comp (_cj 0 n)) r=r • Finsupp.single (σ.comp (_cj 0 n)) (1:F2) by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,smul_eq_mul]
 exact _lCF hL c
lemma _O {a b c : ℕ} (g : Fin b → Fin c) (f : Fin a → Fin b)
   (h:Fin a → Fin c) (hfg:∀ x,(g (f x)).val=(h x).val) (s:stdSimplex ℝ (Fin a)) :
   stdSimplex.map g (stdSimplex.map f s)=stdSimplex.map h s:=by
 rw [stdSimplex.map_comp_apply]
 have heq:g ∘ f=h:=funext fun x=>Fin.ext (hfg x)
 rw [heq]
lemma _0 (X:Type) [TopologicalSpace X] (p q : ℕ)
   (σ : C(stdSimplex ℝ (Fin (p+1+q+1)),X))
   (α : (C(stdSimplex ℝ (Fin (q+1)),X) →₀ F2) →ₗ[F2] F2) :
   let reidx1:C(stdSimplex ℝ (Fin (p+q+2)),X) :=
     σ.comp ⟨stdSimplex.map (finCongr (by omega)),stdSimplex.continuous_map _⟩
   let reidx2:C(stdSimplex ℝ (Fin (p+(q+1)+1)),X) :=
     σ.comp ⟨stdSimplex.map (finCongr (by omega)),stdSimplex.continuous_map _⟩
   _cD X p (_cM X (p+1) q (Finsupp.single σ (1:F2)) α) =
   _cM X p q (_cD X (p+q) (Finsupp.single reidx1 (1:F2))) α +
   _cM X p (q+1) (Finsupp.single reidx2 (1:F2)) (α.comp (_cD X q)):=by
 intro reidx1 reidx2
 rw [_by,map_smul,_cD,Finsupp.linearCombination_single,one_smul,
     Finset.smul_sum,_cD,Finsupp.linearCombination_single,one_smul,
     map_sum,LinearMap.sum_apply,_by]
 simp only [LinearMap.comp_apply,_cD,Finsupp.linearCombination_single,one_smul,
   map_sum,Finset.sum_smul]
 have hL:(∑ i:Fin (p+2),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) =
   (∑ i:Fin (p+1),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.castSucc.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) +
   α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
     Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map (Fin.last (p+1)).succAbove,stdSimplex.continuous_map _⟩) (1:F2) :=
   Fin.sum_univ_castSucc _
 have hM:(∑ i:Fin (p+q+2),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α) =
   (∑ i:Fin (p+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α) +
   (∑ j:Fin (q+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α):=by
   have heq:(p+1)+(q+1)=p+q+2:=by omega
   rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr heq))]
   rw [Fintype.sum_sum_type];congr 1
 have hR:(∑ j:Fin (q+2),
     α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2)) =
   α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2) +
   (∑ j:Fin (q+1),
     α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2)) :=
   Fin.sum_univ_succ _
 rw [hL,hM,hR]
 have hB1:∀ i:Fin (p+1),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.castSucc.succAbove,stdSimplex.continuous_map _⟩) (1:F2) =
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α := by
   intro i;rw [_by];congr 1
   · congr 1;congr 1;ext t;dsimp [_cj,reidx1]
     apply congrArg σ
     rw [_O (finCongr _) (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨i.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O _ _ (fun a:Fin (q+1)=>⟨p+1+a.val,by omega⟩) (fun a=>by
       dsimp [Fin.succAbove];split_ifs with h <;> simp_all [Fin.lt_def] <;> omega)]
   · congr 1;ext t;dsimp [_b8,reidx1]
     apply congrArg σ
     rw [_O (finCongr _) (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨i.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O _ i.castSucc.succAbove
       (fun a:Fin (p+1)=>⟨(i.castSucc.succAbove a).val,by omega⟩) (fun _=>rfl)]
     rw [_O _ _
       (fun a:Fin (p+1)=>⟨(i.castSucc.succAbove a).val,by omega⟩) (fun a=>by
         dsimp [Fin.succAbove]
         by_cases h1:a.val < i.val
         · have ha:a.castSucc < i.castSucc:=h1
           have hb:a < i:=h1
           simp [ha,hb]
         · have ha:¬ a.castSucc < i.castSucc:=h1
           have hb:¬ a < i:=h1
           simp [ha,hb])]
 have hBmid1:(σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map (Fin.last (p+1)).succAbove,stdSimplex.continuous_map _⟩ =
     reidx2.comp (_b8 p (q+1)):=by
   ext t;dsimp [_b8,reidx2];apply congrArg σ
   have h1:(stdSimplex.map (fun i:Fin (p+2)=>(⟨i.val,by omega⟩:Fin (p+1+q+1))))
       (stdSimplex.map (Fin.last (p+1)).succAbove t) =
     stdSimplex.map (fun a:Fin (p+1)=>(⟨a.val,by omega⟩:Fin (p+1+q+1))) t :=
     _O _ _ _ (fun a=>by simp [Fin.succAbove_last]) t
   have h2:(stdSimplex.map (finCongr (by omega:p+(q+1)+1=p+1+q+1)))
       (stdSimplex.map (fun a:Fin (p+1)=>(⟨a.val,by omega⟩:Fin (p+(q+1)+1))) t) =
     stdSimplex.map (fun a:Fin (p+1)=>(⟨a.val,by omega⟩:Fin (p+1+q+1))) t :=
     _O _ _ _ (fun _=>rfl) t
   exact h1.trans h2.symm
 have hBmid2 : σ.comp (_cj (p+1) q) =
     (reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩:=by
   ext t;dsimp [_cj,reidx2];apply congrArg σ
   rw [_O (finCongr (by omega:p+(q+1)+1=p+1+q+1))
     (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+(q+1)+1)))
     (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+1+q+1))) (fun _=>rfl)]
   have hRHS:stdSimplex.map (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+1+q+1)))
       (stdSimplex.map Fin.succ t) =
     stdSimplex.map (fun j:Fin (q+1)=>(⟨p+1+j.val,by omega⟩:Fin (p+1+q+1))) t :=
     _O _ _ _ (fun a=>by simp only [Fin.val_succ];omega) t
   have hsucc:(⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩ :
       C(stdSimplex ℝ (Fin (q+1)),stdSimplex ℝ (Fin (q+2)))) t=stdSimplex.map Fin.succ t:=by
     change stdSimplex.map (0:Fin (q+2)).succAbove t=stdSimplex.map Fin.succ t
     congr 1
   exact hRHS.symm.trans (congrArg (stdSimplex.map (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+1+q+1)))) hsucc.symm)
 have hB3:∀ j:Fin (q+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α =
     α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2):=by
   intro j;rw [_by];congr 1
   · congr 1;congr 1;ext t;dsimp [_cj,reidx1,reidx2];apply congrArg σ
     rw [_O (finCongr _) (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O (finCongr _) _ (fun a:Fin (q+2)=>⟨p+a.val,by omega⟩) (fun _=>rfl)]
     rw [_O _ _ (fun a:Fin (q+1)=>⟨p+(j.succ.succAbove a).val,by omega⟩) (fun a=>by
       dsimp [Fin.succAbove]
       split_ifs with h1 h2 h3
       · rfl
       · exfalso;rw [Fin.lt_def] at h1 h2;simp only [Fin.val_castSucc,Fin.val_succ] at h1 h2;omega
       · exfalso;rw [Fin.lt_def] at h1 h3;simp only [Fin.val_castSucc,Fin.val_succ] at h1 h3;omega
       · simp;omega)]
     rw [_O _ _ (fun a:Fin (q+1)=>⟨p+(j.succ.succAbove a).val,by omega⟩) (fun _=>rfl)]
   · congr 1;ext t;dsimp [_b8,reidx1,reidx2];apply congrArg σ
     rw [_O (finCongr _) (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O _ _ (fun a:Fin (p+1)=>⟨a.val,by omega⟩) (fun a=>by
       dsimp [Fin.succAbove]
       split_ifs with h1
       · rfl
       · exfalso;simp [Fin.lt_def] at h1;omega)]
     rw [_O _ _ (fun a:Fin (p+1)=>⟨a.val,by omega⟩) (fun _=>rfl)]
 have hS1:(∑ i:Fin (p+1),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.castSucc.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) =
     ∑ i:Fin (p+1),
       _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α :=
   Finset.sum_congr rfl fun i _=>hB1 i
 have hS3:(∑ j:Fin (q+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α) =
     ∑ j:Fin (q+1),
       α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
       Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2) :=
   Finset.sum_congr rfl fun j _=>hB3 j
 rw [hS1,hS3,hBmid1,hBmid2]
 generalize (∑ i:Fin (p+1),_cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α)=X1
 generalize (α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
   Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2))=X2
 generalize (∑ j:Fin (q+1),α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
   Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2))=X3
 calc X1+X2=X1+(X3+X3)+X2:=by rw [_bK X3,add_zero]
   _=(X1+X3)+(X2+X3):=by abel
section EulerAndVanishing
lemma _K {n : ℕ} {W : Set (_cE n)} (hWconv : Convex ℝ W) (hWne : W.Nonempty) :
   ContractibleSpace W:=by
 rcases hWne with ⟨x₀,hx₀⟩
 refine ⟨⟨{
   toFun:=ContinuousMap.const _ ()
   invFun:=ContinuousMap.const _ ⟨x₀,hx₀⟩
   left_inv := ⟨{
     toFun:=fun tx =>
       ⟨(1 - (tx.1 : ℝ)) • x₀ + (tx.1 : ℝ) • tx.2.1,
        hWconv hx₀ tx.2.2 (by linarith [tx.1.2.2]) tx.1.2.1 (by ring)⟩
     continuous_toFun :=
       ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const
         |>.add ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp continuous_snd))).subtype_mk _
     map_zero_left:=fun x=>Subtype.ext (by simp)
     map_one_left:=fun x=>Subtype.ext (by simp) }⟩
   right_inv:=ContinuousMap.Homotopic.refl _ }⟩⟩
lemma GoodCover.inter_U_contractible {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (I:Finset (Fin G.m))
   (hIne:I.Nonempty) (hne:(⋂ i ∈ I,G.U i).Nonempty) :
   ContractibleSpace (⋂ i ∈ I,G.U i):=by
 rcases hIne with ⟨i₀,hi₀⟩
 let φ := chartAt (_cE n) (G.base i₀)
 let W := φ '' (⋂ i ∈ I,G.U i)
 have ⟨_,hWconv,_⟩:=G.chart_image_inter_U_convex_open I i₀ hi₀
 have hsub:(⋂ i ∈ I,G.U i) ⊆ φ.source :=
   le_trans (Set.biInter_subset_of_mem hi₀) (G.U_subset_source i₀)
 have hWne:W.Nonempty:=hne.image φ
 haveI:ContractibleSpace W:=_K hWconv hWne
 let e:(⋂ i ∈ I,G.U i:Set M) ≃ₜ W :=
   { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
     invFun:=fun y=>⟨φ.symm y.1,by
       rcases y.2 with ⟨x,hx,hxy⟩
       rw [← hxy,φ.left_inv (hsub hx)];exact hx⟩
     left_inv:=fun x=>Subtype.ext (φ.left_inv (hsub x.2))
     right_inv:=fun y=>Subtype.ext (by
       rcases y.2 with ⟨x,hx,hxy⟩
       change φ (φ.symm y.1)=y.1
       rw [← hxy];exact φ.right_inv (φ.map_source (hsub hx)))
     continuous_toFun:=(φ.continuousOn.comp_continuous continuous_subtype_val (fun x=>hsub x.2)).subtype_mk _
     continuous_invFun:=(φ.symm.continuousOn.comp_continuous continuous_subtype_val (fun y=>by
       rcases y.2 with ⟨x,hx,hxy⟩;rw [← hxy];exact φ.map_source (hsub hx))).subtype_mk
       (fun y=>by rcases y.2 with ⟨x,hx,hxy⟩;change φ.symm y.1 ∈ _;rw [← hxy,φ.left_inv (hsub hx)];exact hx) }
 exact e.contractibleSpace_iff.mpr inferInstance
lemma GoodCover.compact_convex_exhaustion {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (I:Finset (Fin G.m))
   (i₀ : Fin G.m) (hi₀ : i₀ ∈ I) {S : Set M} (hSc : IsCompact S)
   (hSsub:S ⊆ ⋂ i ∈ I,G.U i) :
   ∃ K:Set M,IsCompact K ∧ S ⊆ K ∧ K ⊆ ⋂ i ∈ I,G.U i ∧
     Convex ℝ (chartAt (_cE n) (G.base i₀) '' K):=by
 by_cases hSne:S.Nonempty
 · have hrad:∀ i ∈ I,∃ r' : ℝ,0 < r' ∧ r' < G.radius i ∧
       ∀ x ∈ S,dist (chartAt (_cE n) (G.base i) x) (G.center i) ≤ r':=by
     intro i hi
     have hSi:S ⊆ G.U i:=le_trans hSsub (Set.biInter_subset_of_mem hi)
     have hcont:ContinuousOn (fun x=>dist (chartAt (_cE n) (G.base i) x) (G.center i)) S :=
       continuous_dist.comp_continuousOn
         (((chartAt (_cE n) (G.base i)).continuousOn.mono (le_trans hSi (G.U_subset_source i))).prodMk
           continuousOn_const)
     obtain ⟨xmax,hxmax,hmax⟩:=hSc.exists_isMaxOn hSne hcont
     have hlt:dist (chartAt (_cE n) (G.base i) xmax) (G.center i) < G.radius i:=by
       have:=hSi hxmax;rw [G.U_eq_preimage] at this;exact Metric.mem_ball.mp this.2
     refine ⟨(dist (chartAt (_cE n) (G.base i) xmax) (G.center i)+G.radius i) / 2,
       by linarith [dist_nonneg (x:=chartAt (_cE n) (G.base i) xmax) (y:=G.center i),G.radius_pos i],
       by linarith,
       fun x hx=>le_trans (hmax hx) (by linarith)⟩
   classical
   let rOf (i:Fin G.m) : ℝ := if hi:i ∈ I then (hrad i hi).choose else G.radius i / 2
   have hr_pos:∀ i,0 < rOf i:=fun i=>by
     dsimp [rOf];split_ifs with hi
     · exact (hrad i hi).choose_spec.1
     · exact half_pos (G.radius_pos i)
   have hr_lt:∀ i,rOf i < G.radius i:=fun i=>by
     dsimp [rOf];split_ifs with hi
     · exact (hrad i hi).choose_spec.2.1
     · exact half_lt_self (G.radius_pos i)
   have hr_sub:∀ i ∈ I,∀ x ∈ S,dist (chartAt (_cE n) (G.base i) x) (G.center i) ≤ rOf i:=by
     intro i hi x hx;dsimp [rOf];rw [dif_pos hi];exact (hrad i hi).choose_spec.2.2 x hx
   let B (i:Fin G.m):Set M :=
     (chartAt (_cE n) (G.base i)).symm '' Metric.closedBall (G.center i) (rOf i)
   have hB_sub_U:∀ i,B i ⊆ G.U i:=by
     rintro i _ ⟨y,hy,rfl⟩;exact ⟨y,Metric.closedBall_subset_ball (hr_lt i) hy,rfl⟩
   have hB_comp:∀ i,IsCompact (B i):=fun i =>
     (isCompact_closedBall _ _).image_of_continuousOn
       ((chartAt (_cE n) (G.base i)).symm.continuousOn.mono
         (le_trans (Metric.closedBall_subset_ball (hr_lt i)) (G.ball_subset_target i)))
   let K:Set M := ⋂ i ∈ I,B i
   have hKc:IsCompact K:=by
     have heq:K=B i₀ ∩ ⋂ i ∈ I.erase i₀,B i:=by
       ext x;simp only [K,Set.mem_iInter,Set.mem_inter_iff,Finset.mem_erase]
       constructor
       · intro h;exact ⟨h i₀ hi₀,fun i ⟨_,hi⟩=>h i hi⟩
       · rintro ⟨h0,hr⟩ i hi;by_cases he:i=i₀ <;> [exact he ▸ h0;exact hr i ⟨he,hi⟩]
     rw [heq]
     exact (hB_comp i₀).inter_right (isClosed_biInter fun i _=>(hB_comp i).isClosed)
   have hSK:S ⊆ K:=fun x hx=>Set.mem_iInter₂.mpr fun i hi=>by
     have hxs:x ∈ (chartAt (_cE n) (G.base i)).source :=
       G.U_subset_source i (Set.mem_iInter₂.mp (hSsub hx) i hi)
     exact ⟨chartAt (_cE n) (G.base i) x,Metric.mem_closedBall.mpr (hr_sub i hi x hx),
       (chartAt (_cE n) (G.base i)).left_inv hxs⟩
   have hKU:K ⊆ ⋂ i ∈ I,G.U i:=fun x hx =>
     Set.mem_iInter₂.mpr fun i hi=>hB_sub_U i (Set.mem_iInter₂.mp hx i hi)
   have hKconv:Convex ℝ (chartAt (_cE n) (G.base i₀) '' K):=by
     have heq:chartAt (_cE n) (G.base i₀) '' K =
         (chartAt (_cE n) (G.base i₀) '' (⋂ i ∈ I,G.U i)) ∩
         ⋂ i ∈ I,(G.aff_transition i₀ i).choose ⁻¹' Metric.closedBall (G.center i) (rOf i):=by
       ext y;constructor
       · rintro ⟨x,hxK,rfl⟩
         have hxU:=hKU hxK
         refine ⟨⟨x,hxU,rfl⟩,Set.mem_iInter₂.mpr fun i hi => ?_⟩
         have hxi₀ : x ∈ G.U i₀ := Set.mem_iInter₂.mp hxU i₀ hi₀
         have hxi:x ∈ G.U i:=Set.mem_iInter₂.mp hxU i hi
         have ha:=(G.aff_transition i₀ i).choose_spec x ⟨hxi₀,hxi⟩
         change (G.aff_transition i₀ i).choose (chartAt (_cE n) (G.base i₀) x) ∈
           Metric.closedBall (G.center i) (rOf i)
         rw [← ha]
         rcases Set.mem_iInter₂.mp hxK i hi with ⟨z,hz,hzx⟩
         rw [← hzx,(chartAt (_cE n) (G.base i)).right_inv
           (G.ball_subset_target i (Metric.closedBall_subset_ball (hr_lt i) hz))]
         exact hz
       · rintro ⟨⟨x,hxU,rfl⟩,hyI⟩
         refine ⟨x,Set.mem_iInter₂.mpr fun i hi => ?_,rfl⟩
         have hxi₀ : x ∈ G.U i₀ := Set.mem_iInter₂.mp hxU i₀ hi₀
         have hxi:x ∈ G.U i:=Set.mem_iInter₂.mp hxU i hi
         have ha:=(G.aff_transition i₀ i).choose_spec x ⟨hxi₀,hxi⟩
         have hmem:chartAt (_cE n) (G.base i) x ∈ Metric.closedBall (G.center i) (rOf i):=by
           rw [ha];exact Set.mem_iInter₂.mp hyI i hi
         exact ⟨chartAt (_cE n) (G.base i) x,hmem,
           (chartAt (_cE n) (G.base i)).left_inv (G.U_subset_source i hxi)⟩
     rw [heq]
     exact (G.chart_image_inter_U_convex_open I i₀ hi₀).2.1.inter
       (convex_iInter fun i=>convex_iInter fun _ =>
         (convex_closedBall _ _).affine_preimage (G.aff_transition i₀ i).choose.toAffineMap)
   exact ⟨K,hKc,hSK,hKU,hKconv⟩
 · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
   exact ⟨∅,isCompact_empty,Set.empty_subset _,Set.empty_subset _,by rw [Set.image_empty];exact convex_empty⟩
noncomputable def _cm (k:Type) [Field k] (N : ℕ) (X:Type) [TopologicalSpace X] : ℤ :=
 ∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k (SingH k i X) : ℤ)
noncomputable def _bl {M ι : Type} (I : Finset ι) (U : ι → Set M) : ℤ := by
 classical
 exact ∑ S ∈ I.powerset,
   if S.Nonempty ∧ (⋂ i ∈ S,U i).Nonempty then (-1 : ℤ) ^ (S.card - 1) else 0
lemma _1 {M ι : Type} [DecidableEq ι] (j : ι) (I : Finset ι) (hj : j ∉ I)
   (U : ι → Set M) [Decidable (U j).Nonempty] :
   _bl (insert j I) U =
   (if (U j).Nonempty then (1 : ℤ) else 0) +
   _bl I U -
   _bl I (fun i=>U j ∩ U i):=by
 classical
 dsimp [_bl]
 rw [Finset.powerset_insert,Finset.sum_union]
 · have himg:∑ S ∈ I.powerset.image (insert j),
       (if S.Nonempty ∧ (⋂ i ∈ S,U i).Nonempty then (-1 : ℤ) ^ (S.card - 1) else 0) =
     ∑ T ∈ I.powerset,
       (if (insert j T).Nonempty ∧ (⋂ i ∈ insert j T,U i).Nonempty
        then (-1 : ℤ) ^ ((insert j T).card - 1) else 0) :=
     Finset.sum_image fun A hA B hB hAB=>by
       have hjA:j ∉ A:=fun h=>hj (Finset.mem_powerset.mp hA h)
       have hjB:j ∉ B:=fun h=>hj (Finset.mem_powerset.mp hB h)
       have:=congrArg (fun S=>S.erase j) hAB
       simpa [Finset.erase_insert hjA,Finset.erase_insert hjB] using this
   rw [himg]
   have hsplit_eq:(∑ T ∈ I.powerset,
       (if (insert j T).Nonempty ∧ (⋂ i ∈ insert j T,U i).Nonempty
        then (-1 : ℤ) ^ ((insert j T).card - 1) else 0)) =
     (if (U j).Nonempty then (1 : ℤ) else 0) -
     (∑ T ∈ I.powerset,
       if T.Nonempty ∧ (⋂ i ∈ T,U j ∩ U i).Nonempty then (-1 : ℤ) ^ (T.card - 1) else 0):=by
     have hterm:∀ T ∈ I.powerset,
         (if (insert j T).Nonempty ∧ (⋂ i ∈ insert j T,U i).Nonempty
          then (-1 : ℤ) ^ ((insert j T).card - 1) else 0) =
         (if T = ∅ then (if (U j).Nonempty then (1 : ℤ) else 0) else 0) -
         (if T.Nonempty ∧ (⋂ i ∈ T,U j ∩ U i).Nonempty then (-1 : ℤ) ^ (T.card - 1) else 0):=by
       intro T hT
       by_cases hTe:T = ∅
       · subst hTe;simp
       · have hTne:T.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hTe
         have hjT:j ∉ T:=fun h=>hj (Finset.mem_powerset.mp hT h)
         have hcard:(insert j T).card - 1=(T.card - 1)+1:=by
           rw [Finset.card_insert_of_notMem hjT];have:=hTne.card_pos;omega
         have hinter:(⋂ i ∈ insert j T,U i)=(⋂ i ∈ T,U j ∩ U i):=by
           ext x;simp only [Set.mem_iInter,Set.mem_inter_iff,Finset.mem_insert]
           constructor
           · intro h i hi;exact ⟨h j (Or.inl rfl),h i (Or.inr hi)⟩
           · intro h i hi;rcases hi with rfl | hi
             · rcases hTne with ⟨i0,hi0⟩;exact (h i0 hi0).1
             · exact (h i hi).2
         rw [if_neg hTe,zero_sub]
         simp only [Finset.insert_nonempty,true_and,hTne,hinter,hcard,pow_succ,mul_neg_one]
         split_ifs <;> ring
     rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,Finset.sum_ite_eq']
     simp
   linarith
 · rw [Finset.disjoint_left];intro S hS1 hS2
   rcases Finset.mem_image.mp hS2 with ⟨T,_,rfl⟩
   exact hj (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T))
noncomputable def _bH (k : Type) [Field k] {X : Type} [TopologicalSpace X]
   (W:Set X) (i : ℕ):(_bI k W).toCpx.H i ≃ₗ[k] SingH k i W :=
 (LinearEquiv.ofBijective ((_bG k W).mapH i) (by
   have hbij:=_Q k W
   constructor
   · intro a b hab
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH] at hab;rw [Cpx.mkH_eq_mkH_iff] at hab ⊢
     rcases hab with ⟨w,hw⟩;rcases (hbij (i+1)).2 w with ⟨v,hv⟩
     exact ⟨v,(hbij i).1 (by rw [(_bG k W).comm i,hv,hw,map_sub])⟩
   · intro c
     induction c using Cpx.H_ind with | h x hx =>
     rcases (hbij i).2 x with ⟨y,hy⟩
     have hyZ:y ∈ (SingCpx k W).Z i:=by
       cases i with
       | zero=>trivial
       | succ r=>exact (hbij r).1 (by rw [(_bG k W).comm r,hy,hx,map_zero])
     exact ⟨(SingCpx k W).mkH i y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩)).symm
theorem _u (k : Type) [Field k] {M ι : Type} [TopologicalSpace M]
   [DecidableEq ι] :
   ∀ (I:Finset ι) (U : ι → Set M),
     (∀ i ∈ I,IsOpen (U i)) →
     (∀ S ⊆ I,S.Nonempty → (⋂ i ∈ S,U i).Nonempty → ContractibleSpace (⋂ i ∈ S,U i)) →
     let W:=(⋃ i ∈ I,U i:Set M)
     (∀ i,Module.Finite k (SingH k i W)) ∧
     (∀ i,I.card ≤ i → Subsingleton (SingH k i W)) ∧
     (∀ N,I.card < N → _cm k N W=_bl I U)
 | I,U,hopen,hcontr=>by
   induction I using Finset.induction_on generalizing U with
   | empty =>
     have hWe:(⋃ i ∈ (∅ : Finset ι),U i:Set M) = ∅ := by simp
     refine ⟨fun i=>by rw [hWe];haveI:=_E k i (∅ : Set M);infer_instance,
             fun i _=>by rw [hWe];exact _E k i (∅ : Set M),
             fun N _=>by
               rw [hWe];dsimp [_cm,_bl]
               have h1:∀ i,Module.finrank k (SingH k i (∅ : Set M))=0:=fun i=>by
                 haveI:=_E k i (∅ : Set M);exact Module.finrank_zero_of_subsingleton
               simp [h1]⟩
   | @insert j I hj ih =>
     have hopen':∀ i ∈ I,IsOpen (U i):=fun i hi=>hopen i (Finset.mem_insert_of_mem hi)
     have hcontr':∀ S ⊆ I,S.Nonempty → (⋂ i ∈ S,U i).Nonempty → ContractibleSpace (⋂ i ∈ S,U i) :=
       fun S hS hSne hne=>hcontr S (le_trans hS (Finset.subset_insert _ _)) hSne hne
     have hopenI:∀ i ∈ I,IsOpen (U j ∩ U i):=fun i hi =>
       (hopen j (Finset.mem_insert_self _ _)).inter (hopen' i hi)
     have hcontrI:∀ S ⊆ I,S.Nonempty → (⋂ i ∈ S,U j ∩ U i).Nonempty →
         ContractibleSpace (⋂ i ∈ S,U j ∩ U i):=fun S hS hSne hne=>by
       have heq:(⋂ i ∈ S,U j ∩ U i)=(⋂ i ∈ insert j S,U i):=by
         ext x;simp only [Set.mem_iInter,Set.mem_inter_iff,Finset.mem_insert]
         constructor
         · intro h i hi;rcases hi with rfl | hi
           · rcases hSne with ⟨i0,hi0⟩;exact (h i0 hi0).1
           · exact (h i hi).2
         · intro h i hi;exact ⟨h j (Or.inl rfl),h i (Or.inr hi)⟩
       haveI:=hcontr (insert j S) (Finset.insert_subset_insert j hS)
         (Finset.insert_nonempty _ _) (heq ▸ hne)
       let e:(⋂ i ∈ S,U j ∩ U i:Set M) ≃ₜ (⋂ i ∈ insert j S,U i:Set M) :=
         { toFun := fun x => ⟨x.1, heq ▸ x.2⟩
           invFun:=fun x=>⟨x.1,heq.symm ▸ x.2⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
           continuous_toFun:=continuous_subtype_val.subtype_mk (fun x=>heq ▸ x.2)
           continuous_invFun:=continuous_subtype_val.subtype_mk (fun x=>heq.symm ▸ x.2) }
       exact e.contractibleSpace_iff.mpr inferInstance
     have hIH':=ih U hopen' hcontr'
     have hIHI:=ih (fun i=>U j ∩ U i) hopenI hcontrI
     let W:Set M := ⋃ i ∈ insert j I,U i
     let W':Set M := ⋃ i ∈ I,U i
     let WI:Set M := ⋃ i ∈ I,U j ∩ U i
     have hW_eq:W=U j ∪ W':=by ext x;simp [W,W']
     have hWI_eq:WI=U j ∩ W':=by ext x;simp [WI,W']
     have hUj_contr:(U j).Nonempty → ContractibleSpace (U j):=fun hne=>by
       haveI := hcontr {j} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
         (Finset.singleton_nonempty j) (by simpa using hne)
       let e : (⋂ i ∈ ({j} : Finset ι), U i : Set M) ≃ₜ U j :=
         { toFun := fun x => ⟨x.1, by simpa using x.2⟩
           invFun:=fun x=>⟨x.1,by simpa using x.2⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
           continuous_toFun:=continuous_subtype_val.subtype_mk (fun x=>by simpa using x.2)
           continuous_invFun:=continuous_subtype_val.subtype_mk (fun x=>by simpa using x.2) }
       exact e.contractibleSpace_iff.mp inferInstance
     have hU_fin:∀ i,Module.Finite k (SingH k i (U j)):=fun i=>by
       by_cases hne:(U j).Nonempty
       · haveI:=hUj_contr hne
         cases i with
         | zero=>exact Module.Finite.equiv (_b6 k (U j)).symm
         | succ r=>haveI:=_b k (r+1) (U j) (by omega);infer_instance
       · rw [Set.not_nonempty_iff_eq_empty.mp hne]
         haveI:=_E k i (∅ : Set M);infer_instance
     have hU_van:∀ i,1 ≤ i → Subsingleton (SingH k i (U j)):=fun i hi=>by
       by_cases hne:(U j).Nonempty
       · haveI:=hUj_contr hne;exact _b k i (U j) (by omega)
       · rw [Set.not_nonempty_iff_eq_empty.mp hne];exact _E k i (∅ : Set M)
     let UW : Set W := {x | (x : M) ∈ U j}
     let WW : Set W := {x | (x : M) ∈ W'}
     have hUW_o:IsOpen UW:=(hopen j (Finset.mem_insert_self _ _)).preimage continuous_subtype_val
     have hWW_o:IsOpen WW:=(isOpen_biUnion fun i hi=>hopen' i hi).preimage continuous_subtype_val
     have hcovW:UW ∪ WW=Set.univ:=by
       ext x;constructor;· intro _;trivial
       · intro _;change x.1 ∈ U j ∪ W';rw [← hW_eq];exact x.2
     have hq:=_ak k UW WW hUW_o hWW_o hcovW
     let S:=_cR k UW WW
     have hU_sub:U j ⊆ W:=by rw [hW_eq];exact Set.subset_union_left
     have hW'_sub:W' ⊆ W:=by rw [hW_eq];exact Set.subset_union_right
     have hWI_sub:WI ⊆ W:=by rw [hWI_eq];exact le_trans Set.inter_subset_left hU_sub
     have hhomeo : ∀ (T : Set M) (hT : T ⊆ W), ({x : W | (x : M) ∈ T} : Set W) ≃ₜ T := fun T hT =>
       { toFun := fun x => ⟨x.1.1, x.2⟩
         invFun:=fun x=>⟨⟨x.1,hT x.2⟩,x.2⟩
         left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
         continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
         continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _ }
     have hA_eq:∀ i,Nonempty ((_bI k (UW ∩ WW)).toCpx.H i ≃ₗ[k] SingH k i WI):=fun i=>by
       let eh:(UW ∩ WW:Set W) ≃ₜ WI :=
         { toFun := fun x => ⟨x.1.1, by rw [hWI_eq]; exact x.2⟩
           invFun := fun x => ⟨⟨x.1, hWI_sub x.2⟩, by change x.1 ∈ U j ∧ x.1 ∈ W'; exact (show x.1 ∈ U j ∩ W' by rw [← hWI_eq]; exact x.2)⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
           continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x=>by rw [hWI_eq];exact x.2)
           continuous_invFun:=(continuous_subtype_val.subtype_mk (fun x=>hWI_sub x.2)).subtype_mk (fun x=>(show x.1 ∈ U j ∩ W' by rw [← hWI_eq];exact x.2)) }
       exact ⟨(_bH k (UW ∩ WW) i).trans (SingH.ofHomotopyEquiv k i eh.toHomotopyEquiv)⟩
     have hB_eq:∀ i,Nonempty ((_cB k UW WW).H i ≃ₗ[k] (SingH k i (U j) × SingH k i W')):=fun i=>by
       let pFst:Cpx.Hom (_cB k UW WW) (_bI k UW).toCpx :=
         { f := fun p => LinearMap.fst k ((_bI k UW).toCpx.obj p) ((_bI k WW).toCpx.obj p), comm := fun _ _ => rfl }
       let pSnd:Cpx.Hom (_cB k UW WW) (_bI k WW).toCpx :=
         { f := fun p => LinearMap.snd k ((_bI k UW).toCpx.obj p) ((_bI k WW).toCpx.obj p), comm := fun _ _ => rfl }
       let ePair:(_cB k UW WW).H i ≃ₗ[k]
           ((_bI k UW).toCpx.H i × (_bI k WW).toCpx.H i) :=
         LinearEquiv.ofBijective ((pFst.mapH i).prod (pSnd.mapH i))
           ⟨fun x y h=>by
             induction x using Cpx.H_ind with | h a ha =>
             induction y using Cpx.H_ind with | h b hb =>
             have h1:=(Cpx.mkH_eq_mkH_iff (_bI k UW).toCpx i a.1 b.1
               (by cases i <;> [exact trivial;exact congrArg Prod.fst ha])
               (by cases i <;> [exact trivial;exact congrArg Prod.fst hb])).mp (congrArg Prod.fst h)
             have h2:=(Cpx.mkH_eq_mkH_iff (_bI k WW).toCpx i a.2 b.2
               (by cases i <;> [exact trivial;exact congrArg Prod.snd ha])
               (by cases i <;> [exact trivial;exact congrArg Prod.snd hb])).mp (congrArg Prod.snd h)
             rw [Cpx.mkH_eq_mkH_iff];rcases h1 with ⟨wa,hwa⟩;rcases h2 with ⟨wb,hwb⟩
             exact ⟨(wa,wb),Prod.ext hwa hwb⟩,
            fun ⟨x,y⟩=>by
             induction x using Cpx.H_ind with | h a ha =>
             induction y using Cpx.H_ind with | h b hb =>
             exact ⟨(_cB k UW WW).mkH i (a,b) (by cases i <;> [exact trivial;exact Prod.ext ha hb]),
               Prod.ext (Cpx.Hom.mapH_mkH pFst i _ _) (Cpx.Hom.mapH_mkH pSnd i _ _)⟩⟩
       exact ⟨ePair.trans
         (((_bH k UW i).trans (SingH.ofHomotopyEquiv k i (hhomeo (U j) hU_sub).toHomotopyEquiv)).prodCongr
          ((_bH k WW i).trans (SingH.ofHomotopyEquiv k i (hhomeo W' hW'_sub).toHomotopyEquiv)))⟩
     have hC_eq:∀ i,(_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H i ≃ₗ[k]
         SingH k i W:=fun i=>LinearEquiv.ofBijective _ (hq i)
     refine ⟨?_,?_,?_⟩
     · intro i
       haveI:=hU_fin i;haveI:=hIH'.1 i
       haveI:Module.Finite k ((_cB k UW WW).H i):=Module.Finite.equiv (hB_eq i).some.symm
       cases i with
       | zero =>
         haveI:Module.Finite k ((_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H 0) :=
           Module.Finite.of_surjective (S.p.mapH 0) S.p_mapH_zero_surj
         exact Module.Finite.equiv (hC_eq 0)
       | succ r =>
         haveI:=hIHI.1 r
         haveI:Module.Finite k ((_bI k (UW ∩ WW)).toCpx.H r):=Module.Finite.equiv (hA_eq r).some.symm
         haveI:=Cpx.finite_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r)
         exact Module.Finite.equiv (hC_eq (r+1))
     · intro i hi
       have hcard_ins:(insert j I).card=I.card+1:=Finset.card_insert_of_notMem hj
       haveI:=hU_van i (by omega)
       haveI:=hIH'.2.1 i (by omega)
       haveI:Subsingleton ((_cB k UW WW).H i):=(hB_eq i).some.toEquiv.subsingleton_congr.mpr inferInstance
       cases i with
       | zero=>omega
       | succ r =>
         haveI:=hIHI.2.1 r (by omega)
         haveI:Subsingleton ((_bI k (UW ∩ WW)).toCpx.H r) :=
           (hA_eq r).some.toEquiv.subsingleton_congr.mpr inferInstance
         exact (hC_eq (r+1)).symm.toEquiv.subsingleton_congr.mpr
           (Cpx.subsingleton_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r))
     · intro N hN
       have hcard_ins:(insert j I).card=I.card+1:=Finset.card_insert_of_notMem hj
       haveI:∀ i,Module.Finite k ((_bI k (UW ∩ WW)).toCpx.H i):=fun i=>by
         haveI:=hIHI.1 i;exact Module.Finite.equiv (hA_eq i).some.symm
       haveI:∀ i,Module.Finite k ((_cB k UW WW).H i):=fun i=>by
         haveI:=hU_fin i;haveI:=hIH'.1 i;exact Module.Finite.equiv (hB_eq i).some.symm
       haveI:∀ i,Module.Finite k ((_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H i):=fun i=>by
         haveI:=hU_fin i;haveI:=hIH'.1 i
         cases i with
         | zero=>exact Module.Finite.of_surjective (S.p.mapH 0) S.p_mapH_zero_surj
         | succ r=>exact Cpx.finite_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r)
       haveI:Subsingleton ((_bI k (UW ∩ WW)).toCpx.H (N - 1)):=by
         haveI:=hIHI.2.1 (N - 1) (by omega)
         exact (hA_eq (N - 1)).some.toEquiv.subsingleton_congr.mpr inferInstance
       have hadd:=S.euler_add (N - 1)
       rw [show (N - 1)+1=N by omega] at hadd
       have hsum_A:∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k ((_bI k (UW ∩ WW)).toCpx.H i) : ℤ) =
           _cm k N WI :=
         Finset.sum_congr rfl fun i _=>by rw [LinearEquiv.finrank_eq (hA_eq i).some]
       have hsum_B:∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k ((_cB k UW WW).H i) : ℤ) =
           _cm k N (U j)+_cm k N W':=by
         dsimp [_cm];rw [← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun i _ => ?_
         haveI:=hU_fin i;haveI:=hIH'.1 i
         rw [LinearEquiv.finrank_eq (hB_eq i).some,Module.finrank_prod];push_cast;ring
       have hsum_C:∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k ((_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H i) : ℤ) =
           _cm k N W :=
         Finset.sum_congr rfl fun i _=>by rw [LinearEquiv.finrank_eq (hC_eq i)]
       rw [hsum_A,hsum_B,hsum_C] at hadd
       classical
       have hchi_U:_cm k N (U j)=if (U j).Nonempty then 1 else 0:=by
         dsimp [_cm];rw [Finset.sum_eq_single 0]
         · split_ifs with hne
           · haveI:=hUj_contr hne;rw [LinearEquiv.finrank_eq (_b6 k (U j)),Module.finrank_self];simp
           · rw [Set.not_nonempty_iff_eq_empty.mp hne]
             haveI:=_E k 0 (∅ : Set M);simp [Module.finrank_zero_of_subsingleton]
         · intro i _ hi;haveI:=hU_van i (by omega);simp [Module.finrank_zero_of_subsingleton]
         · intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
       rw [_1 j I hj U,← hIH'.2.2 N (by omega),← hIHI.2.2 N (by omega)]
       change _cm k N W=_
       have hW_add:=hadd inferInstance inferInstance
         (fun i hi=>by haveI:=hIHI.2.1 i (by omega);exact (hA_eq i).some.toEquiv.subsingleton_congr.mpr inferInstance)
         (fun i hi=>by
           cases i with
           | zero=>omega
           | succ r =>
             haveI:=hU_van (r+1) (by omega)
             haveI:=hIH'.2.1 (r+1) (by omega)
             haveI:=hIHI.2.1 r (by omega)
             haveI:Subsingleton ((_cB k UW WW).H (r+1)):=(hB_eq (r+1)).some.toEquiv.subsingleton_congr.mpr inferInstance
             haveI:Subsingleton ((_bI k (UW ∩ WW)).toCpx.H r):=(hA_eq r).some.toEquiv.subsingleton_congr.mpr inferInstance
             exact Cpx.subsingleton_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r))
       rw [show _cm k N W=_cm k N (U j)+_cm k N W' - _cm k N WI by linarith [hW_add],hchi_U]
private lemma _2 {k V₁ V₂ W₁ W₂ : Type} [Field k]
   [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
   [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
   {f₁ : V₁ →ₗ[k] W₁} (hf₁ : Function.Bijective f₁)
   {f₂ : V₂ →ₗ[k] W₂} (hf₂ : Function.Bijective f₂)
   (iV:V₂ →ₗ[k] V₁) (iW:W₂ →ₗ[k] W₁)
   (hcomm:∀ v,iW (f₂ v)=f₁ (iV v)) (w:W₂) :
   (LinearEquiv.ofBijective f₁ hf₁).symm (iW w) =
     iV ((LinearEquiv.ofBijective f₂ hf₂).symm w):=by
 apply (LinearEquiv.ofBijective f₁ hf₁).injective
 rw [LinearEquiv.apply_symm_apply]
 change iW w=f₁ (iV ((LinearEquiv.ofBijective f₂ hf₂).symm w))
 rw [← hcomm]
 exact congrArg iW ((LinearEquiv.ofBijective f₂ hf₂).apply_symm_apply w).symm
private lemma _aK (k:Type) [Field k] (i : ℕ)
   {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
   {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA : A₂ ⊆ A₁) (hB : B₂ ⊆ B₁)
   (hf1:∀ x ∈ A₁,f x ∈ B₁) (hf2:∀ x ∈ A₂,f x ∈ B₂) (w:RelH k i X A₂) :
   _cp k hB i (RelH.map k i f hf2 w)=RelH.map k i f hf1 (_cp k hA i w):=by
 have hcomm:(Cpx.Hom.comp
     (show Cpx.Hom (RelCpx k Y B₂) (RelCpx k Y B₁) from
       { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hB)
         comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl })
     (RelCpx.map k f hf2)) =
   Cpx.Hom.comp
     (RelCpx.map k f hf1)
     (show Cpx.Hom (RelCpx k X A₂) (RelCpx k X A₁) from
       { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hA)
         comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }):=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro y;refine Quotient.inductionOn' y fun _=>rfl
 have:=_lCF (congrArg (fun g=>Cpx.Hom.mapH g i) hcomm) w
 rw [Cpx.Hom.mapH_comp,Cpx.Hom.mapH_comp,LinearMap.comp_apply,LinearMap.comp_apply] at this
 exact this
private lemma GoodCover.exciseChart_exists {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (k:Type) [Field k]
   (j:Fin G.m) (i : ℕ) :
   ∃ (E:∀ (K:Set M),IsCompact K → K ⊆ G.U j →
       RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K)ᶜ ≃ₗ[k] RelH k i M Kᶜ),
     ∀ {K₁ K₂ : Set M} (hK₁c : IsCompact K₁) (hK₂c : IsCompact K₂)
       (hK₁U:K₁ ⊆ G.U j) (hK₂U:K₂ ⊆ G.U j) (hsub:K₁ ⊆ K₂)
       (α : RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K₂)ᶜ),
       _cp k (_sCM hsub) i (E K₂ hK₂c hK₂U α) =
       E K₁ hK₁c hK₁U
         (_cp k (_sCM (Set.image_mono hsub)) i α):=by
 let φ := chartAt (_cE n) (G.base j)
 let U:=G.U j
 let W := φ '' U
 have hW_open:IsOpen W :=
   φ.isOpen_image_of_subset_source (G.isOpen_U j) (G.U_subset_source j)
 let eH:U ≃ₜ W :=
   { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
     invFun:=fun y=>⟨φ.symm y.1,by rcases y.2 with ⟨x,hx,hxy⟩;rw [← hxy,φ.left_inv (G.U_subset_source j hx)];exact hx⟩
     left_inv:=fun x=>Subtype.ext (φ.left_inv (G.U_subset_source j x.2))
     right_inv:=fun y=>Subtype.ext (by
       rcases y.2 with ⟨x,hx,hxy⟩
       change φ (φ.symm y.1)=y.1
       rw [← hxy];exact φ.right_inv (φ.map_source (G.U_subset_source j hx)))
     continuous_toFun:=(φ.continuousOn.comp_continuous continuous_subtype_val (fun x=>G.U_subset_source j x.2)).subtype_mk _
     continuous_invFun:=(φ.symm.continuousOn.comp_continuous continuous_subtype_val (fun y=>by
       rcases y.2 with ⟨x,hx,hxy⟩;rw [← hxy];exact φ.map_source (G.U_subset_source j hx))).subtype_mk
       (fun y=>by rcases y.2 with ⟨x,hx,hxy⟩;change φ.symm y.1 ∈ U;rw [← hxy,φ.left_inv (G.U_subset_source j hx)];exact hx) }
 let eInv:C(↥W,↥U):=⟨eH.symm,eH.symm.continuous⟩
 have hcov1:∀ K,IsCompact K → K ⊆ U → ∀ x:M,x ∈ interior Kᶜ ∨ x ∈ interior U:=fun K hKc hKU x=>by
   by_cases hx:x ∈ U
   · exact Or.inr (by rw [interior_eq_iff_isOpen.mpr (G.isOpen_U j)];exact hx)
   · exact Or.inl (by rw [interior_eq_iff_isOpen.mpr hKc.isClosed.isOpen_compl];exact fun hK=>hx (hKU hK))
 have hcov3:∀ K,IsCompact K → K ⊆ U → ∀ y:_cE n,y ∈ interior (φ '' K)ᶜ ∨ y ∈ interior W:=fun K hKc hKU y=>by
   by_cases hy:y ∈ W
   · exact Or.inr (by rw [interior_eq_iff_isOpen.mpr hW_open];exact hy)
   · exact Or.inl (by
       have hcomp:IsCompact (φ '' K) :=
         hKc.image_of_continuousOn (φ.continuousOn.mono (le_trans hKU (G.U_subset_source j)))
       rw [interior_eq_iff_isOpen.mpr hcomp.isClosed.isOpen_compl]
       rintro ⟨x,hxK,rfl⟩;exact hy ⟨x,hKU hxK,rfl⟩)
 let hinv_map:∀ K,∀ (y:W),y ∈ (_bR W) ⁻¹' (φ '' K)ᶜ → eInv y ∈ (_bR U) ⁻¹' Kᶜ :=
   fun K y hy hmem=>hy ⟨(eH.symm y).1,hmem,congrArg Subtype.val (eH.apply_symm_apply y)⟩
 let e1 (K:Set M) (hKc:IsCompact K) (hKU:K ⊆ U) :
     RelH k i U ((_bR U) ⁻¹' Kᶜ) ≃ₗ[k] RelH k i M Kᶜ :=
   LinearEquiv.ofBijective (RelH.map k i (_bR U) (fun _ h=>h))
     (_ai Kᶜ U (hcov1 K hKc hKU) i)
 let e3 (K:Set M) (hKc:IsCompact K) (hKU:K ⊆ U) :
     RelH k i W ((_bR W) ⁻¹' (φ '' K)ᶜ) ≃ₗ[k] RelH k i (_cE n) (φ '' K)ᶜ :=
   LinearEquiv.ofBijective (RelH.map k i (_bR W) (fun _ h=>h))
     (_ai (φ '' K)ᶜ W (hcov3 K hKc hKU) i)
 let e2 (K:Set M) (hKU:K ⊆ U) :
     RelH k i W ((_bR W) ⁻¹' (φ '' K)ᶜ) ≃ₗ[k] RelH k i U ((_bR U) ⁻¹' Kᶜ) :=
   let f2:=RelCpx.map k (⟨eH,eH.continuous⟩:C(U,W))
     (A:=(_bR U) ⁻¹' Kᶜ) (B:=(_bR W) ⁻¹' (φ '' K)ᶜ)
     (fun x hx hmem=>by
       rcases hmem with ⟨x',hx'K,hx'eq⟩
       have:x'=x.1 := φ.injOn (G.U_subset_source j (hKU hx'K)) (G.U_subset_source j x.2) hx'eq
       exact hx (by change x.1 ∈ K; rwa [← this]))
   let g2:=RelCpx.map k eInv
     (A:=(_bR W) ⁻¹' (φ '' K)ᶜ) (B:=(_bR U) ⁻¹' Kᶜ) (hinv_map K)
   LinearEquiv.ofLinearMap (g2.mapH i) (f2.mapH i)
     (by
       rw [← Cpx.Hom.mapH_comp]
       have:Cpx.Hom.comp g2 f2=Cpx.Hom.id _:=by
         apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;refine Quotient.inductionOn' x fun c => ?_
         change Submodule.Quotient.mk ((SingCpx.map k eInv).f p ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p c))=_
         rw [← LinearMap.comp_apply,show ((SingCpx.map k eInv).f p).comp ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p) =
           (SingCpx.map k (ContinuousMap.comp eInv ⟨eH,eH.continuous⟩)).f p from by rw [SingCpx.map_comp];rfl]
         have hid:ContinuousMap.comp eInv ⟨eH,eH.continuous⟩=ContinuousMap.id U :=
           ContinuousMap.ext fun x=>eH.symm_apply_apply x
         rw [hid,SingCpx.map_id];rfl
       rw [this,Cpx.Hom.mapH_id])
     (by
       rw [← Cpx.Hom.mapH_comp]
       have:Cpx.Hom.comp f2 g2=Cpx.Hom.id _:=by
         apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;refine Quotient.inductionOn' x fun c => ?_
         change Submodule.Quotient.mk ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p ((SingCpx.map k eInv).f p c))=_
         rw [← LinearMap.comp_apply,show ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p).comp ((SingCpx.map k eInv).f p) =
           (SingCpx.map k (ContinuousMap.comp (⟨eH,eH.continuous⟩:C(U,W)) eInv)).f p from by rw [SingCpx.map_comp];rfl]
         have hid:ContinuousMap.comp (⟨eH,eH.continuous⟩:C(U,W)) eInv=ContinuousMap.id W :=
           ContinuousMap.ext fun y=>eH.apply_symm_apply y
         rw [hid,SingCpx.map_id];rfl
       rw [this,Cpx.Hom.mapH_id])
 refine ⟨fun K hKc hKU=>(e3 K hKc hKU).symm.trans ((e2 K hKU).trans (e1 K hKc hKU)),?_⟩
 intro K₁ K₂ hK₁c hK₂c hK₁U hK₂U hsub α
 have hsubA:(K₂ᶜ : Set M) ⊆ K₁ᶜ := _sCM hsub
 have hsubB:(φ '' K₂)ᶜ ⊆ (φ '' K₁)ᶜ := _sCM (Set.image_mono hsub)
 have hn1:=_aK k i (_bR U) (Set.preimage_mono hsubA) hsubA
   (fun _ h=>h) (fun _ h=>h)
 have hn2:=_aK k i eInv (Set.preimage_mono hsubB) (Set.preimage_mono hsubA)
   (hinv_map K₁) (hinv_map K₂)
 have hn3:=_2
   (_ai (φ '' K₁)ᶜ W (hcov3 K₁ hK₁c hK₁U) i)
   (_ai (φ '' K₂)ᶜ W (hcov3 K₂ hK₂c hK₂U) i)
   (_cp k (Set.preimage_mono hsubB) i) (_cp k hsubB i)
   (_aK k i (_bR W) (Set.preimage_mono hsubB) hsubB (fun _ h=>h) (fun _ h=>h))
 exact (hn1 _).trans (congrArg (e1 K₁ hK₁c hK₁U)
   ((hn2 _).trans (congrArg (e2 K₁ hK₁U) (hn3 α).symm)))
noncomputable def GoodCover.exciseChart {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (k:Type) [Field k]
   (j:Fin G.m) (K:Set M) (hKc:IsCompact K) (hKU:K ⊆ G.U j) (i : ℕ) :
   RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K)ᶜ ≃ₗ[k] RelH k i M Kᶜ :=
 (G.exciseChart_exists k j i).choose K hKc hKU
lemma GoodCover.exciseChart_natural {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (k:Type) [Field k]
   (j : Fin G.m) {K₁ K₂ : Set M} (hK₁c : IsCompact K₁) (hK₂c : IsCompact K₂)
   (hK₁U:K₁ ⊆ G.U j) (hK₂U:K₂ ⊆ G.U j) (hsub:K₁ ⊆ K₂) (i : ℕ)
   (α : RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K₂)ᶜ) :
   _cp k (_sCM hsub) i (G.exciseChart k j K₂ hK₂c hK₂U i α) =
   G.exciseChart k j K₁ hK₁c hK₁U i
     (_cp k (_sCM (Set.image_mono hsub)) i α) :=
 (G.exciseChart_exists k j i).choose_spec hK₁c hK₂c hK₁U hK₂U hsub α
private lemma _bV {k : Type} [Field k] {C : Cpx k} {p : ℕ} (a : C.H p) :
   ∃ x hx,a=C.mkH p x hx:=by
 induction a using Cpx.H_ind with | h x hx=>exact ⟨x,hx,rfl⟩
private lemma _B {d : ℕ} {M : Type} {f : M → _cE (d + 1)}
   {K : Set M} {L : List (Set (_cE (d + 1)))}
   (hL_prop:∀ C ∈ L,IsCompact C ∧ Convex ℝ C)
   (hL_eq:(⋃ C ∈ L,C)=f '' K)
   (α : RelH F2 (d+1) (_cE (d+1)) (f '' K)ᶜ)
   (hpt:∀ (x:M) (hx:x ∈ K),
     _cp F2 (_sCM (Set.image_mono (_sSM hx))) (d+1) α = 0) :
   α = 0:=by
 have hEq : ∀ {s t : Set (_cE (d + 1))} (hst : s = t)
     (β : RelH F2 (d+1) (_cE (d+1)) tᶜ),
     (∀ y (hy:y ∈ s),_cp F2 (_sCM (_sSM (hst ▸ hy))) (d+1) β = 0) →
     (∀ (γ : RelH F2 (d+1) (_cE (d+1)) sᶜ),(∀ y (hy:y ∈ s),_cp F2 (_sCM (_sSM hy)) (d+1) γ = 0) → γ = 0) →
     β = 0:=by
   rintro s _ rfl β hβ hinj;exact hinj β hβ
 have heq_img : ∀ {s t : Set (_cE (d + 1))} (hst : s = t)
     {hs : s ⊆ f '' K} {ht : t ⊆ f '' K},
     _cp F2 (_sCM hs) (d+1) α = 0 →
     _cp F2 (_sCM ht) (d+1) α = 0:=by
   rintro s _ rfl _ _ h;exact h
 exact hEq hL_eq α (fun y hy=>by
   have hy':y ∈ f '' K:=hL_eq ▸ hy
   rcases hy' with ⟨x,hx,rfl⟩
   exact heq_img Set.image_singleton
     (hs:=Set.image_mono (_sSM hx))
     (ht:=_sSM ⟨x,hx,rfl⟩) (hpt x hx)) (_s F2 d L hL_prop).2
private lemma _ay {d : ℕ} {M : Type} [TopologicalSpace M]
   [T2Space M] [ChartedSpace (_cE (d+1)) M] (G:GoodCover (d+1) M) (j:Fin G.m)
   {K₁ K₂ : Set M} (hK₁U : K₁ ⊆ G.U j) (hInt_comp : IsCompact (K₁ ∩ K₂))
   {L : List (Set (_cE (d + 1)))}
   (hL_prop:∀ C ∈ L,IsCompact C ∧ Convex ℝ C)
   (hL_eq:(⋃ C ∈ L,C)=chartAt (_cE (d+1)) (G.base j) '' (K₁ ∩ K₂))
   (hF2_uniq : ∀ (x : M) (a b : RelH F2 (d + 1) M {x}ᶜ), a ≠ 0 → b ≠ 0 → a = b)
   (μ₁ : RelH F2 (d+1) M K₁ᶜ) (μ₂ : RelH F2 (d+1) M K₂ᶜ)
   (hμ₁ : ∀ x (hx:x ∈ K₁),_cp F2 (_sCM (_sSM hx)) (d+1) μ₁ ≠ 0)
   (hμ₂ : ∀ x (hx:x ∈ K₂),_cp F2 (_sCM (_sSM hx)) (d+1) μ₂ ≠ 0) :
   _cp F2 (_sCM _iSL) (d+1) μ₁ -
   _cp F2 (_sCM _iSR) (d+1) μ₂ = 0:=by
 have hInt_sub:K₁ ∩ K₂ ⊆ G.U j:=le_trans _iSL hK₁U
 let eI:=G.exciseChart F2 j (K₁ ∩ K₂) hInt_comp hInt_sub (d+1)
 have hδ0:eI.symm (_cp F2 (_sCM _iSL) (d+1) μ₁ -
     _cp F2 (_sCM _iSR) (d+1) μ₂)=0:=by
   refine _B hL_prop hL_eq _ fun x ⟨hx₁,hx₂⟩ => ?_
   have hsub_x : ({x} : Set M) ⊆ K₁ ∩ K₂ := _sSM ⟨hx₁, hx₂⟩
   have hUx : ({x} : Set M) ⊆ G.U j := _sSM (hK₁U hx₁)
   have hnat:=G.exciseChart_natural F2 j isCompact_singleton hInt_comp hUx hInt_sub hsub_x (d+1)
     (eI.symm (_cp F2 (_sCM _iSL) (d+1) μ₁ -
       _cp F2 (_sCM _iSR) (d+1) μ₂))
   have hap:=eI.apply_symm_apply
     (_cp F2 (_sCM _iSL) (d+1) μ₁ -
       _cp F2 (_sCM _iSR) (d+1) μ₂)
   have h1:=_lCF (_bp F2
     (_sCM _iSL)
     (_sCM hsub_x) (d+1)) μ₁
   have h2:=_lCF (_bp F2
     (_sCM _iSR)
     (_sCM hsub_x) (d+1)) μ₂
   have hsub0:_cp F2 (_sCM hsub_x) (d+1)
       (_cp F2 (_sCM _iSL) (d+1) μ₁ -
         _cp F2 (_sCM _iSR) (d+1) μ₂)=0 :=
     (map_sub _ _ _).trans ((congrArg₂ (· - ·) h1 h2).trans (sub_eq_zero.mpr (hF2_uniq x _ _ (hμ₁ x hx₁) (hμ₂ x hx₂))))
   exact (G.exciseChart F2 j {x} isCompact_singleton hUx (d + 1)).injective
     (hnat.symm.trans ((congrArg (_cp F2 (_sCM hsub_x) (d+1)) hap).trans
       (hsub0.trans (map_zero _).symm)))
 exact eI.symm.injective (hδ0.trans (map_zero _).symm)
set_option maxHeartbeats 400000 in
theorem _a {n : ℕ} {M : Type} [TopologicalSpace M]
   [T2Space M] [CompactSpace M] [ChartedSpace (_cE n) M]
   (G:GoodCover n M) (hn:0 < n) :
   (∀ (k:Type) [Field k] (i : ℕ),n < i → Subsingleton (SingH k i M)) ∧
   ∃ μ : SingH F2 n M,
     ∀ x:M,
       _cp F2 (Set.empty_subset ({x}ᶜ : Set M)) n
         ((show Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) from
           { f := fun _ => (_ch F2 ∅ _).mkQ
             comm:=fun _ _=>rfl }).mapH n μ) ≠ 0:=by
 rcases Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0) with ⟨d,rfl⟩
 have hBall_comp:∀ j:Fin G.m,IsCompact (G.K j):=G.isCompact_K
 have hBall_conv:∀ j:Fin G.m,Convex ℝ (chartAt (_cE (d+1)) (G.base j) '' G.K j):=fun j=>by
   have heq:chartAt (_cE (d+1)) (G.base j) '' G.K j =
       Metric.closedBall (G.center j) (G.innerRadius j):=by
     ext y;constructor
     · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
       rw [(chartAt (_cE (d+1)) (G.base j)).right_inv
         (G.ball_subset_target j (Metric.closedBall_subset_ball (G.innerRadius_lt j) hz))]
       exact hz
     · intro hy
       exact ⟨(chartAt (_cE (d+1)) (G.base j)).symm y,⟨y,hy,rfl⟩,
         (chartAt (_cE (d+1)) (G.base j)).right_inv
           (G.ball_subset_target j (Metric.closedBall_subset_ball (G.innerRadius_lt j) hy))⟩
   rw [heq];exact convex_closedBall _ _
 have hBall_ne:∀ j:Fin G.m,(G.K j).Nonempty:=fun j =>
   ⟨(chartAt (_cE (d+1)) (G.base j)).symm (G.center j),G.center j,
     Metric.mem_closedBall_self (G.innerRadius_pos j).le,rfl⟩
 have hloc_F2 : ∀ x : M, Nonempty (RelH F2 (d + 1) M {x}ᶜ ≃ₗ[F2] F2) := fun x => by
   obtain ⟨j,hj⟩:=G.cover_closed x
   have hxc : IsCompact ({x} : Set M) := isCompact_singleton
   have hxU : ({x} : Set M) ⊆ G.U j := _sSM (G.K_subset_U j hj)
   have e := (G.exciseChart F2 j {x} hxc hxU (d + 1)).symm
   rw [Set.image_singleton] at e
   have e2 := (_aS F2 d {chartAt (_cE (d + 1)) (G.base j) x}
     isCompact_singleton (convex_singleton _) ⟨_,rfl⟩).2
   exact ⟨e.trans e2.some⟩
 have hF2_uniq : ∀ (x : M) (a b : RelH F2 (d + 1) M {x}ᶜ), a ≠ 0 → b ≠ 0 → a = b := by
   intro x a b ha hb
   let e:=(hloc_F2 x).some
   apply e.injective
   have ha1:e a ≠ 0:=fun h=>ha (e.injective (h.trans e.map_zero.symm))
   have hb1:e b ≠ 0:=fun h=>hb (e.injective (h.trans e.map_zero.symm))
   have hZ2:∀ u:F2,u ≠ 0 → u=1:=by decide
   rw [hZ2 (e a) ha1,hZ2 (e b) hb1]
 have hInter_list_spec:∀ (j:Fin G.m) (S:Finset (Fin G.m)),
     let φ := chartAt (_cE (d+1)) (G.base j)
     let KS:Set M := ⋃ i ∈ S,G.K i
     let L:List (Set (_cE (d+1))):=S.toList.map fun i => φ '' (G.K j ∩ G.K i)
     (∀ C ∈ L,IsCompact C ∧ Convex ℝ C) ∧ (⋃ C ∈ L,C) = φ '' (G.K j ∩ KS):=by
   intro j S φ KS L
   refine ⟨?_,?_⟩
   · intro C hC
     rcases List.mem_map.mp hC with ⟨i,_,rfl⟩
     have hcomp_ji:IsCompact (G.K j ∩ G.K i):=(G.isCompact_K j).inter_right (G.isCompact_K i).isClosed
     have hsub_ji:G.K j ∩ G.K i ⊆ G.U j:=le_trans _iSL (G.K_subset_U j)
     refine ⟨hcomp_ji.image_of_continuousOn (φ.continuousOn.mono (le_trans hsub_ji (G.U_subset_source j))),?_⟩
     by_cases hne:(G.K j ∩ G.K i).Nonempty
     · have heq : φ '' (G.K j ∩ G.K i) =
           (φ '' (G.U j ∩ G.U i)) ∩
           Metric.closedBall (G.center j) (G.innerRadius j) ∩
           (G.aff_transition j i).choose ⁻¹' Metric.closedBall (G.center i) (G.innerRadius i):=by
         ext y;constructor
         · rintro ⟨x,⟨hxj,hxi⟩,rfl⟩
           have hxUj:=G.K_subset_U j hxj;have hxUi:=G.K_subset_U i hxi
           have ha:=(G.aff_transition j i).choose_spec x ⟨hxUj,hxUi⟩
           refine ⟨⟨⟨x,⟨hxUj,hxUi⟩,rfl⟩,?_⟩,?_⟩
           · rcases hxj with ⟨z,hz,hzx⟩
             rw [← hzx,φ.right_inv (G.ball_subset_target j (Metric.closedBall_subset_ball (G.innerRadius_lt j) hz))]
             exact hz
           · apply Set.mem_preimage.mpr
             rw [← ha];rcases hxi with ⟨z,hz,hzx⟩
             rw [← hzx,(chartAt (_cE (d+1)) (G.base i)).right_inv
               (G.ball_subset_target i (Metric.closedBall_subset_ball (G.innerRadius_lt i) hz))]
             exact hz
         · rintro ⟨⟨⟨x,⟨hxUj,hxUi⟩,rfl⟩,hyj⟩,hyi⟩
           refine ⟨x,⟨⟨φ x,hyj,φ.left_inv (G.U_subset_source j hxUj)⟩,?_⟩,rfl⟩
           have ha:=(G.aff_transition j i).choose_spec x ⟨hxUj,hxUi⟩
           exact ⟨chartAt (_cE (d+1)) (G.base i) x,by rw [ha];exact hyi,
             (chartAt (_cE (d+1)) (G.base i)).left_inv (G.U_subset_source i hxUi)⟩
       rw [heq]
       have hconv_U:Convex ℝ (φ '' (G.U j ∩ G.U i)):=by
         have hbi : (G.U j ∩ G.U i) = ⋂ l ∈ ({j, i} : Finset (Fin G.m)), G.U l := by ext x; simp
         rw [hbi]; exact (G.chart_image_inter_U_convex_open {j, i} j (by simp)).2.1
       exact (hconv_U.inter (convex_closedBall _ _)).inter
         ((convex_closedBall _ _).affine_preimage (G.aff_transition j i).choose.toAffineMap)
     · rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.image_empty];exact convex_empty
   · ext y;simp only [L,KS,Set.mem_iUnion,Set.mem_image,Set.mem_inter_iff,List.mem_map,Finset.mem_toList]
     constructor
     · rintro ⟨_,⟨i,hi,rfl⟩,x,⟨hxj,hxi⟩,rfl⟩;exact ⟨x,⟨hxj,i,hi,hxi⟩,rfl⟩
     · rintro ⟨x,⟨hxj,i,hi,hxi⟩,rfl⟩;exact ⟨φ '' (G.K j ∩ G.K i),⟨i,hi,rfl⟩,x,⟨hxj,hxi⟩,rfl⟩
 have hInd:∀ (k:Type) [Field k] (S:Finset (Fin G.m)),
     let KS:Set M := ⋃ j ∈ S,G.K j
     (∀ i : ℕ,(d+1) < i → Subsingleton (RelH k i M KSᶜ)) ∧
     (∀ α : RelH k (d+1) M KSᶜ,
       (∀ x (hx:x ∈ KS),
         _cp k (_sCM (_sSM hx)) (d+1) α = 0) →
       α = 0):=by
   intro k _ S
   classical
   induction S using Finset.induction_on with
   | empty =>
     have hS:(⋃ j ∈ (∅ : Finset (Fin G.m)),G.K j)ᶜ = Set.univ:=by simp
     have hsub:∀ i,Subsingleton (RelH k i M Set.univ):=fun i=>by
       refine subsingleton_iff.mpr fun a b => ?_
       induction a using Cpx.H_ind with | h x _=>induction b using Cpx.H_ind with | h y _ =>
       have hx0:x=0:=Quotient.inductionOn' x fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       have hy0:y=0:=Quotient.inductionOn' y fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
     refine ⟨fun i _ => ?_,fun α _ => ?_⟩
     · have:=hsub i;rwa [hS]
     · have:Subsingleton (RelH k (d+1) M (⋃ j ∈ (∅ : Finset (Fin G.m)),G.K j)ᶜ):=by
         rw [hS];exact hsub (d+1)
       exact this.elim α 0
   | @insert j S hj ih =>
     let KS:Set M := ⋃ i ∈ S,G.K i
     let K_ins:Set M := ⋃ i ∈ insert j S,G.K i
     let φ := chartAt (_cE (d+1)) (G.base j)
     have hKins_eq:K_ins=G.K j ∪ KS:=by ext x;simp [K_ins,KS]
     have hKS_comp:IsCompact KS:=S.isCompact_biUnion fun i _=>G.isCompact_K i
     have hInt_comp:IsCompact (G.K j ∩ KS):=(G.isCompact_K j).inter_right hKS_comp.isClosed
     have hInt_sub:G.K j ∩ KS ⊆ G.U j:=le_trans _iSL (G.K_subset_U j)
     let L:List (Set (_cE (d+1))):=S.toList.map fun i => φ '' (G.K j ∩ G.K i)
     obtain ⟨hL_prop,hL_eq⟩:=hInter_list_spec j S
     have ⟨hInt_van,hInt_inj⟩:=_s k d L hL_prop
     have hIntM_van:∀ i,(d+1) < i → Subsingleton (RelH k i M (G.K j ∩ KS)ᶜ):=fun i hi=>by
       have e:=G.exciseChart k j (G.K j ∩ KS) hInt_comp hInt_sub i
       rw [← hL_eq] at e
       haveI:=hInt_van i (by omega)
       exact e.symm.toEquiv.subsingleton_congr.mpr inferInstance
     have hKj_van:∀ i,(d+1) < i → Subsingleton (RelH k i M (G.K j)ᶜ):=fun i hi=>by
       have e:=G.exciseChart k j (G.K j) (G.isCompact_K j) (G.K_subset_U j) i
       haveI:=(_aS k d (φ '' G.K j)
         ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
         (hBall_conv j) ((hBall_ne j).image φ)).1 i (by omega)
       exact e.symm.toEquiv.subsingleton_congr.mpr inferInstance
     have hA_open:IsOpen (G.K j)ᶜ := (G.isCompact_K j).isClosed.isOpen_compl
     have hB_open:IsOpen KSᶜ := hKS_comp.isClosed.isOpen_compl
     have hAB_inter:(G.K j)ᶜ ∩ KSᶜ = K_insᶜ := by rw [hKins_eq,Set.compl_union]
     have hAB_union:(G.K j)ᶜ ∪ KSᶜ = (G.K j ∩ KS)ᶜ := by rw [Set.compl_inter]
     constructor
     · intro i hi
       haveI:=hKj_van i hi;haveI:=ih.1 i hi
       haveI:Subsingleton (RelH k (i+1) M ((G.K j)ᶜ ∪ KSᶜ)):=by
         rw [hAB_union];exact hIntM_van (i+1) (by omega)
       rw [← hAB_inter]
       exact _f (G.K j)ᶜ KSᶜ hA_open hB_open i
     · intro α hα
       have hαK:_cp k (_sCM (fun x hx=>by
           change x ∈ K_ins;rw [hKins_eq];exact Or.inl hx)) (d+1) α = 0:=by
         rcases hBall_ne j with ⟨x,hx⟩
         let e:=G.exciseChart k j (G.K j) (G.isCompact_K j) (G.K_subset_U j) (d+1)
         have hbij:=_t k d isCompact_singleton (convex_singleton (φ x))
           ⟨φ x,rfl⟩
           ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
           (hBall_conv j) (_sSM ⟨x,hx,rfl⟩)
         set αK := _cp k (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left)) (d + 1) α
         apply e.symm.injective;rw [map_zero];apply hbij.1;rw [map_zero]
         have hnat:=G.exciseChart_natural k j isCompact_singleton (G.isCompact_K j)
           (_sSM (G.K_subset_U j hx)) (G.K_subset_U j)
           (_sSM hx) (d+1) (e.symm αK)
         rw [e.apply_symm_apply] at hnat
         have h1:_cp k (_sCM (_sSM hx)) (d+1) αK=0:=by
           have:=_lCF (_bp k
             (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left))
             (_sCM (_sSM hx)) (d+1)) α
           exact this.trans (hα x (by change x ∈ K_ins; rw [hKins_eq]; exact Or.inl hx))
         have hex:_cp k (_sCM (Set.image_mono (_sSM hx))) (d+1) (e.symm αK)=0:=by
           apply (G.exciseChart k j {x} isCompact_singleton (_sSM (G.K_subset_U j hx)) (d + 1)).injective
           rw [map_zero,← hnat,h1]
         have heq_img:∀ (s t:Set (_cE (d+1))) (hst:s=t) (hs:s ⊆ φ '' G.K j) (ht:t ⊆ φ '' G.K j),
             _cp k (_sCM hs) (d+1) (e.symm αK)=0 →
             _cp k (_sCM ht) (d+1) (e.symm αK)=0:=by
           rintro s _ rfl _ _ h;exact h
         exact heq_img (φ '' {x}) {φ x} Set.image_singleton
           (Set.image_mono (_sSM hx))
           (_sSM (⟨x,hx,rfl⟩ : φ x ∈ φ '' G.K j)) hex
       have hαS : _cp k (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right)) (d + 1) α = 0 :=
         ih.2 _ fun x hx=>by
           have:=_lCF (_bp k
             (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right))
             (_sCM (_sSM hx)) (d+1)) α
           exact this.trans (hα x (by change x ∈ K_ins; rw [hKins_eq]; exact Or.inr hx))
       let Srel:=_b1 k (G.K j)ᶜ KSᶜ
       haveI hInt_top:Subsingleton ((_aX k (G.K j)ᶜ KSᶜ).H ((d+1)+1)):=by
         have hq:=_D k (G.K j)ᶜ KSᶜ hA_open hB_open ((d+1)+1)
         haveI:Subsingleton (RelH k ((d+1)+1) M ((G.K j)ᶜ ∪ KSᶜ)):=by
           rw [hAB_union];exact hIntM_van ((d+1)+1) (by omega)
         exact (LinearEquiv.ofBijective _ hq).toEquiv.subsingleton_congr.mpr inferInstance
       let α':RelH k (d+1) M ((G.K j)ᶜ ∩ KSᶜ):=_cp k (by rw [hAB_inter]) (d+1) α
       have hker:Srel.i.mapH (d+1) α'=0:=by
         induction α using Cpx.H_ind with | h x hx =>
         have h1:=hαK;dsimp only [_cp] at h1;rw [Cpx.Hom.mapH_mkH] at h1
         have h2:=hαS;dsimp only [_cp] at h2;rw [Cpx.Hom.mapH_mkH] at h2
         rw [Cpx.mkH_eq_zero_iff] at h1 h2
         rcases h1 with ⟨w1,hw1⟩;rcases h2 with ⟨w2,hw2⟩
         dsimp only [α',_cp]
         rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff]
         exact ⟨(w1,w2),Prod.ext
           (hw1.trans (Quotient.inductionOn' x fun _=>rfl))
           (hw2.trans (Quotient.inductionOn' x fun _=>rfl))⟩
       have hker' : α' ∈ LinearMap.range (Srel.delta (d+1)):=by rw [Srel.exact_A (d+1)];exact hker
       rcases hker' with ⟨c,hc⟩
       rw [Subsingleton.elim c 0,map_zero] at hc
       have hback:=LinearMap.congr_fun (_bp k (by rw [hAB_inter]:K_insᶜ ⊆ (G.K j)ᶜ ∩ KSᶜ)
         (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1)) α
       have hid:_cp k (le_rfl:K_insᶜ ⊆ K_insᶜ) (d+1)=LinearMap.id:=by
         apply LinearMap.ext;intro z;induction z using Cpx.H_ind with | h y hy =>
         change (RelCpx k M K_insᶜ).mkH (d+1)
           (Submodule.mapQ (_ch k K_insᶜ (d+1)) (_ch k K_insᶜ (d+1)) LinearMap.id le_rfl y) _ =
           (RelCpx k M K_insᶜ).mkH (d+1) y hy
         congr 1;refine Quotient.inductionOn' y fun c => ?_
         exact (Submodule.mapQ_apply (_ch k K_insᶜ (d+1)) (_ch k K_insᶜ (d+1)) LinearMap.id _).trans rfl
       rw [hid,LinearMap.id_apply] at hback
       rw [← hback];exact (congrArg _ hc.symm).trans (map_zero _)
 have hExist:∀ S:Finset (Fin G.m),
     let KS:Set M := ⋃ j ∈ S,G.K j
     ∃ μ : RelH F2 (d+1) M KSᶜ,
       ∀ x (hx:x ∈ KS),
         _cp F2 (_sCM (_sSM hx)) (d+1) μ ≠ 0:=by
   intro S
   classical
   induction S using Finset.induction_on with
   | empty=>exact ⟨0,fun x hx=>by simp at hx⟩
   | @insert j S hj ih =>
     rcases ih with ⟨μS,hμS⟩
     let e_j:=G.exciseChart F2 j (G.K j) (G.isCompact_K j) (G.K_subset_U j) (d+1)
     let φ := chartAt (_cE (d+1)) (G.base j)
     let e_j2:=(_aS F2 d (φ '' G.K j)
       ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
       (hBall_conv j) ((hBall_ne j).image φ)).2.some
     let μj:RelH F2 (d+1) M (G.K j)ᶜ := e_j (e_j2.symm 1)
     have hμj:∀ x (hx:x ∈ G.K j),
         _cp F2 (_sCM (_sSM hx)) (d+1) μj ≠ 0:=by
       intro x hx
       have hnat:=G.exciseChart_natural F2 j isCompact_singleton (G.isCompact_K j)
         (_sSM (G.K_subset_U j hx)) (G.K_subset_U j)
         (_sSM hx) (d+1) (e_j2.symm 1)
       dsimp only [μj,e_j]
       rw [hnat]
       intro h0
       have h1 := (G.exciseChart F2 j {x} isCompact_singleton (_sSM (G.K_subset_U j hx)) (d + 1)).injective (h0.trans (map_zero _).symm)
       have hbij:=_t F2 d isCompact_singleton (convex_singleton (φ x))
         ⟨φ x,rfl⟩
         ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
         (hBall_conv j) (_sSM ⟨x,hx,rfl⟩)
       have heq_img:∀ (s t:Set (_cE (d+1))) (hst:s=t) (hs:s ⊆ φ '' G.K j) (ht:t ⊆ φ '' G.K j),
           _cp F2 (_sCM hs) (d+1) (e_j2.symm 1)=0 →
           _cp F2 (_sCM ht) (d+1) (e_j2.symm 1)=0:=by
         rintro s _ rfl _ _ h;exact h
       have h1s := heq_img (φ '' {x}) {φ x} Set.image_singleton
         (Set.image_mono (_sSM hx))
         (_sSM (⟨x,hx,rfl⟩ : φ x ∈ φ '' G.K j)) h1
       have h2:=hbij.1 (h1s.trans (map_zero _).symm)
       have h3:=e_j2.symm.injective (h2.trans (map_zero _).symm)
       exact one_ne_zero h3
     let KS:Set M := ⋃ i ∈ S,G.K i
     let K_ins:Set M := ⋃ i ∈ insert j S,G.K i
     have hKins_eq:K_ins=G.K j ∪ KS:=by ext x;simp [K_ins,KS]
     have hKS_comp:IsCompact KS:=S.isCompact_biUnion fun i _=>G.isCompact_K i
     have hInt_comp:IsCompact (G.K j ∩ KS):=(G.isCompact_K j).inter_right hKS_comp.isClosed
     have hInt_sub:G.K j ∩ KS ⊆ G.U j:=le_trans _iSL (G.K_subset_U j)
     have hA_open:IsOpen (G.K j)ᶜ := (G.isCompact_K j).isClosed.isOpen_compl
     have hB_open:IsOpen KSᶜ := hKS_comp.isClosed.isOpen_compl
     have hAB_inter:(G.K j)ᶜ ∩ KSᶜ = K_insᶜ := by rw [hKins_eq,Set.compl_union]
     have hAB_union:(G.K j)ᶜ ∪ KSᶜ = (G.K j ∩ KS)ᶜ := by rw [Set.compl_inter]
     let L:List (Set (_cE (d+1))):=S.toList.map fun i => φ '' (G.K j ∩ G.K i)
     obtain ⟨hL_prop,hL_eq⟩:=hInter_list_spec j S
     have hdiff_zero :
         _cp F2 (_sCM _iSL) (d+1) μj -
         _cp F2 (_sCM _iSR) (d+1) μS=0 :=
       _ay G j (G.K_subset_U j) hInt_comp hL_prop hL_eq hF2_uniq μj μS hμj hμS
     let Srel:=_b1 F2 (G.K j)ᶜ KSᶜ
     rcases _bV μj with ⟨xj,hxj,hμj_eq⟩
     rcases _bV μS with ⟨xS,hxS,hμS_eq⟩
     let b:(_b0 F2 (G.K j)ᶜ KSᶜ).H (d+1) :=
       (_b0 F2 (G.K j)ᶜ KSᶜ).mkH (d+1) (xj,xS) (Prod.ext hxj hxS)
     have hb_ker:Srel.p.mapH (d+1) b=0:=by
       have hq:=_D F2 (G.K j)ᶜ KSᶜ hA_open hB_open (d+1)
       apply (LinearEquiv.ofBijective _ hq).injective
       rw [map_zero]
       have heq_p:(_aY F2 (G.K j)ᶜ KSᶜ).mapH (d+1) (Srel.p.mapH (d+1) b) =
           _cp F2 (by rw [hAB_union];exact Set.compl_subset_compl.mpr Set.inter_subset_left) (d+1)
             ((RelCpx F2 M (G.K j)ᶜ).mkH (d+1) xj hxj) -
           _cp F2 (by rw [hAB_union];exact Set.compl_subset_compl.mpr Set.inter_subset_right) (d+1)
             ((RelCpx F2 M KSᶜ).mkH (d+1) xS hxS):=by
         have hp_eq:Srel.p.mapH (d+1) b=(_aX F2 (G.K j)ᶜ KSᶜ).mkH (d+1) (Srel.p.f (d+1) (xj,xS)) (Srel.p.map_Z (d+1) (Prod.ext hxj hxS)) :=
           Cpx.Hom.mapH_mkH Srel.p (d+1) (xj,xS) (Prod.ext hxj hxS)
         rw [hp_eq,Cpx.Hom.mapH_mkH,_cp,_cp,Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,← Cpx.mkH_sub]
         congr 1
         refine Quotient.inductionOn' xj fun cj=>Quotient.inductionOn' xS fun cS => ?_
         exact (sub_eq_add_neg
           (Submodule.Quotient.mk cj:(Sing (d+1) M →₀ F2) ⧸ _ch F2 ((G.K j)ᶜ ∪ KSᶜ) (d+1))
           (Submodule.Quotient.mk cS)).symm
       change (_aY F2 (G.K j)ᶜ KSᶜ).mapH (d+1) (Srel.p.mapH (d+1) b)=0
       rw [heq_p,← hμj_eq,← hμS_eq]
       have hmap:=congrArg (_cp F2 (by rw [hAB_union]:(G.K j ∩ KS)ᶜ ⊆ (G.K j)ᶜ ∪ KSᶜ) (d+1)) hdiff_zero
       rw [map_zero,map_sub] at hmap
       have hl1:=_lCF (_bp F2
         (_sCM _iSL)
         (by rw [hAB_union]:(G.K j ∩ KS)ᶜ ⊆ (G.K j)ᶜ ∪ KSᶜ) (d+1)) μj
       have hl2:=_lCF (_bp F2
         (_sCM _iSR)
         (by rw [hAB_union]:(G.K j ∩ KS)ᶜ ⊆ (G.K j)ᶜ ∪ KSᶜ) (d+1)) μS
       rw [LinearMap.comp_apply] at hl1 hl2
       exact (congrArg₂ (· - ·) hl1.symm hl2.symm).trans hmap
     have hb':b ∈ LinearMap.range (Srel.i.mapH (d+1)):=by rw [Srel.exact_B (d+1)];exact hb_ker
     rcases hb' with ⟨μ',hμ'⟩
     refine ⟨_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ',fun x hx => ?_⟩
     have hx_u:x ∈ G.K j ∪ KS:=hKins_eq ▸ hx
     rcases hx_u with hxj' | hxS'
     · have hproj : _cp F2 (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left)) (d + 1)
           (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ') = μj:=by
         have hc:=_lCF (_bp F2
           (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ)
           (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left)) (d + 1)) μ'
         rw [LinearMap.comp_apply] at hc;rw [hc,hμj_eq]
         rcases (show ∃ y hy,μ'=(RelCpx F2 M ((G.K j)ᶜ ∩ KSᶜ)).mkH (d+1) y hy from
           Quotient.inductionOn' μ' fun ⟨y,hy⟩=>⟨y,hy,rfl⟩) with ⟨y,hy,hμ'_eq⟩
         rw [hμ'_eq] at hμ' ⊢
         rw [Cpx.Hom.mapH_mkH] at hμ'
         have hpair:=(Cpx.mkH_eq_mkH_iff (_b0 F2 (G.K j)ᶜ KSᶜ) (d+1)
           (Srel.i.f (d+1) y) (xj,xS) (Srel.i.map_Z (d+1) hy) (Prod.ext hxj hxS)).mp hμ'
         rw [_cp,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff]
         rcases hpair with ⟨w,hw⟩;exact ⟨w.1,congrArg Prod.fst hw⟩
       have hcomp:=_lCF (_bp F2
         (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left))
         (_sCM (_sSM hxj')) (d+1))
         (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ')
       rw [LinearMap.comp_apply] at hcomp
       rw [← hcomp,hproj];exact hμj x hxj'
     · have hproj : _cp F2 (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right)) (d + 1)
           (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ') = μS:=by
         have hc:=_lCF (_bp F2
           (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ)
           (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right)) (d + 1)) μ'
         rw [LinearMap.comp_apply] at hc;rw [hc,hμS_eq]
         rcases (show ∃ y hy,μ'=(RelCpx F2 M ((G.K j)ᶜ ∩ KSᶜ)).mkH (d+1) y hy from
           Quotient.inductionOn' μ' fun ⟨y,hy⟩=>⟨y,hy,rfl⟩) with ⟨y,hy,hμ'_eq⟩
         rw [hμ'_eq] at hμ' ⊢
         rw [Cpx.Hom.mapH_mkH] at hμ'
         have hpair:=(Cpx.mkH_eq_mkH_iff (_b0 F2 (G.K j)ᶜ KSᶜ) (d+1)
           (Srel.i.f (d+1) y) (xj,xS) (Srel.i.map_Z (d+1) hy) (Prod.ext hxj hxS)).mp hμ'
         rw [_cp,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff]
         rcases hpair with ⟨w,hw⟩;exact ⟨w.2,congrArg Prod.snd hw⟩
       have hcomp:=_lCF (_bp F2
         (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right))
         (_sCM (_sSM hxS')) (d+1))
         (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ')
       rw [LinearMap.comp_apply] at hcomp
       rw [← hcomp,hproj];exact hμS x hxS'
 constructor
 · intro k _ i hi
   have hcov_univ:(⋃ j ∈ (Finset.univ:Finset (Fin G.m)),G.K j)=Set.univ:=by
     ext x;exact ⟨fun _=>trivial,fun _=>let ⟨j,hj⟩:=G.cover_closed x;Set.mem_biUnion (Finset.mem_univ j) hj⟩
   haveI:=(hInd k Finset.univ).1 i hi
   rw [hcov_univ,Set.compl_univ] at this
   have eEmpty:SingH k i M ≃ₗ[k] RelH k i M ∅ := by
     let qHom:Cpx.Hom (SingCpx k M) (RelCpx k M ∅) :=
       { f := fun _ => (_ch k ∅ _).mkQ, comm := fun _ _ => rfl }
     exact LinearEquiv.ofBijective (qHom.mapH i)
       (_k qHom (fun _ =>
         ⟨fun a b h=>by
           have:=(Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)
           ext σ;by_contra hne
           have h0:(a - b) σ ≠ 0:=by rw [Finsupp.sub_apply];exact sub_ne_zero.mpr hne
           exact this σ h0 (Set.mem_range_self ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩),
          fun y=>Quotient.inductionOn' y fun c=>⟨c,rfl⟩⟩) i)
   exact eEmpty.toEquiv.subsingleton_congr.mpr this
 · rcases hExist Finset.univ with ⟨μ0,hμ0⟩
   have hcov_univ:(⋃ j ∈ (Finset.univ:Finset (Fin G.m)),G.K j)=Set.univ:=by
     ext x;exact ⟨fun _=>trivial,fun _=>let ⟨j,hj⟩:=G.cover_closed x;Set.mem_biUnion (Finset.mem_univ j) hj⟩
   let qHomF2:Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) :=
     { f := fun _ => (_ch F2 ∅ _).mkQ, comm := fun _ _ => rfl }
   let eEmpty:SingH F2 (d+1) M ≃ₗ[F2] RelH F2 (d+1) M ∅ :=
     LinearEquiv.ofBijective (qHomF2.mapH (d+1))
       (_k qHomF2 (fun _ =>
         ⟨fun a b h=>by
           have:=(Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)
           ext σ;by_contra hne
           have h0:(a - b) σ ≠ 0:=by rw [Finsupp.sub_apply];exact sub_ne_zero.mpr hne
           exact this σ h0 (Set.mem_range_self ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩),
          fun y=>Quotient.inductionOn' y fun c=>⟨c,rfl⟩⟩) (d+1))
   let μ':RelH F2 (d+1) M ∅ := _cp F2 (by rw [hcov_univ,Set.compl_univ]) (d+1) μ0
   refine ⟨eEmpty.symm μ',fun x => ?_⟩
   change _cp F2 (Set.empty_subset ({x}ᶜ : Set M)) (d + 1) (eEmpty (eEmpty.symm μ')) ≠ 0
   rw [eEmpty.apply_symm_apply]
   have hcomp:=_lCF (_bp F2
     (by rw [hcov_univ,Set.compl_univ]:(⋃ j ∈ (Finset.univ:Finset (Fin G.m)),G.K j)ᶜ ⊆ ∅)
     (Set.empty_subset ({x}ᶜ : Set M)) (d + 1)) μ0
   exact (hcomp.symm ▸ hμ0 x (by rw [hcov_univ];trivial))
theorem _bN {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [CompactSpace M] [ChartedSpace (_cE n) M] (G:GoodCover n M) (hn:0 < n) :
   _cm ℚ (n+1) M=_cm F2 (n+1) M:=by
 let N:=max (G.m+1) (n+1)
 have hcov:(⋃ i ∈ (Finset.univ:Finset (Fin G.m)),G.U i)=Set.univ:=by
   ext x;simp [G.cover_U x]
 have hgood:=fun (k:Type) [Field k] =>
   _u k (Finset.univ:Finset (Fin G.m)) G.U
     (fun i _=>G.isOpen_U i)
     (fun S _ hSne hne=>G.inter_U_contractible S hSne hne)
 have hvan:=(_a G hn).1
 have hhomeo:(⋃ i ∈ (Finset.univ:Finset (Fin G.m)),G.U i:Set M) ≃ₜ M :=
   { toFun := fun x => x.1
     invFun:=fun x=>⟨x,by rw [hcov];trivial⟩
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
     continuous_toFun:=continuous_subtype_val
     continuous_invFun:=continuous_id.subtype_mk (fun x=>by rw [hcov];trivial) }
 have hsum_eq:∀ (k:Type) [Field k],
     _cm k (n+1) M=_bl (Finset.univ:Finset (Fin G.m)) G.U:=by
   intro k _
   have h1:_cm k N M=_bl (Finset.univ:Finset (Fin G.m)) G.U:=by
     have hcard:(Finset.univ:Finset (Fin G.m)).card=G.m:=by simp
     have h2:=(hgood k).2.2 N (by rw [hcard];exact lt_of_lt_of_le (Nat.lt_succ_self G.m) (le_max_left _ _))
     rw [← h2];dsimp [_cm]
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [LinearEquiv.finrank_eq (SingH.ofHomotopyEquiv k i hhomeo.toHomotopyEquiv)]
   rw [← h1];dsimp [_cm]
   refine Finset.sum_subset (Finset.range_mono (le_max_right (G.m+1) (n+1))) fun i _ hi => ?_
   have hgt:n < i:=by simp only [Finset.mem_range,not_lt] at hi;omega
   haveI:=hvan k i hgt
   simp [Module.finrank_zero_of_subsingleton]
 rw [hsum_eq ℚ,hsum_eq F2]
end EulerAndVanishing
section PoincareDuality
abbrev _cv (C:Cpx F2) (p : ℕ):Type:=C.obj p →ₗ[F2] F2
def _cP (C:Cpx F2) (p : ℕ):_cv C p →ₗ[F2] _cv C (p+1) :=
 { toFun := fun α => α.comp (C.d p)
   map_add':=fun _ _=>by ext _;rfl
   map_smul':=fun _ _=>by ext _;rfl }
lemma _bM (C:Cpx F2) (p : ℕ) (α : _cv C p) :
   _cP C (p+1) (_cP C p α)=0:=by
 ext x;change α ((C.d p).comp (C.d (p+1)) x)=0
 rw [LinearMap.congr_fun (C.dd p) x];simp
def _cO (C:Cpx F2) (p : ℕ):Submodule F2 (_cv C p) :=
 LinearMap.ker (_cP C p)
def _cN (C:Cpx F2):∀ p,Submodule F2 (_cv C p)
 | 0 => ⊥
 | k+1=>LinearMap.range (_cP C k)
def _cl (C:Cpx F2) (p : ℕ):Submodule F2 (_cO C p) where
 carrier := {α | α.1 ∈ _cN C p}
 add_mem' ha hb:=(_cN C p).add_mem ha hb
 zero_mem':=(_cN C p).zero_mem
 smul_mem' r _ ha:=(_cN C p).smul_mem r ha
abbrev coHF2 (C:Cpx F2) (p : ℕ):Type :=
 (_cO C p) ⧸ (_cl C p)
def coHF2.mk (C:Cpx F2) (p : ℕ) (α : _cv C p) (hα : α ∈ _cO C p):coHF2 C p :=
 Submodule.Quotient.mk ⟨α,hα⟩
def coHF2.pull {C D : Cpx F2} (f : Cpx.Hom C D) (p : ℕ) : coHF2 D p →ₗ[F2] coHF2 C p :=
 Submodule.liftQ _
   { toFun := fun α => coHF2.mk C p (α.1.comp (f.f p)) (by
       apply LinearMap.ext;intro x
       change α.1 (f.f p (C.d p x))=0
       rw [f.comm p x];exact LinearMap.congr_fun α.2 (f.f (p+1) x))
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
   (by
     rintro ⟨α,hα⟩ hα'
     change (Submodule.Quotient.mk _:coHF2 C p)=0
     rw [Submodule.Quotient.mk_eq_zero]
     change α.comp (f.f p) ∈ _cN C p
     cases p with
     | zero =>
       change α ∈ (⊥ : Submodule F2 _) at hα';rw [Submodule.mem_bot] at hα'
       rw [hα',LinearMap.zero_comp];exact Submodule.zero_mem _
     | succ k =>
       rcases hα' with ⟨β,rfl⟩
       refine ⟨β.comp (f.f k),?_⟩
       apply LinearMap.ext;intro x
       change β (f.f k (C.d k x)) = β (D.d k (f.f (k+1) x))
       rw [f.comm k x])
noncomputable def _aE (C:Cpx F2) (p : ℕ) :
   coHF2 C p ≃ₗ[F2] Module.Dual F2 (C.H p):=by
 let eval:_cO C p →ₗ[F2] (C.H p →ₗ[F2] F2) :=
   { toFun := fun α => Submodule.liftQ _ (α.1.comp (C.Z p).subtype) (by
       rintro ⟨x,_⟩ ⟨y,rfl⟩
       change α.1 (C.d p y)=0
       exact _lCF α.2 y)
     map_add':=fun _ _=>LinearMap.ext fun c=>Quotient.inductionOn' c fun _=>rfl
     map_smul':=fun _ _=>LinearMap.ext fun c=>Quotient.inductionOn' c fun _=>rfl }
 let evalQ:coHF2 C p →ₗ[F2] (C.H p →ₗ[F2] F2) :=
   Submodule.liftQ _ eval (by
     rintro ⟨α,hα⟩ hα'
     apply LinearMap.ext;intro c;refine Quotient.inductionOn' c fun ⟨x,hx⟩ => ?_
     cases p with
     | zero =>
       change α ∈ (⊥ : Submodule F2 _) at hα';rw [Submodule.mem_bot] at hα'
       simp [eval,hα'];rfl
     | succ k =>
       rcases hα' with ⟨β,rfl⟩
       change β (C.d k x)=0;rw [hx,map_zero])
 have hbij:Function.Bijective evalQ:=by
   constructor
   · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
     refine Quotient.inductionOn' c (fun ⟨α,hα⟩ hc => ?_) hc
     rw [LinearMap.mem_ker] at hc
     change (Submodule.Quotient.mk (⟨α,hα⟩:_cO C p):coHF2 C p)=0
     rw [Submodule.Quotient.mk_eq_zero]
     have hvan:∀ x ∈ C.Z p,α x=0:=fun x hx =>
       _lCF hc (Submodule.Quotient.mk ⟨x,hx⟩)
     cases p with
     | zero=>apply LinearMap.ext;intro x;exact hvan x trivial
     | succ k =>
       have hker:LinearMap.ker (C.d k) ≤ LinearMap.ker α := fun x hx=>hvan x hx
       let φ : LinearMap.range (C.d k) →ₗ[F2] F2 :=
         (Submodule.liftQ _ α hker).comp (LinearMap.quotKerEquivRange (C.d k)).symm.toLinearMap
       obtain ⟨β,hβ⟩:=LinearMap.exists_extend φ
       refine ⟨β,LinearMap.ext fun x => ?_⟩
       have hdx : β (C.d k x) = φ ⟨C.d k x,⟨x,rfl⟩⟩:=_lCF hβ ⟨C.d k x,⟨x,rfl⟩⟩
       change β (C.d k x) = α x
       rw [hdx]
       change (Submodule.liftQ _ α hker)
         ((LinearMap.quotKerEquivRange (C.d k)).symm ⟨C.d k x,⟨x,rfl⟩⟩) = α x
       have heq:(LinearMap.quotKerEquivRange (C.d k)).symm ⟨C.d k x,⟨x,rfl⟩⟩ =
           Submodule.Quotient.mk x:=by
         apply (LinearMap.quotKerEquivRange (C.d k)).injective
         rw [LinearEquiv.apply_symm_apply];rfl
       rw [heq];rfl
   · intro φ
     obtain ⟨α,hα⟩:=LinearMap.exists_extend (φ.comp ((C.B p).comap (C.Z p).subtype).mkQ)
     have hαZ : α ∈ _cO C p:=LinearMap.ext fun y=>by
       have hmem:C.d p y ∈ C.Z p:=by
         cases p with | zero=>trivial | succ k=>exact _lCF (C.dd k) y
       have h1 : α (C.d p y) = φ (C.mkH p (C.d p y) hmem) :=
         _lCF hα ⟨C.d p y,hmem⟩
       change α (C.d p y)=0
       rw [h1,(C.mkH_eq_zero_iff p (C.d p y) hmem).mpr ⟨y,rfl⟩,map_zero]
     exact ⟨Submodule.Quotient.mk (⟨α,hαZ⟩:_cO C p),
       LinearMap.ext fun c=>Quotient.inductionOn' c fun ⟨x,hx⟩=>_lCF hα ⟨x,hx⟩⟩
 exact LinearEquiv.ofBijective evalQ hbij
abbrev _cG (M:Type) [TopologicalSpace M] (A:Set M) (q : ℕ):Type :=
 coHF2 (RelCpx F2 M A) q
noncomputable def _bZ {M : Type} [TopologicalSpace M] {A B : Set M} (hAB : A ⊆ B) (q : ℕ) :
   _cG M B q →ₗ[F2] _cG M A q :=
 coHF2.pull
   { f := fun p => Submodule.mapQ (_ch F2 A p) (_ch F2 B p) LinearMap.id
       (fun _ hc σ hσ => (hc σ hσ).trans hAB)
     comm:=fun p x=>by
       refine Quotient.inductionOn' x fun c => ?_
       exact (Submodule.mapQ_apply _ _ _ _).trans rfl } q
abbrev _cs {M : Type} [TopologicalSpace M] (U : Set M) : Type :=
 {K : Set M // IsCompact K ∧ K ⊆ U}
structure DirSys {M : Type} [TopologicalSpace M] (U : Set M) where
 V:_cs U → Type
 [add:∀ K,AddCommGroup (V K)]
 [mod:∀ K,Module F2 (V K)]
 map : ∀ {K₁ K₂ : _cs U}, K₁.1 ⊆ K₂.1 → V K₁ →ₗ[F2] V K₂
 map_id:∀ (K:_cs U) x,map (Set.Subset.refl K.1) x=x
 map_comp : ∀ {K₁ K₂ K₃ : _cs U} (h12 : K₁.1 ⊆ K₂.1) (h23 : K₂.1 ⊆ K₃.1) x,
   map h23 (map h12 x)=map (le_trans h12 h23) x
instance {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) (K : _cs U) : AddCommGroup (D.V K) := D.add K
instance {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) (K : _cs U) : Module F2 (D.V K) := D.mod K
namespace DirSys
def rel {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   (Σ K:_cs U,D.V K) → (Σ K:_cs U,D.V K) → Prop
 | ⟨K₁,x₁⟩,⟨K₂,x₂⟩ =>
   ∃ (K₃ : _cs U) (h₁ : K₁.1 ⊆ K₃.1) (h₂ : K₂.1 ⊆ K₃.1),
     D.map h₁ x₁ = D.map h₂ x₂
lemma rel_equiv {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   Equivalence D.rel where
 refl:=fun ⟨K,x⟩=>⟨K,le_rfl,le_rfl,rfl⟩
 symm:=fun ⟨K₃,h₁,h₂,heq⟩=>⟨K₃,h₂,h₁,heq.symm⟩
 trans:=by
   rintro ⟨K₁,x₁⟩ ⟨K₂,x₂⟩ ⟨K₃,x₃⟩ ⟨K12,h1,h2a,heq1⟩ ⟨K23,h2b,h3,heq2⟩
   let K:_cs U:=⟨K12.1 ∪ K23.1,K12.2.1.union K23.2.1,Set.union_subset K12.2.2 K23.2.2⟩
   refine ⟨K,le_trans h1 _sUL,le_trans h3 _sUR,?_⟩
   rw [← D.map_comp h1 Set.subset_union_left,heq1,D.map_comp h2a Set.subset_union_left,
       ← D.map_comp h2b _sUR,heq2,D.map_comp h3 _sUR]
def setoid {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   Setoid (Σ K:_cs U,D.V K) :=
 ⟨D.rel,D.rel_equiv⟩
def lim {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) : Type :=
 Quotient D.setoid
def of {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) (K : _cs U) (x : D.V K) : D.lim :=
 Quotient.mk D.setoid ⟨K,x⟩
noncomputable instance {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   Zero D.lim :=
 ⟨D.of ⟨∅,isCompact_empty,Set.empty_subset _⟩ 0⟩
noncomputable def addFun {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   D.lim → D.lim → D.lim :=
 Quotient.lift₂
   (fun ⟨K₁,x₁⟩ ⟨K₂,x₂⟩ =>
     let K:_cs U:=⟨K₁.1 ∪ K₂.1,K₁.2.1.union K₂.2.1,Set.union_subset K₁.2.2 K₂.2.2⟩
     D.of K (D.map _sUL x₁ + D.map _sUR x₂))
   (by
     rintro ⟨K₁,x₁⟩ ⟨K₂,x₂⟩ ⟨L₁,y₁⟩ ⟨L₂,y₂⟩ ⟨M₁,h1,hl1,heq1⟩ ⟨M₂,h2,hl2,heq2⟩
     apply Quotient.sound
     let K:_cs U:=⟨K₁.1 ∪ K₂.1,K₁.2.1.union K₂.2.1,Set.union_subset K₁.2.2 K₂.2.2⟩
     let L:_cs U:=⟨L₁.1 ∪ L₂.1,L₁.2.1.union L₂.2.1,Set.union_subset L₁.2.2 L₂.2.2⟩
     let N:_cs U:=⟨M₁.1 ∪ M₂.1,M₁.2.1.union M₂.2.1,Set.union_subset M₁.2.2 M₂.2.2⟩
     refine ⟨N,Set.union_subset_union h1 h2,Set.union_subset_union hl1 hl2,?_⟩
     simp only [map_add,D.map_comp]
     rw [← D.map_comp h1 Set.subset_union_left,heq1,D.map_comp hl1 Set.subset_union_left,
         ← D.map_comp h2 _sUR,heq2,D.map_comp hl2 _sUR])
noncomputable def negFun {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   D.lim → D.lim :=
 Quotient.lift (fun ⟨K,x⟩=>D.of K (-x))
   (fun ⟨_,_⟩ ⟨_,_⟩ ⟨M',h1,h2,heq⟩=>Quotient.sound ⟨M',h1,h2,by simp [heq]⟩)
noncomputable instance {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   Add D.lim:=⟨D.addFun⟩
noncomputable instance {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   Neg D.lim:=⟨D.negFun⟩
noncomputable instance {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   AddCommGroup D.lim where
 add:=D.addFun
 zero:=D.of ⟨∅,isCompact_empty,Set.empty_subset _⟩ 0
 neg:=D.negFun
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 add_assoc a b c:=by
   refine Quotient.inductionOn₃ a b c fun ⟨K₁,x₁⟩ ⟨K₂,x₂⟩ ⟨K₃,x₃⟩ => ?_
   let K:_cs U:=⟨(K₁.1 ∪ K₂.1) ∪ K₃.1,(K₁.2.1.union K₂.2.1).union K₃.2.1,
     Set.union_subset (Set.union_subset K₁.2.2 K₂.2.2) K₃.2.2⟩
   have h12:K₁.1 ∪ K₂.1 ⊆ K.1:=_sUL
   have h3:K₃.1 ⊆ K.1:=_sUR
   have h1:K₁.1 ⊆ K.1:=le_trans _sUL h12
   have h2:K₂.1 ⊆ K.1:=le_trans _sUR h12
   have h23:K₂.1 ∪ K₃.1 ⊆ K.1:=Set.union_subset h2 h3
   have hR:K₁.1 ∪ (K₂.1 ∪ K₃.1) ⊆ K.1:=Set.union_subset h1 h23
   refine Quotient.sound ⟨K,le_rfl,hR,?_⟩
   rw [D.map_id,map_add,map_add,
       D.map_comp _sUL h12,D.map_comp _sUR h12,
       D.map_comp _sUL hR,D.map_comp _sUR hR,
       map_add,D.map_comp _sUL h23,D.map_comp _sUR h23]
   abel
 zero_add a:=by
   refine Quotient.inductionOn a fun ⟨K,x⟩ => ?_
   refine Quotient.sound ⟨K,Set.union_subset (Set.empty_subset _) le_rfl,le_rfl,?_⟩
   simp only [map_zero,zero_add,D.map_comp,D.map_id]
 add_zero a:=by
   refine Quotient.inductionOn a fun ⟨K,x⟩ => ?_
   refine Quotient.sound ⟨K,Set.union_subset le_rfl (Set.empty_subset _),le_rfl,?_⟩
   simp only [map_zero,add_zero,D.map_comp,D.map_id]
 neg_add_cancel a:=by
   refine Quotient.inductionOn a fun ⟨K,x⟩ => ?_
   refine Quotient.sound ⟨K,Set.union_subset le_rfl le_rfl,Set.empty_subset _,by simp [map_neg]⟩
 add_comm a b:=by
   refine Quotient.inductionOn₂ a b fun ⟨K₁,x₁⟩ ⟨K₂,x₂⟩ => ?_
   let K:_cs U:=⟨K₁.1 ∪ K₂.1,K₁.2.1.union K₂.2.1,Set.union_subset K₁.2.2 K₂.2.2⟩
   refine Quotient.sound ⟨K,le_rfl,Set.union_subset _sUR _sUL,?_⟩
   simp only [map_add,D.map_comp];abel
 nsmul_zero a:=rfl
 nsmul_succ n a:=rfl
 zsmul_zero' a:=rfl
 zsmul_succ' n a:=rfl
 zsmul_neg' n a:=rfl
noncomputable instance {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) :
   Module F2 D.lim where
 smul r:=Quotient.lift (fun ⟨K,x⟩=>D.of K (r • x))
   (fun ⟨_,_⟩ ⟨_,_⟩ ⟨M',h1,h2,heq⟩=>Quotient.sound ⟨M',h1,h2,by simp [map_smul,heq]⟩)
 one_smul a:=Quotient.inductionOn a fun ⟨K,x⟩=>congrArg (D.of K) (one_smul F2 x)
 mul_smul r s a:=Quotient.inductionOn a fun ⟨K,x⟩=>congrArg (D.of K) (mul_smul r s x)
 smul_zero r:=Quotient.sound ⟨⟨∅,isCompact_empty,Set.empty_subset _⟩,le_rfl,le_rfl,by simp⟩
 smul_add r a b:=Quotient.inductionOn₂ a b fun ⟨K₁,x₁⟩ ⟨K₂,x₂⟩ =>
   Quotient.sound ⟨⟨K₁.1 ∪ K₂.1,K₁.2.1.union K₂.2.1,Set.union_subset K₁.2.2 K₂.2.2⟩,
     le_rfl,le_rfl,by simp only [D.map_id,smul_add,map_smul]⟩
 add_smul r s a:=Quotient.inductionOn a fun ⟨K,x⟩ =>
   Quotient.sound ⟨K,le_rfl,Set.union_subset le_rfl le_rfl,by
     simp only [map_add,D.map_comp,D.map_id,add_smul]⟩
 zero_smul a:=Quotient.inductionOn a fun ⟨K,x⟩ =>
   Quotient.sound ⟨K,le_rfl,Set.empty_subset _,by simp⟩
noncomputable def ofL {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U) (K : _cs U) :
   D.V K →ₗ[F2] D.lim where
 toFun:=D.of K
 map_add' x y:=Quotient.sound ⟨K,le_rfl,Set.union_subset le_rfl le_rfl,by
   rw [D.map_id,map_add,D.map_comp,D.map_comp,D.map_id,D.map_id]⟩
 map_smul' _ _:=rfl
lemma of_eq_zero_iff {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U)
   (K:_cs U) (x:D.V K) :
   D.of K x=0 ↔ ∃ (L:_cs U) (h:K.1 ⊆ L.1),D.map h x=0:=by
 let e:_cs U:=⟨∅,isCompact_empty,Set.empty_subset _⟩
 change Quotient.mk D.setoid ⟨K,x⟩=Quotient.mk D.setoid ⟨e,0⟩ ↔ _
 rw [Quotient.eq]
 constructor
 · rintro ⟨L,h1,h2,heq⟩;exact ⟨L,h1,heq.trans (map_zero _)⟩
 · rintro ⟨L,h1,hx⟩;exact ⟨L,h1,Set.empty_subset _,hx.trans (map_zero _).symm⟩
lemma of_map {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U)
   {K₁ K₂ : _cs U} (h : K₁.1 ⊆ K₂.1) (x : D.V K₁) :
   D.of K₂ (D.map h x)=D.of K₁ x :=
 Quotient.sound ⟨K₂,le_rfl,h,by rw [D.map_id]⟩
noncomputable def lift {M : Type} [TopologicalSpace M] {U : Set M} (D : DirSys U)
   {W : Type} [AddCommGroup W] [Module F2 W]
   (g:∀ K:_cs U,D.V K →ₗ[F2] W)
   (hcomm : ∀ {K₁ K₂} (h : K₁.1 ⊆ K₂.1) x, g K₂ (D.map h x) = g K₁ x) :
   D.lim →ₗ[F2] W where
 toFun:=Quotient.lift (fun ⟨K,x⟩=>g K x)
   (by
     rintro ⟨K₁,x₁⟩ ⟨K₂,x₂⟩ ⟨K₃,h1,h2,heq⟩
     change g K₁ x₁ = g K₂ x₂
     rw [← hcomm h1 x₁,← hcomm h2 x₂,heq])
 map_add' a b:=Quotient.inductionOn₂ a b fun ⟨K₁,x₁⟩ ⟨K₂,x₂⟩=>by
   change g _ (D.map _sUL x₁ + D.map _sUR x₂)=g K₁ x₁ + g K₂ x₂
   rw [map_add,hcomm,hcomm]
 map_smul' r a:=Quotient.inductionOn a fun ⟨K,x⟩=>by
   change g K (r • x)=r • g K x
   exact map_smul (g K) r x
noncomputable def equivUniv {M : Type} [TopologicalSpace M] [CompactSpace M]
   (D:DirSys (Set.univ:Set M)) :
   D.lim ≃ₗ[F2] D.V ⟨Set.univ,isCompact_univ,le_rfl⟩ :=
 let top:_cs (Set.univ:Set M):=⟨Set.univ,isCompact_univ,le_rfl⟩
 let f:D.lim →ₗ[F2] D.V top :=
   D.lift (fun K=>D.map (Set.subset_univ K.1)) (fun h x=>D.map_comp h (Set.subset_univ _) x)
 LinearEquiv.ofBijective f ⟨by
   rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro a ha
   refine Quotient.inductionOn a (fun ⟨K,x⟩ ha => ?_) ha
   exact (D.of_eq_zero_iff K x).mpr ⟨top,Set.subset_univ K.1,ha⟩,
  fun y=>⟨D.of top y,D.map_id top y⟩⟩
end DirSys
noncomputable def _cQ (M:Type) [TopologicalSpace M] (q : ℕ) (U:Set M):DirSys U where
 V K:=_cG M K.1ᶜ q
 add K:=Submodule.Quotient.addCommGroup (_cl (RelCpx F2 M K.1ᶜ) q)
 mod K:=Submodule.Quotient.module (_cl (RelCpx F2 M K.1ᶜ) q)
 map h:=_bZ (_sCM h) q
 map_id K x:=by
   refine Quotient.inductionOn' x fun ⟨α,hα⟩ => ?_
   exact congrArg (Quotient.mk'' (s₁ := Submodule.quotientRel _))
     (Subtype.ext (LinearMap.ext fun y=>Quotient.inductionOn' y fun _=>rfl))
 map_comp h12 h23 x:=by
   refine Quotient.inductionOn' x fun ⟨α,hα⟩ => ?_
   exact congrArg (Quotient.mk'' (s₁ := Submodule.quotientRel _))
     (Subtype.ext (LinearMap.ext fun y=>Quotient.inductionOn' y fun _=>rfl))
abbrev Hc (M:Type) [TopologicalSpace M] (q : ℕ) (U:Set M):Type :=
 (_cQ M q U).lim
noncomputable def _af (M:Type) [TopologicalSpace M] [CompactSpace M] (q : ℕ) :
   Hc M q Set.univ ≃ₗ[F2] Module.Dual F2 (SingH F2 q M):=by
 let e1:=(_cQ M q Set.univ).equivUniv
 let eTop:_cG M (Set.univ:Set M)ᶜ q ≃ₗ[F2] _cG M ∅ q :=
   (show (Set.univ:Set M)ᶜ = ∅ from Set.compl_univ) ▸ LinearEquiv.refl F2 (_cG M ∅ q)
 have eEmpty:SingH F2 q M ≃ₗ[F2] RelH F2 q M ∅ := by
   let f:Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) :=
     { f := fun _ => (_ch F2 ∅ _).mkQ, comm := fun _ _ => rfl }
   have hbij:∀ p,Function.Bijective (f.f p):=fun p =>
     ⟨fun a b h=>by
       have:=(Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)
       ext σ;by_contra hne
       exact this σ (by rw [Finsupp.sub_apply];exact sub_ne_zero.mpr hne)
         (Set.mem_range_self ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩),
      fun y=>Quotient.inductionOn' y fun c=>⟨c,rfl⟩⟩
   exact LinearEquiv.ofBijective (f.mapH q)
     ⟨fun a b hab=>by
       induction a using Cpx.H_ind with | h x hx=>induction b using Cpx.H_ind with | h y hy =>
       rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH] at hab
       rw [Cpx.mkH_eq_mkH_iff] at hab ⊢
       rcases hab with ⟨w,hw⟩;rcases (hbij (q+1)).2 w with ⟨v,hv⟩
       exact ⟨v,(hbij q).1 (by rw [f.comm q,hv,hw,map_sub])⟩,
      fun c=>by
       induction c using Cpx.H_ind with | h x hx =>
       rcases (hbij q).2 x with ⟨y,hy⟩
       have hyZ:y ∈ (SingCpx F2 M).Z q:=by
         cases q with
         | zero=>trivial
         | succ r=>exact (hbij r).1 (by rw [f.comm r,hy,hx,map_zero])
       exact ⟨(SingCpx F2 M).mkH q y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩⟩
 let eDual:Module.Dual F2 (RelH F2 q M ∅) ≃ₗ[F2] Module.Dual F2 (SingH F2 q M) :=
   { toFun := fun φ => φ.comp eEmpty.toLinearMap
     invFun:=fun ψ => ψ.comp eEmpty.symm.toLinearMap
     left_inv:=fun φ => LinearMap.ext fun x=>by simp
     right_inv:=fun ψ => LinearMap.ext fun x=>by simp
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
 exact e1.trans ((eTop.trans (_aE (RelCpx F2 M ∅) q)).trans eDual)
lemma _y {n : ℕ} {M : Type} [TopologicalSpace M]
   (hodd:Odd n)
   (hfin:∀ k,Module.Finite F2 (SingH F2 k M))
   (hdim:∀ k ≤ n,Module.finrank F2 (SingH F2 k M)=Module.finrank F2 (SingH F2 (n - k) M)) :
   _cm F2 (n+1) M=0:=by
 dsimp [_cm]
 have hrev:(∑ i ∈ Finset.range (n+1),(-1 : ℤ) ^ i * (Module.finrank F2 (SingH F2 i M) : ℤ)) =
     -(∑ i ∈ Finset.range (n+1),(-1 : ℤ) ^ i * (Module.finrank F2 (SingH F2 i M) : ℤ)):=by
   rw [← Finset.sum_neg_distrib]
   have hbij:(∑ i ∈ Finset.range (n+1),(-1 : ℤ) ^ i * (Module.finrank F2 (SingH F2 i M) : ℤ)) =
       ∑ i ∈ Finset.range (n+1),(-1 : ℤ) ^ (n - i) * (Module.finrank F2 (SingH F2 (n - i) M) : ℤ) :=
     Finset.sum_bij (fun i _=>n - i)
       (fun i hi=>Finset.mem_range.mpr (by rw [Finset.mem_range] at hi;omega))
       (fun a ha b hb hab=>by rw [Finset.mem_range] at ha hb;omega)
       (fun b hb=>⟨n - b,Finset.mem_range.mpr (by rw [Finset.mem_range] at hb;omega),
         by rw [Finset.mem_range] at hb;omega⟩)
       (fun i hi=>by
         have hk:n - (n - i)=i:=Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
         exact congrArg (fun m=>(-1 : ℤ) ^ m * (Module.finrank F2 (SingH F2 m M) : ℤ)) hk.symm)
   conv_lhs=>rw [hbij]
   refine Finset.sum_congr rfl fun i hi => ?_
   have hle:i ≤ n:=by rw [Finset.mem_range] at hi;omega
   have hsign:(-1 : ℤ) ^ (n - i) = -((-1 : ℤ) ^ i):=by
     rcases hodd with ⟨m,rfl⟩
     have hsum:(2 * m+1 - i)+i=2 * m+1:=by omega
     have hprod:(-1 : ℤ) ^ (2 * m+1 - i) * (-1 : ℤ) ^ i = -1:=by
       rw [← pow_add,hsum,pow_succ,pow_mul];norm_num
     have hsq:(-1 : ℤ) ^ i * (-1 : ℤ) ^ i=1:=by rw [← mul_pow];norm_num
     calc (-1 : ℤ) ^ (2 * m+1 - i)
         = (-1 : ℤ) ^ (2 * m+1 - i) * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i):=by rw [hsq,mul_one]
       _=((-1 : ℤ) ^ (2 * m+1 - i) * (-1 : ℤ) ^ i) * (-1 : ℤ) ^ i:=by ring
       _ = -((-1 : ℤ) ^ i):=by rw [hprod];ring
   rw [hsign,← hdim i hle];ring
 linarith
noncomputable def _ce {M : Type} [TopologicalSpace M] {a b : ℕ} (h : a = b)
   (σ : Sing a M):Sing b M :=
 σ.comp ⟨stdSimplex.map (finCongr (congrArg (· + 1) h.symm)),stdSimplex.continuous_map _⟩
noncomputable def _bX {M : Type} [TopologicalSpace M] {a b : ℕ} (h : a = b) :
   (Sing a M →₀ F2) →ₗ[F2] (Sing b M →₀ F2) :=
 Finsupp.lmapDomain F2 F2 (_ce h)
lemma _bo {M : Type} [TopologicalSpace M] {a : ℕ} (c : Sing a M →₀ F2) :
   _bX (rfl:a=a) c=c:=by
 have:_bX (rfl:a=a) (M:=M)=LinearMap.id:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
   simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,_bX,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,LinearMap.id_apply]
   congr 1;ext t;dsimp [_ce];apply congrArg σ
   change stdSimplex.map (finCongr rfl) t=t
   ext j;simp [stdSimplex.map];rfl
 exact _lCF this c
lemma _bE {M : Type} [TopologicalSpace M] {a b : ℕ} (h : a = b)
   (c:Sing (a+1) M →₀ F2) :
   _bX h (_cD M a c)=_cD M b (_bX (congrArg (· + 1) h) c):=by
 subst h;rw [_bo,_bo]
lemma _aM (M:Type) [TopologicalSpace M] (p : ℕ) :
   _cD M p=_cU F2 M p:=by
 apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
 simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,_cD,_bF,
   Finsupp.linearCombination_single,one_smul,neg_one_pow_F2]
 rfl
noncomputable def _ck {M : Type} [TopologicalSpace M] (n q : ℕ) (hq : q ≤ n)
   (c:Sing n M →₀ F2) (α : (Sing q M →₀ F2) →ₗ[F2] F2) :
   Sing (n - q) M →₀ F2 :=
 _cM M (n - q) q (_bX (by omega) c) α
lemma _an {M : Type} [TopologicalSpace M] (n q : ℕ) (hq : q ≤ n)
   (c₁ c₂ : Sing n M →₀ F2) (α : (Sing q M →₀ F2) →ₗ[F2] F2) :
   _ck n q hq (c₁ + c₂) α = _ck n q hq c₁ α + _ck n q hq c₂ α := by
 simp [_ck,map_add]
lemma _ag {M : Type} [TopologicalSpace M] (n q : ℕ) (hq : q ≤ n)
   (c:Sing n M →₀ F2) (α β : (Sing q M →₀ F2) →ₗ[F2] F2) :
   _ck n q hq c (α + β)=_ck n q hq c α + _ck n q hq c β := by
 simp [_ck,map_add]
lemma _7 {M : Type} [TopologicalSpace M] (n q : ℕ) (hq : q ≤ n)
   {U : Set M} {c : Sing n M →₀ F2} (hc : c ∈ _ch F2 U n)
   (α : (Sing q M →₀ F2) →ₗ[F2] F2) :
   _ck n q hq c α ∈ _ch F2 U (n - q):=by
 classical
 dsimp [_ck]
 have hr:_bX (by omega:n=(n - q)+q) c ∈ _ch F2 U ((n - q)+q):=by
   intro τ hτ
   have hτs : τ ∈ (Finsupp.mapDomain (_ce _) c).support:=Finsupp.mem_support_iff.mpr hτ
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
   rintro _ ⟨t,rfl⟩;exact hc σ (_fMS hσ) ⟨_,rfl⟩
 set c':=_bX (by omega:n=(n - q)+q) c
 rw [← Finsupp.sum_single c',Finsupp.sum,map_sum,LinearMap.sum_apply]
 refine Submodule.sum_mem _ fun σ hσ => ?_
 have hsm:Finsupp.single σ (c' σ)=c' σ • Finsupp.single σ (1:F2):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul,LinearMap.smul_apply,_by]
 refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ fun τ hτ => ?_)
 have : τ = σ.comp (_b8 (n - q) q):=by by_contra h;simp [h] at hτ
 subst this;rintro _ ⟨t,rfl⟩;exact hr σ (_fMS hσ) ⟨_,rfl⟩
lemma _n {M : Type} [TopologicalSpace M] (n q : ℕ) (hq : q ≤ n)
   {A : Set M} {c : Sing n M →₀ F2} (hc : c ∈ _ch F2 A n)
   {α : (Sing q M →₀ F2) →ₗ[F2] F2} (hα : ∀ x ∈ _ch F2 A q, α x = 0) :
   _ck n q hq c α = 0:=by
 classical
 dsimp [_ck]
 have hr:_bX (by omega:n=(n - q)+q) c ∈ _ch F2 A ((n - q)+q):=by
   intro τ hτ
   have hτs : τ ∈ (Finsupp.mapDomain (_ce _) c).support:=Finsupp.mem_support_iff.mpr hτ
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
   rintro _ ⟨t,rfl⟩;exact hc σ (_fMS hσ) ⟨_,rfl⟩
 set c':=_bX (by omega:n=(n - q)+q) c
 rw [← Finsupp.sum_single c',Finsupp.sum,map_sum,LinearMap.sum_apply]
 refine Finset.sum_eq_zero fun σ hσ => ?_
 have hsm:Finsupp.single σ (c' σ)=c' σ • Finsupp.single σ (1:F2):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul,LinearMap.smul_apply,_by]
 have h0 : α (Finsupp.single (σ.comp (_cj (n - q) q)) 1)=0 :=
   hα _ fun τ hτ => by
     have : τ = σ.comp (_cj (n - q) q):=by by_contra h;simp [h] at hτ
     subst this;rintro _ ⟨t,rfl⟩;exact hr σ (_fMS hσ) ⟨_,rfl⟩
 rw [h0,zero_smul,smul_zero]
lemma _aV {M : Type} [TopologicalSpace M] {a b c : ℕ}
   (h1:a=b) (h2:b=c) (x:Sing a M →₀ F2) :
   _bX h2 (_bX h1 x)=_bX (h1.trans h2) x:=by
 subst h1;subst h2;simp [_bo]
lemma _ba {M : Type} [TopologicalSpace M] {a b c : ℕ}
   (h1:a=b) (h2:b=c) (σ : Sing a M) :
   _ce h2 (_ce h1 σ)=_ce (h1.trans h2) σ := by
 subst h1;subst h2;ext t;dsimp [_ce];congr 1;ext j;simp [stdSimplex.map];rfl
lemma _6 {M : Type} [TopologicalSpace M] {n q p : ℕ} (hq : q ≤ n) (hp : n - q = p)
   (c:Sing n M →₀ F2) (α : (Sing q M →₀ F2) →ₗ[F2] F2) :
   _bX hp (_ck n q hq c α)=_cM M p q (_bX (by omega) c) α := by
 subst hp;exact _bo _
lemma _aC {M : Type} [TopologicalSpace M] (n q : ℕ) (hq : q < n)
   (c:Sing n M →₀ F2) (α : (Sing q M →₀ F2) →ₗ[F2] F2) :
   _cU F2 M (n - (q+1)) (_bX (by omega) (_ck n q (by omega) c α)) =
   _bX (by omega) (_ck (n - 1) q (by omega) (_cU F2 M (n - 1) (_bX (by omega) c)) α) +
   _ck n (q+1) (by omega) c (α.comp (_cU F2 M q)):=by
 classical
 rw [← _aM,← _aM,← _aM]
 have e1:=_6 (by omega:q ≤ n) (by omega:n - q=n - (q+1)+1) c α
 have e2:=_6 (by omega:q ≤ n - 1) (by omega:(n - 1) - q=n - (q+1))
   (_cD M (n - 1) (_bX (by omega) c)) α
 rw [e1,e2]
 set p:=n - (q+1)
 have hre:∀ (m : ℕ) (hm:m=p+1+q) (x:Sing m M →₀ F2),
     _cD M p (_cM M (p+1) q (_bX (by omega) x) α) =
     _cM M p q (_bX (by omega) (_cD M (m - 1) (_bX (by omega) x))) α +
     _cM M p (q+1) (_bX (by omega) x) (α.comp (_cD M q)):=by
   intro m hm x;subst hm
   have hL:(_cD M p).comp (LinearMap.flip (_cM M (p+1) q) α) =
     (LinearMap.flip (_cM M p q) α).comp
       ((_bX (by omega:p+1+q - 1=p+q)).comp
         ((_cD M (p+1+q - 1)).comp (_bX (by omega:p+1+q=(p+1+q - 1)+1)))) +
     (LinearMap.flip (_cM M p (q+1)) (α.comp (_cD M q))).comp
       (_bX (by omega:p+1+q=p+(q+1))):=by
     apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
     simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.add_apply,
       LinearMap.flip_apply,_bX,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
     have h1:=_0 M p q σ α
     have hsub1:p+1+q - 1=p+q:=by omega
     have hre_d:Finsupp.mapDomain (_ce hsub1)
         (_cD M (p+1+q - 1) (Finsupp.single (_ce (by omega) σ) (1:F2))) =
         _cD M (p+q) (Finsupp.single (_ce (by omega:p+1+q=p+q+1) σ) 1):=by
       have hstep:∀ (a b : ℕ) (h:a=b) (ha:p+1+q=a+1) (τ : Sing (p+1+q) M),
           Finsupp.mapDomain (_ce h) (_cD M a (Finsupp.single (_ce ha τ) (1:F2))) =
           _cD M b (Finsupp.single (_ce (ha.trans (congrArg (· + 1) h)) τ) 1):=by
         intro a b h ha τ;subst h
         have hid:∀ c (y:Sing c M →₀ F2),Finsupp.mapDomain (_ce (rfl:c=c)) y=y :=
           fun c y=>_bo y
         rw [hid]
       exact hstep (p+1+q - 1) (p+q) hsub1 (by omega) σ
     rw [hre_d];exact h1
   have:=_lCF hL (_bX (by omega) x)
   simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.flip_apply,_aV] at this
   exact this
 exact hre n (by omega) c
noncomputable def _b9 {M : Type} [TopologicalSpace M] {A : Set M} {q : ℕ}
   (α : _cv (RelCpx F2 M A) q):(Sing q M →₀ F2) →ₗ[F2] F2 :=
 α.comp (_ch F2 A q).mkQ
structure _cF (n : ℕ) {M : Type} [TopologicalSpace M] (μ : SingH F2 n M) (U : Set M) : Prop where
 hc_van:∀ k,n < k → Subsingleton (Hc M k U)
 h_van:∀ i,n < i → Subsingleton (SingH F2 i U)
 hfin:∀ i,Module.Finite F2 (SingH F2 i U)
 eq_dim:∀ k ≤ n,Module.finrank F2 (Hc M k U)=Module.finrank F2 (SingH F2 (n - k) U)
lemma _e {R : Type} [CommRing R] {C D : Cpx R}
   (f:Cpx.Hom C D) (hbij:∀ p,Function.Bijective (f.f p)):Cpx.QuasiIso f :=
 fun i=>_k f hbij i
noncomputable def _N (k:Type) [Field k] (M:Type) [TopologicalSpace M] (i : ℕ) :
   SingH k i M ≃ₗ[k] RelH k i M ∅ :=
 let qHom:Cpx.Hom (SingCpx k M) (RelCpx k M ∅) :=
   { f := fun _ => (_ch k ∅ _).mkQ, comm := fun _ _ => rfl }
 LinearEquiv.ofBijective (qHom.mapH i)
   (_k qHom (fun _ =>
     ⟨fun a b h=>by
       have:=(Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)
       ext σ;by_contra hne
       exact this σ (by simpa [sub_eq_zero] using hne)
         (Set.mem_range_self ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩),
      fun y=>Quotient.inductionOn' y fun c=>⟨c,rfl⟩⟩) i)
lemma _aJ {M : Type} [TopologicalSpace M] {n : ℕ} (hn : 0 < n)
   {c : Sing n M →₀ F2} (hcZ : c ∈ (SingCpx F2 M).Z n) :
   _cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) c)=0:=by
 rw [← _aM M]
 rcases Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0) with ⟨m,hm⟩
 subst hm
 change _cD M m (_bX (rfl:m+1=m+1) c)=0
 rw [_bo,_aM M,hcZ]
lemma _R (M:Type) [TopologicalSpace M] (k : ℕ) :
   Subsingleton (RelH F2 k M Set.univ) :=
 subsingleton_iff.mpr fun a b=>by
   induction a using Cpx.H_ind with | h x _=>induction b using Cpx.H_ind with | h y _ =>
   have hx0:x=0:=Quotient.inductionOn' x fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
   have hy0:y=0:=Quotient.inductionOn' y fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
   rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
lemma _Y {M : Type} [TopologicalSpace M] {U : Set M} (hUe : U = ∅) (k : ℕ) :
   Subsingleton (Hc M k U) :=
 subsingleton_iff.mpr fun a b=>by
   have hz:∀ x:Hc M k U,x=0:=fun x =>
     Quotient.inductionOn x fun ⟨K,α⟩=>by
       have hKe:K.1 = ∅ := Set.subset_eq_empty (hUe ▸ K.2.2) rfl
       refine ((_cQ M k U).of_eq_zero_iff K α).mpr ⟨K,le_rfl,?_⟩
       have hKu:K.1ᶜ = Set.univ:=by rw [hKe,Set.compl_empty]
       change _bZ (_sCM le_rfl) k α = 0
       have hsub:Subsingleton (_cG M K.1ᶜ k):=by
         rw [hKu];refine subsingleton_iff.mpr fun a b => ?_
         have hz0:∀ z:_cG M Set.univ k,z=0:=fun z =>
           Quotient.inductionOn' z fun ⟨f,_⟩=>by
             change (Submodule.Quotient.mk _:_cG M Set.univ k)=0
             rw [Submodule.Quotient.mk_eq_zero]
             have hf0:f=0:=LinearMap.ext fun y=>Quotient.inductionOn' y fun c=>by
               have hc0:(Submodule.Quotient.mk c:(RelCpx F2 M Set.univ).obj k)=0 :=
                 (Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
               exact (congrArg f hc0).trans (map_zero f)
             have hfeq:(⟨f,by assumption⟩:_cO (RelCpx F2 M Set.univ) k)=0:=Subtype.ext hf0
             change (⟨f,_⟩:_cO (RelCpx F2 M Set.univ) k) ∈ _cl (RelCpx F2 M Set.univ) k
             rw [hfeq];exact Submodule.zero_mem _
         rw [hz0 a,hz0 b]
       exact hsub.elim _ 0
   rw [hz a,hz b]
noncomputable def _M {M : Type} [TopologicalSpace M] (K L : Set M) :
   Cpx.Hom (_aX F2 Kᶜ Lᶜ) (RelCpx F2 M (K ∩ L)ᶜ) where
 f p:=Submodule.mapQ _ _ LinearMap.id (by
   intro c hc
   change c ∈ _cq F2 (fun b:Bool=>if b then Kᶜ else Lᶜ) p at hc
   rw [_aI,Submodule.mem_sup] at hc
   rcases hc with ⟨u,hu,v,hv,rfl⟩
   exact _sAM _
     (fun σ hσ => (hu σ hσ).trans (by rw [Set.compl_inter];exact Set.subset_union_left))
     (fun σ hσ => (hv σ hσ).trans (by rw [Set.compl_inter];exact Set.subset_union_right)))
 comm _ y:=Quotient.inductionOn' y fun _=>rfl
lemma _m {M : Type} [TopologicalSpace M] [T2Space M] (K L : Set M)
   (hKc:IsCompact K) (hLc:IsCompact L) :
   Cpx.QuasiIso (_M K L):=fun m=>by
 have hq:=_D F2 Kᶜ Lᶜ hKc.isClosed.isOpen_compl hLc.isClosed.isOpen_compl m
 let hEq:Cpx.Hom (RelCpx F2 M (Kᶜ ∪ Lᶜ)) (RelCpx F2 M (K ∩ L)ᶜ) :=
   { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => by rw [Set.compl_inter]; exact hc σ hσ)
     comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }
 have hcomp:_M K L=Cpx.Hom.comp hEq (_aY F2 Kᶜ Lᶜ):=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro y;refine Quotient.inductionOn' y fun _=>rfl
 rw [hcomp,Cpx.Hom.mapH_comp]
 have hEq_bij:∀ p,Function.Bijective (hEq.f p):=fun p =>
   ⟨fun a b h=>Quotient.inductionOn' a (fun x h=>Quotient.inductionOn' b (fun y h =>
       sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr
         (by rw [← Set.compl_inter];exact (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)))) h) h,
    fun y=>Quotient.inductionOn' y fun c=>⟨Submodule.Quotient.mk c,rfl⟩⟩
 exact (_k hEq hEq_bij m).comp hq
lemma _C {M : Type} [TopologicalSpace M] {A B : Set M} (h : A = B) (m : ℕ) :
   Function.Bijective (_cp F2 (le_of_eq h) m):=by
 subst h
 have:_cp F2 (le_of_eq (rfl:A=A)) m=LinearMap.id:=by
   let hId:Cpx.Hom (RelCpx F2 M A) (RelCpx F2 M A) :=
     { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun _ hc => hc)
       comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }
   have heq:hId=Cpx.Hom.id _:=by
     apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;refine Quotient.inductionOn' x fun _=>rfl
   change hId.mapH m=LinearMap.id
   rw [heq,Cpx.Hom.mapH_id]
 rw [this];exact Function.bijective_id
lemma _at {V W : Type} [AddCommGroup V] [Module F2 V]
   [AddCommGroup W] [Module F2 W] (f:V →ₗ[F2] W) (hf:Function.Bijective f) :
   Function.Bijective (fun φ : W →ₗ[F2] F2 => φ.comp f):=by
 let e:=LinearEquiv.ofBijective f hf
 exact ⟨fun φ ψ h=>LinearMap.ext fun w=>by
     have:=_lCF h (e.symm w)
     simpa [e] using this,
   fun ψ => ⟨ψ.comp e.symm.toLinearMap,LinearMap.ext fun v=>by simp [e]⟩⟩
lemma _bg {U V W : Type} [AddCommGroup U] [Module F2 U]
   [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]
   (f:U →ₗ[F2] V) (g:V →ₗ[F2] W) (hex:LinearMap.range f=LinearMap.ker g)
   (φ : V →ₗ[F2] F2) :
   φ.comp f=0 ↔ ∃ ψ : W →ₗ[F2] F2,ψ.comp g = φ := by
 constructor
 · intro hφ
   have hker:LinearMap.ker g ≤ LinearMap.ker φ := by
     intro v hv;rw [← hex] at hv;rcases hv with ⟨u,rfl⟩
     exact _lCF hφ u
   let θ : LinearMap.range g →ₗ[F2] F2 :=
     (Submodule.liftQ _ φ hker).comp (LinearMap.quotKerEquivRange g).symm.toLinearMap
   obtain ⟨ψ,hψ⟩:=LinearMap.exists_extend θ
   refine ⟨ψ,LinearMap.ext fun v => ?_⟩
   have hv:=_lCF hψ ⟨g v,⟨v,rfl⟩⟩
   change (ψ.comp g.range.subtype) ⟨g v,⟨v,rfl⟩⟩ = φ v
   rw [hv]
   change (Submodule.liftQ _ φ hker) ((LinearMap.quotKerEquivRange g).symm ⟨g v,⟨v,rfl⟩⟩) = φ v
   have heq:(LinearMap.quotKerEquivRange g).symm ⟨g v,⟨v,rfl⟩⟩=Submodule.Quotient.mk v:=by
     apply (LinearMap.quotKerEquivRange g).injective;rw [LinearEquiv.apply_symm_apply];rfl
   rw [heq];rfl
 · rintro ⟨ψ,rfl⟩;apply LinearMap.ext;intro u
   change ψ (g (f u))=0
   have:f u ∈ LinearMap.ker g:=by rw [← hex];exact ⟨u,rfl⟩
   rw [LinearMap.mem_ker.mp this,map_zero]
lemma _c {C D : Cpx F2} (f : Cpx.Hom C D) (p : ℕ)
   (hfp:Function.Bijective (f.mapH p)) :
   Function.Bijective (coHF2.pull f p):=by
 have hcomm:∀ x,_aE C p (coHF2.pull f p x) =
     (_aE D p x).comp (f.mapH p):=by
   intro x;refine Quotient.inductionOn' x fun ⟨α,hα⟩ => ?_
   apply LinearMap.ext;intro c;induction c using Cpx.H_ind with | h y hy=>rfl
 have hdual:=_at (f.mapH p) hfp
 constructor
 · intro a b hab
   exact (_aE D p).injective (hdual.1 (by
     apply LinearMap.ext;intro c
     have h1:=_lCF (congrArg (_aE C p) hab) c
     have ha:=_lCF (hcomm a) c
     have hb:=_lCF (hcomm b) c
     exact ha.symm.trans (h1.trans hb)))
 · intro y
   rcases hdual.2 (_aE C p y) with ⟨φ,hφ⟩
   exact ⟨(_aE D p).symm φ,(_aE C p).injective (by
     rw [hcomm,(_aE D p).apply_symm_apply];exact hφ)⟩
lemma _d {C D : Cpx F2} (f : Cpx.Hom C D)
   (hf:Cpx.QuasiIso f) (p : ℕ) :
   Function.Bijective (coHF2.pull f p) :=
 _c f p (hf p)
lemma _aR {C D E : Cpx F2} (g : Cpx.Hom D E) (f : Cpx.Hom C D) (p : ℕ) :
   coHF2.pull (g.comp f) p=(coHF2.pull f p).comp (coHF2.pull g p):=by
 apply LinearMap.ext;intro x;refine Quotient.inductionOn' x fun _=>rfl
lemma _be (C:Cpx F2) (p : ℕ) :
   coHF2.pull (Cpx.Hom.id C) p=LinearMap.id:=by
 apply LinearMap.ext;intro x;refine Quotient.inductionOn' x fun _=>rfl
noncomputable def _cr {M : Type} [TopologicalSpace M] (K : Set M) (q : ℕ)
   (α : (Sing q M →₀ F2) →ₗ[F2] F2):(Sing q M →₀ F2) →ₗ[F2] F2:=by
 classical
 exact Finsupp.linearCombination F2 fun σ =>
   if Set.range σ ⊆ Kᶜ then 0 else α (Finsupp.single σ (1:F2))
lemma _a0 {M : Type} [TopologicalSpace M] (K : Set M) (q : ℕ)
   (α : (Sing q M →₀ F2) →ₗ[F2] F2) {c : Sing q M →₀ F2} (hc : c ∈ _ch F2 Kᶜ q) :
   _cr K q α c=0:=by
 classical
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Finset.sum_eq_zero fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:F2):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul]
 have hsub:Set.range σ ⊆ Kᶜ := hc σ (_fMS hσ)
 simp [_cr,hsub]
lemma _am {M : Type} [TopologicalSpace M] (K L : Set M) (q : ℕ)
   (α : (Sing q M →₀ F2) →ₗ[F2] F2) :
   let αK:=_cr K q α
   let αL := α - αK
   αK + αL = α := by
 exact add_sub_cancel _ _
lemma _W {M : Type} [TopologicalSpace M] (K L : Set M) (q : ℕ)
   (α : (Sing q M →₀ F2) →ₗ[F2] F2) (hα : ∀ c ∈ _ch F2 (K ∪ L)ᶜ q,α c=0)
   {c : Sing q M →₀ F2} (hc : c ∈ _ch F2 Lᶜ q) :
   (α - _cr K q α) c=0:=by
 classical
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Finset.sum_eq_zero fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:F2):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul]
 have hL:Set.range σ ⊆ Lᶜ := hc σ (_fMS hσ)
 by_cases hK:Set.range σ ⊆ Kᶜ
 · have hKL:Finsupp.single σ (1:F2) ∈ _ch F2 (K ∪ L)ᶜ q:=fun τ hτ => by
     have : τ = σ := by by_contra h;simp [h] at hτ
     subst this;rintro _ ⟨t,rfl⟩
     rw [Set.compl_union];exact ⟨hK ⟨t,rfl⟩,hL ⟨t,rfl⟩⟩
   simp [_cr,hK,hα _ hKL]
 · simp [_cr,hK]
lemma _L {M : Type} [TopologicalSpace M] (K L : Set M) (q : ℕ)
   (α : (Sing q M →₀ F2) →ₗ[F2] F2) (hαZ : α.comp (_cU F2 M q)=0)
   (hα : ∀ c ∈ _ch F2 (K ∪ L)ᶜ q,α c=0)
   {c : Sing (q + 1) M →₀ F2}
   (hc:c ∈ _cq F2 (fun b:Bool=>if b then Kᶜ else Lᶜ) (q+1)) :
   (_cr K q α).comp (_cU F2 M q) c=0:=by
 rw [_aI,Submodule.mem_sup] at hc
 rcases hc with ⟨u,hu,v,hv,rfl⟩
 rw [map_add]
 have hu0:(_cr K q α) (_cU F2 M q u)=0 :=
   _a0 K q α ((_bI F2 Kᶜ).d_mem q hu)
 have hv0:(_cr K q α) (_cU F2 M q v)=0:=by
   have heq:(_cr K q α) (_cU F2 M q v)=(α - _cr K q α) (_cU F2 M q v):=by
     have h1 : α (_cU F2 M q v)=0:=_lCF hαZ v
     rw [LinearMap.sub_apply,h1,zero_sub,_a9]
   rw [heq]
   exact _W K L q α hα ((_bI F2 Lᶜ).d_mem q hv)
 simp [LinearMap.comp_apply,hu0,hv0]
noncomputable def _bY {M : Type} [TopologicalSpace M] [T2Space M] (K L : Set M)
   (hKc:IsCompact K) (hLc:IsCompact L) (q : ℕ) :
   _cG M (K ∪ L)ᶜ q →ₗ[F2] _cG M (K ∩ L)ᶜ (q+1):=by
 have hq':Function.Bijective (coHF2.pull (_M K L) (q+1)) :=
   _d _ (_m K L hKc hLc) (q+1)
 let e:=LinearEquiv.ofBijective _ hq'
 let raw:_cO (RelCpx F2 M (K ∪ L)ᶜ) q →ₗ[F2] coHF2 (_aX F2 Kᶜ Lᶜ) (q+1) :=
   { toFun := fun α =>
       let αt:=_b9 α.1
       have hαZ : αt.comp (_cU F2 M q)=0:=LinearMap.ext fun x =>
         _lCF α.2 (Submodule.Quotient.mk x)
       have hαV:∀ c ∈ _ch F2 (K ∪ L)ᶜ q,αt c=0:=fun c hc=>by
         change α.1 (Submodule.Quotient.mk c)=0
         exact (congrArg α.1 ((Submodule.Quotient.mk_eq_zero _).mpr hc)).trans (map_zero α.1)
       let β : _cv (_aX F2 Kᶜ Lᶜ) (q+1) :=
         Submodule.liftQ _ ((_cr K q αt).comp (_cU F2 M q))
           (fun _ hc=>_L K L q αt hαZ hαV hc)
       have hβZ : β ∈ _cO (_aX F2 Kᶜ Lᶜ) (q+1):=LinearMap.ext fun x =>
         Quotient.inductionOn' x fun c=>by
           change (_cr K q αt) ((_cU F2 M q ∘ₗ _cU F2 M (q+1)) c)=0
           rw [LinearMap.congr_fun (_aN F2 M q) c];exact map_zero _
       coHF2.mk _ (q+1) β hβZ
     map_add':=fun α₁ α₂ => by
       have hlin:_cr K q (_b9 (α₁.1 + α₂.1)) =
           _cr K q (_b9 α₁.1)+_cr K q (_b9 α₂.1):=by
         apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring;classical
         by_cases h:Set.range σ ⊆ Kᶜ <;> simp [_cr,_b9,h] <;> rfl
       change (Submodule.Quotient.mk _:coHF2 (_aX F2 Kᶜ Lᶜ) (q+1)) =
         Submodule.Quotient.mk _+Submodule.Quotient.mk _
       rw [← Submodule.Quotient.mk_add]
       congr 1;apply Subtype.ext;apply LinearMap.ext;intro x
       refine Quotient.inductionOn' x fun c => ?_
       change _cr K q (_b9 (α₁.1 + α₂.1)) (_cU F2 M q c) =
         _cr K q (_b9 α₁.1) (_cU F2 M q c)+_cr K q (_b9 α₂.1) (_cU F2 M q c)
       rw [hlin];rfl
     map_smul':=fun r α => by
       have hlin:_cr K q (_b9 (r • α.1))=r • _cr K q (_b9 α.1):=by
         apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring;classical
         by_cases h:Set.range σ ⊆ Kᶜ <;> simp [_cr,_b9,h] <;> rfl
       change (Submodule.Quotient.mk _:coHF2 (_aX F2 Kᶜ Lᶜ) (q+1)) =
         r • Submodule.Quotient.mk _
       rw [← Submodule.Quotient.mk_smul]
       congr 1;apply Subtype.ext;apply LinearMap.ext;intro x
       refine Quotient.inductionOn' x fun c => ?_
       change _cr K q (_b9 (r • α.1)) (_cU F2 M q c) =
         r • _cr K q (_b9 α.1) (_cU F2 M q c)
       rw [hlin];rfl }
 refine e.symm.toLinearMap.comp (Submodule.liftQ _ raw ?_)
 rintro ⟨α,hα⟩ hαB
 change (Submodule.Quotient.mk _:coHF2 (_aX F2 Kᶜ Lᶜ) (q+1))=0
 rw [Submodule.Quotient.mk_eq_zero]
 cases q with
 | zero =>
   change α ∈ (⊥ : Submodule F2 _) at hαB;rw [Submodule.mem_bot] at hαB
   refine ⟨0,LinearMap.ext fun x=>Quotient.inductionOn' x fun c => ?_⟩
   change 0=_cr K 0 (_b9 α) (_cU F2 M 0 c)
   have hα0:_b9 α = 0:=by rw [hαB];apply LinearMap.ext;intro y;rfl
   rw [hα0];change 0=_cr K 0 0 (_cU F2 M 0 c)
   simp [_cr,Finsupp.linearCombination_apply]
 | succ r =>
   rcases hαB with ⟨γ,rfl⟩
   let γt:=_b9 γ
   let γK:=_cr K r γt
   have hγV:∀ c ∈ _ch F2 (K ∪ L)ᶜ r,γt c=0:=fun c hc=>by
     change γ (Submodule.Quotient.mk c)=0
     exact (congrArg γ ((Submodule.Quotient.mk_eq_zero _).mpr hc)).trans (map_zero γ)
   let diff:(Sing (r+1) M →₀ F2) →ₗ[F2] F2 :=
     _cr K (r+1) (γt.comp (_cU F2 M r)) - γK.comp (_cU F2 M r)
   have hdiff_van:∀ c ∈ _cq F2 (fun b:Bool=>if b then Kᶜ else Lᶜ) (r+1),
       diff c=0:=by
     intro c hc;rw [_aI,Submodule.mem_sup] at hc
     rcases hc with ⟨u,hu,v,hv,rfl⟩
     rw [map_add]
     have hu0:diff u=0:=by
       dsimp [diff]
       rw [_a0 K (r+1) _ hu,_a0 K r γt ((_bI F2 Kᶜ).d_mem r hu),sub_self]
     have hv0:diff v=0:=by
       classical
       rw [← Finsupp.sum_single v,Finsupp.sum,map_sum]
       refine Finset.sum_eq_zero fun σ hσ => ?_
       have hsm:Finsupp.single σ (v σ)=v σ • Finsupp.single σ (1:F2):=by
         rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       rw [hsm,map_smul]
       have hL:Set.range σ ⊆ Lᶜ := hv σ (_fMS hσ)
       have hd_mem:_cU F2 M r (Finsupp.single σ (1:F2)) ∈ _ch F2 Lᶜ r :=
         (_bI F2 Lᶜ).d_mem r (fun τ hτ => by
           have : τ = σ := by by_contra h;simp [h] at hτ
           subst this;exact hL)
       have hγK_d : γK (_cU F2 M r (Finsupp.single σ (1:F2))) =
           γt (_cU F2 M r (Finsupp.single σ (1:F2))):=by
         have:=_W K L r γt hγV hd_mem
         rw [LinearMap.sub_apply,sub_eq_zero] at this;exact this.symm
       by_cases hK:Set.range σ ⊆ Kᶜ
       · have hKL:_cU F2 M r (Finsupp.single σ (1:F2)) ∈ _ch F2 (K ∪ L)ᶜ r :=
           (_bI F2 (K ∪ L)ᶜ).d_mem r (fun τ hτ => by
             have : τ = σ := by by_contra h;simp [h] at hτ
             subst this;rintro _ ⟨t,rfl⟩
             rw [Set.compl_union];exact ⟨hK ⟨t,rfl⟩,hL ⟨t,rfl⟩⟩)
         dsimp [diff];rw [_a0 K (r+1) _ (fun τ hτ => by
           have : τ = σ := by by_contra h;simp [h] at hτ
           subst this;exact hK),hγK_d,hγV _ hKL,sub_self,mul_zero]
       · dsimp [diff];simp only [LinearMap.comp_apply,_cr,
           Finsupp.linearCombination_single,if_neg hK,hγK_d,one_mul,sub_self,smul_eq_mul,mul_zero]
     simp [hu0,hv0]
   let diffQ:_cv (_aX F2 Kᶜ Lᶜ) (r+1):=Submodule.liftQ _ diff hdiff_van
   refine ⟨diffQ,LinearMap.ext fun x=>Quotient.inductionOn' x fun c => ?_⟩
   change diff (_cU F2 M (r+1) c) =
     _cr K (r+1) (_b9 (_cP (RelCpx F2 M (K ∪ L)ᶜ) r γ)) (_cU F2 M (r+1) c)
   have h2 : γK (_cU F2 M r (_cU F2 M (r+1) c))=0:=by
     rw [show _cU F2 M r (_cU F2 M (r+1) c)=(_cU F2 M r ∘ₗ _cU F2 M (r+1)) c from rfl,
         _lCF (_aN F2 M r) c];exact map_zero _
   change _cr K (r+1) (γt.comp (_cU F2 M r)) (_cU F2 M (r+1) c) -
     γK (_cU F2 M r (_cU F2 M (r+1) c))=_
   rw [h2,sub_zero];rfl
noncomputable def _bq {M : Type} [TopologicalSpace M] (U : Set M) (p : ℕ) :
   (Sing p M →₀ F2) →ₗ[F2] (Sing p M →₀ F2):=by
 classical
 exact { toFun := Finsupp.filter (fun σ => Set.range σ ⊆ U)
         map_add':=fun a b=>Finsupp.ext fun σ => by
           by_cases h:Set.range σ ⊆ U <;> simp [Finsupp.filter_apply,h]
         map_smul':=fun r a=>Finsupp.ext fun σ => by
           by_cases h:Set.range σ ⊆ U <;> simp [Finsupp.filter_apply,h] }
lemma _az {M : Type} [TopologicalSpace M] (U : Set M) (p : ℕ)
   (c:Sing p M →₀ F2):_bq U p c ∈ _ch F2 U p:=by
 classical
 intro σ hσ;dsimp [_bq] at hσ
 by_contra h;simp [Finsupp.filter_apply,h] at hσ
lemma _X {M : Type} [TopologicalSpace M] {U A : Set M} {p : ℕ}
   {c : Sing p M →₀ F2} (hc : c ∈ _cq F2 (fun b : Bool => if b then U else A) p) :
   c - _bq U p c ∈ _ch F2 A p:=by
 classical
 intro σ hσ;dsimp [_bq] at hσ
 by_cases hU:Set.range σ ⊆ U
 · simp [Finsupp.filter_apply,hU] at hσ
 · have hne:c σ ≠ 0:=by simpa [Finsupp.filter_apply,hU] using hσ
   rcases hc σ hne with ⟨b,hb⟩
   cases b with
   | true=>exact (hU hb).elim
   | false=>exact hb
lemma _as {M : Type} [TopologicalSpace M] {U A : Set M} {p : ℕ}
   {c cU : Sing (p + 1) M →₀ F2}
   (hcZ:_cU F2 M p c=0)
   (hcA:c - cU ∈ _ch F2 A (p+1)) :
   _cU F2 M p cU ∈ _ch F2 A p:=by
 have heq:_cU F2 M p cU=_cU F2 M p (c - cU):=by
   rw [map_sub,hcZ,zero_sub,_a9]
 rw [heq];exact (_bI F2 A).d_mem p hcA
lemma _ao {M : Type} [TopologicalSpace M] {n q : ℕ} (hq : q ≤ n)
   {U K : Set M} {c cU : Sing n M →₀ F2}
   (hcZ:c ∈ (SingCpx F2 M).Z n)
   (hcU:cU ∈ _ch F2 U n)
   (hcK:c - cU ∈ _ch F2 Kᶜ n)
   (α : _cO (RelCpx F2 M Kᶜ) q) :
   (⟨_ck n q hq cU (_b9 α.1),_7 n q hq hcU _⟩ :
     (_bI F2 U).toCpx.obj (n - q)) ∈ (_bI F2 U).toCpx.Z (n - q):=by
 let C:Cpx F2:=(_bI F2 U).toCpx
 have hmem:∀ (p : ℕ) (hp:n - q=p+1),
     _cU F2 M p (_bX hp (_ck n q hq cU (_b9 α.1)))=0:=fun p hp=>by
   have hlt:q < n:=by omega
   have hleib:=_aC n q hlt cU (_b9 α.1)
   have h1:_ck (n - 1) q (by omega)
       (_cU F2 M (n - 1) (_bX (by omega) cU)) (_b9 α.1)=0:=by
     refine _n _ _ _ ?_ (fun x hx=>by
       change α.1 (Submodule.Quotient.mk x)=0
       exact (congrArg α.1 ((Submodule.Quotient.mk_eq_zero _).mpr hx)).trans (map_zero α.1))
     have hre:_bX (by omega:n=(n - 1)+1) (c - cU) ∈ _ch F2 Kᶜ ((n - 1)+1):=by
       classical
       intro τ hτ
       have hτs:=Finsupp.mem_support_iff.mpr hτ
       rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
       rintro _ ⟨t,rfl⟩;exact hcK σ (_fMS hσ) ⟨_,rfl⟩
     have hreZ:_cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) c)=0 :=
       _aJ (by omega) hcZ
     exact _as (U:=U) hreZ (by rw [← map_sub];exact hre)
   have h2:(_b9 α.1).comp (_cU F2 M q)=0:=LinearMap.ext fun x =>
     _lCF α.2 (Submodule.Quotient.mk x)
   have hzero:_ck n (q+1) (by omega) cU ((_b9 α.1).comp (_cU F2 M q))=0:=by
     rw [h2];simp [_ck,_cM]
   rw [h1,hzero,add_zero] at hleib
   have hp_eq:n - (q+1)=p:=by omega
   have htr:∀ (a : ℕ) (ha:a=p) (x:Sing (a+1) M →₀ F2),
       _cU F2 M a x=0 → _cU F2 M p (_bX (by omega:a+1=p+1) x)=0:=by
     rintro a rfl x hx
     rw [_bo];exact hx
   have hcomp:_bX hp (_ck n q hq cU (_b9 α.1)) =
       _bX (by omega:n - (q+1)+1=p+1)
         (_bX (by omega:n - q=n - (q+1)+1) (_ck n q hq cU (_b9 α.1))):=by
     have hrc : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : Sing a M →₀ F2),
         _bX (h1.trans h2) z=_bX h2 (_bX h1 z):=by
       rintro a _ _ rfl rfl z;simp [_bo]
     exact hrc (by omega:n - q=n - (q+1)+1) (by omega:n - (q+1)+1=p+1) _
   rw [hcomp];exact htr (n - (q+1)) hp_eq _ hleib
 have haux:∀ (m : ℕ) (hm:n - q=m) (z:(_bI F2 U).toCpx.obj m),
     z.1=_bX hm (_ck n q hq cU (_b9 α.1)) →
     z ∈ (_bI F2 U).toCpx.Z m:=by
   rintro m hm z hz
   cases m with
   | zero=>trivial
   | succ p =>
     apply Subtype.ext
     change _cU F2 M p z.1=0
     rw [hz];exact hmem p hm
 exact haux (n - q) rfl _ (_bo _).symm
lemma _aD {M : Type} [TopologicalSpace M] [T2Space M] {n q : ℕ} (hq : q ≤ n)
   {U K : Set M} (hUo : IsOpen U) (hKU : K ⊆ U) (hKc : IsCompact K)
   {c₁ c₂ cU₁ cU₂ : Sing n M →₀ F2}
   (hc₁_sm:c₁ ∈ _cq F2 (fun b:Bool=>if b then U else Kᶜ) n)
   (hc₂_sm:c₂ ∈ _cq F2 (fun b:Bool=>if b then U else Kᶜ) n)
   (hc₁Z:c₁ ∈ (SingCpx F2 M).Z n) (hc₂Z:c₂ ∈ (SingCpx F2 M).Z n)
   (hsame:(SingCpx F2 M).mkH n c₁ hc₁Z=(SingCpx F2 M).mkH n c₂ hc₂Z)
   (hcU₁ : cU₁ ∈ _ch F2 U n) (hcK₁ : c₁ - cU₁ ∈ _ch F2 Kᶜ n)
   (hcU₂ : cU₂ ∈ _ch F2 U n) (hcK₂ : c₂ - cU₂ ∈ _ch F2 Kᶜ n)
   (α : _cO (RelCpx F2 M Kᶜ) q) :
   (_bI F2 U).toCpx.mkH (n - q)
     ⟨_ck n q hq cU₁ (_b9 α.1),_7 n q hq hcU₁ _⟩
     (_ao hq hc₁Z hcU₁ hcK₁ α) =
   (_bI F2 U).toCpx.mkH (n - q)
     ⟨_ck n q hq cU₂ (_b9 α.1),_7 n q hq hcU₂ _⟩
     (_ao hq hc₂Z hcU₂ hcK₂ α):=by
 have hcov:∀ x:M,∃ b:Bool,x ∈ (if b then U else Kᶜ):=fun x =>
   by_cases (fun hx:x ∈ K=>⟨true,hKU hx⟩) (fun hx=>⟨false,hx⟩)
 have hqi:=_4 F2 (fun b:Bool=>if b then U else Kᶜ)
   (fun b=>by cases b <;> [exact hKc.isClosed.isOpen_compl;exact hUo]) hcov n
 have hdiff_B:∃ w ∈ _cq F2 (fun b:Bool=>if b then U else Kᶜ) (n+1),
     _cU F2 M n w=c₁ - c₂ := by
   let smC:=(_bQ F2 (fun b:Bool=>if b then U else Kᶜ))
   have hsm_Z:(⟨c₁ - c₂,(_cq F2 _ n).sub_mem hc₁_sm hc₂_sm⟩:smC.toCpx.obj n) ∈ smC.toCpx.Z n:=by
     cases n with | zero=>trivial | succ r=>exact Subtype.ext (by
       change _cU F2 M r (c₁ - c₂)=0;rw [map_sub,hc₁Z,hc₂Z,sub_self])
   have hincl:smC.incl.mapH n (smC.toCpx.mkH n ⟨c₁ - c₂,(_cq F2 _ n).sub_mem hc₁_sm hc₂_sm⟩ hsm_Z)=0:=by
     have hm:=Cpx.Hom.mapH_mkH smC.incl n ⟨c₁ - c₂,(_cq F2 _ n).sub_mem hc₁_sm hc₂_sm⟩ hsm_Z
     rw [hm,Cpx.mkH_eq_zero_iff]
     exact (Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp hsame
   have h0:smC.toCpx.mkH n ⟨c₁ - c₂,(_cq F2 _ n).sub_mem hc₁_sm hc₂_sm⟩ hsm_Z=0 :=
     hqi.1 (hincl.trans (map_zero _).symm)
   rw [show smC.toCpx.mkH n ⟨c₁ - c₂,(_cq F2 _ n).sub_mem hc₁_sm hc₂_sm⟩ hsm_Z=0 ↔ _ from
     Cpx.mkH_eq_zero_iff smC.toCpx n _ hsm_Z] at h0
   rcases h0 with ⟨w,hw⟩;exact ⟨w.1,w.2,congrArg Subtype.val hw⟩
 rcases hdiff_B with ⟨w,hw_mem,hw⟩
 let wU:=_bq U (n+1) w
 have hwU_mem:wU ∈ _ch F2 U (n+1):=_az U (n+1) w
 have hwK_mem:w - wU ∈ _ch F2 Kᶜ (n+1):=_X hw_mem
 have hd_diff_K:(cU₁ - cU₂) - _cU F2 M n wU ∈ _ch F2 Kᶜ n:=by
   have heq:(cU₁ - cU₂) - _cU F2 M n wU =
       _cU F2 M n (w - wU) - (c₁ - cU₁)+(c₂ - cU₂):=by
     rw [map_sub,show _cU F2 M n w=c₁ - c₂ from hw];abel
   rw [heq]
   exact _sAM _
     (Submodule.sub_mem _ ((_bI F2 Kᶜ).d_mem n hwK_mem) hcK₁) hcK₂
 refine (Cpx.mkH_eq_mkH_iff (_bI F2 U).toCpx (n - q) _ _ _ _).mpr ?_
 have hαV:∀ x ∈ _ch F2 Kᶜ q,_b9 α.1 x=0:=fun x hx=>by
   change α.1 (Submodule.Quotient.mk x)=0
   exact (congrArg α.1 ((Submodule.Quotient.mk_eq_zero _).mpr hx)).trans (map_zero α.1)
 have hcap_eq:_ck n q hq cU₁ (_b9 α.1) - _ck n q hq cU₂ (_b9 α.1) =
     _ck n q hq (_cU F2 M n wU) (_b9 α.1):=by
   have h1:_ck n q hq (cU₁ - cU₂) (_b9 α.1) -
       _ck n q hq (_cU F2 M n wU) (_b9 α.1)=0:=by
     rw [_aA (_ck n q hq _ _),← _an,
         ← _aA]
     exact _n n q hq hd_diff_K hαV
   rw [show _ck n q hq cU₁ (_b9 α.1) - _ck n q hq cU₂ (_b9 α.1) =
       _ck n q hq (cU₁ - cU₂) (_b9 α.1) by
         rw [_aA,_aA,_an]]
   exact sub_eq_zero.mp h1
 have hleib:=_aC (n+1) q (by omega) wU (_b9 α.1)
 have hαd:(_b9 α.1).comp (_cU F2 M q)=0:=LinearMap.ext fun x =>
   _lCF α.2 (Submodule.Quotient.mk x)
 rw [hαd] at hleib
 have hzero2:_ck (n+1) (q+1) (by omega) wU (0:(Sing (q+1) M →₀ F2) →ₗ[F2] F2)=0:=by
   simp [_ck,_cM]
 rw [hzero2,add_zero] at hleib
 have hdeg:n+1 - (q+1)=n - q:=by omega
 have hdeg2:n+1 - q=n - q+1:=by omega
 have hwU_re_mem:_bX hdeg2 (_ck (n+1) q (by omega) wU (_b9 α.1)) ∈
     _ch F2 U (n - q+1):=by
   classical
   intro τ hτ
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with ⟨σ,hσ,rfl⟩
   rintro _ ⟨t,rfl⟩
   exact _7 (n+1) q (by omega) hwU_mem _ σ (_fMS hσ) ⟨_,rfl⟩
 refine ⟨⟨_bX hdeg2 (_ck (n+1) q (by omega) wU (_b9 α.1)),hwU_re_mem⟩,?_⟩
 apply Subtype.ext
 change _cU F2 M (n - q) (_bX hdeg2 (_ck (n+1) q (by omega) wU (_b9 α.1))) =
   _ck n q hq cU₁ (_b9 α.1) - _ck n q hq cU₂ (_b9 α.1)
 rw [hcap_eq]
 rw [_bo] at hleib
 have hrc : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : Sing a M →₀ F2),
     _bX (h1.trans h2) z=_bX h2 (_bX h1 z):=by
   rintro a _ _ rfl rfl z;simp [_bo]
 have htr_l:∀ (a b : ℕ) (hab:a=b) (x:Sing (a+1) M →₀ F2) (y:Sing a M →₀ F2),
     _cU F2 M a x=y → _cU F2 M b (_bX (by omega:a+1=b+1) x)=_bX hab y:=by
   rintro a _ rfl x y h;rw [_bo,_bo];exact h
 have h1:=htr_l (n+1 - (q+1)) (n - q) hdeg _ _ hleib
 rw [hrc (by omega:n+1 - q=n+1 - (q+1)+1) (by omega:n+1 - (q+1)+1=n - q+1)]
 refine h1.trans ?_
 rw [← hrc (by omega:n+1 - 1 - q=n+1 - (q+1)) hdeg]
 have hc_eq_id:∀ (a b : ℕ) (hab:a=b) (hqa:q ≤ a) (hqb:q ≤ b) (z:Sing a M →₀ F2),
     _bX (by omega:a - q=b - q) (_ck a q hqa z (_b9 α.1)) =
     _ck b q hqb (_bX hab z) (_b9 α.1):=by
   rintro a _ rfl _ _ z;rw [_bo,_bo]
 exact (hc_eq_id (n+1 - 1) n rfl (by omega) hq (_cU F2 M (n+1 - 1) wU)).trans (by rw [_bo];rfl)
lemma _aG {M : Type} [TopologicalSpace M] {n : ℕ}
   (μ : SingH F2 n M) {ι : Type} (𝒰 : ι → Set M)
   (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:M,∃ i,x ∈ 𝒰 i) :
   ∃ (c:Sing n M →₀ F2) (hc_sm:c ∈ _cq F2 𝒰 n) (hcZ:c ∈ (SingCpx F2 M).Z n),
     (SingCpx F2 M).mkH n c hcZ = μ := by
 rcases (_4 F2 𝒰 hopen hcov n).2 μ with ⟨a,ha⟩
 induction a using Cpx.H_ind with | h c hcZ =>
 refine ⟨c.1,c.2,(by cases n with | zero=>trivial | succ r=>exact congrArg Subtype.val hcZ),by rw [Cpx.Hom.mapH_mkH] at ha;exact ha⟩
noncomputable def _cu {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} (μ : SingH F2 n M)
   (U:Set M) (hUo:IsOpen U) (K:_cs U) (q : ℕ) (hq:q ≤ n) :
   _cG M K.1ᶜ q →ₗ[F2] SingH F2 (n - q) U:=by
 have hcov:∀ x:M,∃ b:Bool,x ∈ (if b then U else K.1ᶜ):=fun x =>
   by_cases (fun hx:x ∈ K.1=>⟨true,K.2.2 hx⟩) (fun hx=>⟨false,hx⟩)
 have hex:=_aG μ (fun b:Bool=>if b then U else K.1ᶜ)
   (fun b=>by cases b <;> [exact K.2.1.isClosed.isOpen_compl;exact hUo]) hcov
 let c:=hex.choose
 let hc_sm:=hex.choose_spec.1
 let hcZ:=hex.choose_spec.2.1
 let cU:=_bq U n c
 have hcU:cU ∈ _ch F2 U n:=_az U n c
 have hcK:c - cU ∈ _ch F2 K.1ᶜ n:=_X hc_sm
 let raw:_cO (RelCpx F2 M K.1ᶜ) q →ₗ[F2] SingH F2 (n - q) U :=
   { toFun := fun α => _bH F2 U (n - q)
       ((_bI F2 U).toCpx.mkH (n - q)
         ⟨_ck n q hq cU (_b9 α.1),_7 n q hq hcU _⟩
         (_ao hq hcZ hcU hcK α))
     map_add':=fun α β => by
       rw [← map_add];congr 1
       let x1:(_bI F2 U).toCpx.obj (n - q) :=
         ⟨_ck n q hq cU (_b9 α.1),_7 n q hq hcU _⟩
       let x2:(_bI F2 U).toCpx.obj (n - q) :=
         ⟨_ck n q hq cU (_b9 β.1),_7 n q hq hcU _⟩
       have h1:=_ao hq hcZ hcU hcK α
       have h2:=_ao hq hcZ hcU hcK β
       have hsum:(⟨_ck n q hq cU (_b9 (α + β).1),_7 n q hq hcU _⟩ :
           (_bI F2 U).toCpx.obj (n - q))=x1+x2 :=
         Subtype.ext (by
           change _ck n q hq cU (_b9 α.1+_b9 β.1)=_
           exact _ag n q hq cU _ _)
       refine Eq.trans ?_ (Cpx.mkH_add (_bI F2 U).toCpx (n - q) x1 x2 h1 h2).symm
       congr 1
     map_smul':=fun r α => by
       rw [← map_smul];congr 1
       let x1:(_bI F2 U).toCpx.obj (n - q) :=
         ⟨_ck n q hq cU (_b9 α.1),_7 n q hq hcU _⟩
       have h1:=_ao hq hcZ hcU hcK α
       have hsm:(⟨_ck n q hq cU (_b9 (r • α).1),_7 n q hq hcU _⟩ :
           (_bI F2 U).toCpx.obj (n - q))=r • x1 :=
         Subtype.ext (by
           change _ck n q hq cU (r • _b9 α.1)=r • _ck n q hq cU (_b9 α.1)
           exact map_smul _ r _)
       refine Eq.trans ?_ (Cpx.mkH_smul (_bI F2 U).toCpx (n - q) r x1 h1).symm
       congr 1 }
 refine Submodule.liftQ _ raw ?_
 rintro ⟨α,hα⟩ hαB
 change _bH F2 U (n - q) _=0
 rw [show (0:SingH F2 (n - q) U)=_bH F2 U (n - q) 0 from (map_zero _).symm]
 congr 1
 refine (Cpx.mkH_eq_zero_iff (_bI F2 U).toCpx (n - q) _ _).mpr ?_
 cases q with
 | zero =>
   change α ∈ (⊥ : Submodule F2 _) at hαB;rw [Submodule.mem_bot] at hαB
   refine ⟨0,Subtype.ext (by
     change _cU F2 M (n - 0) 0=_ck n 0 hq cU (_b9 α)
     have h0:_b9 α = 0:=by rw [hαB];apply LinearMap.ext;intro _;rfl
     rw [map_zero,h0];simp [_ck,_cM])⟩
 | succ r =>
   rcases hαB with ⟨β,rfl⟩
   have hlt:r < n:=by omega
   have hleib:=_aC n r hlt cU (_b9 β)
   have h1:_ck (n - 1) r (by omega)
       (_cU F2 M (n - 1) (_bX (by omega) cU)) (_b9 β)=0:=by
     refine _n _ _ _ ?_ (fun x hx=>by
       change β (Submodule.Quotient.mk x)=0
       exact (congrArg β ((Submodule.Quotient.mk_eq_zero _).mpr hx)).trans (map_zero β))
     have hre:_bX (by omega:n=(n - 1)+1) (c - cU) ∈ _ch F2 K.1ᶜ ((n - 1)+1):=by
       classical
       intro τ hτ
       rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with ⟨σ,hσ,rfl⟩
       rintro _ ⟨t,rfl⟩;exact hcK σ (_fMS hσ) ⟨_,rfl⟩
     have hreZ:_cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) c)=0 :=
       _aJ (by omega) hcZ
     exact _as (U:=U) hreZ (by rw [← map_sub];exact hre)
   rw [h1,map_zero,zero_add] at hleib
   classical
   have hre_mem:_bX (by omega:n - r=n - (r+1)+1) (_ck n r (by omega) cU (_b9 β)) ∈
       _ch F2 U (n - (r+1)+1):=fun τ hτ => by
     rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with ⟨σ,hσ,rfl⟩
     rintro _ ⟨t,rfl⟩
     exact _7 n r (by omega) hcU (_b9 β) σ (_fMS hσ) ⟨_,rfl⟩
   refine ⟨⟨_bX (by omega:n - r=n - (r+1)+1) (_ck n r (by omega) cU (_b9 β)),hre_mem⟩,?_⟩
   exact Subtype.ext hleib
lemma _bT {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} (μ : SingH F2 n M)
   (U:Set M) (hUo:IsOpen U) (K:_cs U) (q : ℕ) (hq:q ≤ n)
   {c cU : Sing n M →₀ F2}
   (hc_sm:c ∈ _cq F2 (fun b:Bool=>if b then U else K.1ᶜ) n)
   (hcZ:c ∈ (SingCpx F2 M).Z n) (hμc:(SingCpx F2 M).mkH n c hcZ = μ)
   (hcU:cU ∈ _ch F2 U n) (hcK:c - cU ∈ _ch F2 K.1ᶜ n)
   (α : _cO (RelCpx F2 M K.1ᶜ) q) :
   _cu μ U hUo K q hq (coHF2.mk _ q α.1 α.2) =
   _bH F2 U (n - q)
     ((_bI F2 U).toCpx.mkH (n - q)
       ⟨_ck n q hq cU (_b9 α.1),_7 n q hq hcU _⟩
       (_ao hq hcZ hcU hcK α)):=by
 have hcov:∀ x:M,∃ b:Bool,x ∈ (if b then U else K.1ᶜ):=fun x =>
   by_cases (fun hx:x ∈ K.1=>⟨true,K.2.2 hx⟩) (fun hx=>⟨false,hx⟩)
 let hex:=_aG μ (fun b:Bool=>if b then U else K.1ᶜ)
   (fun b=>by cases b <;> [exact K.2.1.isClosed.isOpen_compl;exact hUo]) hcov
 change _bH F2 U (n - q) _=_bH F2 U (n - q) _
 congr 1
 exact _aD hq hUo K.2.2 K.2.1 hex.choose_spec.1 hc_sm hex.choose_spec.2.1 hcZ
   (hex.choose_spec.2.2.trans hμc.symm)
   (_az U n hex.choose) (_X hex.choose_spec.1) hcU hcK α
lemma _bz {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} (μ : SingH F2 n M)
   (U : Set M) (hUo : IsOpen U) {K₁ K₂ : _cs U} (h : K₁.1 ⊆ K₂.1)
   (q : ℕ) (hq:q ≤ n) (x:_cG M K₁.1ᶜ q) :
   _cu μ U hUo K₂ q hq (_bZ (_sCM h) q x) =
   _cu μ U hUo K₁ q hq x:=by
 have hcov:∀ m:M,∃ b:Bool,m ∈ (if b then U else K₂.1ᶜ):=fun m =>
   by_cases (fun hm:m ∈ K₂.1=>⟨true,K₂.2.2 hm⟩) (fun hm=>⟨false,hm⟩)
 obtain ⟨c,hc_sm,hcZ,hμc⟩:=_aG μ (fun b:Bool=>if b then U else K₂.1ᶜ)
   (fun b=>by cases b <;> [exact K₂.2.1.isClosed.isOpen_compl;exact hUo]) hcov
 have hc_sm1:c ∈ _cq F2 (fun b:Bool=>if b then U else K₁.1ᶜ) n:=fun σ hσ => by
   rcases hc_sm σ hσ with ⟨b,hb⟩
   exact ⟨b,by cases b <;> [exact hb.trans (_sCM h);exact hb]⟩
 let cU:=_bq U n c
 have hcU:=_az U n c
 have hcK₂ := _X hc_sm
 have hcK₁ : c - cU ∈ _ch F2 K₁.1ᶜ n:=fun σ hσ =>
   (hcK₂ σ hσ).trans (_sCM h)
 refine Quotient.inductionOn' x fun α => ?_
 change _cu μ U hUo K₂ q hq _=_cu μ U hUo K₁ q hq (coHF2.mk _ q α.1 α.2)
 rw [_bT μ U hUo K₁ q hq hc_sm1 hcZ hμc hcU hcK₁ α]
 have heq:=_bT μ U hUo K₂ q hq hc_sm hcZ hμc hcU hcK₂
   ⟨α.1.comp (Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ =>
     (hc σ hσ).trans (_sCM h))),by
       apply LinearMap.ext;intro y
       exact Quotient.inductionOn' y fun c=>_lCF α.2 (Submodule.Quotient.mk c)⟩
 exact heq
noncomputable def _bU {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} (μ : SingH F2 n M)
   (U:Set M) (hUo:IsOpen U) (q : ℕ) (hq:q ≤ n) :
   Hc M q U →ₗ[F2] SingH F2 (n - q) U :=
 (_cQ M q U).lift (fun K=>_cu μ U hUo K q hq)
   (fun h x=>_bz μ U hUo h q hq x)
set_option maxHeartbeats 800000 in
lemma _A {M : Type} [TopologicalSpace M] [T2Space M] (K L : Set M)
   (hKc:IsCompact K) (hLc:IsCompact L) (q : ℕ)
   (x:_cG M (K ∪ L)ᶜ q) :
   let hpair_hom:Cpx.Hom (_aX F2 Kᶜ Lᶜ) (RelCpx F2 M (K ∩ L)ᶜ):=_M K L
   let S:=_b1 F2 Kᶜ Lᶜ
   (_aE _ (q+1) (coHF2.pull hpair_hom (q+1) (_bY K L hKc hLc q x))) =
   (_aE _ q x).comp ((show Cpx.Hom (RelCpx F2 M (Kᶜ ∩ Lᶜ)) (RelCpx F2 M (K ∪ L)ᶜ) from
     { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => by have h := hc σ hσ; rwa [Set.compl_union])
       comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }).mapH q |>.comp (S.delta q)):=by
 intro hpair_hom S
 refine Quotient.inductionOn' x fun ⟨α,hα⟩ => ?_
 apply LinearMap.ext;intro z
 induction z using Cpx.H_ind with | h z hz =>
 refine Quotient.inductionOn' z (fun c hz => ?_) hz
 have hdc_sm:_cU F2 M q c ∈ _cq F2 (fun b:Bool=>if b then Kᶜ else Lᶜ) q:=by
   exact (Submodule.Quotient.mk_eq_zero _).mp hz
 rw [_aI,Submodule.mem_sup] at hdc_sm
 rcases hdc_sm with ⟨u,hu,v,hv,huv⟩
 have hlift:S.i.f q (Submodule.Quotient.mk v) =
     (_b0 F2 Kᶜ Lᶜ).d q (Submodule.Quotient.mk c,0):=by
   refine Prod.ext ?_ ?_
   · change (Submodule.Quotient.mk v:(RelCpx F2 M Kᶜ).obj q)=Submodule.Quotient.mk (_cU F2 M q c)
     rw [← huv,← sub_eq_zero,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
     have:v - (u+v) = -u:=by abel
     rw [this];exact Submodule.neg_mem _ hu
   · change (Submodule.Quotient.mk v:(RelCpx F2 M Lᶜ).obj q)=0
     exact (Submodule.Quotient.mk_eq_zero _).mpr hv
 have hδ : S.delta q ((_aX F2 Kᶜ Lᶜ).mkH (q+1) (Quotient.mk'' c) hz) =
     (RelCpx F2 M (Kᶜ ∩ Lᶜ)).mkH q (Submodule.Quotient.mk v)
       (S.lift_mem_Z q (Submodule.Quotient.mk c,0) (Submodule.Quotient.mk v) hlift) :=
   S.delta_mkH q ((Quotient.mk'' c):(_aX F2 Kᶜ Lᶜ).obj (q+1)) hz
     ((Submodule.Quotient.mk c,0):(_b0 F2 Kᶜ Lᶜ).obj (q+1))
     (by
       have h0:S.p.f (q+1) (Submodule.Quotient.mk c,0) =
           (Submodule.Quotient.mk c:(Sing (q+1) M →₀ F2) ⧸
             _cq F2 (fun b:Bool=>if b then Kᶜ else Lᶜ) (q+1)) +
           -(0:(Sing (q+1) M →₀ F2) ⧸
             _cq F2 (fun b:Bool=>if b then Kᶜ else Lᶜ) (q+1)):=rfl
       rw [h0,neg_zero,add_zero];rfl)
     (Submodule.Quotient.mk v) hlift
 have hLHS:(_aE _ (q+1) (coHF2.pull hpair_hom (q+1) (_bY K L hKc hLc q (coHF2.mk _ q α hα))))
     ((_aX F2 Kᶜ Lᶜ).mkH (q+1) (Quotient.mk'' c) hz) =
     _cr K q (_b9 α) (_cU F2 M q c):=by
   dsimp [_bY]
   have hap:=(LinearEquiv.ofBijective (coHF2.pull hpair_hom (q+1))
     (_d _ (_m K L hKc hLc) (q+1))).apply_symm_apply
   exact congrArg (fun z=>_aE _ (q+1) z ((_aX F2 Kᶜ Lᶜ).mkH (q+1) (Quotient.mk'' c) hz)) (hap _)
 rw [show (Quotient.mk'' ⟨α,hα⟩:_cG M (K ∪ L)ᶜ q)=coHF2.mk _ q α hα from rfl]
 rw [hLHS]
 change _=(_aE (RelCpx F2 M (K ∪ L)ᶜ) q (coHF2.mk _ q α hα))
   ((show Cpx.Hom (RelCpx F2 M (Kᶜ ∩ Lᶜ)) (RelCpx F2 M (K ∪ L)ᶜ) from
     { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => by have h := hc σ hσ; rwa [Set.compl_union])
       comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }).mapH q
     (S.delta q ((_aX F2 Kᶜ Lᶜ).mkH (q+1) (Quotient.mk'' c) hz)))
 rw [hδ]
 change _cr K q (_b9 α) (_cU F2 M q c)=_b9 α v
 rw [← huv,map_add,_a0 K q _ hu,zero_add]
 have hαV:∀ w ∈ _ch F2 (K ∪ L)ᶜ q,_b9 α w=0:=fun w hw=>by
   change α (Submodule.Quotient.mk w)=0
   exact (congrArg α ((Submodule.Quotient.mk_eq_zero _).mpr hw)).trans (map_zero α)
 have hc0:=_W K L q (_b9 α) hαV hv
 rw [LinearMap.sub_apply,sub_eq_zero] at hc0
 exact hc0.symm
set_option maxHeartbeats 800000 in
lemma _aW {M : Type} [TopologicalSpace M] [T2Space M]
   {K₁ K₂ L₁ L₂ : Set M} (hK : K₁ ⊆ K₂) (hL : L₁ ⊆ L₂)
   (hK1c:IsCompact K₁) (hK2c:IsCompact K₂) (hL1c:IsCompact L₁) (hL2c:IsCompact L₂)
   (q : ℕ) (x:_cG M (K₁ ∪ L₁)ᶜ q) :
   _bZ (_sCM (_iSI hK hL)) (q+1)
     (_bY K₁ L₁ hK1c hL1c q x) =
   _bY K₂ L₂ hK2c hL2c q
     (_bZ (_sCM (Set.union_subset_union hK hL)) q x):=by
 let hpair2:=_M K₂ L₂
 have hbij:Function.Bijective (coHF2.pull hpair2 (q+1)) :=
   _d _ (_m K₂ L₂ hK2c hL2c) (q+1)
 apply hbij.1
 refine Quotient.inductionOn' x fun ⟨α,hα⟩ => ?_
 let αt:=_b9 α
 have hαV1:∀ c ∈ _ch F2 (K₁ ∪ L₁)ᶜ q,αt c=0:=fun c hc=>by
   change α (Submodule.Quotient.mk c)=0
   exact (congrArg α ((Submodule.Quotient.mk_eq_zero _).mpr hc)).trans (map_zero α)
 have hαV2:∀ c ∈ _ch F2 (K₂ ∪ L₂)ᶜ q,αt c=0:=fun c hc =>
   hαV1 c (fun σ hσ => (hc σ hσ).trans (_sCM (Set.union_subset_union hK hL)))
 have hL_val:∀ z:_cG M (K₁ ∩ L₁)ᶜ (q+1),
     coHF2.pull hpair2 (q+1) (_bZ (_sCM (_iSI hK hL)) (q+1) z) =
     coHF2.pull (show Cpx.Hom (_aX F2 K₂ᶜ L₂ᶜ) (_aX F2 K₁ᶜ L₁ᶜ) from
       { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun c hc => by
           change c ∈ _cq F2 (fun b:Bool=>if b then K₂ᶜ else L₂ᶜ) p at hc
           change c ∈ _cq F2 (fun b:Bool=>if b then K₁ᶜ else L₁ᶜ) p
           rw [_aI,Submodule.mem_sup] at hc ⊢
           rcases hc with ⟨u,hu,v,hv,rfl⟩
           exact ⟨u,fun σ hσ => (hu σ hσ).trans (_sCM hK),
                  v,fun σ hσ => (hv σ hσ).trans (_sCM hL),rfl⟩)
         comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }) (q+1)
       (coHF2.pull (_M K₁ L₁) (q+1) z):=by
   intro z
   change ((coHF2.pull hpair2 (q+1)).comp (coHF2.pull _ (q+1))) z =
     ((coHF2.pull _ (q+1)).comp (coHF2.pull (_M K₁ L₁) (q+1))) z
   rw [← _aR,← _aR]
   have hhom:((show Cpx.Hom (RelCpx F2 M (K₂ ∩ L₂)ᶜ) (RelCpx F2 M (K₁ ∩ L₁)ᶜ) from
         { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ =>
             (hc σ hσ).trans (_sCM (_iSI hK hL)))
           comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }).comp hpair2) =
       ((_M K₁ L₁).comp
         (show Cpx.Hom (_aX F2 K₂ᶜ L₂ᶜ) (_aX F2 K₁ᶜ L₁ᶜ) from
           { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun c hc => by
               change c ∈ _cq F2 (fun b:Bool=>if b then K₂ᶜ else L₂ᶜ) p at hc
               change c ∈ _cq F2 (fun b:Bool=>if b then K₁ᶜ else L₁ᶜ) p
               rw [_aI,Submodule.mem_sup] at hc ⊢
               rcases hc with ⟨u,hu,v,hv,rfl⟩
               exact ⟨u,fun σ hσ => (hu σ hσ).trans (_sCM hK),
                      v,fun σ hσ => (hv σ hσ).trans (_sCM hL),rfl⟩)
             comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl })):=by
     apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro y
     exact Quotient.inductionOn' y fun _=>rfl
   exact _lCF (congrArg (fun φ => coHF2.pull φ (q+1)) hhom) z
 rw [hL_val]
 have h1:=(LinearEquiv.ofBijective (coHF2.pull (_M K₁ L₁) (q+1))
   (_d _ (_m K₁ L₁ hK1c hL1c) (q+1))).apply_symm_apply
 have h2:=(LinearEquiv.ofBijective (coHF2.pull hpair2 (q+1)) hbij).apply_symm_apply
 dsimp [_bY]
 rw [show (coHF2.pull (_M K₁ L₁) (q+1)) _=_ from h1 _,
     show (coHF2.pull hpair2 (q+1)) _=_ from h2 _]
 change (Submodule.Quotient.mk _:coHF2 (_aX F2 K₂ᶜ L₂ᶜ) (q+1))=Submodule.Quotient.mk _
 rw [← sub_eq_zero,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
 let diff:(Sing q M →₀ F2) →ₗ[F2] F2:=_cr K₁ q αt - _cr K₂ q αt
 have hdiff_van:∀ c ∈ _cq F2 (fun b:Bool=>if b then K₂ᶜ else L₂ᶜ) q,diff c=0:=by
   intro c hc;rw [_aI,Submodule.mem_sup] at hc
   rcases hc with ⟨u,hu,v,hv,rfl⟩
   rw [map_add]
   have hu0:diff u=0:=by
     dsimp [diff]
     rw [_a0 K₁ q _ (fun σ hσ => (hu σ hσ).trans (Set.compl_subset_compl.mpr hK)),
         _a0 K₂ q _ hu,sub_self]
   have hv0:diff v=0:=by
     have h1:=_W K₁ L₁ q αt hαV1 (fun σ hσ => (hv σ hσ).trans (_sCM hL))
     have h2:=_W K₂ L₂ q αt hαV2 hv
     rw [LinearMap.sub_apply,sub_eq_zero] at h1 h2
     change _cr K₁ q αt v - _cr K₂ q αt v=0
     rw [← h1,← h2,sub_self]
   simp [hu0,hv0]
 refine ⟨Submodule.liftQ _ diff hdiff_van,LinearMap.ext fun y=>Quotient.inductionOn' y fun c => ?_⟩
 change diff (_cU F2 M q c) =
   _cr K₁ q αt (_cU F2 M q c) - _cr K₂ q αt (_cU F2 M q c)
 rfl
lemma _8 {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
   {U V C : Set M} (hUo : IsOpen U) (hVo : IsOpen V) (hCc : IsCompact C) (hCsub : C ⊆ U ∪ V) :
   ∃ (K:_cs U) (L:_cs V),C=K.1 ∪ L.1:=by
 have hF1:IsClosed (C \ U):=hCc.isClosed.sdiff hUo
 have hF2:IsClosed (C \ V):=hCc.isClosed.sdiff hVo
 have hdisj:Disjoint (C \ U) (C \ V):=Set.disjoint_left.mpr fun x ⟨hxC,hxU⟩ ⟨_,hxV⟩ =>
   (hCsub hxC).elim hxU hxV
 obtain ⟨W₂,W₁,hW2o,hW1o,hF1W2,hF2W1,hWdisj⟩:=normal_separation hF1 hF2 hdisj
 let K:_cs U:=⟨C \ W₂,hCc.diff hW2o,fun x ⟨hxC,hxW2⟩ =>
   by_contra fun hxU=>hxW2 (hF1W2 ⟨hxC,hxU⟩)⟩
 let L:_cs V:=⟨C \ W₁,hCc.diff hW1o,fun x ⟨hxC,hxW1⟩ =>
   by_contra fun hxV=>hxW1 (hF2W1 ⟨hxC,hxV⟩)⟩
 refine ⟨K,L,Set.ext fun x => ?_⟩
 constructor
 · intro hxC;by_cases hxW2:x ∈ W₂
   · exact Or.inr ⟨hxC,fun hxW1=>Set.disjoint_left.mp hWdisj hxW2 hxW1⟩
   · exact Or.inl ⟨hxC,hxW2⟩
 · rintro (⟨hxC,_⟩ | ⟨hxC,_⟩) <;> exact hxC
noncomputable def _cI {M : Type} [TopologicalSpace M] {A B : Set M} (hAB : A ⊆ B) (q : ℕ) :
   Hc M q A →ₗ[F2] Hc M q B :=
 (_cQ M q A).lift
   (fun K=>(_cQ M q B).ofL (⟨K.1,K.2.1,le_trans K.2.2 hAB⟩:_cs B))
   (fun {K₁ K₂} h x => (_cQ M q B).of_map (K₁ := ⟨K₁.1, K₁.2.1, le_trans K₁.2.2 hAB⟩) (K₂ := ⟨K₂.1, K₂.2.1, le_trans K₂.2.2 hAB⟩) h x)
private lemma _U {M : Type} [TopologicalSpace M] {A B C : Set M}
   (h1:A ⊆ B) (h2:B ⊆ C) (q : ℕ) (x:_cG M C q) :
   _bZ h1 q (_bZ h2 q x)=_bZ (le_trans h1 h2) q x:=by
 rw [← LinearMap.comp_apply];dsimp only [_bZ];rw [← _aR]
 exact _lCF (congrArg (fun φ => coHF2.pull φ q) (by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro y
   exact Quotient.inductionOn' y fun _=>rfl)) x
private lemma _bk {M : Type} [TopologicalSpace M] [T2Space M]
   {U V : Set M} (q : ℕ) (C : _cs (U ∪ V)) (K₁ K₂ : _cs U) (L₁ L₂ : _cs V)
   (h1:C.1 ⊆ K₁.1 ∪ L₁.1) (h2:C.1 ⊆ K₂.1 ∪ L₂.1) (x:_cG M C.1ᶜ q) :
   (_cQ M (q+1) (U ∩ V)).of ⟨K₁.1 ∩ L₁.1,K₁.2.1.inter_right L₁.2.1.isClosed,
     _iSI K₁.2.2 L₁.2.2⟩
     (_bY K₁.1 L₁.1 K₁.2.1 L₁.2.1 q (_bZ (_sCM h1) q x)) =
   (_cQ M (q+1) (U ∩ V)).of ⟨K₂.1 ∩ L₂.1,K₂.2.1.inter_right L₂.2.1.isClosed,
     _iSI K₂.2.2 L₂.2.2⟩
     (_bY K₂.1 L₂.1 K₂.2.1 L₂.2.1 q (_bZ (_sCM h2) q x)):=by
 let K₃ : _cs U:=⟨K₁.1 ∪ K₂.1,K₁.2.1.union K₂.2.1,Set.union_subset K₁.2.2 K₂.2.2⟩
 let L₃ : _cs V:=⟨L₁.1 ∪ L₂.1,L₁.2.1.union L₂.2.1,Set.union_subset L₁.2.2 L₂.2.2⟩
 let KL₃ : _cs (U ∩ V):=⟨K₃.1 ∩ L₃.1,K₃.2.1.inter_right L₃.2.1.isClosed,
   _iSI K₃.2.2 L₃.2.2⟩
 have hm1:=_aW (_sUL:K₁.1 ⊆ K₃.1) (_sUL:L₁.1 ⊆ L₃.1)
   K₁.2.1 K₃.2.1 L₁.2.1 L₃.2.1 q (_bZ (_sCM h1) q x)
 have hm2:=_aW (_sUR:K₂.1 ⊆ K₃.1) (_sUR:L₂.1 ⊆ L₃.1)
   K₂.2.1 K₃.2.1 L₂.2.1 L₃.2.1 q (_bZ (_sCM h2) q x)
 rw [_U] at hm1 hm2
 have heq1:(_cQ M (q+1) (U ∩ V)).of ⟨K₁.1 ∩ L₁.1,K₁.2.1.inter_right L₁.2.1.isClosed,
       _iSI K₁.2.2 L₁.2.2⟩
       (_bY K₁.1 L₁.1 K₁.2.1 L₁.2.1 q (_bZ (_sCM h1) q x)) =
     (_cQ M (q+1) (U ∩ V)).of KL₃
       (_bZ (_sCM (_iSI _sUL _sUL:K₁.1 ∩ L₁.1 ⊆ K₃.1 ∩ L₃.1)) (q+1)
         (_bY K₁.1 L₁.1 K₁.2.1 L₁.2.1 q (_bZ (_sCM h1) q x))) :=
   ((_cQ M (q+1) (U ∩ V)).of_map (K₁ := ⟨K₁.1 ∩ L₁.1,K₁.2.1.inter_right L₁.2.1.isClosed,
     _iSI K₁.2.2 L₁.2.2⟩) (K₂ := KL₃)
     (_iSI _sUL _sUL) _).symm
 have heq2:(_cQ M (q+1) (U ∩ V)).of ⟨K₂.1 ∩ L₂.1,K₂.2.1.inter_right L₂.2.1.isClosed,
       _iSI K₂.2.2 L₂.2.2⟩
       (_bY K₂.1 L₂.1 K₂.2.1 L₂.2.1 q (_bZ (_sCM h2) q x)) =
     (_cQ M (q+1) (U ∩ V)).of KL₃
       (_bZ (_sCM (_iSI _sUR _sUR:K₂.1 ∩ L₂.1 ⊆ K₃.1 ∩ L₃.1)) (q+1)
         (_bY K₂.1 L₂.1 K₂.2.1 L₂.2.1 q (_bZ (_sCM h2) q x))) :=
   ((_cQ M (q+1) (U ∩ V)).of_map (K₁ := ⟨K₂.1 ∩ L₂.1,K₂.2.1.inter_right L₂.2.1.isClosed,
     _iSI K₂.2.2 L₂.2.2⟩) (K₂ := KL₃)
     (_iSI _sUR _sUR) _).symm
 rw [heq1,heq2,hm1,hm2]
noncomputable def _cy {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
   (U V:Set M) (hUo:IsOpen U) (hVo:IsOpen V) (q : ℕ) :
   Hc M q (U ∪ V) →ₗ[F2] Hc M (q+1) (U ∩ V) :=
 (_cQ M q (U ∪ V)).lift
   (fun C =>
     let sp:=_8 hUo hVo C.2.1 C.2.2
     let K:=sp.choose;let L:=sp.choose_spec.choose;let hKL:=sp.choose_spec.choose_spec
     let KL:_cs (U ∩ V):=⟨K.1 ∩ L.1,K.2.1.inter_right L.2.1.isClosed,
       _iSI K.2.2 L.2.2⟩
     ((_cQ M (q+1) (U ∩ V)).ofL KL).comp
       ((_bY K.1 L.1 K.2.1 L.2.1 q).comp (_bZ (by rw [← hKL]) q)))
   (fun {C₁ C₂} h x => by
     let sp1:=_8 hUo hVo C₁.2.1 C₁.2.2
     let sp2:=_8 hUo hVo C₂.2.1 C₂.2.2
     have hsub1:C₁.1 ⊆ sp2.choose.1 ∪ sp2.choose_spec.choose.1 :=
       le_trans h (le_of_eq sp2.choose_spec.choose_spec)
     have hcomp:=_U (_sCM (le_of_eq sp2.choose_spec.choose_spec))
       (_sCM h) q x
     have hstep :
         (_cQ M (q+1) (U ∩ V)).of ⟨sp2.choose.1 ∩ sp2.choose_spec.choose.1,
           sp2.choose.2.1.inter_right sp2.choose_spec.choose.2.1.isClosed,
           _iSI sp2.choose.2.2 sp2.choose_spec.choose.2.2⟩
           (_bY sp2.choose.1 sp2.choose_spec.choose.1 sp2.choose.2.1 sp2.choose_spec.choose.2.1 q
             (_bZ (_sCM (le_of_eq sp2.choose_spec.choose_spec)) q
               (_bZ (_sCM h) q x))) =
         (_cQ M (q+1) (U ∩ V)).of ⟨sp2.choose.1 ∩ sp2.choose_spec.choose.1,
           sp2.choose.2.1.inter_right sp2.choose_spec.choose.2.1.isClosed,
           _iSI sp2.choose.2.2 sp2.choose_spec.choose.2.2⟩
           (_bY sp2.choose.1 sp2.choose_spec.choose.1 sp2.choose.2.1 sp2.choose_spec.choose.2.1 q
             (_bZ (_sCM hsub1) q x)) :=
       congrArg _ (congrArg _ hcomp)
     exact hstep.trans (_bk q C₁ sp2.choose sp1.choose sp2.choose_spec.choose sp1.choose_spec.choose
       hsub1 (le_of_eq sp1.choose_spec.choose_spec) x))
lemma _aj {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}
   {U V K L : Set M} (hUo : IsOpen U) (hVo : IsOpen V)
   (hKc:IsCompact K) (hLc:IsCompact L) (hKU:K ⊆ U) (hLV:L ⊆ V)
   (μ : SingH F2 n M) :
   ∃ (c c1 c2 c3 c0:Sing n M →₀ F2) (hcZ:c ∈ (SingCpx F2 M).Z n),
     (SingCpx F2 M).mkH n c hcZ = μ ∧
     c=c1+c2+c3+c0 ∧
     c1 ∈ _ch F2 (U \ L) n ∧
     c2 ∈ _ch F2 (V \ K) n ∧
     c3 ∈ _ch F2 (U ∩ V) n ∧
     c0 ∈ _ch F2 (K ∪ L)ᶜ n:=by
 let 𝒰 : Fin 4 → Set M
   | 0=>U \ L
   | 1=>V \ K
   | 2=>U ∩ V
   | 3=>(K ∪ L)ᶜ
 have hopen:∀ i,IsOpen (𝒰 i):=fun i=>by
   fin_cases i
   · exact hUo.sdiff hLc.isClosed
   · exact hVo.sdiff hKc.isClosed
   · exact hUo.inter hVo
   · exact (hKc.union hLc).isClosed.isOpen_compl
 have hcov:∀ x:M,∃ i,x ∈ 𝒰 i:=fun x=>by
   by_cases hxK:x ∈ K <;> by_cases hxL:x ∈ L
   · exact ⟨2,hKU hxK,hLV hxL⟩
   · exact ⟨0,hKU hxK,hxL⟩
   · exact ⟨1,hLV hxL,hxK⟩
   · exact ⟨3,by rintro (h | h) <;> [exact hxK h;exact hxL h]⟩
 obtain ⟨c,hc_sm,hcZ,hμc⟩:=_aG μ 𝒰 hopen hcov
 classical
 let P1 (σ : Sing n M):Prop:=Set.range σ ⊆ U \ L
 let P2 (σ : Sing n M):Prop:=¬ P1 σ ∧ Set.range σ ⊆ V \ K
 let P3 (σ : Sing n M):Prop:=¬ P1 σ ∧ ¬ P2 σ ∧ Set.range σ ⊆ U ∩ V
 let P0 (σ : Sing n M):Prop:=¬ P1 σ ∧ ¬ P2 σ ∧ ¬ P3 σ
 let c1:=Finsupp.filter P1 c
 let c2:=Finsupp.filter P2 c
 let c3:=Finsupp.filter P3 c
 let c0:=Finsupp.filter P0 c
 refine ⟨c,c1,c2,c3,c0,hcZ,hμc,?_,?_,?_,?_,?_⟩
 · apply Finsupp.ext;intro σ
   simp only [c1,c2,c3,c0,Finsupp.add_apply,Finsupp.filter_apply]
   by_cases h1:P1 σ
   · simp [P2,P3,P0,h1]
   · by_cases h2:P2 σ
     · simp [P3,P0,h1,h2]
     · by_cases h3:P3 σ
       · simp [P0,h1,h2,h3]
       · simp [P0,h1,h2,h3]
 · intro σ hσ;dsimp [c1] at hσ;by_contra h;simp [P1,h] at hσ
 · intro σ hσ;dsimp [c2] at hσ;by_contra h
   have:¬ P2 σ := fun hp=>h hp.2
   simp [this] at hσ
 · intro σ hσ;dsimp [c3] at hσ;by_contra h
   have:¬ P3 σ := fun hp=>h hp.2.2
   simp [this] at hσ
 · intro σ hσ;dsimp [c0] at hσ
   have h0:P0 σ := by by_contra h;simp [h] at hσ
   have hne:c σ ≠ 0:=by simpa [Finsupp.filter_apply,h0] using hσ
   rcases hc_sm σ hne with ⟨i,hi⟩
   fin_cases i
   · exact (h0.1 hi).elim
   · exact (h0.2.1 ⟨h0.1,hi⟩).elim
   · exact (h0.2.2 ⟨h0.1,h0.2.1,hi⟩).elim
   · exact hi
private def _bs {M : Type} [TopologicalSpace M] {A B : Set M} (hAB : A ⊆ B) :
   Cpx.Hom (_bI F2 A).toCpx (_bI F2 B).toCpx where
 f _ := { toFun := fun z => ⟨z.1, fun σ hσ => (z.2 σ hσ).trans hAB⟩,
          map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 comm _ _:=rfl
private lemma _aP {M : Type} [TopologicalSpace M] {A B : Set M} (hAB : A ⊆ B) (q : ℕ)
   (y:(_bI F2 A).toCpx.H q) :
   (SingCpx.map F2 (⟨fun x=>⟨x.1,hAB x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥A,↥B))).mapH q
     (_bH F2 A q y) =
   _bH F2 B q ((_bs hAB).mapH q y):=by
 let f:C(↥A,↥B):=⟨fun x=>⟨x.1,hAB x.2⟩,continuous_subtype_val.subtype_mk _⟩
 have hcomm:Cpx.Hom.comp (_bs hAB) (_bG F2 A) =
     Cpx.Hom.comp (_bG F2 B) (SingCpx.map F2 f):=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro a
   apply Subtype.ext
   change (Finsupp.lmapDomain F2 F2 _ a)=(Finsupp.lmapDomain F2 F2 _ (Finsupp.lmapDomain F2 F2 _ a))
   simp only [Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp]
   rfl
 apply (_bH F2 B q).symm.injective
 rw [LinearEquiv.symm_apply_apply]
 have h1:=_lCF (congrArg (fun g=>Cpx.Hom.mapH g q) hcomm) (_bH F2 A q y)
 rw [Cpx.Hom.mapH_comp,Cpx.Hom.mapH_comp,LinearMap.comp_apply,LinearMap.comp_apply] at h1
 exact h1.symm.trans (congrArg ((_bs hAB).mapH q) ((_bH F2 A q).symm_apply_apply y))
set_option maxHeartbeats 600000 in
lemma _ah {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
   {n : ℕ} (μ : SingH F2 n M) (U V : Set M) (hUo : IsOpen U) (hVo : IsOpen V) :
   let W:=U ∪ V
   let hWo:IsOpen W:=hUo.union hVo
   let hUVo:IsOpen (U ∩ V):=hUo.inter hVo
   let UW : Set W := {x | (x : M) ∈ U}
   let VW : Set W := {x | (x : M) ∈ V}
   let eU:∀ q,SingH F2 q U ≃ₗ[F2] SingH F2 q UW:=fun q=>SingH.ofHomotopyEquiv F2 q
     ({ toFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
        left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
        continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _,
        continuous_invFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }:U ≃ₜ UW).toHomotopyEquiv
   let eV:∀ q,SingH F2 q V ≃ₗ[F2] SingH F2 q VW:=fun q=>SingH.ofHomotopyEquiv F2 q
     ({ toFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
        left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
        continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _,
        continuous_invFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }:V ≃ₜ VW).toHomotopyEquiv
   let eI:∀ q,SingH F2 q ↥(U ∩ V) ≃ₗ[F2] SingH F2 q ↥(UW ∩ VW:Set W):=fun q=>SingH.ofHomotopyEquiv F2 q
     ({ toFun := fun x => ⟨⟨x.1, Or.inl x.2.1⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
        left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
        continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _,
        continuous_invFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ } : ↥(U ∩ V) ≃ₜ ↥(UW ∩ VW:Set W)).toHomotopyEquiv
   let S:=_cR F2 UW VW
   let hincI:∀ q,SingH F2 q ↥(U ∩ V) →ₗ[F2] SingH F2 q U × SingH F2 q V:=fun q =>
     ((SingCpx.map F2 (⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩:C(↥(U ∩ V),↥U))).mapH q).prod
     ((SingCpx.map F2 (⟨fun x=>⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥(U ∩ V),↥V))).mapH q)
   let hincP:∀ q,SingH F2 q U × SingH F2 q V →ₗ[F2] SingH F2 q W:=fun q =>
     ((SingCpx.map F2 (⟨fun x=>⟨x.1,Or.inl x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥U,↥W))).mapH q).coprod
     ((SingCpx.map F2 (⟨fun x=>⟨x.1,Or.inr x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥V,↥W))).mapH q)
   let hδ : ∀ q,SingH F2 (q+1) W →ₗ[F2] SingH F2 q ↥(U ∩ V):=fun q =>
     let hq:=_ak F2 UW VW (hUo.preimage continuous_subtype_val)
       (hVo.preimage continuous_subtype_val) (by ext x;exact ⟨fun _=>trivial,fun _=>x.2⟩)
     (eI q).symm.toLinearMap.comp ((_bH F2 (UW ∩ VW) q).toLinearMap.comp ((S.delta q).comp
       (LinearEquiv.ofBijective _ (hq (q+1))).symm.toLinearMap))
   (∀ q (hq:q ≤ n) (x:Hc M q (U ∩ V)),
     ((_bU μ U hUo q hq).prodMap (_bU μ V hVo q hq))
       (((_cI _iSL q).prod (_cI _iSR q)) x) =
     hincI (n - q) (_bU μ (U ∩ V) hUVo q hq x)) ∧
   (∀ q (hq:q ≤ n) (x:Hc M q U × Hc M q V),
     _bU μ W hWo q hq (((_cI _sUL q).coprod (_cI _sUR q)) x) =
     hincP (n - q) (((_bU μ U hUo q hq).prodMap (_bU μ V hVo q hq)) x)) ∧
   (∀ q (hq:q < n) (x:Hc M q (U ∪ V)),
     _bU μ (U ∩ V) hUVo (q+1) (by omega) (_cy U V hUo hVo q x) =
     hδ (n - (q+1)) (by rw [show n - (q+1)+1=n - q by omega];exact _bU μ W hWo q (by omega) x)):=by
 intro W hWo hUVo UW VW eU eV eI S hincI hincP hδ
 refine ⟨?_,?_,?_⟩
 ·
   intro q hq x
   refine Quotient.inductionOn x fun ⟨KL,α⟩ => ?_
   obtain ⟨c,c1,c2,c3,c0,hcZ,hμc,hc_eq,hc1,hc2,hc3,hc0⟩ :=
     _aj hUo hVo KL.2.1 KL.2.1 (le_trans KL.2.2 _iSL)
       (le_trans KL.2.2 _iSR) μ
   have hc_smI:c ∈ _cq F2 (fun b:Bool=>if b then U ∩ V else (KL.1 ∩ KL.1)ᶜ) n:=by
     have:KL.1 ∩ KL.1=KL.1:=Set.inter_self _
     rw [this];rw [hc_eq]
     exact _sAM _ (_sAM _ (_sAM _
       (fun σ hσ => ⟨false,fun y hy=>(hc1 σ hσ hy).2⟩)
       (fun σ hσ => ⟨false,fun y hy=>(hc2 σ hσ hy).2⟩))
       (fun σ hσ => ⟨true,hc3 σ hσ⟩))
       (fun σ hσ => ⟨false,fun y hy hk=>(hc0 σ hσ hy) (Or.inl hk)⟩)
   have hc_smU:c ∈ _cq F2 (fun b:Bool=>if b then U else KL.1ᶜ) n:=by
     rw [hc_eq]
     exact _sAM _ (_sAM _ (_sAM _
       (fun σ hσ => ⟨true,fun y hy=>(hc1 σ hσ hy).1⟩)
       (fun σ hσ => ⟨false,fun y hy=>(hc2 σ hσ hy).2⟩))
       (fun σ hσ => ⟨true,fun y hy=>(hc3 σ hσ hy).1⟩))
       (fun σ hσ => ⟨false,fun y hy hk=>(hc0 σ hσ hy) (Or.inl hk)⟩)
   have hc_smV:c ∈ _cq F2 (fun b:Bool=>if b then V else KL.1ᶜ) n:=by
     rw [hc_eq]
     exact _sAM _ (_sAM _ (_sAM _
       (fun σ hσ => ⟨false,fun y hy=>(hc1 σ hσ hy).2⟩)
       (fun σ hσ => ⟨true,fun y hy=>(hc2 σ hσ hy).1⟩))
       (fun σ hσ => ⟨true,fun y hy=>(hc3 σ hσ hy).2⟩))
       (fun σ hσ => ⟨false,fun y hy hk=>(hc0 σ hσ hy) (Or.inr hk)⟩)
   refine Quotient.inductionOn' α fun α0=>Prod.ext ?_ ?_
   · have hsq1L:=_bT μ U hUo ⟨KL.1,KL.2.1,le_trans KL.2.2 _iSL⟩ q hq
       (c:=c) (cU:=c1+c3) hc_smU hcZ hμc
       (_sAM _ (fun σ hσ y hy=>(hc1 σ hσ hy).1) (fun σ hσ y hy=>(hc3 σ hσ hy).1))
       (by rw [hc_eq,show c1+c2+c3+c0 - (c1+c3)=c2+c0 by abel]
           exact _sAM _ (fun σ hσ y hy=>(hc2 σ hσ hy).2)
             (fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inl hk))) α0
     have hsq1I:=_bT μ (U ∩ V) hUVo KL q hq
       (c:=c) (cU:=c3) (by simpa [Set.inter_self] using hc_smI) hcZ hμc hc3
       (by rw [hc_eq,show c1+c2+c3+c0 - c3=c1+c2+c0 by abel]
           exact _sAM _ (_sAM _
             (fun σ hσ y hy=>(hc1 σ hσ hy).2) (fun σ hσ y hy=>(hc2 σ hσ hy).2))
             (fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inl hk))) α0
     have hα0V:∀ w ∈ _ch F2 KL.1ᶜ q,_b9 α0.1 w=0:=fun w hw =>
       (congrArg α0.1 ((Submodule.Quotient.mk_eq_zero _).mpr hw)).trans (map_zero α0.1)
     have hc1_zero:_ck n q hq c1 (_b9 α0.1)=0 :=
       _n n q hq (fun σ hσ y hy=>(hc1 σ hσ hy).2) hα0V
     have hc_cap_eq:_ck n q hq (c1+c3) (_b9 α0.1)=_ck n q hq c3 (_b9 α0.1):=by
       rw [_an,hc1_zero,zero_add]
     change _cu μ U hUo ⟨KL.1,KL.2.1,le_trans KL.2.2 _iSL⟩ q hq (coHF2.mk _ q α0.1 α0.2) =
       (SingCpx.map F2 (⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩:C(↥(U ∩ V),↥U))).mapH (n - q)
         (_cu μ (U ∩ V) hUVo KL q hq (coHF2.mk _ q α0.1 α0.2))
     rw [hsq1L,hsq1I,_aP Set.inter_subset_left (n - q)]
     congr 1;change (_bI F2 U).toCpx.mkH (n - q) _ _=(_bI F2 U).toCpx.mkH (n - q) _ _
     congr 1;exact Subtype.ext hc_cap_eq
   · have hsq1R:=_bT μ V hVo ⟨KL.1,KL.2.1,le_trans KL.2.2 _iSR⟩ q hq
       (c:=c) (cU:=c2+c3) hc_smV hcZ hμc
       (_sAM _ (fun σ hσ y hy=>(hc2 σ hσ hy).1) (fun σ hσ y hy=>(hc3 σ hσ hy).2))
       (by rw [hc_eq,show c1+c2+c3+c0 - (c2+c3)=c1+c0 by abel]
           exact _sAM _ (fun σ hσ y hy=>(hc1 σ hσ hy).2)
             (fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inr hk))) α0
     have hsq1I:=_bT μ (U ∩ V) hUVo KL q hq
       (c:=c) (cU:=c3) (by simpa [Set.inter_self] using hc_smI) hcZ hμc hc3
       (by rw [hc_eq,show c1+c2+c3+c0 - c3=c1+c2+c0 by abel]
           exact _sAM _ (_sAM _
             (fun σ hσ y hy=>(hc1 σ hσ hy).2) (fun σ hσ y hy=>(hc2 σ hσ hy).2))
             (fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inr hk))) α0
     have hα0V:∀ w ∈ _ch F2 KL.1ᶜ q,_b9 α0.1 w=0:=fun w hw =>
       (congrArg α0.1 ((Submodule.Quotient.mk_eq_zero _).mpr hw)).trans (map_zero α0.1)
     have hc2_zero:_ck n q hq c2 (_b9 α0.1)=0 :=
       _n n q hq (fun σ hσ y hy=>(hc2 σ hσ hy).2) hα0V
     have hc_cap_eq:_ck n q hq (c2+c3) (_b9 α0.1)=_ck n q hq c3 (_b9 α0.1):=by
       rw [_an,hc2_zero,zero_add]
     change _cu μ V hVo ⟨KL.1,KL.2.1,le_trans KL.2.2 _iSR⟩ q hq (coHF2.mk _ q α0.1 α0.2) =
       (SingCpx.map F2 (⟨fun x=>⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥(U ∩ V),↥V))).mapH (n - q)
         (_cu μ (U ∩ V) hUVo KL q hq (coHF2.mk _ q α0.1 α0.2))
     rw [hsq1R,hsq1I,_aP Set.inter_subset_right (n - q)]
     congr 1;change (_bI F2 V).toCpx.mkH (n - q) _ _=(_bI F2 V).toCpx.mkH (n - q) _ _
     congr 1;exact Subtype.ext hc_cap_eq
 ·
   rintro q hq ⟨xU,xV⟩
   refine Quotient.inductionOn₂ xU xV fun ⟨K,αK⟩ ⟨L,αL⟩ => ?_
   refine Quotient.inductionOn₂' αK αL fun αK0 αL0 => ?_
   obtain ⟨c,c1,c2,c3,c0,hcZ,hμc,hc_eq,hc1,hc2,hc3,hc0⟩ :=
     _aj hUo hVo K.2.1 L.2.1 K.2.2 L.2.2 μ
   have hc_smU:c ∈ _cq F2 (fun b:Bool=>if b then U else K.1ᶜ) n:=by
     rw [hc_eq];exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
       (fun σ hσ => ⟨true,fun y hy=>(hc1 σ hσ hy).1⟩)
       (fun σ hσ => ⟨false,fun y hy=>(hc2 σ hσ hy).2⟩))
       (fun σ hσ => ⟨true,fun y hy=>(hc3 σ hσ hy).1⟩))
       (fun σ hσ => ⟨false,fun y hy hk=>hc0 σ hσ hy (Or.inl hk)⟩)
   have hc_smV:c ∈ _cq F2 (fun b:Bool=>if b then V else L.1ᶜ) n:=by
     rw [hc_eq];exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
       (fun σ hσ => ⟨false,fun y hy=>(hc1 σ hσ hy).2⟩)
       (fun σ hσ => ⟨true,fun y hy=>(hc2 σ hσ hy).1⟩))
       (fun σ hσ => ⟨true,fun y hy=>(hc3 σ hσ hy).2⟩))
       (fun σ hσ => ⟨false,fun y hy hl=>hc0 σ hσ hy (Or.inr hl)⟩)
   have hc_smK:c ∈ _cq F2 (fun b:Bool=>if b then W else K.1ᶜ) n:=fun σ hσ =>
     let ⟨b,hb⟩:=hc_smU σ hσ
     ⟨b,by cases b with | false=>exact hb | true=>exact fun y hy=>Or.inl (hb hy)⟩
   have hc_smL:c ∈ _cq F2 (fun b:Bool=>if b then W else L.1ᶜ) n:=fun σ hσ =>
     let ⟨b,hb⟩:=hc_smV σ hσ
     ⟨b,by cases b with | false=>exact hb | true=>exact fun y hy=>Or.inr (hb hy)⟩
   have hK_eq:_ck n q hq (c1+c2+c3) (_b9 αK0.1) =
       _ck n q hq (c1+c3) (_b9 αK0.1):=by
     have h0:_ck n q hq c2 (_b9 αK0.1)=0 :=
       _n n q hq (fun σ hσ y hy=>(hc2 σ hσ hy).2)
         (fun w hw=>(congrArg αK0.1 ((Submodule.Quotient.mk_eq_zero _).mpr hw)).trans (map_zero αK0.1))
     rw [_an,_an,h0,add_zero,← _an]
   have hL_eq:_ck n q hq (c1+c2+c3) (_b9 αL0.1) =
       _ck n q hq (c2+c3) (_b9 αL0.1):=by
     have h0:_ck n q hq c1 (_b9 αL0.1)=0 :=
       _n n q hq (fun σ hσ y hy=>(hc1 σ hσ hy).2)
         (fun w hw=>(congrArg αL0.1 ((Submodule.Quotient.mk_eq_zero _).mpr hw)).trans (map_zero αL0.1))
     rw [_an,_an,h0,zero_add,← _an]
   simp only [LinearMap.coprod_apply,LinearMap.prodMap_apply,map_add]
   congr 1
   · have h1:=_bT μ W hWo ⟨K.1,K.2.1,le_trans K.2.2 _sUL⟩ q hq
       (c:=c) (cU:=c1+c2+c3) hc_smK hcZ hμc
       (_sAM _ (_sAM _
         (fun σ hσ y hy=>Or.inl (hc1 σ hσ hy).1)
         (fun σ hσ y hy=>Or.inr (hc2 σ hσ hy).1))
         (fun σ hσ y hy=>Or.inl (hc3 σ hσ hy).1))
       (by rw [hc_eq,show c1+c2+c3+c0 - (c1+c2+c3)=c0 by abel]
           exact fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inl hk)) αK0
     have h2:=_bT μ U hUo K q hq
       (c:=c) (cU:=c1+c3) hc_smU hcZ hμc
       (_sAM _ (fun σ hσ y hy=>(hc1 σ hσ hy).1) (fun σ hσ y hy=>(hc3 σ hσ hy).1))
       (by rw [hc_eq,show c1+c2+c3+c0 - (c1+c3)=c2+c0 by abel]
           exact _sAM _ (fun σ hσ y hy=>(hc2 σ hσ hy).2)
             (fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inl hk))) αK0
     change _cu μ W hWo ⟨K.1,K.2.1,le_trans K.2.2 _sUL⟩ q hq (coHF2.mk _ q αK0.1 αK0.2) =
       (SingCpx.map F2 (⟨fun x=>⟨x.1,Or.inl x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥U,↥W))).mapH (n - q)
         (_cu μ U hUo K q hq (coHF2.mk _ q αK0.1 αK0.2))
     rw [h1,h2,_aP Set.subset_union_left (n - q)]
     congr 1;change (_bI F2 W).toCpx.mkH (n - q) _ _=(_bI F2 W).toCpx.mkH (n - q) _ _
     congr 1;exact Subtype.ext hK_eq
   · have h1:=_bT μ W hWo ⟨L.1,L.2.1,le_trans L.2.2 _sUR⟩ q hq
       (c:=c) (cU:=c1+c2+c3) hc_smL hcZ hμc
       (_sAM _ (_sAM _
         (fun σ hσ y hy=>Or.inl (hc1 σ hσ hy).1)
         (fun σ hσ y hy=>Or.inr (hc2 σ hσ hy).1))
         (fun σ hσ y hy=>Or.inl (hc3 σ hσ hy).1))
       (by rw [hc_eq,show c1+c2+c3+c0 - (c1+c2+c3)=c0 by abel]
           exact fun σ hσ y hy hl=>hc0 σ hσ hy (Or.inr hl)) αL0
     have h2:=_bT μ V hVo L q hq
       (c:=c) (cU:=c2+c3) hc_smV hcZ hμc
       (_sAM _ (fun σ hσ y hy=>(hc2 σ hσ hy).1) (fun σ hσ y hy=>(hc3 σ hσ hy).2))
       (by rw [hc_eq,show c1+c2+c3+c0 - (c2+c3)=c1+c0 by abel]
           exact _sAM _ (fun σ hσ y hy=>(hc1 σ hσ hy).2)
             (fun σ hσ y hy hl=>hc0 σ hσ hy (Or.inr hl))) αL0
     change _cu μ W hWo ⟨L.1,L.2.1,le_trans L.2.2 _sUR⟩ q hq (coHF2.mk _ q αL0.1 αL0.2) =
       (SingCpx.map F2 (⟨fun x=>⟨x.1,Or.inr x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥V,↥W))).mapH (n - q)
         (_cu μ V hVo L q hq (coHF2.mk _ q αL0.1 αL0.2))
     rw [h1,h2,_aP Set.subset_union_right (n - q)]
     congr 1;change (_bI F2 W).toCpx.mkH (n - q) _ _=(_bI F2 W).toCpx.mkH (n - q) _ _
     congr 1;exact Subtype.ext hL_eq
 ·
   intro q hq x
   refine Quotient.inductionOn x fun ⟨C,α⟩ => ?_
   obtain ⟨K,L,hKL⟩:=_8 hUo hVo C.2.1 C.2.2
   obtain ⟨c,c1,c2,c3,c0,hcZ,hμc,hc_eq,hc1,hc2,hc3,hc0⟩ :=
     _aj hUo hVo K.2.1 L.2.1 K.2.2 L.2.2 μ
   let KL:_cs (U ∩ V):=⟨K.1 ∩ L.1,K.2.1.inter_right L.2.1.isClosed,
     _iSI K.2.2 L.2.2⟩
   refine Quotient.inductionOn' α fun α0 => ?_
   let αt:=_b9 α0.1
   have hαV:∀ w ∈ _ch F2 (K.1 ∪ L.1)ᶜ q,αt w=0:=fun w hw=>by
     rw [← hKL] at hw;exact (congrArg α0.1 ((Submodule.Quotient.mk_eq_zero _).mpr hw)).trans (map_zero α0.1)
   let αK:=_cr K.1 q αt
   let αL := αt - αK
   have hαKV:∀ w ∈ _ch F2 K.1ᶜ q,αK w=0:=fun _ hw=>_a0 K.1 q αt hw
   have hαLV:∀ w ∈ _ch F2 L.1ᶜ q,αL w=0:=fun _ hw=>_W K.1 L.1 q αt hαV hw
   have hα_sum : αt = αK + αL:=by dsimp [αL];abel
   have hαKd_eq : αK.comp (_cU F2 M q) = αL.comp (_cU F2 M q):=by
     apply LinearMap.ext;intro w
     have h0 : αt (_cU F2 M q w)=0:=_lCF α0.2 (Submodule.Quotient.mk w)
     change αK (_cU F2 M q w) = αt (_cU F2 M q w) - αK (_cU F2 M q w)
     rw [h0,zero_sub,_a9]
   have hαKd_LV:∀ w ∈ _ch F2 L.1ᶜ (q+1),αK.comp (_cU F2 M q) w=0:=fun w hw=>by
     rw [hαKd_eq];exact hαLV _ ((_bI F2 L.1ᶜ).d_mem q hw)
   have hαKd_KV:∀ w ∈ _ch F2 K.1ᶜ (q+1),αK.comp (_cU F2 M q) w=0:=fun w hw =>
     hαKV _ ((_bI F2 K.1ᶜ).d_mem q hw)
   have hc_split:_ck n q (by omega) (c1+c2+c3) αt =
       _ck n q (by omega) (c1+c3) αK+_ck n q (by omega) (c2+c3) αL:=by
     rw [hα_sum,_ag,_an,_an,
         _an,_an,
         _n n q (by omega) (fun σ hσ y hy=>(hc2 σ hσ hy).2) hαKV,
         _n n q (by omega) (fun σ hσ y hy=>(hc1 σ hσ hy).2) hαLV,
         add_zero,zero_add,← _an,← _an]
   have hd_eq:_cU F2 M (n - (q+1)) (_bX (by omega) (_ck n q (by omega) (c1+c3) αK)) =
       _ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)):=by
     rw [_aC n q hq (c1+c3) αK]
     have hd13:_ck (n - 1) q (by omega) (_cU F2 M (n - 1) (_bX (by omega) (c1+c3))) αK=0:=by
       classical
       refine _n _ _ _ ?_ hαKV
       have hreZ:_cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) c)=0:=by
         rcases Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0) with ⟨m,hm⟩
         subst hm;change _cU F2 M m (_bX rfl c)=0;rw [_bo,hcZ]
       have hreK:_bX (by omega:n=(n - 1)+1) (c - (c1+c3)) ∈ _ch F2 K.1ᶜ ((n - 1)+1):=by
         intro τ hτ
         rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with ⟨σ,hσ,rfl⟩
         have:c - (c1+c3)=c2+c0:=by rw [hc_eq];abel
         rw [this] at hσ
         rintro _ ⟨t,rfl⟩
         have hmem20:c2+c0 ∈ _ch F2 K.1ᶜ n :=
           _sAM _ (fun τ hτ y hy=>(hc2 τ hτ hy).2)
             (fun τ hτ y hy hk=>hc0 τ hτ hy (Or.inl hk))
         exact hmem20 σ (_fMS hσ) ⟨_,rfl⟩
       exact _as (U:=K.1) hreZ (by rw [← map_sub];exact hreK)
     rw [hd13,map_zero,zero_add,_an,
         _n n (q+1) (by omega) (fun σ hσ y hy=>(hc1 σ hσ hy).2) hαKd_LV,
         zero_add]
   obtain ⟨β,hβ_eq⟩:∃ β : _cG M (K.1 ∩ L.1)ᶜ (q+1),
       _bY K.1 L.1 K.2.1 L.2.1 q (_bZ (by rw [← hKL]) q (coHF2.mk _ q α0.1 α0.2)) = β := ⟨_,rfl⟩
   refine Quotient.inductionOn' β (fun β0 hβ_eq => ?_) hβ_eq
   have hβ_sub:∃ γ : (Sing q M →₀ F2) →ₗ[F2] F2,
       (∀ w ∈ _ch F2 K.1ᶜ q,γ w=0) ∧
       (∀ w ∈ _ch F2 L.1ᶜ q,γ w=0) ∧
       _b9 β0.1 - αK.comp (_cU F2 M q) = γ.comp (_cU F2 M q):=by
     have hq':=_d _ (_m K.1 L.1 K.2.1 L.2.1) (q+1)
     have hp:=((LinearEquiv.ofBijective _ hq').apply_symm_apply _).symm.trans
       (congrArg (coHF2.pull (_M K.1 L.1) (q+1)) hβ_eq)
     have hαZ_t : αt.comp (_cU F2 M q)=0:=LinearMap.ext fun w =>
       _lCF α0.2 (Submodule.Quotient.mk w)
     let βQ:_cv (_aX F2 K.1ᶜ L.1ᶜ) (q+1) :=
       Submodule.liftQ _ (αK.comp (_cU F2 M q))
         (fun _ hc=>_L K.1 L.1 q αt hαZ_t hαV hc)
     have hβQZ : βQ ∈ _cO (_aX F2 K.1ᶜ L.1ᶜ) (q+1):=LinearMap.ext fun w =>
       Quotient.inductionOn' w fun z=>by
         change αK ((_cU F2 M q ∘ₗ _cU F2 M (q+1)) z)=0
         rw [LinearMap.congr_fun (_aN F2 M q) z];exact map_zero αK
     let βR:_cv (_aX F2 K.1ᶜ L.1ᶜ) (q+1) :=
       β0.1.comp ((_M K.1 L.1).f (q+1))
     have hβRZ : βR ∈ _cO (_aX F2 K.1ᶜ L.1ᶜ) (q+1) :=
       LinearMap.ext fun w =>
         (congrArg β0.1 ((_M K.1 L.1).comm (q+1) w)).trans
           (_lCF β0.2 ((_M K.1 L.1).f (q+2) w))
     have hmemB:(⟨βR,hβRZ⟩:_cO (_aX F2 K.1ᶜ L.1ᶜ) (q+1)) - ⟨βQ,hβQZ⟩ ∈
         _cl (_aX F2 K.1ᶜ L.1ᶜ) (q+1):=by
       exact (Submodule.Quotient.eq _).mp hp.symm
     rcases hmemB with ⟨γQ,hγQ⟩
     let γ := γQ.comp (_cq F2 (fun b:Bool=>if b then K.1ᶜ else L.1ᶜ) q).mkQ
     refine ⟨γ,fun w hw=>(congrArg γQ ((Submodule.Quotient.mk_eq_zero _).mpr (fun σ hσ => ⟨true,hw σ hσ⟩))).trans (map_zero γQ),
                fun w hw=>(congrArg γQ ((Submodule.Quotient.mk_eq_zero _).mpr (fun σ hσ => ⟨false,hw σ hσ⟩))).trans (map_zero γQ),
                LinearMap.ext fun w=>(_lCF hγQ (Submodule.Quotient.mk w)).symm⟩
   rcases hβ_sub with ⟨γ,hγK,hγL,hγ_eq⟩
   have hc3_diff:_ck n (q+1) (by omega) c3 (_b9 β0.1) -
       _ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)) =
       _cU F2 M (n - (q+1)) (_bX (by omega) (_ck n q (by omega) c3 γ)):=by
     have hsub_r:_ck n (q+1) (by omega) c3 (_b9 β0.1) -
         _ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)) =
         _ck n (q+1) (by omega) c3 (γ.comp (_cU F2 M q)):=by
       have hsum_α : _b9 β0.1 - αK.comp (_cU F2 M q)=_b9 β0.1 + αK.comp (_cU F2 M q) :=
         LinearMap.ext fun w=>_aA (_b9 β0.1 w) (αK.comp (_cU F2 M q) w)
       rw [← hγ_eq,hsum_α,_ag,_aA]
     rw [hsub_r,_aC n q hq c3 γ]
     have hd3:_ck (n - 1) q (by omega) (_cU F2 M (n - 1) (_bX (by omega) c3)) γ = 0:=by
       classical
       have hsum:c3=c - (c1+c2+c0):=by rw [hc_eq];abel
       have hreZ:_cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) c)=0:=by
         rcases Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0) with ⟨m,hm⟩
         subst hm;change _cU F2 M m (_bX rfl c)=0;rw [_bo,hcZ]
       have hdc3:_cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) c3) =
           _cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) c1) +
           _cU F2 M (n - 1) (_bX (by omega:n=(n - 1)+1) (c2+c0)):=by
         rw [hsum,map_sub,map_sub,hreZ,zero_sub,_a9,
             show c1+c2+c0=c1+(c2+c0) by abel,map_add,map_add]
       rw [hdc3,_an]
       have h1:_ck (n - 1) q (by omega) (_cU F2 M (n - 1) (_bX (by omega) c1)) γ = 0 :=
         _n _ _ _ ((_bI F2 L.1ᶜ).d_mem (n - 1) (by
           intro τ hτ
           rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with ⟨σ,hσ,rfl⟩
           rintro _ ⟨t,rfl⟩;exact (hc1 σ (_fMS hσ) ⟨_,rfl⟩).2)) hγL
       have h2:_ck (n - 1) q (by omega) (_cU F2 M (n - 1) (_bX (by omega) (c2+c0))) γ = 0 :=
         _n _ _ _ ((_bI F2 K.1ᶜ).d_mem (n - 1) (by
           intro τ hτ
           rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with ⟨σ,hσ,rfl⟩
           rintro _ ⟨t,rfl⟩
           have hmem20:c2+c0 ∈ _ch F2 K.1ᶜ n :=
             _sAM _ (fun τ hτ y hy=>(hc2 τ hτ hy).2)
               (fun τ hτ y hy hk=>hc0 τ hτ hy (Or.inl hk))
           exact hmem20 σ (_fMS hσ) ⟨_,rfl⟩)) hγK
       rw [h1,h2,add_zero]
     rw [hd3,map_zero,zero_add]
   have hsm_W:c ∈ _cq F2 (fun b:Bool=>if b then W else C.1ᶜ) n:=by
     rw [hc_eq,hKL];exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
       (fun σ hσ => ⟨true,fun y hy=>Or.inl (hc1 σ hσ hy).1⟩)
       (fun σ hσ => ⟨true,fun y hy=>Or.inr (hc2 σ hσ hy).1⟩))
       (fun σ hσ => ⟨true,fun y hy=>Or.inl (hc3 σ hσ hy).1⟩))
       (fun σ hσ => ⟨false,hc0 σ hσ⟩)
   have hsm_KL:c ∈ _cq F2 (fun b:Bool=>if b then U ∩ V else KL.1ᶜ) n:=by
     rw [hc_eq];exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
       (fun σ hσ => ⟨false,fun y hy hk=>(hc1 σ hσ hy).2 hk.2⟩)
       (fun σ hσ => ⟨false,fun y hy hk=>(hc2 σ hσ hy).2 hk.1⟩))
       (fun σ hσ => ⟨true,hc3 σ hσ⟩))
       (fun σ hσ => ⟨false,fun y hy hk=>hc0 σ hσ hy (Or.inl hk.1)⟩)
   have hcapW:=_bT μ W hWo C q (by omega) hsm_W hcZ hμc
     (_sAM _ (_sAM _
       (fun σ hσ y hy=>Or.inl (hc1 σ hσ hy).1) (fun σ hσ y hy=>Or.inr (hc2 σ hσ hy).1))
       (fun σ hσ y hy=>Or.inl (hc3 σ hσ hy).1))
     (by rw [hc_eq,hKL,show c1+c2+c3+c0 - (c1+c2+c3)=c0 by abel];exact hc0) α0
   have hcapKL:=_bT μ (U ∩ V) hUVo KL (q+1) (by omega) hsm_KL hcZ hμc hc3
     (by rw [hc_eq,show c1+c2+c3+c0 - c3=c1+c2+c0 by abel]
         exact _sAM _ (_sAM _
           (fun σ hσ y hy hk=>(hc1 σ hσ hy).2 hk.2) (fun σ hσ y hy hk=>(hc2 σ hσ hy).2 hk.1))
           (fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inl hk.1))) β0
   change _bU μ (U ∩ V) hUVo (q+1) (by omega)
     (_cy U V hUo hVo q ((_cQ M q (U ∪ V)).of C (coHF2.mk _ q α0.1 α0.2)))=_
   have hδ_val:_cy U V hUo hVo q ((_cQ M q (U ∪ V)).of C (coHF2.mk _ q α0.1 α0.2)) =
       (_cQ M (q+1) (U ∩ V)).of KL (coHF2.mk _ (q+1) β0.1 β0.2) :=
     (_bk q C _ K _ L
       (le_of_eq (_8 hUo hVo C.2.1 C.2.2).choose_spec.choose_spec)
       (le_of_eq hKL) (coHF2.mk _ q α0.1 α0.2)).trans (congrArg _ hβ_eq)
   have hD_KL:_bU μ (U ∩ V) hUVo (q+1) (by omega)
       ((_cQ M (q+1) (U ∩ V)).of KL (coHF2.mk _ (q+1) β0.1 β0.2)) =
       _cu μ (U ∩ V) hUVo KL (q+1) (by omega) (coHF2.mk _ (q+1) β0.1 β0.2):=rfl
   have hD_W:_bU μ W hWo q (by omega)
       (Quotient.mk'' ⟨C,Quotient.mk'' α0⟩) =
       _cu μ W hWo C q (by omega) (coHF2.mk _ q α0.1 α0.2):=rfl
   rw [hδ_val,hD_KL,hcapKL,hD_W,hcapW]
   have hdeg_eq:n - (q+1)+1=n - q:=by omega
   let p:=n - (q+1)
   have hre_mem : ∀ {T : Set M} {a b : ℕ} (hab : a = b) {u : Sing a M →₀ F2},
       u ∈ _ch F2 T a → _bX hab u ∈ _ch F2 T b:=by
     rintro T a _ rfl u hu;simpa [_bo] using hu
   have hre_add : ∀ {a b : ℕ} (hab : a = b) (u v : Sing a M →₀ F2),
       _bX hab (u+v)=_bX hab u+_bX hab v:=by
     rintro a _ rfl u v;simp [_bo]
   have haU_mem:_ck n q (by omega) (c1+c3) αK ∈ _ch F2 U (n - q) :=
     _7 n q (by omega)
       (_sAM _ (fun σ hσ y hy=>(hc1 σ hσ hy).1) (fun σ hσ y hy=>(hc3 σ hσ hy).1)) αK
   have haV_mem:_ck n q (by omega) (c2+c3) αL ∈ _ch F2 V (n - q) :=
     _7 n q (by omega)
       (_sAM _ (fun σ hσ y hy=>(hc2 σ hσ hy).1) (fun σ hσ y hy=>(hc3 σ hσ hy).2)) αL
   have haW_mem:_ck n q (by omega) (c1+c2+c3) αt ∈ _ch F2 W (n - q) :=
     _7 n q (by omega)
       (_sAM _ (_sAM _
         (fun σ hσ y hy=>Or.inl (hc1 σ hσ hy).1) (fun σ hσ y hy=>Or.inr (hc2 σ hσ hy).1))
         (fun σ hσ y hy=>Or.inl (hc3 σ hσ hy).1)) αt
   have hc3_mem_d:_ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)) ∈ _ch F2 (U ∩ V) p :=
     _7 n (q+1) (by omega) hc3 _
   let liftW (T:Set M) (hT:T ⊆ W) (d : ℕ) (a:Sing d M →₀ F2) (ha:a ∈ _ch F2 T d) :
       Sing d W →₀ F2 :=
     (SingCpx.map F2 (⟨fun y=>⟨y.1,hT y.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥T,↥W))).f d
       ((_Q F2 T d).2 ⟨a,ha⟩).choose
   have hliftW_spec:∀ T hT d a ha,
       (SingCpx.map F2 (_bR W)).f d (liftW T hT d a ha)=a:=fun T hT d a ha=>by
     dsimp [liftW,SingCpx.map]
     simp only [← Finsupp.mapDomain_comp]
     have hs:=((_Q F2 T d).2 ⟨a,ha⟩).choose_spec
     exact congrArg Subtype.val hs
   have hliftW_mem:∀ T (hT:T ⊆ W) (TW:Set W) (hTW:∀ y:W,(y:M) ∈ T → y ∈ TW)
       d a ha,liftW T hT d a ha ∈ _ch F2 TW d:=fun T hT TW hTW d a ha σ hσ => by
     classical
     dsimp [liftW,SingCpx.map,Finsupp.lmapDomain_apply] at hσ
     rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hσ)) with ⟨τ,_,rfl⟩
     rintro _ ⟨t,rfl⟩;exact hTW ⟨(τ t).1,hT (τ t).2⟩ (τ t).2
   have hinjW:∀ d,Function.Injective ((SingCpx.map F2 (_bR W)).f d):=fun d u v huv=>by
     have hinjS:Function.Injective (Sing.map (_bR W) (p:=d)):=fun s1 s2 hs=>by
       ext t;exact congrArg (fun f:Sing d M=>f t) hs
     exact Finsupp.mapDomain_injective hinjS huv
   have hliftW_d:∀ T hT d a ha,
       _cU F2 W d (liftW T hT (d+1) a ha) =
       liftW T hT d (_cU F2 M d a) ((_bI F2 T).d_mem d ha):=fun T hT d a ha=>by
     apply hinjW d
     change (SingCpx.map F2 (_bR W)).f d ((SingCpx F2 W).d d (liftW T hT (d+1) a ha))=_
     rw [(SingCpx.map F2 (_bR W)).comm d,hliftW_spec]
     exact (hliftW_spec T hT d (_cU F2 M d a) ((_bI F2 T).d_mem d ha)).symm
   let aU:=liftW U _sUL (p+1)
     (_bX hdeg_eq.symm (_ck n q (by omega) (c1+c3) αK)) (hre_mem hdeg_eq.symm haU_mem)
   let aV:=liftW V _sUR (p+1)
     (_bX hdeg_eq.symm (_ck n q (by omega) (c2+c3) αL)) (hre_mem hdeg_eq.symm haV_mem)
   let aW:=liftW W le_rfl (p+1)
     (_bX hdeg_eq.symm (_ck n q (by omega) (c1+c2+c3) αt)) (hre_mem hdeg_eq.symm haW_mem)
   let aUV:=liftW (U ∩ V) (le_trans _iSL _sUL) p
     (_ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q))) hc3_mem_d
   have haU_UW:aU ∈ _ch F2 UW (p+1):=hliftW_mem U _ UW (fun _ h=>h) _ _ _
   have haV_VW:aV ∈ _ch F2 VW (p+1):=hliftW_mem V _ VW (fun _ h=>h) _ _ _
   have haUV_m:aUV ∈ _ch F2 (UW ∩ VW) p:=hliftW_mem (U ∩ V) _ (UW ∩ VW) (fun _ h=>h) _ _ _
   have hsum_eq:aU+aV=aW:=by
     apply hinjW (p+1)
     rw [map_add,hliftW_spec,hliftW_spec,hliftW_spec,← hre_add,hc_split]
   have hd_aU:_cU F2 W p aU=aUV:=by
     apply hinjW p
     change (SingCpx.map F2 (_bR W)).f p ((SingCpx F2 W).d p aU)=_
     rw [(SingCpx.map F2 (_bR W)).comm p,hliftW_spec]
     exact hd_eq.trans (hliftW_spec (U ∩ V) (le_trans _iSL _sUL) p _ hc3_mem_d).symm
   have hd_sum:_cU F2 W p (aU+aV)=0:=by
     rw [hsum_eq,hliftW_d]
     apply hinjW p
     refine (hliftW_spec W le_rfl p _ _).trans ?_
     rw [map_zero]
     have hre_dZ : ∀ {k : ℕ} (hk : p + 1 = k) (u : Sing k M →₀ F2) (hu : u ∈ _ch F2 W k),
         (⟨u,hu⟩:(_bI F2 W).sub k) ∈ (_bI F2 W).toCpx.Z k →
         _cU F2 M p (_bX hk.symm u)=0:=by
       rintro k rfl u hu hZ;rw [_bo];exact congrArg Subtype.val hZ
     have hcZ':=_ao (by omega:q ≤ n) hcZ
       (_sAM _ (_sAM _
         (fun σ hσ y hy=>Or.inl (hc1 σ hσ hy).1) (fun σ hσ y hy=>Or.inr (hc2 σ hσ hy).1))
         (fun σ hσ y hy=>Or.inl (hc3 σ hσ hy).1))
       (by rw [hc_eq,hKL,show c1+c2+c3+c0 - (c1+c2+c3)=c0 by abel];exact hc0) α0
     exact hre_dZ hdeg_eq _ _ hcZ'
   have hsum_mem:aU+aV ∈ (_bQ F2 (fun b:Bool=>if b then UW else VW)).sub (p+1) :=
     _sAM _ (fun σ hσ => ⟨true,haU_UW σ hσ⟩) (fun σ hσ => ⟨false,haV_VW σ hσ⟩)
   have hlift_p:S.p.f (p+1) (⟨aU,haU_UW⟩,⟨aV,haV_VW⟩)=⟨aU+aV,hsum_mem⟩:=by
     apply Subtype.ext;change aU - aV=aU+aV;exact _aA aU aV
   have hlift_i:S.i.f p ⟨aUV,haUV_m⟩=(_cB F2 UW VW).d p (⟨aU,haU_UW⟩,⟨aV,haV_VW⟩):=by
     apply Prod.ext
     · exact Subtype.ext hd_aU.symm
     · apply Subtype.ext
       have hd_add:_cU F2 W p aU+_cU F2 W p aV=0:=by rwa [← map_add]
       have:_cU F2 W p aV=_cU F2 W p aU:=by
         calc _cU F2 W p aV=_cU F2 W p aU+(_cU F2 W p aU+_cU F2 W p aV):=by
               rw [← add_assoc,_bK,zero_add]
           _=_cU F2 W p aU:=by rw [hd_add,add_zero]
       change aUV=_cU F2 W p aV
       rw [this,hd_aU]
   have hδ_res:S.delta p ((_bQ F2 (fun b:Bool=>if b then UW else VW)).toCpx.mkH (p+1)
       ⟨aU+aV,hsum_mem⟩ (Subtype.ext hd_sum)) =
       (_bI F2 (UW ∩ VW)).toCpx.mkH p ⟨aUV,haUV_m⟩
         (S.lift_mem_Z p (⟨aU,haU_UW⟩,⟨aV,haV_VW⟩) ⟨aUV,haUV_m⟩ hlift_i) :=
     S.delta_mkH p _ _ (⟨aU,haU_UW⟩,⟨aV,haV_VW⟩) hlift_p ⟨aUV,haUV_m⟩ hlift_i
   have hZ_β : (⟨_ck n (q+1) (by omega) c3 (_b9 β0.1),
       _7 n (q+1) (by omega) hc3 _⟩:(_bI F2 (U ∩ V)).sub p) ∈
       (_bI F2 (U ∩ V)).toCpx.Z p :=
     _ao (by omega:q+1 ≤ n) hcZ hc3
       (by rw [hc_eq,show c1+c2+c3+c0 - c3=c1+c2+c0 by abel]
           exact _sAM _ (_sAM _
             (fun σ hσ y hy hk=>(hc1 σ hσ hy).2 hk.2) (fun σ hσ y hy hk=>(hc2 σ hσ hy).2 hk.1))
             (fun σ hσ y hy hk=>hc0 σ hσ hy (Or.inl hk.1))) β0
   have hZ_d:(⟨_ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)),hc3_mem_d⟩ :
       (_bI F2 (U ∩ V)).sub p) ∈ (_bI F2 (U ∩ V)).toCpx.Z p:=by
     let βsub:(_bI F2 (U ∩ V)).toCpx.obj p :=
       ⟨_ck n (q+1) (by omega) c3 (_b9 β0.1),_7 n (q+1) (by omega) hc3 _⟩
     let dsub:(_bI F2 (U ∩ V)).toCpx.obj p :=
       ⟨_ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)),hc3_mem_d⟩
     let γsub:(_bI F2 (U ∩ V)).toCpx.obj (p+1) :=
       ⟨_bX hdeg_eq.symm (_ck n q (by omega) c3 γ),
         hre_mem hdeg_eq.symm (_7 n q (by omega) hc3 γ)⟩
     have hsub:dsub = βsub - (_bI F2 (U ∩ V)).toCpx.d p γsub :=
       Subtype.ext (by
         change _ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)) =
           _ck n (q+1) (by omega) c3 (_b9 β0.1) -
             _cU F2 M p (_bX hdeg_eq.symm (_ck n q (by omega) c3 γ))
         rw [← hc3_diff];abel)
     change dsub ∈ (_bI F2 (U ∩ V)).toCpx.Z p
     rw [hsub]
     exact Submodule.sub_mem _ hZ_β (Cpx.B_le_Z _ p ⟨γsub,rfl⟩)
   have hZ_W:(⟨_ck n q (by omega) (c1+c2+c3) αt,haW_mem⟩ :
       (_bI F2 W).sub (n - q)) ∈ (_bI F2 W).toCpx.Z (n - q) :=
     _ao (by omega:q ≤ n) hcZ
       (_sAM _ (_sAM _
         (fun σ hσ y hy=>Or.inl (hc1 σ hσ hy).1) (fun σ hσ y hy=>Or.inr (hc2 σ hσ hy).1))
         (fun σ hσ y hy=>Or.inl (hc3 σ hσ hy).1))
       (by rw [hc_eq,hKL,show c1+c2+c3+c0 - (c1+c2+c3)=c0 by abel];exact hc0) α0
   have hUV_eq:(_bI F2 (U ∩ V)).toCpx.mkH p
       ⟨_ck n (q+1) (by omega) c3 (_b9 β0.1),_7 n (q+1) (by omega) hc3 _⟩ hZ_β =
       (_bI F2 (U ∩ V)).toCpx.mkH p
       ⟨_ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)),hc3_mem_d⟩ hZ_d :=
     (Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mpr
       ⟨⟨_bX hdeg_eq.symm (_ck n q (by omega) c3 γ),
         hre_mem hdeg_eq.symm (_7 n q (by omega) hc3 γ)⟩,Subtype.ext hc3_diff.symm⟩
   have hcast_eq:(Eq.mpr (congrArg (fun d=>SingH F2 d W) hdeg_eq) (_bH F2 W (n - q)
       ((_bI F2 W).toCpx.mkH (n - q) ⟨_ck n q (by omega) (c1+c2+c3) αt,haW_mem⟩ hZ_W))) =
       (SingCpx F2 W).mkH (p+1) aW (show _cU F2 W p aW=0 by rw [← hsum_eq];exact hd_sum):=by
     have hkey:∀ (m r : ℕ) (hk:m+1=r) (u:Sing r M →₀ F2) (hu:u ∈ _ch F2 W r)
         (hZ:(⟨u,hu⟩:(_bI F2 W).sub r) ∈ (_bI F2 W).toCpx.Z r),
         Eq.mpr (congrArg (fun d=>SingH F2 d W) hk)
           (_bH F2 W r ((_bI F2 W).toCpx.mkH r ⟨u,hu⟩ hZ)) =
         (SingCpx F2 W).mkH (m+1) (liftW W le_rfl (m+1) (_bX hk.symm u) (hre_mem hk.symm hu)) (by
           change _cU F2 W m _=0
           apply hinjW m
           change (SingCpx.map F2 (_bR W)).f m ((SingCpx F2 W).d m _)=_
           rw [(SingCpx.map F2 (_bR W)).comm m,hliftW_spec,map_zero]
           subst hk;rw [_bo];exact congrArg Subtype.val hZ):=by
       rintro m r hk u hu hZ;subst hk
       change _bH F2 W (m+1) _=_
       apply (_bH F2 W (m+1)).symm.injective
       rw [LinearEquiv.symm_apply_apply]
       change _=(_bG F2 W).mapH (m+1)
         ((SingCpx F2 W).mkH (m+1) (liftW W le_rfl (m+1) (_bX rfl u) _) _)
       rw [Cpx.Hom.mapH_mkH];congr 1
       exact Subtype.ext ((hliftW_spec W le_rfl (m+1) (_bX rfl u) _).trans (_bo u)).symm
     exact hkey p (n - q) hdeg_eq (_ck n q (by omega) (c1+c2+c3) αt) haW_mem hZ_W
   have hmatch:(LinearEquiv.ofBijective _ (_ak F2 UW VW
         (hUo.preimage continuous_subtype_val) (hVo.preimage continuous_subtype_val)
         (by ext y;exact ⟨fun _=>trivial,fun _=>y.2⟩) (p+1))).symm
       (Eq.mpr (congrArg (fun d=>SingH F2 d W) hdeg_eq) (_bH F2 W (n - q)
         ((_bI F2 W).toCpx.mkH (n - q) ⟨_ck n q (by omega) (c1+c2+c3) αt,haW_mem⟩ hZ_W))) =
       (_bQ F2 (fun b:Bool=>if b then UW else VW)).toCpx.mkH (p+1)
         ⟨aU+aV,hsum_mem⟩ (Subtype.ext hd_sum):=by
     apply (LinearEquiv.ofBijective _ (_ak F2 UW VW
         (hUo.preimage continuous_subtype_val) (hVo.preimage continuous_subtype_val)
         (by ext y;exact ⟨fun _=>trivial,fun _=>y.2⟩) (p+1))).injective
     rw [LinearEquiv.apply_symm_apply,hcast_eq]
     change (SingCpx F2 W).mkH (p+1) aW _=(SingCpx F2 W).mkH (p+1) (aU+aV) _
     congr 1;exact hsum_eq.symm
   change _bH F2 (U ∩ V) p _=(eI p).symm (_bH F2 (UW ∩ VW) p (S.delta p _))
   rw [hUV_eq]
   have hstep_δ : (eI p).symm (_bH F2 (UW ∩ VW) p (S.delta p
       ((LinearEquiv.ofBijective _ (_ak F2 UW VW
         (hUo.preimage continuous_subtype_val) (hVo.preimage continuous_subtype_val)
         (by ext y;exact ⟨fun _=>trivial,fun _=>y.2⟩) (p+1))).symm
         (Eq.mpr (congrArg (fun d=>SingH F2 d W) hdeg_eq) (_bH F2 W (n - q)
           ((_bI F2 W).toCpx.mkH (n - q) ⟨_ck n q (by omega) (c1+c2+c3) αt,haW_mem⟩ hZ_W)))))) =
       (eI p).symm (_bH F2 (UW ∩ VW) p ((_bI F2 (UW ∩ VW)).toCpx.mkH p ⟨aUV,haUV_m⟩
         (S.lift_mem_Z p (⟨aU,haU_UW⟩,⟨aV,haV_VW⟩) ⟨aUV,haUV_m⟩ hlift_i))) :=
     congrArg (fun z=>(eI p).symm (_bH F2 (UW ∩ VW) p z))
       ((congrArg (S.delta p) hmatch).trans hδ_res)
   refine Eq.trans ?_ hstep_δ.symm
   apply (eI p).injective;rw [LinearEquiv.apply_symm_apply]
   have hcompI:(eI p) (_bH F2 (U ∩ V) p
       ((_bI F2 (U ∩ V)).toCpx.mkH p
         ⟨_ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)),hc3_mem_d⟩ hZ_d)) =
       _bH F2 (UW ∩ VW) p ((_bI F2 (UW ∩ VW)).toCpx.mkH p ⟨aUV,haUV_m⟩
         (S.lift_mem_Z p (⟨aU,haU_UW⟩,⟨aV,haV_VW⟩) ⟨aUV,haUV_m⟩ hlift_i)):=by
     apply (_bH F2 (UW ∩ VW) p).symm.injective
     rw [LinearEquiv.symm_apply_apply]
     change (_bG F2 (UW ∩ VW)).mapH p (eI p (_bH F2 (U ∩ V) p _))=_
     let liftHom:Cpx.Hom (_bI F2 (U ∩ V)).toCpx (_bI F2 (UW ∩ VW)).toCpx :=
       { f := fun d => { toFun := fun z => ⟨liftW (U ∩ V) (le_trans _iSL _sUL) d z.1 z.2,
                           hliftW_mem (U ∩ V) _ (UW ∩ VW) (fun _ h=>h) d z.1 z.2⟩
                         map_add':=fun u v=>Subtype.ext (hinjW d (by
                           refine (hliftW_spec (U ∩ V) _ d (u.1+v.1) _).trans ?_
                           exact (congrArg₂ (· + ·) (hliftW_spec (U ∩ V) _ d u.1 u.2).symm
                             (hliftW_spec (U ∩ V) _ d v.1 v.2).symm).trans (map_add _ _ _).symm))
                         map_smul':=fun r u=>Subtype.ext (hinjW d (by
                           refine (hliftW_spec (U ∩ V) _ d (r • u.1) _).trans ?_
                           exact (congrArg (r • ·) (hliftW_spec (U ∩ V) _ d u.1 u.2).symm).trans (map_smul _ _ _).symm)) }
         comm:=fun d z=>Subtype.ext (hliftW_d (U ∩ V) _ d z.1 z.2).symm }
     have hcommI:Cpx.Hom.comp (_bG F2 (UW ∩ VW))
         (SingCpx.map F2 (⟨fun y=>⟨⟨y.1,Or.inl y.2.1⟩,y.2⟩,
           (continuous_subtype_val.subtype_mk _).subtype_mk _⟩:C(↥(U ∩ V),↥(UW ∩ VW:Set W)))) =
         Cpx.Hom.comp liftHom (_bG F2 (U ∩ V)):=by
       apply Cpx.Hom.ext;funext d;apply LinearMap.ext;intro u
       apply Subtype.ext;apply hinjW d
       refine Eq.trans ?_ (hliftW_spec (U ∩ V) _ d _ _).symm
       change (Finsupp.lmapDomain F2 F2 _ (Finsupp.lmapDomain F2 F2 _ (Finsupp.lmapDomain F2 F2 _ u))) =
         (Finsupp.lmapDomain F2 F2 _ u)
       simp only [Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp];rfl
     have h1:=_lCF (congrArg (fun g=>Cpx.Hom.mapH g p) hcommI)
       (_bH F2 (U ∩ V) p ((_bI F2 (U ∩ V)).toCpx.mkH p
         ⟨_ck n (q+1) (by omega) c3 (αK.comp (_cU F2 M q)),hc3_mem_d⟩ hZ_d))
     rw [Cpx.Hom.mapH_comp,Cpx.Hom.mapH_comp,LinearMap.comp_apply,LinearMap.comp_apply] at h1
     rw [show (_bG F2 (U ∩ V)).mapH p (_bH F2 (U ∩ V) p _)=_ from
       (_bH F2 (U ∩ V) p).symm_apply_apply _] at h1
     exact h1
   exact hcompI
set_option maxHeartbeats 400000 in
lemma _bb {M : Type} [TopologicalSpace M] [T2Space M] (K L : Set M)
   (hKc:IsCompact K) (hLc:IsCompact L) (q : ℕ) :
   let hI:_cG M (K ∩ L)ᶜ q →ₗ[F2] _cG M Kᶜ q × _cG M Lᶜ q :=
     (_bZ (_sCM _iSL) q).prod
     (_bZ (_sCM _iSR) q)
   let hP:_cG M Kᶜ q × _cG M Lᶜ q →ₗ[F2] _cG M (K ∪ L)ᶜ q :=
     (_bZ (_sCM _sUL) q).coprod
     (_bZ (_sCM _sUR) q)
   let hδ := _bY K L hKc hLc q
   (LinearMap.range hI=LinearMap.ker hP) ∧
   (LinearMap.range hP=LinearMap.ker hδ) ∧
   (LinearMap.range hδ = LinearMap.ker
     ((_bZ (_sCM _iSL) (q+1)).prod
      (_bZ (_sCM _iSR) (q+1)))):=by
 intro hI hP hδ
 let S:=_b1 F2 Kᶜ Lᶜ
 let hpair_hom:=_M K L
 have hpair_qi:=_m K L hKc hLc
 let eU:∀ m,_cG M (K ∪ L)ᶜ m ≃ₗ[F2] Module.Dual F2 ((RelCpx F2 M (Kᶜ ∩ Lᶜ)).H m):=fun m =>
   let eEq:(RelCpx F2 M (Kᶜ ∩ Lᶜ)).H m ≃ₗ[F2] (RelCpx F2 M (K ∪ L)ᶜ).H m :=
     LinearEquiv.ofBijective _ (_C (Set.compl_union K L).symm m)
   (_aE (RelCpx F2 M (K ∪ L)ᶜ) m).trans
     { toFun := fun φ => φ.comp eEq.toLinearMap
       invFun:=fun ψ => ψ.comp eEq.symm.toLinearMap
       left_inv:=fun φ => LinearMap.ext fun z=>by simp
       right_inv:=fun ψ => LinearMap.ext fun z=>by simp
       map_add':=fun _ _=>rfl
       map_smul':=fun _ _=>rfl }
 let eB:∀ m,(_cG M Kᶜ m × _cG M Lᶜ m) ≃ₗ[F2] Module.Dual F2 ((_b0 F2 Kᶜ Lᶜ).H m):=fun m =>
   let eprod:(_b0 F2 Kᶜ Lᶜ).H m ≃ₗ[F2] RelH F2 m M Kᶜ × RelH F2 m M Lᶜ :=
     let pF:Cpx.Hom (_b0 F2 Kᶜ Lᶜ) (RelCpx F2 M Kᶜ) :=
       { f := fun p => LinearMap.fst F2 ((RelCpx F2 M Kᶜ).obj p) ((RelCpx F2 M Lᶜ).obj p), comm := fun _ _ => rfl }
     let pS:Cpx.Hom (_b0 F2 Kᶜ Lᶜ) (RelCpx F2 M Lᶜ) :=
       { f := fun p => LinearMap.snd F2 ((RelCpx F2 M Kᶜ).obj p) ((RelCpx F2 M Lᶜ).obj p), comm := fun _ _ => rfl }
     LinearEquiv.ofBijective ((pF.mapH m).prod (pS.mapH m))
       ⟨fun a b h=>by
         induction a using Cpx.H_ind with | h x hx=>induction b using Cpx.H_ind with | h y hy =>
         rw [Cpx.mkH_eq_mkH_iff]
         have h1:=(Cpx.mkH_eq_mkH_iff (RelCpx F2 M Kᶜ) m x.1 y.1
           (by cases m <;> [exact trivial;exact congrArg Prod.fst hx])
           (by cases m <;> [exact trivial;exact congrArg Prod.fst hy])).mp (congrArg Prod.fst h)
         have h2:=(Cpx.mkH_eq_mkH_iff (RelCpx F2 M Lᶜ) m x.2 y.2
           (by cases m <;> [exact trivial;exact congrArg Prod.snd hx])
           (by cases m <;> [exact trivial;exact congrArg Prod.snd hy])).mp (congrArg Prod.snd h)
         rcases h1 with ⟨w1,hw1⟩;rcases h2 with ⟨w2,hw2⟩
         exact ⟨(w1,w2),Prod.ext hw1 hw2⟩,
        fun ⟨a,b⟩=>by
         induction a using Cpx.H_ind with | h x hx=>induction b using Cpx.H_ind with | h y hy =>
         exact ⟨(_b0 F2 Kᶜ Lᶜ).mkH m (x,y) (by cases m <;> [exact trivial;exact Prod.ext hx hy]),
           Prod.ext (Cpx.Hom.mapH_mkH pF m _ _) (Cpx.Hom.mapH_mkH pS m _ _)⟩⟩
   { toFun := fun ⟨α, β⟩ => ((_aE _ m α).coprod (_aE _ m β)).comp eprod.toLinearMap
     invFun:=fun φ =>
       let ψ := φ.comp eprod.symm.toLinearMap
       ((_aE _ m).symm (ψ.comp (LinearMap.inl _ _ _)),
        (_aE _ m).symm (ψ.comp (LinearMap.inr _ _ _)))
     left_inv:=fun ⟨α,β⟩=>Prod.ext
       ((_aE _ m).injective (LinearMap.ext fun x=>by simp))
       ((_aE _ m).injective (LinearMap.ext fun y=>by simp))
     right_inv:=fun φ => LinearMap.ext fun z=>by
       dsimp only
       simp only [LinearEquiv.apply_symm_apply,LinearMap.comp_apply,LinearMap.coprod_apply,
         LinearMap.inl_apply,LinearMap.inr_apply]
       rw [← map_add,← map_add]
       simp
     map_add':=fun ⟨α₁,β₁⟩ ⟨α₂,β₂⟩=>LinearMap.ext fun z=>by
       change (_aE _ m (α₁ + α₂)) (eprod z).1+(_aE _ m (β₁ + β₂)) (eprod z).2 =
              ((_aE _ m α₁) (eprod z).1+(_aE _ m β₁) (eprod z).2) +
              ((_aE _ m α₂) (eprod z).1+(_aE _ m β₂) (eprod z).2)
       simp only [map_add,LinearMap.add_apply];abel
     map_smul':=fun r ⟨α,β⟩=>LinearMap.ext fun z=>by
       change (_aE _ m (r • α)) (eprod z).1+(_aE _ m (r • β)) (eprod z).2 =
         r * ((_aE _ m α) (eprod z).1+(_aE _ m β) (eprod z).2)
       simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_add] }
 let eI:∀ m,_cG M (K ∩ L)ᶜ m ≃ₗ[F2] Module.Dual F2 ((_aX F2 Kᶜ Lᶜ).H m):=fun m =>
   (_aE (RelCpx F2 M (K ∩ L)ᶜ) m).trans
     { toFun := fun φ => φ.comp (hpair_hom.mapH m)
       invFun:=fun ψ => ψ.comp (LinearEquiv.ofBijective _ (hpair_qi m)).symm.toLinearMap
       left_inv:=fun φ => LinearMap.ext fun z =>
         congrArg φ ((LinearEquiv.ofBijective _ (hpair_qi m)).apply_symm_apply z)
       right_inv:=fun ψ => LinearMap.ext fun z =>
         congrArg ψ ((LinearEquiv.ofBijective _ (hpair_qi m)).symm_apply_apply z)
       map_add':=fun _ _=>rfl
       map_smul':=fun _ _=>rfl }
 let hIm:∀ m,_cG M (K ∩ L)ᶜ m →ₗ[F2] _cG M Kᶜ m × _cG M Lᶜ m:=fun m =>
   (_bZ (_sCM _iSL) m).prod
   (_bZ (_sCM _iSR) m)
 let hPm:∀ m,_cG M Kᶜ m × _cG M Lᶜ m →ₗ[F2] _cG M (K ∪ L)ᶜ m:=fun m =>
   (_bZ (_sCM _sUL) m).coprod
   (_bZ (_sCM _sUR) m)
 have hcomm_I:∀ m x,eB m (hIm m x)=(eI m x).comp (S.p.mapH m):=fun m x=>by
   refine Quotient.inductionOn' x fun α => LinearMap.ext fun z => ?_
   induction z using Cpx.H_ind with | h z hz =>
   rcases z with ⟨a,b⟩
   rcases Quotient.exists_rep a with ⟨ca,rfl⟩
   rcases Quotient.exists_rep b with ⟨cb,rfl⟩
   change _b9 α.1 ca+_b9 α.1 cb=_b9 α.1 (ca + -cb)
   rw [map_add,map_neg,_a9]
 have hcomm_P:∀ m x,eU m (hPm m x)=(eB m x).comp (S.i.mapH m):=fun m ⟨x,y⟩=>by
   refine Quotient.inductionOn' x fun α => Quotient.inductionOn' y fun β => LinearMap.ext fun z => ?_
   induction z using Cpx.H_ind with | h c hc =>
   rcases Quotient.exists_rep c with ⟨cc,rfl⟩
   change (_b9 α.1 cc+_b9 β.1 cc)=_b9 α.1 cc+_b9 β.1 cc
   rfl
 have hcomm_δ : ∀ x,eI (q+1) (hδ x)=(eU q x).comp (S.delta q):=fun x =>
   LinearMap.ext fun z=>by
     have h:=_lCF (_A K L hKc hLc q x) z
     change (_aE (RelCpx F2 M (K ∩ L)ᶜ) (q+1) (_bY K L hKc hLc q x)) (hpair_hom.mapH (q+1) z) =
       (_aE (RelCpx F2 M (K ∪ L)ᶜ) q x) (_cp F2 (by rw [Set.compl_union]) q (S.delta q z))
     have hlhs:(_aE (RelCpx F2 M (K ∩ L)ᶜ) (q+1) (_bY K L hKc hLc q x)) (hpair_hom.mapH (q+1) z) =
         (_aE (_aX F2 Kᶜ Lᶜ) (q+1) (coHF2.pull hpair_hom (q+1) (_bY K L hKc hLc q x))) z:=by
       refine Quotient.inductionOn' (_bY K L hKc hLc q x) fun α => ?_
       induction z using Cpx.H_ind with | h w hw=>rfl
     refine hlhs.trans (h.trans ?_)
     change (_aE (RelCpx F2 M (K ∪ L)ᶜ) q x) _ =
       (_aE (RelCpx F2 M (K ∪ L)ᶜ) q x) _
     congr 1
 refine ⟨?_,?_,?_⟩
 · ext ⟨x,y⟩;constructor
   · rintro ⟨z,hz⟩;rw [← hz];change hPm q (hIm q z)=0
     apply (eU q).injective;rw [map_zero,hcomm_P,hcomm_I,LinearMap.comp_assoc]
     have:(S.p.mapH q).comp (S.i.mapH q)=0:=LinearMap.ext fun w =>
       LinearMap.mem_ker.mp ((SetLike.ext_iff.mp (S.exact_B q) _).mp ⟨w,rfl⟩)
     rw [this,LinearMap.comp_zero]
   · intro hxy;rw [LinearMap.mem_ker] at hxy
     have h0:(eB q (x,y)).comp (S.i.mapH q)=0:=by rw [← hcomm_P,hxy,map_zero]
     rcases (_bg (S.i.mapH q) (S.p.mapH q) (S.exact_B q) (eB q (x,y))).mp h0 with ⟨ψ,hψ⟩
     exact ⟨(eI q).symm ψ,(eB q).injective (by rw [hcomm_I,(eI q).apply_symm_apply,hψ])⟩
 · ext x;constructor
   · rintro ⟨⟨a,b⟩,hab⟩;rw [← hab];change hδ (hPm q (a,b))=0
     apply (eI (q+1)).injective;rw [map_zero,hcomm_δ,hcomm_P,LinearMap.comp_assoc]
     have:(S.i.mapH q).comp (S.delta q)=0:=LinearMap.ext fun w =>
       LinearMap.mem_ker.mp ((SetLike.ext_iff.mp (S.exact_A q) _).mp ⟨w,rfl⟩)
     rw [this,LinearMap.comp_zero]
   · intro hx;rw [LinearMap.mem_ker] at hx
     have h0:(eU q x).comp (S.delta q)=0:=by rw [← hcomm_δ,hx,map_zero]
     rcases (_bg (S.delta q) (S.i.mapH q) (S.exact_A q) (eU q x)).mp h0 with ⟨ψ,hψ⟩
     exact ⟨(eB q).symm ψ,(eU q).injective (by rw [hcomm_P,(eB q).apply_symm_apply,hψ])⟩
 · ext x;constructor
   · rintro ⟨z,hz⟩;rw [← hz];change hIm (q+1) (hδ z)=0
     apply (eB (q+1)).injective;rw [map_zero,hcomm_I,hcomm_δ,LinearMap.comp_assoc]
     have:(S.delta q).comp (S.p.mapH (q+1))=0:=LinearMap.ext fun w =>
       LinearMap.mem_ker.mp ((SetLike.ext_iff.mp (S.exact_C q) _).mp ⟨w,rfl⟩)
     rw [this,LinearMap.comp_zero]
   · intro hx;rw [LinearMap.mem_ker] at hx
     have h0:(eI (q+1) x).comp (S.p.mapH (q+1))=0:=by rw [← hcomm_I,hx,map_zero]
     rcases (_bg (S.p.mapH (q+1)) (S.delta q) (S.exact_C q) (eI (q+1) x)).mp h0 with ⟨ψ,hψ⟩
     exact ⟨(eU q).symm ψ,(eI (q+1)).injective (by rw [hcomm_δ,(eU q).apply_symm_apply,hψ])⟩
set_option maxHeartbeats 600000 in
lemma _bO {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
   (U V:Set M) (hUo:IsOpen U) (hVo:IsOpen V) (q : ℕ) :
   let hI:Hc M q (U ∩ V) →ₗ[F2] Hc M q U × Hc M q V :=
     (_cI _iSL q).prod (_cI _iSR q)
   let hP:Hc M q U × Hc M q V →ₗ[F2] Hc M q (U ∪ V) :=
     (_cI _sUL q).coprod (_cI _sUR q)
   let hδ := _cy U V hUo hVo q
   (LinearMap.range hI=LinearMap.ker hP) ∧
   (LinearMap.range hP=LinearMap.ker hδ) ∧
   (LinearMap.range hδ = LinearMap.ker
     ((_cI _iSL (q+1)).prod (_cI _iSR (q+1)))) ∧
   Function.Injective ((_cI (M:=M) (A:=U ∩ V) (B:=U) _iSL 0).prod
     (_cI (M:=M) (A:=U ∩ V) (B:=V) _iSR 0)):=by
 intro hI hP hδ
 have hrc_comp : ∀ {A B C : Set M} (h1 : A ⊆ B) (h2 : B ⊆ C) (r : ℕ) (w : _cG M C r),
     _bZ h1 r (_bZ h2 r w)=_bZ (le_trans h1 h2) r w:=fun h1 h2 r w=>by
   rw [← LinearMap.comp_apply];dsimp only [_bZ];rw [← _aR]
   exact _lCF (congrArg (fun φ => coHF2.pull φ r) (by
     apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro y
     exact Quotient.inductionOn' y fun _=>rfl)) w
 have hrc_id : ∀ {A : Set M} (r : ℕ) (w : _cG M A r),
     _bZ (le_refl A) r w = w := fun {A} r w => by
   refine Quotient.inductionOn' w fun α => ?_
   change coHF2.mk (RelCpx F2 M A) r _ _=coHF2.mk (RelCpx F2 M A) r α.1 α.2
   congr 1
   exact LinearMap.ext fun y=>Quotient.inductionOn' y fun _=>rfl
 have hδ_indep:∀ (C:_cs (U ∪ V)) (K₁ K₂ : _cs U) (L₁ L₂ : _cs V)
     (h1:C.1 ⊆ K₁.1 ∪ L₁.1) (h2:C.1 ⊆ K₂.1 ∪ L₂.1) (w:_cG M C.1ᶜ q),
     (_cQ M (q+1) (U ∩ V)).of ⟨K₁.1 ∩ L₁.1,K₁.2.1.inter_right L₁.2.1.isClosed,_iSI K₁.2.2 L₁.2.2⟩
       (_bY K₁.1 L₁.1 K₁.2.1 L₁.2.1 q (_bZ (_sCM h1) q w)) =
     (_cQ M (q+1) (U ∩ V)).of ⟨K₂.1 ∩ L₂.1,K₂.2.1.inter_right L₂.2.1.isClosed,_iSI K₂.2.2 L₂.2.2⟩
       (_bY K₂.1 L₂.1 K₂.2.1 L₂.2.1 q (_bZ (_sCM h2) q w)):=by
   intro C K₁ K₂ L₁ L₂ h1 h2 w
   let K₃ : _cs U:=⟨K₁.1 ∪ K₂.1,K₁.2.1.union K₂.2.1,Set.union_subset K₁.2.2 K₂.2.2⟩
   let L₃ : _cs V:=⟨L₁.1 ∪ L₂.1,L₁.2.1.union L₂.2.1,Set.union_subset L₁.2.2 L₂.2.2⟩
   let KL₃ : _cs (U ∩ V):=⟨K₃.1 ∩ L₃.1,K₃.2.1.inter_right L₃.2.1.isClosed,_iSI K₃.2.2 L₃.2.2⟩
   have hm1:=_aW (_sUL:K₁.1 ⊆ K₃.1) (_sUL:L₁.1 ⊆ L₃.1)
     K₁.2.1 K₃.2.1 L₁.2.1 L₃.2.1 q (_bZ (_sCM h1) q w)
   have hm2:=_aW (_sUR:K₂.1 ⊆ K₃.1) (_sUR:L₂.1 ⊆ L₃.1)
     K₂.2.1 K₃.2.1 L₂.2.1 L₃.2.1 q (_bZ (_sCM h2) q w)
   rw [hrc_comp] at hm1 hm2
   calc _=(_cQ M (q+1) (U ∩ V)).of KL₃ (_bZ (_sCM
               (_iSI _sUL _sUL)) (q+1) _) :=
             ((_cQ M (q+1) (U ∩ V)).of_map (K₁ := ⟨K₁.1 ∩ L₁.1,K₁.2.1.inter_right L₁.2.1.isClosed,_iSI K₁.2.2 L₁.2.2⟩)
               (K₂ := KL₃) (_iSI _sUL _sUL) _).symm
     _=(_cQ M (q+1) (U ∩ V)).of KL₃ (_bY K₃.1 L₃.1 K₃.2.1 L₃.2.1 q _):=congrArg _ hm1
     _=(_cQ M (q+1) (U ∩ V)).of KL₃ (_bZ (_sCM
               (_iSI _sUR _sUR)) (q+1) _):=congrArg _ hm2.symm
     _=_:=(_cQ M (q+1) (U ∩ V)).of_map (K₁ := ⟨K₂.1 ∩ L₂.1,K₂.2.1.inter_right L₂.2.1.isClosed,_iSI K₂.2.2 L₂.2.2⟩)
               (K₂ := KL₃) (_iSI _sUR _sUR) _
 refine ⟨?_,?_,?_,?_⟩
 · ext ⟨xU,xV⟩;constructor
   · rintro ⟨z,hz⟩;rw [← hz];change hP (hI z)=0
     refine Quotient.inductionOn z fun ⟨KL,α⟩ => ?_
     change (_cQ M q (U ∪ V)).of ⟨KL.1,KL.2.1,le_trans KL.2.2 (le_trans _iSL _sUL)⟩ α +
            (_cQ M q (U ∪ V)).of ⟨KL.1,KL.2.1,le_trans KL.2.2 (le_trans _iSR _sUR)⟩ α = 0
     exact _bK _
   · intro hxy;rw [LinearMap.mem_ker] at hxy
     refine Quotient.inductionOn₂ xU xV (fun ⟨K,α⟩ ⟨L,β⟩ hxy => ?_) hxy
     let KU:_cs (U ∪ V):=⟨K.1 ∪ L.1,K.2.1.union L.2.1,Set.union_subset_union K.2.2 L.2.2⟩
     have h0:(_cQ M q (U ∪ V)).of KU
         (_bZ (_sCM _sUL) q α +
          _bZ (_sCM _sUR) q β)=0:=by
       rw [← hxy];apply Quotient.sound
       refine ⟨KU,Set.union_subset _sUL _sUR,le_rfl,?_⟩
       simp only [map_add,(_cQ M q (U ∪ V)).map_id];rfl
     rcases ((_cQ M q (U ∪ V)).of_eq_zero_iff KU _).mp h0 with ⟨C,hKU_C,hC0⟩
     obtain ⟨K',L',hKL'⟩:=_8 hUo hVo C.2.1 C.2.2
     let K2:_cs U:=⟨K.1 ∪ K'.1,K.2.1.union K'.2.1,Set.union_subset K.2.2 K'.2.2⟩
     let L2:_cs V:=⟨L.1 ∪ L'.1,L.2.1.union L'.2.1,Set.union_subset L.2.2 L'.2.2⟩
     have hC_sub:C.1 ⊆ K2.1 ∪ L2.1:=by rw [hKL'];exact Set.union_subset_union Set.subset_union_right Set.subset_union_right
     let α2:=_bZ (_sCM (_sUL:K.1 ⊆ K2.1)) q α
     let β2:=_bZ (_sCM (_sUL:L.1 ⊆ L2.1)) q β
     have hKL2_0:_bZ (_sCM _sUL) q α2 +
         _bZ (_sCM _sUR) q β2=0:=by
       have hcomp:_bZ (_sCM hC_sub) q
           (_bZ (_sCM hKU_C) q
             (_bZ (_sCM _sUL) q α +
              _bZ (_sCM _sUR) q β))=0 :=
         (congrArg (_bZ (_sCM hC_sub) q) hC0).trans (map_zero _)
       have hcomp' :
           _bZ (_sCM (le_trans (_sUL:K.1 ⊆ KU.1) (le_trans hKU_C hC_sub))) q α +
           _bZ (_sCM (le_trans (_sUR:L.1 ⊆ KU.1) (le_trans hKU_C hC_sub))) q β = 0 :=
         calc _=_bZ (_sCM (le_trans hKU_C hC_sub)) q
                    (_bZ (_sCM _sUL) q α) +
                  _bZ (_sCM (le_trans hKU_C hC_sub)) q
                    (_bZ (_sCM _sUR) q β) :=
                     congrArg₂ (· + ·) (hrc_comp _ _ q _).symm (hrc_comp _ _ q _).symm
           _=_bZ (_sCM (le_trans hKU_C hC_sub)) q
                 (_bZ (_sCM _sUL) q α +
                  _bZ (_sCM _sUR) q β):=(map_add _ _ _).symm
           _=_bZ (_sCM hC_sub) q
                 (_bZ (_sCM hKU_C) q
                   (_bZ (_sCM _sUL) q α +
                    _bZ (_sCM _sUR) q β)):=(hrc_comp _ _ q _).symm
           _=0:=hcomp
       exact (congrArg₂ (· + ·)
         (hrc_comp (_sCM (_sUL:K2.1 ⊆ K2.1 ∪ L2.1))
           (_sCM (_sUL:K.1 ⊆ K2.1)) q (α : _cG M K.1ᶜ q))
         (hrc_comp (_sCM (_sUR:L2.1 ⊆ K2.1 ∪ L2.1))
           (_sCM (_sUL:L.1 ⊆ L2.1)) q (β : _cG M L.1ᶜ q))).trans hcomp'
     have hex:=(_bb K2.1 L2.1 K2.2.1 L2.2.1 q).1
     have hmem:(α2,β2) ∈ LinearMap.range
         ((_bZ (_sCM _iSL) q).prod
          (_bZ (_sCM _iSR) q)):=by
       rw [hex];exact hKL2_0
     rcases hmem with ⟨γ,hγ⟩
     let KL2:_cs (U ∩ V):=⟨K2.1 ∩ L2.1,K2.2.1.inter_right L2.2.1.isClosed,_iSI K2.2.2 L2.2.2⟩
     refine ⟨(_cQ M q (U ∩ V)).of KL2 γ,Prod.ext ?_ ?_⟩
     · calc (hI ((_cQ M q (U ∩ V)).of KL2 γ)).1
           = (_cQ M q U).of K2 (_bZ (_sCM _iSL) q γ) :=
               ((_cQ M q U).of_map (K₁ := ⟨KL2.1,KL2.2.1,le_trans KL2.2.2 _iSL⟩) (K₂ := K2)
                 _iSL γ).symm
         _=(_cQ M q U).of K2 α2:=congrArg _ (congrArg Prod.fst hγ)
         _=(_cQ M q U).of K α := (_cQ M q U).of_map (K₁ := K) (K₂ := K2) _sUL α
     · calc (hI ((_cQ M q (U ∩ V)).of KL2 γ)).2
           = (_cQ M q V).of L2 (_bZ (_sCM _iSR) q γ) :=
               ((_cQ M q V).of_map (K₁ := ⟨KL2.1,KL2.2.1,le_trans KL2.2.2 _iSR⟩) (K₂ := L2)
                 _iSR γ).symm
         _=(_cQ M q V).of L2 β2:=congrArg _ (congrArg Prod.snd hγ)
         _=(_cQ M q V).of L β := (_cQ M q V).of_map (K₁ := L) (K₂ := L2) _sUL β
 · ext x;constructor
   · rintro ⟨⟨xU,xV⟩,hxy⟩;rw [← hxy];change hδ (hP (xU,xV))=0
     refine Quotient.inductionOn₂ xU xV fun ⟨K,α⟩ ⟨L,β⟩ => ?_
     let KL:_cs (U ∩ V):=⟨K.1 ∩ L.1,K.2.1.inter_right L.2.1.isClosed,_iSI K.2.2 L.2.2⟩
     let C:_cs (U ∪ V):=⟨K.1 ∪ L.1,K.2.1.union L.2.1,Set.union_subset_union K.2.2 L.2.2⟩
     have hP_eq:hP ((_cQ M q U).of K α,(_cQ M q V).of L β) =
         (_cQ M q (U ∪ V)).of C
           (_bZ (_sCM _sUL) q α +
            _bZ (_sCM _sUR) q β):=by
       calc (_cQ M q (U ∪ V)).of ⟨K.1,K.2.1,le_trans K.2.2 _sUL⟩ α +
             (_cQ M q (U ∪ V)).of ⟨L.1,L.2.1,le_trans L.2.2 _sUR⟩ β
           = (_cQ M q (U ∪ V)).of C (_bZ (_sCM _sUL) q α) +
             (_cQ M q (U ∪ V)).of C (_bZ (_sCM _sUR) q β) :=
               congrArg₂ (· + ·)
                 ((_cQ M q (U ∪ V)).of_map (K₁ := ⟨K.1,K.2.1,le_trans K.2.2 _sUL⟩) (K₂ := C)
                   _sUL α).symm
                 ((_cQ M q (U ∪ V)).of_map (K₁ := ⟨L.1,L.2.1,le_trans L.2.2 _sUR⟩) (K₂ := C)
                   _sUR β).symm
         _=_:=((_cQ M q (U ∪ V)).ofL C).map_add _ _ |>.symm
     refine (congrArg hδ hP_eq).trans ?_
     let sp:=_8 hUo hVo C.2.1 C.2.2
     have hsum:=hδ_indep C sp.choose K sp.choose_spec.choose L
       (le_of_eq sp.choose_spec.choose_spec) le_rfl
       (_bZ (_sCM _sUL) q α +
        _bZ (_sCM _sUR) q β)
     refine hsum.trans ?_
     have h0:_bY K.1 L.1 K.2.1 L.2.1 q
         (_bZ (_sCM _sUL) q α +
          _bZ (_sCM _sUR) q β)=0:=by
       rw [← LinearMap.mem_ker,← (_bb K.1 L.1 K.2.1 L.2.1 q).2.1]
       exact ⟨(α,β),rfl⟩
     have hid_eq:=hrc_id q
       (_bZ (_sCM _sUL) q α +
        _bZ (_sCM _sUR) q β)
     rw [hid_eq,h0];exact ((_cQ M (q+1) (U ∩ V)).ofL KL).map_zero
   · intro hx;rw [LinearMap.mem_ker] at hx
     refine Quotient.inductionOn x (fun ⟨C,α⟩ hx => ?_) hx
     obtain ⟨K,L,hKL⟩:=_8 hUo hVo C.2.1 C.2.2
     let KL:_cs (U ∩ V):=⟨K.1 ∩ L.1,K.2.1.inter_right L.2.1.isClosed,_iSI K.2.2 L.2.2⟩
     have h0:(_cQ M (q+1) (U ∩ V)).of KL
         (_bY K.1 L.1 K.2.1 L.2.1 q (_bZ (by rw [← hKL]) q α))=0:=by
       let sp:=_8 hUo hVo C.2.1 C.2.2
       exact (hδ_indep C K sp.choose L sp.choose_spec.choose (le_of_eq hKL)
         (le_of_eq sp.choose_spec.choose_spec) α).trans hx
     rcases ((_cQ M (q+1) (U ∩ V)).of_eq_zero_iff KL _).mp h0 with ⟨D,hKL_D,hD0⟩
     let K2:_cs U:=⟨K.1 ∪ D.1,K.2.1.union D.2.1,Set.union_subset K.2.2 (le_trans D.2.2 _iSL)⟩
     let L2:_cs V:=⟨L.1 ∪ D.1,L.2.1.union D.2.1,Set.union_subset L.2.2 (le_trans D.2.2 _iSR)⟩
     have hD_sub:D.1 ⊆ K2.1 ∩ L2.1:=Set.subset_inter _sUR _sUR
     have hδ0:_bY K2.1 L2.1 K2.2.1 L2.2.1 q
         (_bZ (Set.compl_subset_compl.mpr (by rw [hKL];exact Set.union_subset_union Set.subset_union_left Set.subset_union_left)) q α)=0:=by
       have hrel:=_aW (_sUL:K.1 ⊆ K2.1) (_sUL:L.1 ⊆ L2.1)
         K.2.1 K2.2.1 L.2.1 L2.2.1 q (_bZ (by rw [← hKL]) q α)
       have hstep1:=congrArg (_bY K2.1 L2.1 K2.2.1 L2.2.1 q)
         (hrc_comp (_sCM (Set.union_subset_union _sUL _sUL))
           (by rw [← hKL]) q α).symm
       have hstep2:=(hrc_comp (_sCM hD_sub) (_sCM hKL_D) (q+1)
         (_bY K.1 L.1 K.2.1 L.2.1 q (_bZ (by rw [← hKL]) q α))).symm
       have hstep3:=(congrArg (_bZ (_sCM hD_sub) (q+1)) hD0).trans (map_zero _)
       exact hstep1.trans (hrel.symm.trans (hstep2.trans hstep3))
     have hmem:_bZ (Set.compl_subset_compl.mpr (by rw [hKL];exact Set.union_subset_union Set.subset_union_left Set.subset_union_left)) q α ∈
         LinearMap.range ((_bZ (_sCM (_sUL:K2.1 ⊆ K2.1 ∪ L2.1)) q).coprod
           (_bZ (_sCM (_sUR:L2.1 ⊆ K2.1 ∪ L2.1)) q)):=by
       rw [(_bb K2.1 L2.1 K2.2.1 L2.2.1 q).2.1];exact hδ0
     rcases hmem with ⟨⟨a,b⟩,hab⟩
     refine ⟨((_cQ M q U).of K2 a,(_cQ M q V).of L2 b),?_⟩
     change (_cQ M q (U ∪ V)).of ⟨K2.1,K2.2.1,le_trans K2.2.2 _sUL⟩ a +
            (_cQ M q (U ∪ V)).of ⟨L2.1,L2.2.1,le_trans L2.2.2 _sUR⟩ b =
            (_cQ M q (U ∪ V)).of C α
     let C2:_cs (U ∪ V):=⟨K2.1 ∪ L2.1,K2.2.1.union L2.2.1,Set.union_subset_union K2.2.2 L2.2.2⟩
     have h1:=((_cQ M q (U ∪ V)).of_map (K₁ := ⟨K2.1,K2.2.1,le_trans K2.2.2 _sUL⟩) (K₂ := C2)
       _sUL a).symm
     have h2:=((_cQ M q (U ∪ V)).of_map (K₁ := ⟨L2.1,L2.2.1,le_trans L2.2.2 _sUR⟩) (K₂ := C2)
       _sUR b).symm
     refine (congrArg₂ (· + ·) h1 h2).trans ?_
     refine (((_cQ M q (U ∪ V)).ofL C2).map_add _ _).symm.trans ?_
     refine (congrArg ((_cQ M q (U ∪ V)).of C2) hab).trans ?_
     exact (_cQ M q (U ∪ V)).of_map (K₁ := C) (K₂ := C2)
       (by rw [hKL];exact Set.union_subset_union Set.subset_union_left Set.subset_union_left) α
 · ext x;constructor
   · rintro ⟨z,hz⟩;rw [← hz];change ((_cI _ (q+1)).prod (_cI _ (q+1))) (hδ z)=0
     refine Quotient.inductionOn z fun ⟨C,α⟩ => ?_
     let sp:=_8 hUo hVo C.2.1 C.2.2
     let K:=sp.choose;let L:=sp.choose_spec.choose
     have h0:=(_bb K.1 L.1 K.2.1 L.2.1 q).2.2
     have hker:_bY K.1 L.1 K.2.1 L.2.1 q (_bZ (by rw [← sp.choose_spec.choose_spec]) q α) ∈
         LinearMap.ker ((_bZ (_sCM _iSL) (q+1)).prod
           (_bZ (_sCM _iSR) (q+1))):=by
       rw [← h0];exact ⟨_,rfl⟩
     rw [LinearMap.mem_ker] at hker
     let KLU1:_cs U:=⟨K.1 ∩ L.1,K.2.1.inter_right L.2.1.isClosed,le_trans _iSL K.2.2⟩
     let KLV1:_cs V:=⟨K.1 ∩ L.1,K.2.1.inter_right L.2.1.isClosed,le_trans _iSR L.2.2⟩
     have hker1:_bZ (_sCM _iSL) (q+1)
         (_bY K.1 L.1 K.2.1 L.2.1 q (_bZ (by rw [← sp.choose_spec.choose_spec]) q α))=0 :=
       congrArg Prod.fst hker
     have hker2:_bZ (_sCM _iSR) (q+1)
         (_bY K.1 L.1 K.2.1 L.2.1 q (_bZ (by rw [← sp.choose_spec.choose_spec]) q α))=0 :=
       congrArg Prod.snd hker
     exact Prod.ext
       (((_cQ M (q+1) U).of_map (K₁ := KLU1) (K₂ := K) _iSL _).symm.trans
         ((congrArg ((_cQ M (q+1) U).of K) hker1).trans ((_cQ M (q+1) U).ofL K).map_zero))
       (((_cQ M (q+1) V).of_map (K₁ := KLV1) (K₂ := L) _iSR _).symm.trans
         ((congrArg ((_cQ M (q+1) V).of L) hker2).trans ((_cQ M (q+1) V).ofL L).map_zero))
   · intro hx;rw [LinearMap.mem_ker] at hx
     refine Quotient.inductionOn x (fun ⟨KL,α⟩ hx => ?_) hx
     have h0U:(_cQ M (q+1) U).of ⟨KL.1,KL.2.1,le_trans KL.2.2 _iSL⟩ α = 0:=congrArg Prod.fst hx
     have h0V:(_cQ M (q+1) V).of ⟨KL.1,KL.2.1,le_trans KL.2.2 _iSR⟩ α = 0:=congrArg Prod.snd hx
     let KLU:_cs U:=⟨KL.1,KL.2.1,le_trans KL.2.2 _iSL⟩
     let KLV:_cs V:=⟨KL.1,KL.2.1,le_trans KL.2.2 _iSR⟩
     rcases ((_cQ M (q+1) U).of_eq_zero_iff KLU α).mp h0U with ⟨K,hKL_K,hK0⟩
     rcases ((_cQ M (q+1) V).of_eq_zero_iff KLV α).mp h0V with ⟨L,hKL_L,hL0⟩
     let KL2:_cs (U ∩ V):=⟨K.1 ∩ L.1,K.2.1.inter_right L.2.1.isClosed,_iSI K.2.2 L.2.2⟩
     have hKL_sub:KL.1 ⊆ KL2.1:=Set.subset_inter hKL_K hKL_L
     let α2:=_bZ (_sCM hKL_sub) (q+1) α
     have hα2_ker : α2 ∈ LinearMap.ker ((_bZ (_sCM _iSL) (q+1)).prod
         (_bZ (_sCM _iSR) (q+1))) :=
       Prod.ext
         ((hrc_comp (_sCM (_iSL:KL2.1 ⊆ K.1))
             (_sCM hKL_sub) (q+1) α).trans hK0)
         ((hrc_comp (_sCM (_iSR:KL2.1 ⊆ L.1))
             (_sCM hKL_sub) (q+1) α).trans hL0)
     rw [← (_bb K.1 L.1 K.2.1 L.2.1 q).2.2] at hα2_ker
     rcases hα2_ker with ⟨β,hβ⟩
     let C:_cs (U ∪ V):=⟨K.1 ∪ L.1,K.2.1.union L.2.1,Set.union_subset_union K.2.2 L.2.2⟩
     refine ⟨(_cQ M q (U ∪ V)).of C β,?_⟩
     calc hδ ((_cQ M q (U ∪ V)).of C β)
         = (_cQ M (q+1) (U ∩ V)).of KL2 (_bY K.1 L.1 K.2.1 L.2.1 q β):=by
             let sp:=_8 hUo hVo C.2.1 C.2.2
             have hid:=hrc_id q β
             refine (hδ_indep C sp.choose K sp.choose_spec.choose L
               (le_of_eq sp.choose_spec.choose_spec) le_rfl β).trans ?_
             rw [hid]
       _=(_cQ M (q+1) (U ∩ V)).of KL2 α2:=congrArg _ hβ
       _=(_cQ M (q+1) (U ∩ V)).of KL α := (_cQ M (q+1) (U ∩ V)).of_map hKL_sub α
 · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro x hx
   refine Quotient.inductionOn x (fun ⟨KL,α⟩ hx => ?_) hx
   let KLU0:_cs U:=⟨KL.1,KL.2.1,le_trans KL.2.2 _iSL⟩
   rcases ((_cQ M 0 U).of_eq_zero_iff KLU0 α).mp (congrArg Prod.fst hx) with ⟨K,hKL_K,hK0⟩
   have hzero:_bZ (_sCM hKL_K) 0 α = 0:=hK0
   have hα0 : α = 0:=by
     refine Quotient.inductionOn' α (fun α0 h0 => ?_) hzero
     have hK_bot : α0.1.comp (Submodule.mapQ (_ch F2 K.1ᶜ 0) (_ch F2 KL.1ᶜ 0) LinearMap.id
         (fun _ hw=>Submodule.mem_comap.mpr (fun σ hσ => (hw σ hσ).trans (_sCM hKL_K))))=0:=by
       have hb:=(Submodule.Quotient.mk_eq_zero _).mp h0
       change _ ∈ (⊥ : Submodule F2 _) at hb
       exact (Submodule.mem_bot F2).mp hb
     have hα0_zero : α0.1=0:=LinearMap.ext fun y=>Quotient.inductionOn' y fun c =>
       _lCF hK_bot (Submodule.Quotient.mk c)
     change Submodule.Quotient.mk α0=(0:_cG M KL.1ᶜ 0)
     exact congrArg Submodule.Quotient.mk (Subtype.ext hα0_zero)
   exact ((_cQ M 0 (U ∩ V)).of_eq_zero_iff KL α).mpr ⟨KL,le_rfl,by rw [hα0,map_zero]⟩
structure StrongPD (n : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] (μ : SingH F2 n M)
   (U:Set M) (hUo:IsOpen U):Prop where
 hc_van:∀ k,n < k → Subsingleton (Hc M k U)
 h_van:∀ i,n < i → Subsingleton (SingH F2 i U)
 hfin:∀ i,Module.Finite F2 (SingH F2 i U)
 bij:∀ q (hq:q ≤ n),Function.Bijective (_bU μ U hUo q hq)
set_option maxHeartbeats 600000 in
lemma _a6 {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (hn:0 < n)
   (μ : SingH F2 n M)
   (hμ : ∀ x : M, _cp F2 (Set.empty_subset ({x}ᶜ : Set M)) n
       ((show Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) from
         { f := fun _ => (_ch F2 ∅ _).mkQ, comm := fun _ _ => rfl }).mapH n μ) ≠ 0)
   (I:Finset (Fin G.m)) (hIne:I.Nonempty) :
   let U := ⋂ i ∈ I,G.U i
   let hUo:IsOpen U:=isOpen_biInter_finset fun i _=>G.isOpen_U i
   StrongPD n μ U hUo:=by
 intro U hUo
 by_cases hUne:U.Nonempty
 · rcases hIne with ⟨i₀,hi₀⟩
   rcases hUne with ⟨x₀,hx₀⟩
   haveI:ContractibleSpace U:=G.inter_U_contractible I ⟨i₀,hi₀⟩ ⟨x₀,hx₀⟩
   let φ := chartAt (_cE n) (G.base i₀)
   have hU_sub_i₀ : U ⊆ G.U i₀ := Set.biInter_subset_of_mem hi₀
   have hU_sub_src:U ⊆ φ.source:=le_trans hU_sub_i₀ (G.U_subset_source i₀)
   rcases Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0) with ⟨d,rfl⟩
   have hRelCo_van:∀ (K:_cs U),Convex ℝ (φ '' K.1) → ∀ k,k ≠ d+1 → Subsingleton (_cG M K.1ᶜ k):=by
     intro K hKconv k hkn
     have e1:=G.exciseChart F2 i₀ K.1 K.2.1 (le_trans K.2.2 hU_sub_i₀) k
     have hKc_img:IsCompact (φ '' K.1):=K.2.1.image_of_continuousOn (φ.continuousOn.mono (le_trans K.2.2 hU_sub_src))
     haveI hsubH:Subsingleton (RelH F2 k M K.1ᶜ):=by
       by_cases hKne:K.1.Nonempty
       · have hsubE:Subsingleton (RelH F2 k (_cE (d+1)) (φ '' K.1)ᶜ) :=
           (_aS F2 d (φ '' K.1) hKc_img hKconv (hKne.image φ)).1 k hkn
         exact e1.symm.toEquiv.subsingleton_congr.mpr hsubE
       · rw [Set.not_nonempty_iff_eq_empty.mp hKne,Set.compl_empty]
         exact _R M k
     exact (_aE (RelCpx F2 M K.1ᶜ) k).toEquiv.subsingleton_congr.mpr
       (subsingleton_iff.mpr fun f g=>LinearMap.ext fun z=>by rw [Subsingleton.elim z 0,map_zero,map_zero])
   have hHc_van:∀ k,k ≠ d+1 → Subsingleton (Hc M k U):=fun k hkn =>
     subsingleton_iff.mpr fun a b=>by
       have hzero:∀ x:Hc M k U,x=0:=fun x =>
         Quotient.inductionOn x fun ⟨K,α⟩=>by
           obtain ⟨K',hK'c,hKK',hK'U,hK'conv⟩:=G.compact_convex_exhaustion I i₀ hi₀ K.2.1 K.2.2
           haveI:Subsingleton ((_cQ M k U).V ⟨K',hK'c,hK'U⟩):=hRelCo_van ⟨K',hK'c,hK'U⟩ hK'conv k hkn
           exact ((_cQ M k U).of_eq_zero_iff K α).mpr ⟨⟨K',hK'c,hK'U⟩,hKK',Subsingleton.elim _ _⟩
       rw [hzero a,hzero b]
   refine ⟨fun k hk=>hHc_van k (by omega),
           fun i hi=>_b F2 i U (by omega),
           fun i=>by
             cases i with
             | zero=>exact Module.Finite.equiv (_b6 F2 U).symm
             | succ r=>haveI:=_b F2 (r+1) U (by omega);infer_instance,
           fun q hq => ?_⟩
   by_cases hqn:q=d+1
   ·
     subst hqn
     have hdeg0:(d+1) - (d+1)=0:=Nat.sub_self (d+1)
     let K0 : _cs U := ⟨{x₀}, isCompact_singleton, _sSM hx₀⟩
     have hK0_conv:Convex ℝ (φ '' K0.1):=by simp [K0,convex_singleton]
     have hK0_dim:RelH F2 (d+1) M K0.1ᶜ ≃ₗ[F2] F2 :=
       (G.exciseChart F2 i₀ K0.1 K0.2.1 (le_trans K0.2.2 hU_sub_i₀) (d+1)).symm.trans
         (_aS F2 d (φ '' K0.1) (by simp [K0]) hK0_conv ⟨φ x₀,by simp [K0]⟩).2.some
     have hcap_ne:∃ α : _cG M K0.1ᶜ (d+1),_cu μ U hUo K0 (d+1) le_rfl α ≠ 0:=by
       let toEmpty:Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) :=
         { f := fun _ => (_ch F2 ∅ _).mkQ, comm := fun _ _ => rfl }
       have hμ0:_cp F2 (Set.empty_subset K0.1ᶜ) (d+1) (toEmpty.mapH (d+1) μ) ≠ 0:=hμ x₀
       let φ_dual:Module.Dual F2 (RelH F2 (d+1) M K0.1ᶜ) :=
         (LinearMap.id:F2 →ₗ[F2] F2).comp hK0_dim.toLinearMap
       let α := (_aE (RelCpx F2 M K0.1ᶜ) (d+1)).symm φ_dual
       refine ⟨α,?_⟩
       rcases (show ∃ α0:_cO (RelCpx F2 M K0.1ᶜ) (d+1),Quotient.mk'' α0 = α from
         Quotient.inductionOn' α fun α0=>⟨α0,rfl⟩) with ⟨α0,hα0⟩
       rw [← hα0]
       have hcov:∀ m:M,∃ b:Bool,m ∈ (if b then U else K0.1ᶜ):=fun m =>
         by_cases (fun hm:m ∈ K0.1=>⟨true,K0.2.2 hm⟩) (fun hm=>⟨false,hm⟩)
       obtain ⟨c,hc_sm,hcZ,hμc⟩:=_aG μ (fun b:Bool=>if b then U else K0.1ᶜ)
         (fun b=>by cases b <;> [exact K0.2.1.isClosed.isOpen_compl;exact hUo]) hcov
       let cU:=_bq U (d+1) c
       have hcU:=_az U (d+1) c
       have hcK:=_X hc_sm
       rw [show (Quotient.mk'' α0:_cG M K0.1ᶜ (d+1))=coHF2.mk _ (d+1) α0.1 α0.2 from rfl]
       rw [_bT μ U hUo K0 (d+1) le_rfl hc_sm hcZ hμc hcU hcK α0]
       intro hzero
       let cap0:Sing 0 M →₀ F2 :=
         _bX (Nat.sub_self (d+1)) (_ck (d+1) (d+1) le_rfl cU (_b9 α0.1))
       have hcap0_mem:cap0 ∈ _ch F2 U 0:=by
         classical
         have h:=_7 (d+1) (d+1) le_rfl hcU (_b9 α0.1)
         exact fun σ hσ => by
           dsimp [cap0,_bX] at hσ
           rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hσ)) with ⟨τ,hτ,rfl⟩
           rintro _ ⟨t,rfl⟩;exact h τ (_fMS hτ) ⟨_,rfl⟩
       have haug0:_b6 F2 U (_bH F2 U 0
           ((_bI F2 U).toCpx.mkH 0 ⟨cap0,hcap0_mem⟩ Submodule.mem_top))=0:=by
         have hmk:∀ (k : ℕ) (hk:k=0) (z:Sing k M →₀ F2) (hz:z ∈ _ch F2 U k)
             (hZ:(⟨z,hz⟩:(_bI F2 U).sub k) ∈ (_bI F2 U).toCpx.Z k)
             (hz0:_bX hk z ∈ _ch F2 U 0),
             _bH F2 U k ((_bI F2 U).toCpx.mkH k ⟨z,hz⟩ hZ)=0 →
             (_bI F2 U).toCpx.mkH 0 ⟨_bX hk z,hz0⟩ Submodule.mem_top=0:=by
           rintro _ rfl z hz hZ hz0 h0
           have h0':(_bI F2 U).toCpx.mkH 0 ⟨z,hz⟩ hZ=0 :=
             (LinearEquiv.map_eq_zero_iff (_bH F2 U 0)).mp h0
           refine Eq.trans ?_ h0'
           exact congrArg (fun u=>(_bI F2 U).toCpx.mkH 0 u Submodule.mem_top) (Subtype.ext (_bo z))
         rw [hmk _ (Nat.sub_self (d+1)) _ _ _ _ hzero,map_zero,map_zero]
       have haug_val:_b6 F2 U (_bH F2 U 0
           ((_bI F2 U).toCpx.mkH 0 ⟨cap0,hcap0_mem⟩ Submodule.mem_top)) =
           _b9 α0.1 c:=by
         have haug_sub:∀ (z:Sing 0 U →₀ F2),
             Finsupp.linearCombination F2 (fun _=>(1:F2)) z =
             Finsupp.linearCombination F2 (fun _=>(1:F2)) ((_bG F2 U).f 0 z).1:=fun z=>by
           have:(Finsupp.linearCombination F2 (fun _=>(1:F2)):(Sing 0 U →₀ F2) →ₗ[F2] F2) =
               (Finsupp.linearCombination F2 (fun _=>(1:F2))).comp
                 ((_ch F2 U 0).subtype.comp ((_bG F2 U).f 0)):=by
             apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
             change Finsupp.linearCombination F2 (fun _=>(1:F2)) (Finsupp.single σ 1) =
               Finsupp.linearCombination F2 (fun _=>(1:F2))
                 (Finsupp.mapDomain (Sing.map (_bR U)) (Finsupp.single σ 1))
             rw [Finsupp.mapDomain_single,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
           exact _lCF this z
         have h1:=_a2 M (d+1) (_bX (by omega) cU) (_b9 α0.1)
         have hre_id:Finsupp.lmapDomain F2 F2 (fun σ => σ.comp (_cj 0 (d+1)))
             (_bX (by omega:(d+1)=0+(d+1)) cU)=cU:=by
           have:(Finsupp.lmapDomain F2 F2 (fun σ : Sing (0+(d+1)) M => σ.comp (_cj 0 (d+1)))).comp
               (_bX (by omega:(d+1)=0+(d+1)))=LinearMap.id:=by
             apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
             simp only [LinearMap.comp_apply,Finsupp.lmapDomain_apply,_bX,
               LinearMap.id_apply,Finsupp.lsingle_apply,Finsupp.mapDomain_single]
             congr 1;ext t;apply congrArg σ
             change (stdSimplex.map (⇑(finCongr _)) (stdSimplex.map (fun j=>⟨0+j.1,_⟩) t))=t
             rw [stdSimplex.map_comp_apply,show (⇑(finCongr _) ∘ fun j:Fin (d+1+1) =>
               (⟨0+j.1,by omega⟩:Fin (0+(d+1)+1)))=id from funext fun j=>Fin.ext (zero_add j.1)]
             exact Subtype.ext (funext fun i=>by simp [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply])
           exact _lCF this cU
         rw [hre_id] at h1
         have hcap0_eq:cap0=_cM M 0 (d+1) (_bX (by omega) cU) (_b9 α0.1):=by
           have hgen:∀ (k : ℕ) (hk:k=0) (hk2:d+1=k+(d+1)),
               _bX hk (_cM M k (d+1) (_bX hk2 cU) (_b9 α0.1)) =
               _cM M 0 (d+1) (_bX (by omega) cU) (_b9 α0.1):=by
             rintro _ rfl hk2;exact _bo _
           exact hgen (d+1 - (d+1)) (Nat.sub_self (d+1)) _
         have hc_eq_val:_b9 α0.1 cU=_b9 α0.1 c:=by
           have:_b9 α0.1 (c - cU)=0 :=
             (congrArg α0.1 ((Submodule.Quotient.mk_eq_zero _).mpr hcK)).trans (map_zero α0.1)
           rw [map_sub,sub_eq_zero] at this;exact this.symm
         rw [← hc_eq_val]
         let w0:=((_Q F2 U 0).2 ⟨cap0,hcap0_mem⟩).choose
         have hz:((_bG F2 U).f 0 w0).1=cap0 :=
           congrArg Subtype.val ((_Q F2 U 0).2 ⟨cap0,hcap0_mem⟩).choose_spec
         have heq0:_bH F2 U 0 ((_bI F2 U).toCpx.mkH 0 ⟨cap0,hcap0_mem⟩ (by trivial)) =
             (SingCpx F2 U).mkH 0 w0 (by trivial):=by
           apply (_bH F2 U 0).symm.injective
           rw [LinearEquiv.symm_apply_apply]
           change (_bI F2 U).toCpx.mkH 0 ⟨cap0,hcap0_mem⟩ (by trivial) =
             (_bI F2 U).toCpx.mkH 0 ((_bG F2 U).f 0 w0) (by trivial)
           congr 1;exact Subtype.ext hz.symm
         rw [heq0]
         exact (haug_sub w0).trans (by rw [hz,hcap0_eq];exact h1)
       have hval_eval:_b9 α0.1 c=hK0_dim (_cp F2 (Set.empty_subset K0.1ᶜ) (d+1) (toEmpty.mapH (d+1) μ)):=by
         rw [← hμc]
         have hα_eval:=_lCF ((_aE (RelCpx F2 M K0.1ᶜ) (d+1)).apply_symm_apply φ_dual)
           (_cp F2 (Set.empty_subset K0.1ᶜ) (d+1) (toEmpty.mapH (d+1) ((SingCpx F2 M).mkH (d+1) c hcZ)))
         have hα_eq:(_aE (RelCpx F2 M K0.1ᶜ) (d+1)).symm φ_dual=Quotient.mk'' α0:=hα0.symm
         rw [hα_eq] at hα_eval
         exact hα_eval
       have hne:hK0_dim (_cp F2 (Set.empty_subset K0.1ᶜ) (d+1) (toEmpty.mapH (d+1) μ)) ≠ 0 :=
         fun h0=>hμ0 (hK0_dim.injective (h0.trans (map_zero _).symm))
       exact hne (hval_eval.symm.trans (haug_val.symm.trans haug0))
     let hHc_iso:Hc M (d+1) U ≃ₗ[F2] _cG M K0.1ᶜ (d+1):=by
       let f:_cG M K0.1ᶜ (d+1) →ₗ[F2] Hc M (d+1) U:=(_cQ M (d+1) U).ofL K0
       refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).symm
       · intro a b hab;rw [← sub_eq_zero] at hab ⊢
         rw [← map_sub] at hab
         rcases ((_cQ M (d+1) U).of_eq_zero_iff K0 (a - b)).mp hab with ⟨K,hK0_K,hK0z⟩
         obtain ⟨K',hK'c,hKK',hK'U,hK'conv⟩:=G.compact_convex_exhaustion I i₀ hi₀ K.2.1 K.2.2
         have hbij:=_t F2 d (by simp [K0]) hK0_conv ⟨φ x₀,by simp [K0]⟩
           (hK'c.image_of_continuousOn (φ.continuousOn.mono (le_trans hK'U hU_sub_src))) hK'conv
           (Set.image_mono (le_trans hK0_K hKK'))
         have hpull_bij:Function.Bijective (_bZ (_sCM (le_trans hK0_K hKK')) (d+1)):=by
           have hnat:=fun z=>G.exciseChart_natural F2 i₀ K0.2.1 hK'c (le_trans K0.2.2 hU_sub_i₀)
             (le_trans hK'U hU_sub_i₀) (le_trans hK0_K hKK') (d+1) z
           have hrel_bij:Function.Bijective (_cp F2 (_sCM (le_trans hK0_K hKK')) (d+1)):=by
             let e1:=G.exciseChart F2 i₀ K0.1 K0.2.1 (le_trans K0.2.2 hU_sub_i₀) (d+1)
             let e2:=G.exciseChart F2 i₀ K' hK'c (le_trans hK'U hU_sub_i₀) (d+1)
             have:∀ z,_cp F2 (_sCM (le_trans hK0_K hKK')) (d+1) (e2 z) =
                 e1 (_cp F2 (_sCM (Set.image_mono (le_trans hK0_K hKK'))) (d+1) z):=hnat
             refine ⟨fun x y hxy=>e2.symm.injective (hbij.1 (e1.injective (by
                 rw [← this,← this,e2.apply_symm_apply,e2.apply_symm_apply,hxy]))),
               fun y=>let ⟨z,hz⟩:=hbij.2 (e1.symm y)
                 ⟨e2 z,by rw [this,hz,e1.apply_symm_apply]⟩⟩
           exact _c _ (d+1) hrel_bij
         have hsub0:_bZ (_sCM (le_trans hK0_K hKK')) (d+1) (a - b)=0:=by
           have hstep:=(congrArg (_bZ (_sCM hKK') (d+1)) hK0z).trans (map_zero _)
           refine Eq.trans ?_ hstep
           change (coHF2.pull _ (d+1)) (a - b)=((coHF2.pull _ (d+1)).comp (coHF2.pull _ (d+1))) (a - b)
           rw [← _aR]
           exact _lCF (congrArg (fun φ => coHF2.pull φ (d+1)) (by
             apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro y;exact Quotient.inductionOn' y fun _=>rfl)) (a - b)
         exact hpull_bij.1 (hsub0.trans (map_zero _).symm)
       · intro x;refine Quotient.inductionOn x fun ⟨K,α⟩ => ?_
         obtain ⟨K',hK'c,hKK',hK'U,hK'conv⟩:=G.compact_convex_exhaustion I i₀ hi₀ (K.2.1.union K0.2.1)
           (Set.union_subset K.2.2 K0.2.2)
         have hK0_K':K0.1 ⊆ K':=le_trans _sUR hKK'
         have hK_K':K.1 ⊆ K':=le_trans _sUL hKK'
         have hbij:=_t F2 d (by simp [K0]) hK0_conv ⟨φ x₀,by simp [K0]⟩
           (hK'c.image_of_continuousOn (φ.continuousOn.mono (le_trans hK'U hU_sub_src))) hK'conv
           (Set.image_mono hK0_K')
         have hpull_bij:Function.Bijective (_bZ (_sCM hK0_K') (d+1)):=by
           let e1:=G.exciseChart F2 i₀ K0.1 K0.2.1 (le_trans K0.2.2 hU_sub_i₀) (d+1)
           let e2:=G.exciseChart F2 i₀ K' hK'c (le_trans hK'U hU_sub_i₀) (d+1)
           have hnat:=fun z=>G.exciseChart_natural F2 i₀ K0.2.1 hK'c (le_trans K0.2.2 hU_sub_i₀)
             (le_trans hK'U hU_sub_i₀) hK0_K' (d+1) z
           have hrel_bij:Function.Bijective (_cp F2 (_sCM hK0_K') (d+1)) :=
             ⟨fun x y hxy=>e2.symm.injective (hbij.1 (e1.injective (by
                 rw [← hnat,← hnat,e2.apply_symm_apply,e2.apply_symm_apply,hxy]))),
              fun y=>let ⟨z,hz⟩:=hbij.2 (e1.symm y)
                 ⟨e2 z,by rw [hnat,hz,e1.apply_symm_apply]⟩⟩
           exact _c _ (d+1) hrel_bij
         rcases hpull_bij.2 (_bZ (_sCM hK_K') (d+1) α) with ⟨β,hβ⟩
         refine ⟨β,Quotient.sound ⟨⟨K',hK'c,hK'U⟩,hK0_K',hK_K',hβ⟩⟩
     let eDom:Hc M (d+1) U ≃ₗ[F2] F2:=hHc_iso.trans ((_aE _ (d+1)).trans
       { toFun := fun φ => φ (hK0_dim.symm 1)
         invFun:=fun r=>r • (LinearMap.id.comp hK0_dim.toLinearMap)
         left_inv:=fun φ => LinearMap.ext fun z=>by
           change φ (hK0_dim.symm 1) * hK0_dim z = φ z
           have hz:z=hK0_dim z • hK0_dim.symm 1:=by
             apply hK0_dim.injective;simp
           rw [hz,map_smul,hK0_dim.apply_symm_apply,smul_eq_mul,mul_one]
           exact (mul_comm _ _).trans (map_smul φ (hK0_dim z) (hK0_dim.symm 1)).symm
         right_inv:=fun r=>by simp
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl })
     let eCod:SingH F2 ((d+1) - (d+1)) U ≃ₗ[F2] F2:=(hdeg0 ▸ _b6 F2 U)
     let g:F2 →ₗ[F2] F2:=eCod.toLinearMap.comp ((_bU μ U hUo (d+1) le_rfl).comp eDom.symm.toLinearMap)
     have hg1:g 1 ≠ 0:=by
       rcases hcap_ne with ⟨α,hαne⟩
       have heq_a:eDom ((_cQ M (d+1) U).of K0 α)=1:=by
         have:eDom ((_cQ M (d+1) U).of K0 α) ≠ 0:=fun h0=>hαne (by
           have h1:(_cQ M (d+1) U).of K0 α = 0:=eDom.injective (h0.trans (map_zero eDom).symm)
           have h2 : α = 0:=(LinearEquiv.map_eq_zero_iff hHc_iso.symm).mp h1
           rw [h2,map_zero])
         generalize eDom ((_cQ M (d+1) U).of K0 α)=r at this ⊢
         fin_cases r
         · exact (this rfl).elim
         · rfl
       have hval:g 1=eCod (_cu μ U hUo K0 (d+1) le_rfl α):=by
         dsimp [g];rw [← heq_a,eDom.symm_apply_apply];rfl
       rw [hval];intro h0;exact hαne (eCod.injective (h0.trans (map_zero _).symm))
     have hg_bij:Function.Bijective g:=by
       have hg1_eq:g 1=1:=by
         generalize g 1=r at hg1 ⊢
         fin_cases r
         · exact (hg1 rfl).elim
         · rfl
       have hgid:g=LinearMap.id:=LinearMap.ext fun r=>by
         have:r=r • (1:F2):=by simp
         rw [this,map_smul,hg1_eq,smul_eq_mul,mul_one];rfl
       rw [hgid];exact Function.bijective_id
     exact ⟨fun a b h=>eDom.injective (hg_bij.1 (by dsimp [g];simp [h])),
            fun y=>let ⟨r,hr⟩:=hg_bij.2 (eCod y)
              ⟨eDom.symm r,eCod.injective (by dsimp [g] at hr;exact hr)⟩⟩
   ·
     haveI:=hHc_van q hqn
     haveI:=_b F2 ((d+1) - q) U (by omega)
     exact ⟨fun a b _=>Subsingleton.elim a b,fun y=>⟨0,Subsingleton.elim _ y⟩⟩
 ·
   have hUe:U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
   have hHc_empty:∀ k,Subsingleton (Hc M k U):=fun k =>
     subsingleton_iff.mpr fun a b=>by
       haveI:=_Y hUe k
       exact Subsingleton.elim a b
   refine ⟨fun k _=>hHc_empty k,
           fun i _=>by rw [hUe];exact _E F2 i (∅ : Set M),
           fun i=>by rw [hUe];haveI:=_E F2 i (∅ : Set M);infer_instance,
           fun q _=>by
             haveI:=hHc_empty q
             haveI:Subsingleton (SingH F2 (n - q) U):=by rw [hUe];exact _E F2 (n - q) (∅ : Set M)
             exact ⟨fun a b _=>Subsingleton.elim a b,fun y=>⟨0,Subsingleton.elim _ y⟩⟩⟩
set_option maxHeartbeats 600000 in
lemma _bh {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
   (μ : SingH F2 n M) (U V:Set M) (hUo:IsOpen U) (hVo:IsOpen V)
   (hU:StrongPD n μ U hUo) (hV:StrongPD n μ V hVo)
   (hUV:StrongPD n μ (U ∩ V) (hUo.inter hVo)) :
   StrongPD n μ (U ∪ V) (hUo.union hVo):=by
 let W:=U ∪ V
 let hWo:IsOpen W:=hUo.union hVo
 let hUVo:IsOpen (U ∩ V):=hUo.inter hVo
 let UW : Set W := {x | (x : M) ∈ U}
 let VW : Set W := {x | (x : M) ∈ V}
 let S:=_cR F2 UW VW
 have hq:=_ak F2 UW VW (hUo.preimage continuous_subtype_val)
   (hVo.preimage continuous_subtype_val) (by ext x;exact ⟨fun _=>trivial,fun _=>x.2⟩)
 let eU:∀ i,SingH F2 i U ≃ₗ[F2] SingH F2 i UW:=fun i=>SingH.ofHomotopyEquiv F2 i
   ({ toFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
      continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _,
      continuous_invFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }:U ≃ₜ UW).toHomotopyEquiv
 let eV:∀ i,SingH F2 i V ≃ₗ[F2] SingH F2 i VW:=fun i=>SingH.ofHomotopyEquiv F2 i
   ({ toFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
      continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _,
      continuous_invFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }:V ≃ₜ VW).toHomotopyEquiv
 let eI:∀ i,SingH F2 i ↥(U ∩ V) ≃ₗ[F2] SingH F2 i ↥(UW ∩ VW:Set W):=fun i=>SingH.ofHomotopyEquiv F2 i
   ({ toFun := fun x => ⟨⟨x.1, Or.inl x.2.1⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
      continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _,
      continuous_invFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ } : ↥(U ∩ V) ≃ₜ ↥(UW ∩ VW:Set W)).toHomotopyEquiv
 let eW:∀ i,SingH F2 i W ≃ₗ[F2] (_bQ F2 (fun b:Bool=>if b then UW else VW)).toCpx.H i:=fun i =>
   (LinearEquiv.ofBijective _ (hq i)).symm
 let hincI:∀ i,SingH F2 i ↥(U ∩ V) →ₗ[F2] SingH F2 i U × SingH F2 i V:=fun i =>
   ((SingCpx.map F2 (⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩:C(↥(U ∩ V),↥U))).mapH i).prod
   ((SingCpx.map F2 (⟨fun x=>⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥(U ∩ V),↥V))).mapH i)
 let hincP:∀ i,SingH F2 i U × SingH F2 i V →ₗ[F2] SingH F2 i W:=fun i =>
   ((SingCpx.map F2 (⟨fun x=>⟨x.1,Or.inl x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥U,↥W))).mapH i).coprod
   ((SingCpx.map F2 (⟨fun x=>⟨x.1,Or.inr x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥V,↥W))).mapH i)
 let hδH:∀ i,SingH F2 (i+1) W →ₗ[F2] SingH F2 i ↥(U ∩ V):=fun i =>
   (eI i).symm.toLinearMap.comp ((_bH F2 (UW ∩ VW) i).toLinearMap.comp ((S.delta i).comp (eW (i+1)).toLinearMap))
 have ⟨hsq1,hsq2,hsq3⟩:=_ah μ U V hUo hVo
 let p1:Cpx.Hom (_cB F2 UW VW) (_bI F2 UW).toCpx :=
   { f := fun d => LinearMap.fst F2 ((_bI F2 UW).toCpx.obj d) ((_bI F2 VW).toCpx.obj d)
     comm:=fun _ _=>rfl }
 let p2:Cpx.Hom (_cB F2 UW VW) (_bI F2 VW).toCpx :=
   { f := fun d => LinearMap.snd F2 ((_bI F2 UW).toCpx.obj d) ((_bI F2 VW).toCpx.obj d)
     comm:=fun _ _=>rfl }
 let eP:∀ i,(_cB F2 UW VW).H i ≃ₗ[F2] (_bI F2 UW).toCpx.H i × (_bI F2 VW).toCpx.H i:=fun i =>
   LinearEquiv.ofBijective ((p1.mapH i).prod (p2.mapH i))
     ⟨fun a b h=>by
       induction a using Cpx.H_ind with | h x hx=>induction b using Cpx.H_ind with | h y hy =>
       rw [Cpx.mkH_eq_mkH_iff]
       rcases (Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (congrArg Prod.fst h) with ⟨w1,hw1⟩
       rcases (Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (congrArg Prod.snd h) with ⟨w2,hw2⟩
       exact ⟨(w1,w2),Prod.ext hw1 hw2⟩,
      fun ⟨a,b⟩=>by
       induction a using Cpx.H_ind with | h x hx=>induction b using Cpx.H_ind with | h y hy =>
       exact ⟨(_cB F2 UW VW).mkH i (x,y) (by cases i <;> [exact trivial;exact Prod.ext hx hy]),rfl⟩⟩
 let eB:∀ i,(SingH F2 i U × SingH F2 i V) ≃ₗ[F2] (_cB F2 UW VW).H i:=fun i =>
   ((eU i).prodCongr (eV i)).trans (((_bH F2 UW i).symm.prodCongr (_bH F2 VW i).symm).trans (eP i).symm)
 let eI':∀ i,SingH F2 i ↥(U ∩ V) ≃ₗ[F2] (_bI F2 (UW ∩ VW:Set W)).toCpx.H i:=fun i =>
   (eI i).trans (_bH F2 (UW ∩ VW:Set W) i).symm
 have hnat_sub : ∀ {A B : Set W} (hAB : A ⊆ B) (i : ℕ) (y : (_bI F2 A).toCpx.H i),
     (SingCpx.map F2 (⟨fun x=>⟨x.1,hAB x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥A,↥B))).mapH i
       (_bH F2 A i y) =
     _bH F2 B i
       ((show Cpx.Hom (_bI F2 A).toCpx (_bI F2 B).toCpx from
         { f := fun _ => { toFun := fun z => ⟨z.1, fun σ hσ => (z.2 σ hσ).trans hAB⟩,
                           map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
           comm := fun _ _ => rfl }).mapH i y) := fun {A B} hAB i y => by
   let f:C(↥A,↥B):=⟨fun x=>⟨x.1,hAB x.2⟩,continuous_subtype_val.subtype_mk _⟩
   let incl:Cpx.Hom (_bI F2 A).toCpx (_bI F2 B).toCpx :=
     { f := fun _ => { toFun := fun z => ⟨z.1, fun σ hσ => (z.2 σ hσ).trans hAB⟩,
                       map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
       comm:=fun _ _=>rfl }
   have hcomm:Cpx.Hom.comp incl (_bG F2 A) =
       Cpx.Hom.comp (_bG F2 B) (SingCpx.map F2 f):=by
     apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro a;apply Subtype.ext
     change Finsupp.lmapDomain F2 F2 _ a=Finsupp.lmapDomain F2 F2 _ (Finsupp.lmapDomain F2 F2 _ a)
     simp only [Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp];rfl
   apply (_bH F2 B i).symm.injective
   rw [LinearEquiv.symm_apply_apply]
   have h1:=_lCF (congrArg (fun g=>Cpx.Hom.mapH g i) hcomm) (_bH F2 A i y)
   rw [Cpx.Hom.mapH_comp,Cpx.Hom.mapH_comp,LinearMap.comp_apply,LinearMap.comp_apply] at h1
   exact h1.symm.trans (congrArg (incl.mapH i) ((_bH F2 A i).symm_apply_apply y))
 have hcomm_hI:∀ i z,S.i.mapH i (eI' i z)=eB i (hincI i z):=fun i z=>by
   let inclUW:Cpx.Hom (_bI F2 (UW ∩ VW:Set W)).toCpx (_bI F2 UW).toCpx :=
     { f := fun _ => { toFun := fun w => ⟨w.1, fun σ hσ y hy => (w.2 σ hσ hy).1⟩,
                       map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
       comm:=fun _ _=>rfl }
   let inclVW:Cpx.Hom (_bI F2 (UW ∩ VW:Set W)).toCpx (_bI F2 VW).toCpx :=
     { f := fun _ => { toFun := fun w => ⟨w.1, fun σ hσ y hy => (w.2 σ hσ hy).2⟩,
                       map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
       comm:=fun _ _=>rfl }
   apply (eB i).symm.injective
   rw [LinearEquiv.symm_apply_apply]
   dsimp [eB,eI']
   have hcomp_eq : ∀ {A B : Set W} (hAB : A ⊆ B) (y : (_bI F2 A).toCpx.H i),
       (SingCpx.map F2 (⟨fun x=>⟨x.1,hAB x.2⟩,continuous_subtype_val.subtype_mk _⟩:C(↥A,↥B))).mapH i
         (_bH F2 A i y) =
       _bH F2 B i
         ((show Cpx.Hom (_bI F2 A).toCpx (_bI F2 B).toCpx from
           { f := fun _ => { toFun := fun w => ⟨w.1, fun σ hσ => (w.2 σ hσ).trans hAB⟩,
                             map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
             comm:=fun _ _=>rfl }).mapH i y):=fun hAB y=>hnat_sub hAB i y
   have hfst_eq:(eU i).symm (_bH F2 UW i (inclUW.mapH i ((_bH F2 (UW ∩ VW:Set W) i).symm (eI i z)))) =
       (hincI i z).1:=by
     have h1:=hcomp_eq (_iSL:(UW ∩ VW:Set W) ⊆ UW)
       ((_bH F2 (UW ∩ VW:Set W) i).symm (eI i z))
     rw [LinearEquiv.apply_symm_apply] at h1
     apply (eU i).injective;rw [LinearEquiv.apply_symm_apply]
     refine h1.symm.trans ?_
     change ((SingCpx.map F2 _).mapH i ∘ₗ (SingCpx.map F2 _).mapH i) z =
       ((SingCpx.map F2 _).mapH i ∘ₗ (SingCpx.map F2 _).mapH i) z
     rw [← Cpx.Hom.mapH_comp,← Cpx.Hom.mapH_comp,← SingCpx.map_comp,← SingCpx.map_comp]
     rfl
   have hsnd_eq:(eV i).symm (_bH F2 VW i (inclVW.mapH i ((_bH F2 (UW ∩ VW:Set W) i).symm (eI i z)))) =
       (hincI i z).2:=by
     have h1:=hcomp_eq (_iSR:(UW ∩ VW:Set W) ⊆ VW)
       ((_bH F2 (UW ∩ VW:Set W) i).symm (eI i z))
     rw [LinearEquiv.apply_symm_apply] at h1
     apply (eV i).injective;rw [LinearEquiv.apply_symm_apply]
     refine h1.symm.trans ?_
     change ((SingCpx.map F2 _).mapH i ∘ₗ (SingCpx.map F2 _).mapH i) z =
       ((SingCpx.map F2 _).mapH i ∘ₗ (SingCpx.map F2 _).mapH i) z
     rw [← Cpx.Hom.mapH_comp,← Cpx.Hom.mapH_comp,← SingCpx.map_comp,← SingCpx.map_comp]
     rfl
   have hpeq:eP i (S.i.mapH i ((_bH F2 (UW ∩ VW:Set W) i).symm (eI i z))) =
       (inclUW.mapH i ((_bH F2 (UW ∩ VW:Set W) i).symm (eI i z)),
        inclVW.mapH i ((_bH F2 (UW ∩ VW:Set W) i).symm (eI i z))):=by
     induction (_bH F2 (UW ∩ VW:Set W) i).symm (eI i z) using Cpx.H_ind with | h w hw =>
     refine Prod.ext ?_ ?_
     · change (_bI F2 UW).toCpx.mkH i ⟨w.1,_⟩ _=(_bI F2 UW).toCpx.mkH i ⟨w.1,_⟩ _;rfl
     · change (_bI F2 VW).toCpx.mkH i ⟨w.1,_⟩ _=(_bI F2 VW).toCpx.mkH i ⟨w.1,_⟩ _;rfl
   exact Prod.ext
     ((congrArg (fun u=>(eU i).symm (_bH F2 UW i u)) (congrArg Prod.fst hpeq)).trans hfst_eq)
     ((congrArg (fun u=>(eV i).symm (_bH F2 VW i u)) (congrArg Prod.snd hpeq)).trans hsnd_eq)
 have hcomm_hP:∀ i x,S.p.mapH i (eB i x)=eW i (hincP i x):=fun i ⟨a,b⟩=>by
   apply (LinearEquiv.ofBijective _ (hq i)).injective
   rw [LinearEquiv.apply_symm_apply]
   have hp_sum:∀ w:(_cB F2 UW VW).H i,
       ((_bQ F2 (fun b:Bool=>if b then UW else VW)).incl.mapH i) (S.p.mapH i w) =
       (SingCpx.map F2 (_bR UW)).mapH i (_bH F2 UW i (p1.mapH i w)) +
       (SingCpx.map F2 (_bR VW)).mapH i (_bH F2 VW i (p2.mapH i w)):=fun w=>by
     have hterm:∀ (T:Set W) (y:(_bI F2 T).toCpx.H i),
         (SingCpx.map F2 (_bR T)).mapH i (_bH F2 T i y) =
         (_bI F2 T).incl.mapH i y:=fun T y=>by
       have h:=congrArg (fun g=>Cpx.Hom.mapH g i (_bH F2 T i y))
         (show Cpx.Hom.comp (_bI F2 T).incl (_bG F2 T)=SingCpx.map F2 (_bR T) from by
           apply Cpx.Hom.ext;funext d;apply LinearMap.ext;intro u;rfl)
       rw [Cpx.Hom.mapH_comp,LinearMap.comp_apply] at h
       have hsym:(_bG F2 T).mapH i (_bH F2 T i y)=y :=
         (_bH F2 T i).symm_apply_apply y
       rw [hsym] at h;exact h.symm
     rw [hterm UW,hterm VW]
     induction w using Cpx.H_ind with | h z hz =>
     rcases z with ⟨u,v⟩
     exact (Cpx.mkH_eq_mkH_iff (SingCpx F2 W) i (u.1 - v.1) (u.1+v.1) _ _).mpr
       ⟨0,by rw [map_zero];exact (sub_eq_zero.mpr (_aA u.1 v.1)).symm⟩
   change ((_bQ F2 (fun b:Bool=>if b then UW else VW)).incl.mapH i) (S.p.mapH i (eB i (a,b)))=_
   rw [hp_sum (eB i (a,b))]
   have h12:(p1.mapH i (eB i (a,b)),p2.mapH i (eB i (a,b))) =
       ((_bH F2 UW i).symm (eU i a),(_bH F2 VW i).symm (eV i b)) :=
     (eP i).apply_symm_apply _
   rw [show p1.mapH i (eB i (a,b))=(_bH F2 UW i).symm (eU i a) from congrArg Prod.fst h12,
       show p2.mapH i (eB i (a,b))=(_bH F2 VW i).symm (eV i b) from congrArg Prod.snd h12,
       LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
   change ((SingCpx.map F2 (_bR UW)).mapH i ∘ₗ (SingCpx.map F2 _).mapH i) a +
          ((SingCpx.map F2 (_bR VW)).mapH i ∘ₗ (SingCpx.map F2 _).mapH i) b =
          (SingCpx.map F2 _).mapH i a+(SingCpx.map F2 _).mapH i b
   rw [← Cpx.Hom.mapH_comp,← Cpx.Hom.mapH_comp,← SingCpx.map_comp,← SingCpx.map_comp]
   rfl
 have hcomm_hδ : ∀ i x,eI' i (hδH i x)=S.delta i (eW (i+1) x):=fun i x=>by
   dsimp [hδH,eI'];rw [LinearEquiv.apply_symm_apply]
   exact (_bH F2 (UW ∩ VW:Set W) i).symm_apply_apply _
 have hExH_B:∀ i,LinearMap.range (hincI i)=LinearMap.ker (hincP i):=fun i=>by
   ext x;constructor
   · rintro ⟨z,rfl⟩;rw [LinearMap.mem_ker]
     apply (eW i).injective;rw [map_zero,← hcomm_hP,← hcomm_hI]
     exact LinearMap.mem_ker.mp (by rw [← S.exact_B i];exact ⟨eI' i z,rfl⟩)
   · intro hx;rw [LinearMap.mem_ker] at hx
     have h0:eB i x ∈ LinearMap.ker (S.p.mapH i):=by
       rw [LinearMap.mem_ker,hcomm_hP,hx,map_zero]
     rw [← S.exact_B i] at h0;rcases h0 with ⟨z,hz⟩
     exact ⟨(eI' i).symm z,(eB i).injective (by rw [← hcomm_hI,(eI' i).apply_symm_apply,hz])⟩
 have hExH_C:∀ i,LinearMap.range (hincP (i+1))=LinearMap.ker (hδH i):=fun i=>by
   ext x;constructor
   · rintro ⟨y,rfl⟩;rw [LinearMap.mem_ker]
     apply (eI' i).injective;rw [map_zero,hcomm_hδ,← hcomm_hP]
     exact LinearMap.mem_ker.mp (by rw [← S.exact_C i];exact ⟨eB (i+1) y,rfl⟩)
   · intro hx;rw [LinearMap.mem_ker] at hx
     have h0:eW (i+1) x ∈ LinearMap.ker (S.delta i):=by
       rw [LinearMap.mem_ker,← hcomm_hδ,hx,map_zero]
     rw [← S.exact_C i] at h0;rcases h0 with ⟨z,hz⟩
     exact ⟨(eB (i+1)).symm z,(eW (i+1)).injective (by rw [← hcomm_hP,(eB (i+1)).apply_symm_apply,hz])⟩
 have hExH_A:∀ i,LinearMap.range (hδH i)=LinearMap.ker (hincI i):=fun i=>by
   ext x;constructor
   · rintro ⟨y,rfl⟩;rw [LinearMap.mem_ker]
     apply (eB i).injective;rw [map_zero,← hcomm_hI,hcomm_hδ]
     exact LinearMap.mem_ker.mp (by rw [← S.exact_A i];exact ⟨eW (i+1) y,rfl⟩)
   · intro hx;rw [LinearMap.mem_ker] at hx
     have h0:eI' i x ∈ LinearMap.ker (S.i.mapH i):=by
       rw [LinearMap.mem_ker,hcomm_hI,hx,map_zero]
     rw [← S.exact_A i] at h0;rcases h0 with ⟨z,hz⟩
     exact ⟨(eW (i+1)).symm z,(eI' i).injective (by rw [hcomm_hδ,(eW (i+1)).apply_symm_apply,hz])⟩
 refine ⟨?_,?_,?_,?_⟩
 ·
   intro k hk
   haveI:=hU.hc_van k hk;haveI:=hV.hc_van k hk;haveI:=hUV.hc_van (k+1) (by omega)
   refine subsingleton_iff.mpr fun a b => ?_
   have hz:∀ x:Hc M k W,x=0:=fun x=>by
     have hx:_cy U V hUo hVo k x=0:=Subsingleton.elim _ _
     rw [← LinearMap.mem_ker,← (_bO U V hUo hVo k).2.1] at hx
     rcases hx with ⟨⟨u,v⟩,huv⟩
     rw [Subsingleton.elim u 0,Subsingleton.elim v 0] at huv
     simpa using huv.symm
   rw [hz a,hz b]
 ·
   intro i hi
   refine subsingleton_iff.mpr fun a b => ?_
   have hz:∀ x:SingH F2 i W,x=0:=fun x=>by
     cases i with
     | zero=>omega
     | succ j =>
       by_cases hj:n < j
       · haveI:=hU.h_van (j+1) (by omega);haveI:=hV.h_van (j+1) (by omega)
         haveI:=hUV.h_van j hj
         have hx:hδH j x=0:=Subsingleton.elim _ _
         rw [← LinearMap.mem_ker,← hExH_C j] at hx
         rcases hx with ⟨⟨u,v⟩,huv⟩
         rw [Subsingleton.elim u 0,Subsingleton.elim v 0] at huv
         rw [show ((0,0):SingH F2 (j+1) U × SingH F2 (j+1) V)=0 from rfl,map_zero] at huv
         exact huv.symm
       ·
         have hjn:j=n:=by omega
         subst hjn
         have hinj:Function.Injective (hincI j):=by
           intro x1 x2 h12
           rcases (hUV.bij 0 (Nat.zero_le j)).2 x1 with ⟨α1,rfl⟩
           rcases (hUV.bij 0 (Nat.zero_le j)).2 x2 with ⟨α2,rfl⟩
           have hcomm1:=hsq1 0 (Nat.zero_le j) α1
           have hcomm2:=hsq1 0 (Nat.zero_le j) α2
           have heqD:((_bU μ U hUo 0 (Nat.zero_le j)).prodMap (_bU μ V hVo 0 (Nat.zero_le j)))
               (((_cI _iSL 0).prod (_cI _iSR 0)) α1) =
               ((_bU μ U hUo 0 (Nat.zero_le j)).prodMap (_bU μ V hVo 0 (Nat.zero_le j)))
               (((_cI _iSL 0).prod (_cI _iSR 0)) α2):=by
             rw [hcomm1,hcomm2];exact h12
           have hprod_inj:Function.Injective
               ((_bU μ U hUo 0 (Nat.zero_le j)).prodMap (_bU μ V hVo 0 (Nat.zero_le j))) :=
             fun ⟨a1,b1⟩ ⟨a2,b2⟩ h=>Prod.ext ((hU.bij 0 (Nat.zero_le j)).1 (congrArg Prod.fst h))
               ((hV.bij 0 (Nat.zero_le j)).1 (congrArg Prod.snd h))
           have hαeq:=(_bO U V hUo hVo 0).2.2.2 (hprod_inj heqD)
           exact congrArg _ hαeq
         have hδ0:hδH j x=0:=hinj (by
           rw [map_zero];rw [← LinearMap.mem_ker,← hExH_A j];exact ⟨x,rfl⟩)
         haveI:=hU.h_van (j+1) (by omega);haveI:=hV.h_van (j+1) (by omega)
         rw [← LinearMap.mem_ker,← hExH_C j] at hδ0
         rcases hδ0 with ⟨⟨u,v⟩,huv⟩
         rw [Subsingleton.elim u 0,Subsingleton.elim v 0] at huv
         rw [show ((0,0):SingH F2 (j+1) U × SingH F2 (j+1) V)=0 from rfl,map_zero] at huv
         exact huv.symm
   rw [hz a,hz b]
 ·
   intro i
   haveI:=hU.hfin i;haveI:=hV.hfin i
   cases i with
   | zero =>
     have hsurj:Function.Surjective (hincP 0):=by
       intro w
       rcases S.p_mapH_zero_surj (eW 0 w) with ⟨b,hb⟩
       exact ⟨(eB 0).symm b,(eW 0).injective (by rw [← hcomm_hP,(eB 0).apply_symm_apply,hb])⟩
     exact Module.Finite.of_surjective (hincP 0) hsurj
   | succ j =>
     haveI:=hUV.hfin j
     let h1:=(hincP (j+1)).rangeRestrict
     haveI:Module.Finite F2 (LinearMap.range (hincP (j+1))):=inferInstance
     haveI:Module.Finite F2 (LinearMap.range (hδH j)):=inferInstance
     have heq_quot:(SingH F2 (j+1) W ⧸ LinearMap.ker (hδH j)) ≃ₗ[F2] LinearMap.range (hδH j) :=
       LinearMap.quotKerEquivRange (hδH j)
     haveI:Module.Finite F2 (SingH F2 (j+1) W ⧸ LinearMap.ker (hδH j)) :=
       Module.Finite.equiv heq_quot.symm
     haveI:Module.Finite F2 (LinearMap.ker (hδH j)):=by rw [← hExH_C j];infer_instance
     exact Module.Finite.of_submodule_quotient (LinearMap.ker (hδH j))
 ·
   intro q hq
   let D_I:=fun k (hk:k ≤ n)=>_bU μ (U ∩ V) hUVo k hk
   let D_B:=fun k (hk:k ≤ n)=>(_bU μ U hUo k hk).prodMap (_bU μ V hVo k hk)
   let D_W:=fun k (hk:k ≤ n)=>_bU μ W hWo k hk
   by_cases hqn:q=n
   ·
     subst hqn
     haveI:=hUV.hc_van (q+1) (by omega)
     have hsurj_P:Function.Surjective
         ((_cI (M:=M) (A:=U) (B:=U ∪ V) _sUL q).coprod
          (_cI (M:=M) (A:=V) (B:=U ∪ V) _sUR q)):=by
       intro y;rw [← LinearMap.mem_range,(_bO U V hUo hVo q).2.1]
       exact Subsingleton.elim _ _
     exact Cpx.five_lemma
       ((_cI _iSL q).prod (_cI _iSR q))
       ((_cI _sUL q).coprod (_cI _sUR q))
       (0:Hc M q W →ₗ[F2] PUnit) (0:PUnit →ₗ[F2] PUnit)
       (hincI (q - q)) (hincP (q - q))
       (0:SingH F2 (q - q) W →ₗ[F2] PUnit) (0:PUnit →ₗ[F2] PUnit)
       (D_I q le_rfl) (D_B q le_rfl) (D_W q le_rfl) LinearMap.id LinearMap.id
       (_bO U V hUo hVo q).1
       (by rw [LinearMap.range_eq_top.mpr hsurj_P,LinearMap.ker_zero])
       (by ext x;simp)
       (hExH_B (q - q))
       (by
         rw [Nat.sub_self q];ext x;simp only [LinearMap.mem_range,LinearMap.ker_zero,Submodule.mem_top,iff_true]
         rcases S.p_mapH_zero_surj (eW 0 x) with ⟨b,hb⟩
         exact ⟨(eB 0).symm b,(eW 0).injective (by rw [← hcomm_hP,(eB 0).apply_symm_apply,hb])⟩)
       (by ext x;simp)
       (hsq1 q le_rfl) (hsq2 q le_rfl) (fun _=>rfl) (fun _=>rfl)
       (hUV.bij q le_rfl).2
       ⟨fun ⟨a1,b1⟩ ⟨a2,b2⟩ h=>Prod.ext ((hU.bij q le_rfl).1 (congrArg Prod.fst h)) ((hV.bij q le_rfl).1 (congrArg Prod.snd h)),
        fun ⟨y1,y2⟩=>let ⟨a,ha⟩:=(hU.bij q le_rfl).2 y1;let ⟨b,hb⟩:=(hV.bij q le_rfl).2 y2;⟨(a,b),Prod.ext ha hb⟩⟩
       Function.bijective_id Function.injective_id
   ·
     have hlt:q < n:=by omega
     have hdeg_q:n - (q+1)+1=n - q:=by omega
     let mkEq : ∀ {a b : ℕ} (h : a = b), SingH F2 a W ≃ₗ[F2] SingH F2 b W :=
       fun h=>h ▸ LinearEquiv.refl F2 _
     let eEq_q:SingH F2 (n - q) W ≃ₗ[F2] SingH F2 (n - (q+1)+1) W:=mkEq hdeg_q.symm
     let hδ_q:SingH F2 (n - q) W →ₗ[F2] SingH F2 (n - (q+1)) ↥(U ∩ V) :=
       (hδH (n - (q+1))).comp eEq_q.toLinearMap
     have hex_C_q:LinearMap.range (hincP (n - q))=LinearMap.ker hδ_q:=by
       have hstep : ∀ {a b : ℕ} (hab : a + 1 = b),
           LinearMap.range (hincP (a+1))=LinearMap.ker (hδH a) →
           LinearMap.range (hincP b)=LinearMap.ker ((hδH a).comp (mkEq hab.symm).toLinearMap):=by
         rintro a _ rfl h;exact h
       exact hstep hdeg_q (hExH_C (n - (q+1)))
     have hex_A_q:LinearMap.range hδ_q=LinearMap.ker (hincI (n - (q+1))):=by
       dsimp only [hδ_q]
       rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eEq_q)]
       exact hExH_A (n - (q+1))
     have hcast_eq : ∀ {a b : ℕ} (h : a = b) (y : SingH F2 a W),
         Eq.mpr (congrArg (fun d=>SingH F2 d W) h.symm) y=mkEq h y:=by
       rintro a _ rfl y;rfl
     have hsq3_q:∀ x,D_I (q+1) (by omega) (_cy U V hUo hVo q x)=hδ_q (D_W q hq x):=fun x =>
       (hsq3 q hlt x).trans (congrArg (hδH (n - (q+1))) (hcast_eq hdeg_q.symm (D_W q hq x)))
     exact Cpx.five_lemma
       ((_cI _iSL q).prod (_cI _iSR q))
       ((_cI _sUL q).coprod (_cI _sUR q))
       (_cy U V hUo hVo q)
       ((_cI _iSL (q+1)).prod (_cI _iSR (q+1)))
       (hincI (n - q)) (hincP (n - q))
       hδ_q (hincI (n - (q+1)))
       (D_I q hq) (D_B q hq) (D_W q hq) (D_I (q+1) (by omega)) (D_B (q+1) (by omega))
       (_bO U V hUo hVo q).1
       (_bO U V hUo hVo q).2.1
       (_bO U V hUo hVo q).2.2.1
       (hExH_B (n - q))
       hex_C_q
       hex_A_q
       (hsq1 q hq) (hsq2 q hq) hsq3_q (hsq1 (q+1) (by omega))
       (hUV.bij q hq).2
       ⟨fun ⟨a1,b1⟩ ⟨a2,b2⟩ h=>Prod.ext ((hU.bij q hq).1 (congrArg Prod.fst h)) ((hV.bij q hq).1 (congrArg Prod.snd h)),
        fun ⟨y1,y2⟩=>let ⟨a,ha⟩:=(hU.bij q hq).2 y1;let ⟨b,hb⟩:=(hV.bij q hq).2 y2;⟨(a,b),Prod.ext ha hb⟩⟩
       (hUV.bij (q+1) (by omega))
       (fun ⟨a1,b1⟩ ⟨a2,b2⟩ h=>Prod.ext ((hU.bij (q+1) (by omega)).1 (congrArg Prod.fst h)) ((hV.bij (q+1) (by omega)).1 (congrArg Prod.snd h)))
lemma _aT {n : ℕ} {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
   [DecidableEq ι] (μ : SingH F2 n M) :
   ∀ (I:Finset ι) (U : ι → Set M)
     (hopen:∀ i ∈ I,IsOpen (U i))
     (hbase:∀ S,(hS:S ⊆ I) → S.Nonempty → StrongPD n μ (⋂ i ∈ S,U i) (isOpen_biInter_finset fun i hi=>hopen i (hS hi))),
     StrongPD n μ (⋃ i ∈ I,U i) (isOpen_biUnion fun i hi=>hopen i hi)
 | I,U,hopen,hbase=>by
   induction I using Finset.induction_on generalizing U with
   | empty =>
     have hWe:(⋃ i ∈ (∅ : Finset ι),U i:Set M) = ∅ := by simp
     refine ⟨fun k _=>_Y hWe k,
             fun i _=>by rw [hWe];exact _E F2 i (∅ : Set M),
             fun i=>by rw [hWe];haveI:=_E F2 i (∅ : Set M);infer_instance,
             fun q _ => ?_⟩
     · haveI:=_Y hWe q
       haveI:Subsingleton (SingH F2 (n - q) (⋃ i ∈ (∅ : Finset ι),U i)):=by
         rw [hWe];exact _E F2 (n - q) (∅ : Set M)
       exact ⟨fun a b _=>Subsingleton.elim a b,fun y=>⟨0,Subsingleton.elim _ y⟩⟩
   | @insert j I hj ih =>
     have hcast : ∀ {A B : Set M} (h : A = B) (hAo : IsOpen A) (hBo : IsOpen B),
         StrongPD n μ A hAo → StrongPD n μ B hBo:=by rintro A _ rfl _ _ hP;exact hP
     have hopen':∀ i ∈ I,IsOpen (U i):=fun i hi=>hopen i (Finset.mem_insert_of_mem hi)
     have hbase':∀ S,(hS:S ⊆ I) → S.Nonempty → StrongPD n μ (⋂ i ∈ S,U i) (isOpen_biInter_finset fun i hi=>hopen' i (hS hi)) :=
       fun S hS hSne=>hbase S (le_trans hS (Finset.subset_insert _ _)) hSne
     have hopenI:∀ i ∈ I,IsOpen (U j ∩ U i):=fun i hi=>(hopen j (Finset.mem_insert_self _ _)).inter (hopen' i hi)
     have hbaseI:∀ S,(hS:S ⊆ I) → S.Nonempty → StrongPD n μ (⋂ i ∈ S,U j ∩ U i) (isOpen_biInter_finset fun i hi=>hopenI i (hS hi)) :=
       fun S hS hSne=>by
         have heq:(⋂ i ∈ S,U j ∩ U i)=(⋂ i ∈ insert j S,U i):=by
           ext x;simp only [Set.mem_iInter,Set.mem_inter_iff,Finset.mem_insert]
           exact ⟨fun h i hi=>hi.elim (fun he=>he ▸ (h hSne.choose hSne.choose_spec).1) (fun hi=>(h i hi).2),
                  fun h i hi=>⟨h j (Or.inl rfl),h i (Or.inr hi)⟩⟩
         exact hcast heq.symm _ _ (hbase (insert j S) (Finset.insert_subset_insert j hS) (Finset.insert_nonempty _ _))
     have hPD_Uj:StrongPD n μ (U j) (hopen j (Finset.mem_insert_self _ _)):=by
       have heq : (⋂ i ∈ ({j} : Finset ι), U i) = U j := by ext x; simp
       exact hcast heq _ _ (hbase {j} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty j))
     have hPD_W':=ih U hopen' hbase'
     have hPD_WI:=ih (fun i=>U j ∩ U i) hopenI hbaseI
     have hW_eq:(⋃ i ∈ insert j I,U i)=U j ∪ (⋃ i ∈ I,U i):=by ext x;simp
     have hWI_eq:(⋃ i ∈ I,U j ∩ U i)=U j ∩ (⋃ i ∈ I,U i):=by ext x;simp
     have hPD_int:=hcast hWI_eq _ ((hopen j (Finset.mem_insert_self _ _)).inter (isOpen_biUnion fun i hi=>hopen' i hi)) hPD_WI
     exact hcast hW_eq.symm _ _ (_bh μ (U j) (⋃ i ∈ I,U i) (hopen j (Finset.mem_insert_self _ _))
       (isOpen_biUnion fun i hi=>hopen' i hi) hPD_Uj hPD_W' hPD_int)
theorem _q {n : ℕ} {M : Type} [TopologicalSpace M]
   [T2Space M] [CompactSpace M] [ChartedSpace (_cE n) M]
   (G:GoodCover n M) (hn:0 < n)
   (μ : SingH F2 n M)
   (hμ : ∀ x:M,
     _cp F2 (Set.empty_subset ({x}ᶜ : Set M)) n
       ((show Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) from
         { f := fun _ => (_ch F2 ∅ _).mkQ
           comm:=fun _ _=>rfl }).mapH n μ) ≠ 0)
   (k : ℕ) (hk:k ≤ n) :
   Module.finrank F2 (SingH F2 k M)=Module.finrank F2 (SingH F2 (n - k) M):=by
 have hPD_cov:=_aT μ (Finset.univ:Finset (Fin G.m)) G.U
   (fun i _=>G.isOpen_U i) (fun S _ hSne=>_a6 G hn μ hμ S hSne)
 have hcov:(⋃ i ∈ (Finset.univ:Finset (Fin G.m)),G.U i)=Set.univ:=by
   ext x;simp [G.cover_U x]
 have hcast : ∀ {A B : Set M} (h : A = B) (hAo : IsOpen A) (hBo : IsOpen B),
     StrongPD n μ A hAo → StrongPD n μ B hBo:=by rintro A _ rfl _ _ hP;exact hP
 have hPD_univ:=hcast hcov _ isOpen_univ hPD_cov
 let eD:Hc M k Set.univ ≃ₗ[F2] SingH F2 (n - k) Set.univ :=
   LinearEquiv.ofBijective (_bU μ Set.univ isOpen_univ k hk) (hPD_univ.bij k hk)
 let eh_univ:(Set.univ:Set M) ≃ₜ M :=
   { toFun := fun x => x.1, invFun := fun x => ⟨x, trivial⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
     continuous_toFun:=continuous_subtype_val,
     continuous_invFun:=continuous_id.subtype_mk (fun _=>trivial) }
 let eH_univ:∀ i,SingH F2 i Set.univ ≃ₗ[F2] SingH F2 i M:=fun i =>
   SingH.ofHomotopyEquiv F2 i eh_univ.toHomotopyEquiv
 haveI:Module.Finite F2 (SingH F2 k Set.univ):=hPD_univ.hfin k
 haveI:Module.Finite F2 (SingH F2 k M):=Module.Finite.equiv (eH_univ k)
 calc Module.finrank F2 (SingH F2 k M)
     = Module.finrank F2 (Module.Dual F2 (SingH F2 k M)):=(Subspace.dual_finrank_eq).symm
   _=Module.finrank F2 (Hc M k Set.univ):=LinearEquiv.finrank_eq (_af M k).symm
   _=Module.finrank F2 (SingH F2 (n - k) Set.univ):=LinearEquiv.finrank_eq eD
   _=Module.finrank F2 (SingH F2 (n - k) M):=LinearEquiv.finrank_eq (eH_univ (n - k))
theorem chern_odd_euler_zero
   (n : ℕ) (M:Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
   [CompactSpace M] [ConnectedSpace M] [ChartedSpace (_cE n) M]
   (hn:0 < n) (hodd:Odd n) (haff:IsAffineManifold n M) :
   (∑ i ∈ Finset.range (n+1),
     (-1 : ℤ) ^ i *
       (Module.finrank ℚ
         (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) i).obj
           (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) : ℤ))=0:=by
 obtain ⟨G⟩:=_aF n M haff
 have heq_Q:(∑ i ∈ Finset.range (n+1),
     (-1 : ℤ) ^ i *
       (Module.finrank ℚ
         (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) i).obj
           (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) : ℤ))=_cm ℚ (n+1) M :=
   Finset.sum_congr rfl fun i _=>by rw [_z ℚ i M]
 rw [heq_Q,_bN G hn]
 obtain ⟨_,μ,hμ⟩:=_a G hn
 have hcov:(⋃ i ∈ (Finset.univ:Finset (Fin G.m)),G.U i)=Set.univ:=by
   ext x;simp [G.cover_U x]
 have hhomeo:(⋃ i ∈ (Finset.univ:Finset (Fin G.m)),G.U i:Set M) ≃ₜ M :=
   { toFun := fun x => x.1
     invFun:=fun x=>⟨x,by rw [hcov];trivial⟩
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
     continuous_toFun:=continuous_subtype_val
     continuous_invFun:=continuous_id.subtype_mk (fun x=>by rw [hcov];trivial) }
 have hfin:∀ i,Module.Finite F2 (SingH F2 i M):=fun i=>by
   haveI:=(_u F2 (Finset.univ:Finset (Fin G.m)) G.U
     (fun j _=>G.isOpen_U j) (fun S _ hSne hne=>G.inter_U_contractible S hSne hne)).1 i
   exact Module.Finite.equiv (SingH.ofHomotopyEquiv F2 i hhomeo.toHomotopyEquiv)
 exact _y hodd hfin (_q G hn μ hμ)
end PoincareDuality
end ChernOdd
theorem OMA.solution : OMA.R_wp_chern_s_conjecture_affine_geometry_R1_H2_R1.H1 := by
 intro n M _ _ _ _ _ _ hn hodd haff
 exact ChernOdd.chern_odd_euler_zero n M hn hodd haff
