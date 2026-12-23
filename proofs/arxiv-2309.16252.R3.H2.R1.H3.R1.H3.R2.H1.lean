import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R2
import Mathlib

-- Credit: @magnusbjorklof
-- A uniform lift through every finite cover of A₂₁, via two explicit matched pairs.
-- Motivated by the alternating group strategy in project notes 2891398, 2891859, 2892628.

/-!
Synchronization. If A and B are finitely generated perfect groups with
a common finite quotient, the derived group of their fibre product is
a finitely generated perfect group surjecting to both. The proof uses
Grün's lemma for the second centre and Schur's finiteness theorem.
-/
namespace Synchronized
open Function Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

lemma stable (perf : commutator G = ⊤) (K : Subgroup G) [K.Normal] :
    ⁅K, (⊤ : Subgroup G)⁆ ≤ ⁅⁅K, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ := by
  let C := ⁅K, (⊤ : Subgroup G)⁆
  let N := ⁅C, (⊤ : Subgroup G)⁆
  let q := QuotientGroup.mk' N
  have gp : Group.IsPerfect G := ⟨perf⟩
  have onto := QuotientGroup.mk'_surjective N
  have key (k : G) (hk : k ∈ K) : q k ∈ center (G ⧸ N) := by
    rw [← Group.IsPerfect.upperCentralSeries_eq_center (G ⧸ N) (n := 2) (by decide)]
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro x
    obtain ⟨a,rfl⟩ := onto x
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    obtain ⟨b,rfl⟩ := onto y
    rw [← map_commutatorElement, ← map_commutatorElement, Subgroup.upperCentralSeries_zero, mem_bot]
    exact (QuotientGroup.eq_one_iff _).mpr
      (commutator_mem_commutator (commutator_mem_commutator hk (mem_top a)) (mem_top b))
  apply commutator_le.mpr
  intro k hk g _
  apply (QuotientGroup.eq_one_iff (N := N) _).mp
  change q ⁅k,g⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp (key k hk) (q g)).symm


lemma cancelCentral {a b x y : G} (hx : x⁻¹*a ∈ center G) (hy : y⁻¹*b ∈ center G) :
    ⁅a,b⁆ = ⁅x,y⁆ := by
  let c := x⁻¹*a
  let d := y⁻¹*b
  have hc : ∀ t, t*c = c*t := mem_center_iff.mp hx
  have hd : ∀ t, t*d = d*t := mem_center_iff.mp hy
  calc
    ⁅a,b⁆ = ⁅x*c,y*d⁆ := by simp [c,d]
    _ = ⁅x,y⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul,
        commutatorElement_eq_one_iff_mul_comm.mpr (hc _).symm, mul_one, mul_inv_cancel,one_mul,
        commutatorElement_mul_right_eq_mul_conj,
        commutatorElement_eq_one_iff_mul_comm.mpr (hd _),mul_one,mul_inv_cancel_right]

lemma agree (K : Subgroup G) [K.Normal] {a b x y : G}
    (hx : x⁻¹*a ∈ K) (hy : y⁻¹*b ∈ K) :
    let q := QuotientGroup.mk' ⁅K, (⊤ : Subgroup G)⁆
    q ⁅a,b⁆ = q ⁅x,y⁆ := by
  intro q
  have cent (k : G) (hk : k ∈ K) : q k ∈ center _ := by
    apply mem_center_iff.mpr
    intro w
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective ⁅K, (⊤ : Subgroup G)⁆ w
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    change ⁅q k,q z⁆ = 1
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator hk (mem_top _))
  rw [map_commutatorElement,map_commutatorElement]
  apply cancelCentral
  · rw [← map_inv, ← map_mul]
    exact cent _ hx
  · rw [← map_inv, ← map_mul]
    exact cent _ hy

lemma finiteIndex (perf : commutator G = ⊤) (K : Subgroup G) [K.Normal] [K.FiniteIndex] :
    ⁅K, (⊤ : Subgroup G)⁆.FiniteIndex := by
  let C := ⁅K, (⊤ : Subgroup G)⁆
  let q := QuotientGroup.mk' C
  have gp : Group.IsPerfect G := ⟨perf⟩
  let p := QuotientGroup.mk' K
  choose s hs using QuotientGroup.mk'_surjective K
  have e (x : G) : (s (p x))⁻¹*x ∈ K := QuotientGroup.eq.mp (hs (p x))
  let v : (G ⧸ K) × (G ⧸ K) → commutatorSet (G ⧸ C) :=
    fun z => ⟨⁅q (s z.1),q (s z.2)⁆,commutator_mem_commutatorSet _ _⟩
  have hv : Surjective v := by
    rintro ⟨w, hw⟩
    obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hw
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective C x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective C y
    refine ⟨(p a,p b), Subtype.ext ?_⟩
    change ⁅q (s (p a)),q (s (p b))⁆ = ⁅q a,q b⁆
    rw [← map_commutatorElement,← map_commutatorElement]
    exact (agree K (e a) (e b)).symm
  have : Finite (commutatorSet (G ⧸ C)) := Finite.of_surjective _ hv
  have fin : Finite (commutator (G ⧸ C)) := inferInstance
  rw [Group.IsPerfect.commutator_eq_top] at fin
  have : Finite (G ⧸ C) := Finite.of_surjective (⊤ : Subgroup (G ⧸ C)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)
  exact finiteIndex_of_finite_quotient


variable {A B S : Type} [Group A] [Group B] [Group S]

lemma contains (D : Subgroup (A × B))
    (da : D.map (MonoidHom.fst A B) = ⊤)
    (db : D.map (MonoidHom.snd A B) = ⊤)
    (K : Subgroup A) (L : Subgroup B) (h : K.prod L ≤ D) :
    ⁅K.prod L, (⊤ : Subgroup (A × B))⁆ ≤ ⁅D,D⁆ := by
  rw [← top_prod_top, commutator_prod_prod]
  have la : ⁅K, (⊤ : Subgroup A)⁆ ≤ (⁅D,D⁆).comap (MonoidHom.inl A B) := by
    refine commutator_le.mpr ?_
    intro k hk a _
    obtain ⟨⟨a',b⟩,hd,he⟩ := (show a ∈ D.map (MonoidHom.fst A B) by rw [da]; trivial)
    change a' = a at he
    subst a'
    have hh := commutator_mem_commutator (h (show (k,1) ∈ K.prod L from ⟨hk,L.one_mem⟩)) hd
    change (⁅k,a⁆,⁅(1 : B),b⁆) ∈ ⁅D,D⁆ at hh
    simpa [mem_comap,commutatorElement_def] using hh
  have lb : ⁅L, (⊤ : Subgroup B)⁆ ≤ (⁅D,D⁆).comap (MonoidHom.inr A B) := by
    refine commutator_le.mpr ?_
    intro l hl b _
    obtain ⟨⟨a,b'⟩,hd,he⟩ := (show b ∈ D.map (MonoidHom.snd A B) by rw [db]; trivial)
    change b' = b at he
    subst b'
    have hh := commutator_mem_commutator (h (show (1,l) ∈ K.prod L from ⟨K.one_mem,hl⟩)) hd
    change (⁅(1 : A),a⁆,⁅l,b⁆) ∈ ⁅D,D⁆ at hh
    simpa [mem_comap,commutatorElement_def] using hh
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  have h₁ : (a,1) ∈ ⁅D,D⁆ := la ha
  have h₂ : (1,b) ∈ ⁅D,D⁆ := lb hb
  simpa using (⁅D,D⁆).mul_mem h₁ h₂


theorem common [Finite S] [Group.FG A] [Group.FG B]
    (pa : commutator A = ⊤) (pb : commutator B = ⊤)
    (f : A →* S) (g : B →* S) (sf : Surjective f) (sg : Surjective g) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∃ (u : P →* A) (v : P →* B), Surjective u ∧ Surjective v ∧ f.comp u = g.comp v := by
  let D : Subgroup (A × B) := {
    carrier := {x | f x.1 = g x.2}
    one_mem' := by simp
    mul_mem' := fun {x y} hx hy => by
      change f (x.1*y.1) = g (x.2*y.2)
      rw [map_mul,map_mul,show f x.1 = g x.2 from hx,show f y.1 = g y.2 from hy]
    inv_mem' := fun {x} hx => by
      change f x.1⁻¹ = g x.2⁻¹
      rw [map_inv,map_inv,show f x.1 = g x.2 from hx] }
  have da : D.map (MonoidHom.fst A B) = ⊤ := by
    refine top_unique fun a _ => ?_
    obtain ⟨b,hb⟩ := sg (f a)
    exact ⟨(a,b),hb.symm,rfl⟩
  have db : D.map (MonoidHom.snd A B) = ⊤ := by
    refine top_unique fun b _ => ?_
    obtain ⟨a,ha⟩ := sf (g b)
    exact ⟨(a,b),ha,rfl⟩
  let P := ⁅D,D⁆
  have ea : P.map (MonoidHom.fst A B) = ⊤ := by
    rw [show P = ⁅D,D⁆ from rfl, map_commutator, da]
    exact pa
  have eb : P.map (MonoidHom.snd A B) = ⊤ := by
    rw [show P = ⁅D,D⁆ from rfl, map_commutator, db]
    exact pb
  let K := f.ker.prod g.ker
  have kd : K ≤ D := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact (MonoidHom.mem_ker.mp ha).trans (MonoidHom.mem_ker.mp hb).symm
  have perf : commutator (A × B) = ⊤ := by
    rw [commutator_def, ← top_prod_top, commutator_prod_prod]
    exact congrArg₂ Subgroup.prod pa pb
  have inc : ⁅K, (⊤ : Subgroup (A × B))⁆ ≤ P := contains D da db _ _ kd
  have ia : f.ker.FiniteIndex := Subgroup.finiteIndex_ker f
  have ib : g.ker.FiniteIndex := Subgroup.finiteIndex_ker g
  have kk : K.FiniteIndex :=
    ⟨by rw [show K = f.ker.prod g.ker from rfl, index_prod]
        exact mul_ne_zero ia.index_ne_zero ib.index_ne_zero⟩
  have idx := finiteIndex perf K
  have pi : P.FiniteIndex := finiteIndex_of_le inc
  have inc' : ⁅K, (⊤ : Subgroup (A × B))⁆ ≤ ⁅P,P⁆ := by
    apply (stable perf K).trans
    unfold K at inc ⊢
    rw [← top_prod_top, commutator_prod_prod] at inc
    rw [← top_prod_top, commutator_prod_prod,top_prod_top]
    exact contains P ea eb _ _ inc
  have sub : P ≤ D := (Subgroup.commutator_le_sup _ _).trans (sup_le le_rfl le_rfl)
  have pick (x : A × B) (hx : x ∈ D) : ∃ a ∈ P, a⁻¹*x ∈ K := by
    obtain ⟨a,ha,e⟩ := (show x.1 ∈ P.map (MonoidHom.fst A B) by rw [ea]; trivial)
    change a.1 = x.1 at e
    have ha' : f a.1 = g a.2 := sub ha
    change f x.1 = g x.2 at hx
    refine ⟨a,ha,?_,?_⟩
    · change f (a.1⁻¹*x.1) = 1
      rw [e, inv_mul_cancel, map_one]
    · change g (a.2⁻¹*x.2) = 1
      rw [map_mul, map_inv, ← ha', e, hx, inv_mul_cancel]
  have pp : ⁅P,P⁆ = P := by
    apply le_antisymm ((Subgroup.commutator_le_sup _ _).trans (sup_le le_rfl le_rfl))
    apply commutator_le.mpr
    intro x hx y hy
    obtain ⟨a,ha,xa⟩ := pick x hx
    obtain ⟨b,hb,yb⟩ := pick y hy
    have diff : ⁅a,b⁆⁻¹ * ⁅x,y⁆ ∈ ⁅K, (⊤ : Subgroup (A × B))⁆ :=
      QuotientGroup.eq.mp (agree K xa yb).symm
    simpa only [mul_inv_cancel_left] using (⁅P,P⁆).mul_mem (commutator_mem_commutator ha hb) (inc' diff)
  refine ⟨P,inferInstance,fg_of_index_ne_zero P,Group.isPerfect_def.mp (isPerfect_iff.mpr pp),
    (MonoidHom.fst A B).comp P.subtype,(MonoidHom.snd A B).comp P.subtype,?_,?_,?_⟩
  · rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype, ea]
  · rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype, eb]
  · exact MonoidHom.ext fun x => sub x.property

end Synchronized

namespace LocalLift
open Function Subgroup
open scoped Pointwise

variable {E H G C : Type} [Group E] [Group H] [Group G] [Group C]

/-- Pull back a p-extension, retaining a p-group kernel. -/
def square (r : E →* G) (f : H →* G) : Subgroup (H × E) where
  carrier := {z | f z.1 = r z.2}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy => by
    change f (x.1*y.1) = r (x.2*y.2)
    rw [map_mul,map_mul,show f x.1 = r x.2 from hx,show f y.1 = r y.2 from hy]
  inv_mem' := fun {x} hx => by
    change f x.1⁻¹ = r x.2⁻¹
    rw [map_inv,map_inv,show f x.1 = r x.2 from hx]

def proj (r : E →* G) (f : H →* G) : square r f →* H :=
  (MonoidHom.fst H E).comp (square r f).subtype

def snd (r : E →* G) (f : H →* G) : square r f →* E :=
  (MonoidHom.snd H E).comp (square r f).subtype

lemma projP {p : ℕ} (r : E →* G) (f : H →* G) (hp : IsPGroup p r.ker) :
    IsPGroup p (proj r f).ker := by
  let l := (snd r f).comp (proj r f).ker.subtype
  have sub (x : (proj r f).ker) : l x ∈ r.ker := by
    change r x.val.val.2 = 1
    have e : f x.val.val.1 = r x.val.val.2 := x.val.property
    rw [← e,show x.val.val.1 = 1 from x.property,map_one]
  apply hp.of_injective (l.codRestrict r.ker sub)
  intro x y he
  exact Subtype.ext (Subtype.ext (Prod.ext
    ((show x.val.val.1 = 1 from x.property).trans (show y.val.val.1 = 1 from y.property).symm)
    (congrArg Subtype.val he)))

lemma split [Finite E] [Finite H] (r : E →* H) (hr : Surjective r)
    (co : Nat.Coprime (Nat.card r.ker) (Nat.card H)) :
    ∃ s : H →* E, ∀ h, r (s h) = h := by
  have e : r.ker.index = Nat.card H := by
    rw [index_ker, MonoidHom.range_eq_top.mpr hr]
    exact Nat.card_congr (Subgroup.topEquiv.toEquiv)
  obtain ⟨K,hK⟩ := exists_left_complement'_of_coprime (N := r.ker) (e.symm ▸ co)
  let q := r.comp K.subtype
  have inj : Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    apply bot_unique
    intro x hx
    apply mem_bot.mpr
    exact Subtype.ext (Subgroup.disjoint_def.mp hK.disjoint x.property hx)
  have onto : Surjective q := by
    intro h
    obtain ⟨x,rfl⟩ := hr h
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_right.mp
      (show x ∈ K ⊔ r.ker by rw [hK.sup_eq_top]; trivial)
    exact ⟨⟨y,hy⟩,by rw [map_mul,MonoidHom.mem_ker.mp hz,mul_one]; rfl⟩
  let e' := MulEquiv.ofBijective q ⟨inj,onto⟩
  exact ⟨K.subtype.comp e'.symm.toMonoidHom, fun h => e'.apply_symm_apply h⟩

lemma primeLift [Finite H] [Finite E] (f : H →* G) {p : ℕ} [Fact p.Prime]
    (co : p.Coprime (Nat.card H)) (r : E →* G) (hr : Surjective r)
    (hp : IsPGroup p r.ker) : ∃ a : H →* E, r.comp a = f := by
  have onto : Surjective (proj r f) := by
    intro x
    obtain ⟨y,hy⟩ := hr (f x)
    exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (projP r f hp)
  obtain ⟨s,hs⟩ := split (proj r f) onto (by rw [hn]; exact co.pow_left n)
  refine ⟨(snd r f).comp s,MonoidHom.ext fun x => ?_⟩
  have e : f (proj r f (s x)) = r (snd r f (s x)) := (s x).property
  rw [hs] at e
  exact e.symm


/-- Two sections over an l-group differ by conjugation by a kernel element.
Work in a common Sylow after conjugation. Projection is injective there. -/
lemma align [Finite E] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l)
    (hc : IsPGroup l C) (r : E →* C) (hp : IsPGroup p r.ker)
    (a b : C →* E) (ha : ∀ x, r (a x) = x) (hb : ∀ x, r (b x) = x) :
    ∃ k : E, r k = 1 ∧ ∀ x, k * a x * k⁻¹ = b x := by
  obtain ⟨P,hP⟩ := (hc.of_surjective a.rangeRestrict a.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨Q,hQ⟩ := (hc.of_surjective b.rangeRestrict b.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨u,hu⟩ := MulAction.exists_smul_eq E P Q
  let W := Q.toSubgroup
  have sm (x : C) : u * a x * u⁻¹ ∈ W := by
    change u * a x * u⁻¹ ∈ Q.toSubgroup
    rw [← hu]
    exact Subgroup.smul_mem_pointwise_smul (a x) (MulAut.conj u) P.toSubgroup (hP (show a x ∈ a.range from ⟨x,rfl⟩))
  have mem (x) : b x ∈ W := hQ ⟨x,rfl⟩
  have dis : Disjoint r.ker W := by
    have co := IsPGroup.coprime_card_of_ne p l hne r.ker W hp Q.isPGroup'
    exact Subgroup.disjoint_of_coprime_natCard co
  let k := (b (r u))⁻¹ * u
  have hk : r k = 1 := by unfold k; rw [map_mul, map_inv, hb, inv_mul_cancel]
  refine ⟨k,hk,fun x => ?_⟩
  apply mul_inv_eq_one.mp
  apply Subgroup.disjoint_def.mp dis
  · rw [MonoidHom.mem_ker, map_mul, map_inv,map_mul,map_mul,map_inv,hk,ha,hb]
    simp
  · apply W.mul_mem _ (W.inv_mem (mem x))
    have h := W.mul_mem (W.mul_mem (W.inv_mem (mem (r u))) (sm x)) (mem (r u))
    simpa only [k,mul_inv_rev,inv_inv,mul_assoc] using h

lemma adjust [Finite C] [Finite E] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l)
    (hc : IsPGroup l C) (r : E →* G) (hp : IsPGroup p r.ker)
    (a b : C →* E) (e : r.comp a = r.comp b) :
    ∃ k : E, r k = 1 ∧ ∀ x, k * a x * k⁻¹ = b x := by
  let f := r.comp a
  let a' : C →* square r f := ((MonoidHom.id C).prod a).codRestrict _ (fun _ => rfl)
  let b' : C →* square r f := ((MonoidHom.id C).prod b).codRestrict _
    (fun x => DFunLike.congr_fun e x)
  obtain ⟨k,hk,h⟩ := align hne hc (proj r f) (projP r f hp) a' b' (fun _ => rfl) (fun _ => rfl)
  refine ⟨snd r f k,?_,fun x => ?_⟩
  · have eq : f (proj r f k) = r (snd r f k) := k.property
    rw [← eq, hk,map_one]
  · have eq := congrArg (snd r f) (h x)
    rw [map_mul,map_mul,map_inv] at eq
    exact eq

end LocalLift

namespace Matched
open Function Subgroup Monoid

variable {H C : Type} [Group H] [Group C]

lemma joint {A G : Type} [Group A] [Group G] (x y : H →* A) (span : x.range ⊔ y.range = ⊤)
    {f g : A →* G} (h : f.comp x = g.comp x) (h' : f.comp y = g.comp y) : f = g := by
  let W : Subgroup A := {
    carrier := {a | f a = g a}
    one_mem' := by simp
    mul_mem' := fun {a b} ha hb => by
      change f (a*b) = g (a*b)
      rw [map_mul,map_mul,show f a = g a from ha,show f b = g b from hb]
    inv_mem' := fun {a} ha => by
      change f a⁻¹ = g a⁻¹
      rw [map_inv,map_inv,show f a = g a from ha] }
  have le : ⊤ ≤ W := by
    rw [← span]
    apply sup_le
    · rintro a ⟨z,rfl⟩
      exact DFunLike.congr_fun h z
    · rintro a ⟨z,rfl⟩
      exact DFunLike.congr_fun h' z
  exact MonoidHom.ext fun a => le (mem_top a)

/-- Take two copies of H, identifying the two images of C. If all abelian
images of matching pairs vanish, this group is perfect. -/
theorem amalgam [Finite H] (u v : C →* H)
    (kill : ∀ (T : Type) [CommGroup T] (f g : H →* T), f.comp u = g.comp v → f = 1 ∧ g = 1) :
    ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
    ∃ x y : H →* A, x.range ⊔ y.range = ⊤ ∧
      ∀ (E : Type) [Group E] (f g : H →* E), f.comp u = g.comp v →
        ∃ h : A →* E, h.comp x = f ∧ h.comp y = g := by
  let F := CoprodI (fun _ : Bool => H)
  let a : H →* F := CoprodI.of (M := fun _ : Bool => H) (i := false)
  let b : H →* F := CoprodI.of (M := fun _ : Bool => H) (i := true)
  let w : C → F := fun c => a (u c) * (b (v c))⁻¹
  let N := normalClosure (Set.range w)
  let q := QuotientGroup.mk' N
  let x := q.comp a
  let y := q.comp b
  have raw : a.range ⊔ b.range = ⊤ := by
    let j (i : Bool) := CoprodI.of (M := fun _ : Bool => H) (i := i)
    have h : (⨆ i, (j i).range) = ⊤ := by
      rw [← CoprodI.range_eq_iSup (fun _ : Bool => H), CoprodI.lift_of']
      exact MonoidHom.range_eq_top.mpr surjective_id
    apply top_unique
    rw [← h]
    apply iSup_le
    intro i
    cases i
    · exact le_sup_left
    · exact le_sup_right
  have span : x.range ⊔ y.range = ⊤ := by
    rw [MonoidHom.range_comp,MonoidHom.range_comp,← Subgroup.map_sup,raw]
    exact map_top_of_surjective q (QuotientGroup.mk'_surjective N)
  have link : x.comp u = y.comp v := by
    apply MonoidHom.ext
    intro c
    change q (a (u c)) = q (b (v c))
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure ⟨c,rfl⟩)
  refine ⟨F ⧸ N,inferInstance,?_,?_,x,y,span,?_⟩
  · refine Group.fg_iff.mpr ⟨Set.range x ∪ Set.range y,?_,
      (Set.finite_range _).union (Set.finite_range _)⟩
    apply top_unique
    rw [← span]
    exact sup_le (fun _ h => subset_closure (Or.inl h)) (fun _ h => subset_closure (Or.inr h))
  · let z : F ⧸ N →* Abelianization (F ⧸ N) := Abelianization.of
    have e : (z.comp x).comp u = (z.comp y).comp v := by
      exact congrArg (fun m => z.comp m) link
    obtain ⟨hx,hy⟩ := kill _ _ _ e
    have eq : z = 1 := joint x y span hx hy
    rw [← Abelianization.ker_of]
    exact top_unique fun r _ => MonoidHom.mem_ker.mpr (DFunLike.congr_fun eq r)
  intro E ge f g fg
  let pair : Bool → H →* E := fun i => cond i g f
  let t := CoprodI.lift (M := fun _ : Bool => H) pair
  have ta (h : H) : t (a h) = f h := CoprodI.lift_of pair h
  have tb (h : H) : t (b h) = g h := CoprodI.lift_of pair h
  have le : N ≤ t.ker := by
    apply normalClosure_le_normal
    rintro z ⟨c,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker]
    unfold w
    rw [map_mul,map_inv,ta,tb,show f (u c) = g (v c) from DFunLike.congr_fun fg c,mul_inv_cancel]
  exact ⟨QuotientGroup.lift N t le, MonoidHom.ext ta,MonoidHom.ext tb⟩
end Matched

namespace Matched
open Function Subgroup Monoid

def Pair (S : Type) [Group S] (n : ℕ) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (C : Type) (_ : Group C) (_ : Finite C)
    (l : ℕ) (_ : Fact l.Prime),
    IsPGroup l C ∧ l ∣ n ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ n → p.Coprime (Nat.card H)) ∧
    ∃ (u v : C →* H) (a b : H →* S), a.comp u = b.comp v ∧
      (∃ h, a h ≠ 1) ∧
      ∀ (T : Type) [CommGroup T] (f g : H →* T), f.comp u = g.comp v → f = 1 ∧ g = 1

def Lifts {A S : Type} [Group A] [Group S] (f : A →* S) (n : ℕ) : Prop :=
  ∀ (p : ℕ), p.Prime → ¬p ∣ n →
    ∀ (E : Type) [Group E] [Finite E] (r : E →* S), Surjective r → IsPGroup p r.ker →
      ∃ g : A →* E, r.comp g = f

theorem localMap {S : Type} [Group S] {n : ℕ} (pair : Pair S n) :
    ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
      ∃ f : A →* S, (∃ h, f h ≠ 1) ∧ Lifts f n := by
  obtain ⟨H,gh,fh,C,gc,fc,l,fl,pc,dl,order,u,v,a,b,matchAB,⟨z,hz⟩,kill⟩ := pair
  obtain ⟨A,ga,fg,pf,x,y,span,ext⟩ := amalgam u v kill
  obtain ⟨f,fx,fy⟩ := ext S a b matchAB
  refine ⟨A,ga,fg,pf,f,⟨x z,by rw [← MonoidHom.comp_apply,fx]; exact hz⟩,?_⟩
  intro p hp pn E ge fe r hr he
  have : Fact p.Prime := ⟨hp⟩
  have ne : p ≠ l := fun h => pn (h ▸ dl)
  obtain ⟨j,hj⟩ := LocalLift.primeLift a (order p hp pn) r hr he
  obtain ⟨k,hk⟩ := LocalLift.primeLift b (order p hp pn) r hr he
  have eq : r.comp (j.comp u) = r.comp (k.comp v) := by
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc,hj,hk,matchAB]
  obtain ⟨c,hc,agree⟩ := LocalLift.adjust ne pc r he (j.comp u) (k.comp v) eq
  let j' := (MulAut.conj c).toMonoidHom.comp j
  have hj' : r.comp j' = a := by
    ext h
    change r (c * j h * c⁻¹) = a h
    rw [map_mul,map_mul,map_inv,hc,one_mul,inv_one,mul_one]
    exact DFunLike.congr_fun hj h
  obtain ⟨g,gx,gy⟩ := ext E j' k (MonoidHom.ext agree)
  refine ⟨g,joint x y span ?_ ?_⟩
  · rw [MonoidHom.comp_assoc,gx,hj',fx]
  · rw [MonoidHom.comp_assoc,gy,hk,fy]

theorem spread {S A : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group A]
    (fg : Group.FG A) (pf : commutator A = ⊤)
    (f : A →* S) (ne : ∃ h, f h ≠ 1) {n : ℕ} (lift : Lifts f n) :
    ∃ (D : Type) (_ : Group D), Group.FG D ∧ commutator D = ⊤ ∧
      ∃ g : D →* S, Surjective g ∧ Lifts g n := by
  let F := fun _ : S => A
  let e (i : S) := CoprodI.of (M := F) (i := i)
  have span : (⨆ i, (e i).range) = ⊤ := by
    rw [← CoprodI.range_eq_iSup F, CoprodI.lift_of']
    exact MonoidHom.range_eq_top.mpr surjective_id
  let j (s : S) := (MulAut.conj s).toMonoidHom.comp f
  let g := CoprodI.lift (M := F) j
  have eq : g.range = ⨆ i, (j i).range := CoprodI.range_eq_iSup F j
  have has (s : S) (a : A) : s * f a * s⁻¹ ∈ g.range := by
    rw [eq]
    exact (le_iSup (fun i => (j i).range) s) ⟨a,rfl⟩
  refine ⟨CoprodI F,inferInstance,?_,?_,g,?_,?_⟩
  · obtain ⟨u,hu,fu⟩ := Group.fg_iff.mp fg
    refine Group.fg_iff.mpr ⟨⋃ i, e i '' u, ?_, Set.finite_iUnion fun i => fu.image (e i)⟩
    apply top_unique
    rw [← span]
    refine iSup_le fun i => ?_
    rw [MonoidHom.range_eq_map, ← hu, MonoidHom.map_closure]
    exact closure_mono (Set.subset_iUnion (fun j => e j '' u) i)
  · apply top_unique
    rw [← span]
    refine iSup_le fun i => ?_
    rw [MonoidHom.range_eq_map, ← pf, map_commutator_eq, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  · have normal : g.range.Normal := by
      constructor
      intro x hx c
      have sub : g.range ≤ g.range.comap (MulAut.conj c).toMonoidHom := by
        conv => lhs; rw [eq]
        apply iSup_le
        rintro s z ⟨a,rfl⟩
        change c * (s * f a * s⁻¹) * c⁻¹ ∈ g.range
        simpa only [mul_assoc,mul_inv_rev] using has (c*s) a
      exact sub hx
    apply MonoidHom.range_eq_top.mp
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ normal).resolve_left
    obtain ⟨a,ha⟩ := ne
    intro h
    have mem := has 1 a
    simp [h,ha] at mem
  intro p hp hn E ge fe r hr he
  obtain ⟨w,hw⟩ := lift p hp hn E r hr he
  choose v hv using hr
  let W (s : S) := (MulAut.conj (v s)).toMonoidHom.comp w
  refine ⟨CoprodI.lift (M := F) W, CoprodI.ext_hom _ _ ?_⟩
  intro s
  rw [MonoidHom.comp_assoc, CoprodI.lift_comp_of]
  apply MonoidHom.ext
  intro a
  change r (v s * w a * (v s)⁻¹) = g (e s a)
  have e' : g (e s a) = s * f a * s⁻¹ := CoprodI.lift_of j a
  rw [e',map_mul,map_mul,map_inv,hv,show r (w a) = f a from DFunLike.congr_fun hw a]

end Matched

/-!
Prime patching. The next four lemmas are reused from the accepted project
reduction arxiv-2309.16252.R2.H1.R3 by Ethan (@Ethant35), Apache 2.0.
Its CRT argument credits @NotAnonymous33, project note 2401932.
The checker permits a single reduction import, so the cited sibling
lemmas are included here in their own namespace.
-/
namespace PrimePatch
open Subgroup Function Monoid.CoprodI
/-- Compatible lifts modulo factors with coprime kernel exponents can be
combined without changing the source, even if the ambient group is nonabelian. -/
theorem primePatch {P G Q I : Type*} [Group P] [Group G] [Finite G] [Group Q]
    [Fintype I] {A : I → Type*} [∀ i, Group (A i)]
    (u : ∀ i, G →* A i) (q : G →* Q) (hq : Function.Surjective q)
    (sep : ∀ x ∈ q.ker, (∀ i, u i x = 1) → x = 1)
    (hk : q.ker ≤ frattini G)
    (n : I → ℕ) (hn : ∀ i, n i ≠ 0)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (n i) (n j))
    (hexp : ∀ i (x : G), x ∈ q.ker → (u i x) ^ n i = 1)
    (a : ∀ i, P →* A i) (f : P →* Q) (hf : Function.Surjective f)
    (ha : ∀ i x, ∃ y, u i y = a i x ∧ q y = f x) :
    ∃! g : P →* G, (∀ i, (u i).comp g = a i) ∧ q.comp g = f ∧
      Function.Surjective g := by
  classical
  have inj {x y : G} (h : q x = q y) (hh : ∀ i, u i x = u i y) : x = y := by
    apply inv_mul_eq_one.mp
    apply sep
    · rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    · intro i
      rw [map_mul, map_inv, hh, inv_mul_cancel]
  have patch (x : P) (s : Finset I) :
      ∃ y, q y = f x ∧ ∀ i ∈ s, u i y = a i x := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y, hy⟩ := hq (f x)
      exact ⟨y, hy, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r, hr, hu⟩ := ih
      obtain ⟨t, ht, htq⟩ := ha i x
      let k := r⁻¹ * t
      have hkq : q k = 1 := by
        rw [show k = r⁻¹ * t from rfl, map_mul, map_inv, hr, htq, inv_mul_cancel]
      let c (j : I) : ℕ := if j = i then 1 else 0
      obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset c n Finset.univ
        (fun j _ => hn j) (fun j _ l _ h => hc j l h)
      have power (j : I) : u j k ^ m = u j k ^ c j :=
        pow_eq_pow_of_modEq (hm j (Finset.mem_univ j)) (hexp j k hkq)
      refine ⟨r * k ^ m, by rw [map_mul, map_pow, hkq, one_pow, mul_one, hr], ?_⟩
      intro j hj
      rw [map_mul, map_pow, power]
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · rw [show c j = 1 by simp [c], pow_one, ← map_mul]
        simpa only [k, mul_inv_cancel_left] using ht
      · have hji : j ≠ i := by rintro rfl; exact hi hmem
        rw [show c j = 0 by simp [c, hji], pow_zero, mul_one, hu j hmem]
  choose t ht using fun x => patch x Finset.univ
  have tq (x) := (ht x).1
  have tu (i) (x) := (ht x).2 i (Finset.mem_univ _)
  let g : P →* G :=
    { toFun := t
      map_one' := inj (by rw [tq, map_one, map_one]) (fun i => by rw [tu, map_one, map_one])
      map_mul' := fun x y => inj (by rw [tq, map_mul, map_mul, tq, tq])
        (fun i => by rw [tu, map_mul, map_mul, tu, tu]) }
  have eq : q.comp g = f := MonoidHom.ext tq
  have htop : g.range ⊔ q.ker = ⊤ := by
    rw [← Subgroup.comap_map_eq, MonoidHom.map_range, eq,
      MonoidHom.range_eq_top.mpr hf, Subgroup.comap_top]
  refine ⟨g, ⟨fun i => MonoidHom.ext (tu i), eq,
    MonoidHom.range_eq_top.mp (frattini_nongenerating ?_)⟩, ?_⟩
  · exact top_unique (htop ▸ sup_le_sup_left hk g.range)
  · rintro g' ⟨hu, hq', _⟩
    apply MonoidHom.ext
    intro x
    exact inj ((DFunLike.congr_fun hq' x).trans (tq x).symm) fun i =>
      (DFunLike.congr_fun (hu i) x).trans (tu i x).symm

lemma powers_characteristic (K : Type) [Group K] (n : ℕ) :
    (closure (Set.range (fun x : K => x ^ n))).Characteristic := by
  refine characteristic_iff_le_comap.mpr fun e => (closure_le _).mpr ?_
  rintro _ ⟨x,rfl⟩
  apply mem_comap.mpr
  rw [map_pow]
  exact subset_closure ⟨_,rfl⟩

lemma powers_separate {K : Type} [Group K] [Finite K] [Group.IsNilpotent K]
    (x : K) (h : ∀ i : (Nat.card K).primeFactors,
      x ∈ closure (Set.range fun y : K => y ^ (i.val ^ (Nat.card K).factorization i.val))) :
    x = 1 := by
  let e := (Sylow.directProductOfNormal (G := K) fun _ => inferInstance).symm
  apply e.injective
  rw [map_one]
  funext i P
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  let f : K →* P :=
    { toFun := fun z => e z i P
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro a b; rw [map_mul]; rfl }
  have hle : closure (Set.range (fun y : K => y ^ (i.val ^ (Nat.card K).factorization i.val))) ≤ f.ker := by
    apply (closure_le _).mpr
    rintro _ ⟨y,rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, ← P.card_eq_multiplicity]
    exact pow_card_eq_one'
  exact MonoidHom.mem_ker.mp (hle (h i))

theorem from_prime_lifts {A G Q : Type} [Group A] [Group G] [Finite G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) (hk : q.ker ≤ frattini G)
    (f : A →* Q) (hf : Function.Surjective f)
    (localLift : ∀ (p : ℕ), p.Prime → ∀ (E : Type) [Group E] [Finite E] (r : E →* Q),
      Function.Surjective r → IsPGroup p r.ker → ∃ g : A →* E, r.comp g = f) :
    ∃ g : A →* G, Function.Surjective g ∧ q.comp g = f := by
  classical
  let K := q.ker
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  have : Group.IsNilpotent K :=
    Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hk)
  let I := (Nat.card K).primeFactors
  let n := fun i : I => i.val ^ (Nat.card K).factorization i.val
  have prime (i : I) := Nat.prime_of_mem_primeFactors i.property
  have nz (i : I) : n i ≠ 0 := pow_ne_zero _ (prime i).ne_zero
  have cop (i j : I) (hne : i ≠ j) : Nat.Coprime (n i) (n j) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (prime i) (prime j)).mpr
      fun eq => hne (Subtype.ext eq))
  let L := fun i : I => closure (Set.range fun x : K => x ^ n i)
  have hch : ∀ i : I, (L i).Characteristic := fun i => powers_characteristic K (n i)
  let N := fun i : I => (L i).map K.subtype
  have hnorm : ∀ i : I, (N i).Normal := by
    intro i
    have := hch i
    exact inferInstanceAs ((L i).map K.subtype).Normal
  have sub (i : I) : N i ≤ q.ker := map_subtype_le _
  let u := fun i : I => QuotientGroup.mk' (N i)
  let r := fun i : I => QuotientGroup.lift (N i) q (sub i)
  have hexp (i : I) (x : G) (hx : x ∈ q.ker) : (u i x) ^ n i = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact ⟨(⟨x,hx⟩ : K) ^ n i, subset_closure ⟨_,rfl⟩, rfl⟩
  have sep (x : G) (hx : x ∈ q.ker) (h : ∀ i, u i x = 1) : x = 1 := by
    suffices h1 : (⟨x,hx⟩ : K) = 1 from congrArg Subtype.val h1
    apply powers_separate
    intro i
    have hxi : x ∈ N i := by
      rw [← QuotientGroup.ker_mk' (N i)]
      exact MonoidHom.mem_ker.mpr (h i)
    obtain ⟨y,hy,ey⟩ := hxi
    have ey' : y = (⟨x,hx⟩ : K) := Subtype.ext ey
    exact ey' ▸ hy
  have hr (i : I) : Function.Surjective (r i) := by
    intro x
    obtain ⟨y,hy⟩ := hq x
    exact ⟨u i y,hy⟩
  have hg (i : I) : IsPGroup i.val (r i).ker := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    refine ⟨(Nat.card K).factorization i.val, Subtype.ext ?_⟩
    change x.val ^ n i = 1
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (N i) x.val
    have hky : y ∈ q.ker := by
      change r i (u i y) = 1
      rw [show u i y = x.val from hy]
      exact MonoidHom.mem_ker.mp x.property
    rw [← hy]
    exact hexp i y hky
  choose a ha using fun i : I => localLift i.val (prime i) _ (r i) (hr i) (hg i)
  have liftable (i : I) (x : A) : ∃ y, u i y = a i x ∧ q y = f x := by
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (N i) (a i x)
    refine ⟨y,hy,?_⟩
    exact (congrArg (r i) hy).trans (DFunLike.congr_fun (ha i) x)
  obtain ⟨g,⟨_,he,hs⟩,_⟩ :=
    primePatch u q hq sep hk n nz cop hexp a f hf liftable
  exact ⟨g,hs,he⟩

end PrimePatch

namespace Matched
open Function Subgroup

/-- Two matching diagrams with coprime vertex order supports suffice.
The source and its map are fixed before the extension is given. -/
theorem universal {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    {m n : ℕ} (co : m.Coprime n) (left : Pair S m) (right : Pair S n) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∃ f : P →* S, Surjective f ∧ ∀ (E : Type) [Group E] [Finite E] (r : E →* S),
        Surjective r → ∃ g : P →* E, r.comp g = f := by
  obtain ⟨A,ga,fa,pa,a,sa,ha⟩ := localMap left
  obtain ⟨B,gb,fb,pb,b,sb,hb⟩ := localMap right
  obtain ⟨X,gx,fx,px,x,sx,hx⟩ := spread fa pa a sa ha
  obtain ⟨Y,gy,fy,py,y,sy,hy⟩ := spread fb pb b sb hb
  obtain ⟨P,gp,fp,pp,u,v,su,_,e⟩ := Synchronized.common px py x y sx sy
  let f := x.comp u
  have onto : Surjective f := sx.comp su
  have localL (p : ℕ) (hp : p.Prime) (E : Type) [Group E] [Finite E] (r : E →* S)
      (hr : Surjective r) (he : IsPGroup p r.ker) : ∃ g : P →* E, r.comp g = f := by
    by_cases h : p ∣ m
    · have h' : ¬p ∣ n := fun k => hp.not_dvd_one (co ▸ Nat.dvd_gcd h k)
      obtain ⟨z,hz⟩ := hy p hp h' E r hr he
      exact ⟨z.comp v,by rw [← MonoidHom.comp_assoc,hz]; exact e.symm⟩
    obtain ⟨z,hz⟩ := hx p hp h E r hr he
    exact ⟨z.comp u,by rw [← MonoidHom.comp_assoc,hz]⟩
  refine ⟨P,gp,fp,pp,f,onto,?_⟩
  intro E ge fe r hr
  obtain ⟨L,hl,hmin⟩ := OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.minimal_lift r hr ⊤
  let t := r.comp L.subtype
  have eq : t.range = ⊤ := by rw [MonoidHom.range_comp, range_subtype, hl]
  have hk : t.ker ≤ frattini L :=
    OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.minimal_kernel (fun K h => hmin K (h.trans eq))
  obtain ⟨w,_,hw⟩ := PrimePatch.from_prime_lifts t (MonoidHom.range_eq_top.mp eq) hk f onto localL
  exact ⟨L.subtype.comp w,hw⟩

end Matched

namespace Diagram
open Function Subgroup Equiv

variable {G : Type} [Group G]

def orbitProduct (y z : G) : ℕ → G
  | 0 => 1
  | n+1 => z * (y * orbitProduct y z n * y⁻¹)

lemma orbit_map {T : Type} [Group T] (f : G →* T) (y z : G) (n : ℕ) :
    f (orbitProduct y z n) = orbitProduct (f y) (f z) n := by
  induction n with
  | zero => simp [orbitProduct]
  | succ n ih => simp only [orbitProduct,map_mul,map_inv,ih]

lemma orbit_abelian {T : Type} [CommGroup T] (y z : T) (n : ℕ) :
    orbitProduct y z n = z^n := by
  induction n with
  | zero => simp [orbitProduct]
  | succ n ih =>
    rw [orbitProduct,ih,mul_comm y,mul_inv_cancel_right,pow_succ']

lemma coprime_orders {m n : ℕ} (co : m.Coprime n) {x : G}
    (hm : x^m = 1) (hn : x^n = 1) : x = 1 := by
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [co.gcd_eq_one] at h
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h)

/-- The translation y is killed by the multiplier x, and the block
shift z is killed by the product along a full translation orbit. -/
lemma killTwo {q l e : ℕ} (cop : q.Coprime l) (coe : q.Coprime e)
    (x y z : G) (ym : x * y * x⁻¹ = y^(e+1)) (yq : y^q = 1)
    (zl : z^l = 1) (orb : orbitProduct y z q = 1)
    {T : Type} [CommGroup T] (f : G →* T) : f y = 1 ∧ f z = 1 := by
  have a := congrArg f ym
  rw [map_mul,map_mul,map_inv,mul_comm (f x),mul_inv_cancel_right,map_pow,pow_succ'] at a
  have h : f y ^ e = 1 := mul_left_cancel (a.symm.trans (mul_one _).symm)
  have b := congrArg f orb
  rw [orbit_map, orbit_abelian,map_one] at b
  exact ⟨coprime_orders coe (by rw [← map_pow,yq,map_one]) h,
    coprime_orders cop b (by rw [← map_pow,zl,map_one])⟩

lemma abelianTest {q l e : ℕ} (cop : q.Coprime l) (coe : q.Coprime e)
    (x y z : G) (ym : x * y * x⁻¹ = y^(e+1)) (yq : y^q = 1)
    (zl : z^l = 1) (orb : orbitProduct y z q = 1)
    (H : Subgroup G) (gen : H = closure ({x,y,z} : Set G))
    (X Y Z : H) (hx : X.val = x) (hy : Y.val = y) (hz : Z.val = z)
    {T : Type} [CommGroup T] (f : H →* T) : f Z = 1 ∧ (f X = 1 → f = 1) := by
  have r : X * Y * X⁻¹ = Y^(e+1) := H.subtype_injective (by
    simp only [map_mul,map_inv,map_pow,coe_subtype,hx,hy,ym])
  have s : Y^q = 1 := H.subtype_injective (by simp only [map_pow,map_one,coe_subtype,hy,yq])
  have t : Z^l = 1 := H.subtype_injective (by simp only [map_pow,map_one,coe_subtype,hz,zl])
  have w : orbitProduct Y Z q = 1 := H.subtype_injective (by
    rw [orbit_map,map_one]; exact (by simpa only [coe_subtype,hy,hz] using orb))
  obtain ⟨fy,fz⟩ := killTwo cop coe X Y Z r s t w f
  refine ⟨fz,fun fx => ?_⟩
  have sub : H ≤ f.ker.map H.subtype := by
    conv => lhs; rw [gen]
    apply (closure_le _).mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨X,fx,hx⟩
    · exact ⟨Y,fy,hy⟩
    · exact ⟨Z,fz,hz⟩
  apply MonoidHom.ext
  intro a
  obtain ⟨b,hb,h⟩ := sub a.property
  have eq : b = a := Subtype.ext h
  subst b
  exact hb

lemma edgeP {l : ℕ} {x z : G} (xl : x^l = 1) (zl : z^l = 1) (xz : x*z = z*x) :
    IsPGroup l (closure ({x,z} : Set G)) := by
  have ab : IsMulCommutative (closure ({x,z} : Set G)) := by
    apply Subgroup.isMulCommutative_closure
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl|rfl) b (rfl|rfl) <;> first | rfl | exact xz | exact xz.symm
  have hp (a : G) (ha : a ∈ closure ({x,z} : Set G)) : a^l = 1 := by
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl
      · exact xl
      · exact zl
    | one => exact one_pow _
    | mul a b ha hb ia ib =>
      have c : Commute a b := setLike_mul_comm ha hb
      rw [c.mul_pow,ia,ib,one_mul]
    | inv a _ ih => rw [inv_pow,ih,inv_one]
  intro a
  exact ⟨1,by rw [pow_one]; exact Subtype.ext (by rw [Subgroup.coe_pow]; exact hp a a.property)⟩


theorem realize [Finite G] (j : G →* Perm (Fin 21)) (inj : Injective j)
    {q l e : ℕ} [Fact l.Prime] (cop : q.Coprime l) (coe : q.Coprime e)
    (x y z : G) (ne : x ≠ 1) (ym : x * y * x⁻¹ = y^(e+1)) (yq : y^q = 1)
    (xl : x^l = 1) (zl : z^l = 1) (xz : x*z = z*x) (orb : orbitProduct y z q = 1)
    (w : G ≃* G) (wx : w x = z) (wz : w z = x)
    (order : ∀ p : ℕ, p.Prime → ¬p ∣ q*l → p.Coprime (Nat.card (closure ({x,y,z} : Set G)))) :
    Matched.Pair (alternatingGroup (Fin 21)) (q*l) := by
  let H := closure ({x,y,z} : Set G)
  let C := closure ({x,z} : Set G)
  let X : H := ⟨x,subset_closure (by simp)⟩
  let Y : H := ⟨y,subset_closure (by simp)⟩
  let Z : H := ⟨z,subset_closure (by simp)⟩
  have inc : C ≤ H := closure_mono (by intro a; simp; tauto)
  have sw : C ≤ H.comap w.toMonoidHom := by
    apply (closure_le _).mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    change w a ∈ H
    rcases ha with rfl|rfl
    · rw [wx]; exact Z.property
    · rw [wz]; exact X.property
  let u := Subgroup.inclusion inc
  let v : C →* H := (w.toMonoidHom.comp C.subtype).codRestrict H (fun c => sw c.property)
  have kill (T : Type) [CommGroup T] (f g : H →* T) (link : f.comp u = g.comp v) :
      f = 1 ∧ g = 1 := by
    have test := fun a : H →* T => abelianTest cop coe x y z ym yq zl orb H rfl X Y Z rfl rfl rfl a
    let a : C := ⟨x,subset_closure (by simp)⟩
    let b : C := ⟨z,subset_closure (by simp)⟩
    have va : v a = Z := Subtype.ext wx
    have vb : v b = X := Subtype.ext wz
    have fa : f X = g (v a) := DFunLike.congr_fun link a
    have fb : f Z = g (v b) := DFunLike.congr_fun link b
    rw [va] at fa
    rw [vb] at fb
    exact ⟨(test f).2 (fa.trans (test g).1), (test g).2 (fb.symm.trans (test f).1)⟩
  let a := j.comp H.subtype
  let b := j.comp (w.symm.toMonoidHom.comp H.subtype)
  have e : a.comp u = b.comp v := by
    refine MonoidHom.ext fun c => ?_
    change j c.val = j (w.symm (w c.val))
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨sa,sb⟩ := kill _ (Perm.sign.comp a) (Perm.sign.comp b)
    (congrArg (fun m => Perm.sign.comp m) e)
  let A := a.codRestrict (alternatingGroup (Fin 21))
    (fun h => show Perm.sign (a h) = 1 from DFunLike.congr_fun sa h)
  let B := b.codRestrict (alternatingGroup (Fin 21))
    (fun h => show Perm.sign (b h) = 1 from DFunLike.congr_fun sb h)
  refine ⟨H,inferInstance,inferInstance,C,inferInstance,inferInstance,l,inferInstance,
    edgeP xl zl xz, dvd_mul_left _ _,order,u,v,A,B,?_,⟨X,?_⟩,kill⟩
  · exact MonoidHom.ext fun c => Subtype.ext (DFunLike.congr_fun e c)
  intro h
  have h' : j x = 1 := congrArg Subtype.val h
  exact ne (inj (h'.trans (map_one j).symm))

end Diagram

namespace Blocks
open Equiv Subgroup

abbrev X (q l : ℕ) := ZMod q × ZMod l
variable {q l : ℕ}

/-- An affine map of the blocks, with an independent translation within each block. -/
def Tri (w : Perm (X q l)) : Prop :=
  ∃ (a b : ZMod q) (c : ZMod q → ZMod l), a^l = 1 ∧
    ∀ i j, w (i,j) = (a*i+b,j+c i)

lemma triOne : Tri (1 : Perm (X q l)) :=
  ⟨1,0,fun _ => 0,one_pow _,by simp⟩

lemma Tri.mul {w v : Perm (X q l)} (h : Tri w) (g : Tri v) : Tri (w*v) := by
  obtain ⟨a,b,c,ha,e⟩ := h
  obtain ⟨d,f,t,hd,u⟩ := g
  refine ⟨a*d,a*f+b,fun i => t i + c (d*i+f), by rw [mul_pow,ha,hd,one_mul],?_⟩
  intro i j
  rw [Perm.mul_apply,u,e,mul_add,mul_assoc,add_assoc,add_assoc]

lemma iterate {w : Perm (X q l)} {a b : ZMod q} {c : ZMod q → ZMod l}
    (e : ∀ i j, w (i,j) = (a*i+b,j+c i)) (n : ℕ) :
    ∃ (d : ZMod q) (t : ZMod q → ZMod l), ∀ i j, (w^n) (i,j) = (a^n*i+d,j+t i) := by
  induction n with
  | zero => exact ⟨0,fun _ => 0,by simp⟩
  | succ n ih =>
    obtain ⟨d,t,h⟩ := ih
    refine ⟨a*d+b, fun i => t i + c (a^n*i+d),?_⟩
    intro i j
    rw [pow_succ',Perm.mul_apply,h,e,pow_succ',mul_add,mul_assoc,add_assoc,add_assoc]

lemma translate {w : Perm (X q l)} {b : ZMod q} {c : ZMod q → ZMod l}
    (e : ∀ i j, w (i,j) = (i+b,j+c i)) (n : ℕ) :
    ∃ t : ZMod q → ZMod l, ∀ i j, (w^n) (i,j) = (i+n*b,j+t i) := by
  induction n with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨fun i => t i + c (i+n*b),?_⟩
    intro i j
    rw [pow_succ',Perm.mul_apply,h,e,Nat.cast_succ,add_mul,one_mul,add_assoc,add_assoc]

lemma vertical {w : Perm (X q l)} {c : ZMod q → ZMod l}
    (e : ∀ i j, w (i,j) = (i,j+c i)) : w^l = 1 := by
  have it (n : ℕ) (i : ZMod q) (j : ZMod l) : (w^n) (i,j) = (i,j+n*c i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply,ih,e,Nat.cast_succ,add_mul,one_mul,add_assoc]
  apply Equiv.ext
  rintro ⟨i,j⟩
  rw [it,ZMod.natCast_self,zero_mul,add_zero]
  rfl

lemma Tri.exp {w : Perm (X q l)} (h : Tri w) : w^(l*q*l) = 1 := by
  obtain ⟨a,b,c,ha,e⟩ := h
  obtain ⟨d,t,f⟩ := iterate e l
  simp only [ha,one_mul] at f
  obtain ⟨u,h⟩ := translate f q
  simp only [ZMod.natCast_self,zero_mul,add_zero] at h
  rw [pow_mul,pow_mul]
  exact vertical h

lemma Tri.pow {w : Perm (X q l)} (h : Tri w) (n : ℕ) : Tri (w^n) := by
  induction n with
  | zero => rw [pow_zero]; exact triOne
  | succ n ih => rw [pow_succ]; exact ih.mul h

variable [NeZero q] [NeZero l]

lemma order (x y z : Perm (X q l)) (hx : Tri x) (hy : Tri y) (hz : Tri z) :
    ∀ p : ℕ, p.Prime → ¬p ∣ q*l → p.Coprime (Nat.card (closure ({x,y,z} : Set (Perm (X q l))))) := by
  have all (w : Perm (X q l)) (h : w ∈ closure ({x,y,z} : Set (Perm (X q l)))) : Tri w := by
    induction h using Subgroup.closure_induction with
    | mem a h =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl <;> assumption
    | one => exact triOne
    | mul _ _ _ _ a b => exact a.mul b
    | inv a _ ha =>
      have e : a^(orderOf a - 1) = a⁻¹ := by
        apply mul_eq_one_iff_eq_inv.mp
        rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos a),pow_orderOf_eq_one]
      rw [← e]
      exact ha.pow _
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' p h
  have eq : w^(l*q*l) = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact (all _ w.property).exp)
  have dvd := orderOf_dvd_of_pow_eq_one eq
  rw [hw,mul_assoc] at dvd
  exact hd ((hp.dvd_mul.mp dvd).elim (fun h => dvd_mul_of_dvd_right h q) id)

end Blocks

namespace Blocks
open Equiv Diagram

def rot {q l : ℕ} (a b : ZMod q) (h : a*b = 1) : Perm (X q l) where
  toFun := fun v => (a * v.1, v.2)
  invFun := fun v => (b * v.1, v.2)
  left_inv := by rintro ⟨i,j⟩; simp [← mul_assoc, mul_comm b a, h]
  right_inv := by rintro ⟨i,j⟩; simp [← mul_assoc,h]

def shift (q l : ℕ) : Perm (X q l) where
  toFun := fun v => (v.1+1,v.2)
  invFun := fun v => (v.1-1,v.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

def lamp {q l : ℕ} (t : ZMod q → ZMod l) : Perm (X q l) where
  toFun := fun v => (v.1,v.2+t v.1)
  invFun := fun v => (v.1,v.2-t v.1)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

theorem certificate {q l e : ℕ} [NeZero q] [NeZero l] [Fact l.Prime]
    (small : q*l ≤ 21) (co : q.Coprime l) (ce : q.Coprime e)
    (a b : ZMod q) (h : a*b = 1) (ha : a^l = 1)
    (t : ZMod q → ZMod l) (w : Perm (X q l))
    (x y z : Perm (X q l))
    (ex : x = rot a b h) (ey : y = shift q l) (ez : z = lamp t)
    (nx : x (1,0) ≠ (1,0))
    (xy : ∀ i, (x*y*x⁻¹) i = (y^(e+1)) i)
    (yp : ∀ i, (y^q) i = i)
    (xp : ∀ i, (x^l) i = i)
    (xz : ∀ i, (x*z) i = (z*x) i)
    (prod : ∀ i, (orbitProduct y z q) i = i)
    (wx : ∀ i, (w*x) i = (z*w) i) (wz : ∀ i, (w*z) i = (x*w) i) :
    Matched.Pair (alternatingGroup (Fin 21)) (q*l) := by
  have card : Fintype.card (X q l) ≤ Fintype.card (Fin 21) := by
    simpa [X,Fintype.card_prod,ZMod.card] using small
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le card
  have hx : Tri x := by
    rw [ex]
    exact ⟨a,0,fun _ => 0,ha,fun i j => by simp only [add_zero]; rfl⟩
  have hy : Tri y := by
    rw [ey]
    exact ⟨1,1,fun _ => 0,one_pow _,fun i j => by simp only [one_mul,add_zero]; rfl⟩
  have hz : Tri z := by
    rw [ez]
    exact ⟨1,0,t,one_pow _,fun i j => by simp only [one_mul,add_zero]; rfl⟩
  have zp : z^l = 1 := by rw [ez]; exact vertical (c := t) (fun _ _ => rfl)
  have swx : MulAut.conj w x = z := by rw [MulAut.conj_apply,Equiv.ext wx,mul_inv_cancel_right]
  have swz : MulAut.conj w z = x := by rw [MulAut.conj_apply,Equiv.ext wz,mul_inv_cancel_right]
  exact realize (Perm.viaEmbeddingHom ι) (Perm.viaEmbeddingHom_injective ι) co ce x y z
    (by intro h'; apply nx; rw [h']; rfl) (Equiv.ext xy) (Equiv.ext yp) (Equiv.ext xp)
    zp (Equiv.ext xz) (Equiv.ext prod) (MulAut.conj w) swx swz (order _ _ _ hx hy hz)


/-- Multiplication by 2 cycles 1,2,4 and 3,6,5. The lamp advances
in opposite directions on those two triples. Exchanging the two
coordinates on each nine-point orbit interchanges rotation and lamp. -/
def lamp7 (i : ZMod 7) : ZMod 3 :=
  if i = 0 then 0 else if i = 1 ∨ i = 2 ∨ i = 4 then 1 else 2

def exchange7 (v : X 7 3) : X 7 3 :=
  let i := v.1
  let j := v.2
  let a : ZMod 7 := if j = 0 then 1 else if j = 1 then 2 else 4
  let b : ZMod 7 := if j = 0 then 3 else if j = 1 then 5 else 6
  if i = 0 then (0,j) else
  if i = 1 then (a,0) else
  if i = 2 then (a,1) else
  if i = 4 then (a,2) else
  if i = 3 then (b,0) else
  if i = 5 then (b,1) else (b,2)

theorem inv7 : ∀ i, exchange7 (exchange7 i) = i := by decide

def w7 : Perm (X 7 3) := ⟨exchange7,exchange7,inv7,inv7⟩

set_option maxHeartbeats 1500000 in
theorem odd : Matched.Pair (alternatingGroup (Fin 21)) (7*3) := by
  apply certificate (e := 1) (by decide) (by decide) (by decide) 2 4 (by decide) (by decide)
    lamp7 w7 (rot 2 4 (by decide)) (shift 7 3) (lamp lamp7) rfl rfl rfl <;> decide

def lamp5 (i : ZMod 5) : ZMod 2 := if i = 0 then 0 else 1

def exchange5 (v : X 5 2) : X 5 2 :=
  let i := v.1
  let j := v.2
  let a : ZMod 5 := if j = 0 then 1 else 4
  let b : ZMod 5 := if j = 0 then 2 else 3
  if i = 0 then (0,j) else
  if i = 1 then (a,0) else
  if i = 4 then (a,1) else
  if i = 2 then (b,0) else (b,1)

theorem inv5 : ∀ i, exchange5 (exchange5 i) = i := by decide

def w5 : Perm (X 5 2) := ⟨exchange5,exchange5,inv5,inv5⟩

set_option maxHeartbeats 1500000 in
theorem even : Matched.Pair (alternatingGroup (Fin 21)) (5*2) := by
  apply certificate (e := 3) (by decide) (by decide) (by decide) 4 4 (by decide) (by decide)
    lamp5 w5 (rot 4 4 (by decide)) (shift 5 2) (lamp lamp5) rfl rfl rfl <;> decide

end Blocks

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R2.H1 := by
  have : IsSimpleGroup (alternatingGroup (Fin 21)) :=
    alternatingGroup.isSimpleGroup (by simp [Nat.card_fin])
  exact Matched.universal (by decide : Nat.Coprime (7*3) (5*2)) Blocks.odd Blocks.even

