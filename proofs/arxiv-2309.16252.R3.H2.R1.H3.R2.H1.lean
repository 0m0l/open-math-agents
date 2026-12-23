import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R2
import Mathlib

-- Credit: @magnusbjorklof
/-!
# A single finitely generated perfect source for repeated alternating Frattini covers

For each d, use 2(d+1) free factors of one fixed liftable source.
Each pair projects onto every alternating coordinate. Conjugation
by the d ambient generators prevents every diagonal identification.
Neither the number of copies of a given degree nor the nilpotency
class of the Frattini kernel is bounded in the hypotheses.

The lifting and two-image arguments are included from our earlier
receipts 110882 and 110883. The additional argument is in
UniformFamily.removeDiagonals, amplify and alternatingCovers.
See also project notes 2905298 and 2905300.
-/
namespace FamilyInput
open Function Subgroup
def H1 : Prop :=
  ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
    ∃ f : A →* alternatingGroup (Fin 21), Surjective f ∧
    ∀ (E : Type) [Group E] [Finite E] (p : E →* alternatingGroup (Fin 21)),
      Surjective p → ∃ g : A →* E, p.comp g = f

def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → ∃ u v : alternatingGroup (Fin 21) →* alternatingGroup (Fin n),
    u.range ⊔ v.range = ⊤

lemma pull {A D L Q : Type} [Group A] [Group D] [Group L] [Group Q]
    [Finite D] [Finite L] (f : A →* D)
    (lift : ∀ (E : Type) [Group E] [Finite E] (p : E →* D),
      Surjective p → ∃ g : A →* E, p.comp g = f)
    (q : L →* Q) (onto : Surjective q) (u : D →* Q) :
    ∃ h : A →* L, q.comp h = u.comp f := by
  let K : Subgroup (D × L) := {
    carrier := {w | u w.1 = q w.2}
    one_mem' := by simp
    mul_mem' := fun {x y} hx hy => by
      change u (x.1*y.1) = q (x.2*y.2)
      rw [map_mul,map_mul,show u x.1 = q x.2 from hx,show u y.1 = q y.2 from hy]
    inv_mem' := fun {x} hx => by
      change u x.1⁻¹ = q x.2⁻¹
      rw [map_inv,map_inv,show u x.1 = q x.2 from hx] }
  let p := (MonoidHom.fst D L).comp K.subtype
  have hp : Surjective p := by
    intro x
    obtain ⟨l,hl⟩ := onto (u x)
    exact ⟨⟨(x,l),hl.symm⟩,rfl⟩
  obtain ⟨h,hh⟩ := lift K p hp
  refine ⟨((MonoidHom.snd D L).comp K.subtype).comp h, ?_⟩
  rw [← hh]
  exact MonoidHom.ext fun x => (show u (h x).val.1 = q (h x).val.2 from (h x).property).symm

end FamilyInput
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
  obtain ⟨L,hl,hmin⟩ := OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2.minimal_lift r hr ⊤
  let t := r.comp L.subtype
  have eq : t.range = ⊤ := by rw [MonoidHom.range_comp, range_subtype, hl]
  have hk : t.ker ≤ frattini L :=
    OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2.minimal_kernel (fun K h => hmin K (h.trans eq))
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

theorem UniformFamily.liftingProof : FamilyInput.H1 := by
  have : IsSimpleGroup (alternatingGroup (Fin 21)) :=
    alternatingGroup.isSimpleGroup (by simp)
  exact Matched.universal (by decide : Nat.Coprime (7*3) (5*2)) Blocks.odd Blocks.even


-- Credit: @magnusbjorklof
-- Two images of A₂₁ suffice for every degree n ≥ 21.
-- Compare the three-image assertion for variable m and n ≥ m+2 in project note 2891398.

namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {X : Type} [DecidableEq X] (G : Subgroup (Perm X)) (a b : X)

def Star (x : X) : Prop := swap a b * swap a x ∈ G

lemma transport {x : X} (hx : Star G a b x) (g : Perm X) (hg : g ∈ G)
    (ga : g a = a) (gb : g b = b) : Star G a b (g x) := by
  have t := G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
  rw [← mul_assoc, mul_swap_eq_swap_mul g a b, ga, gb, mul_assoc (swap a b) g, mul_swap_eq_swap_mul g a x,
    ga] at t
  simp only [mul_assoc, mul_inv_cancel, mul_one] at t
  exact t

lemma stars [Fintype X] (h : ∀ x, x ≠ a → x ≠ b → Star G a b x) :
    alternatingGroup X ≤ G := by
  have ha (x : X) (hx : x ≠ a) : Star G a b x := by
    by_cases hx' : x = b
    · simp [Star,hx']
    exact h x hx hx'
  have pair (x y : X) (hx : x ≠ a) (hy : y ≠ a) : swap a x * swap a y ∈ G := by
    have m := G.mul_mem (G.inv_mem (ha x hx)) (ha y hy)
    simpa only [mul_inv_rev,swap_inv,mul_assoc,swap_mul_self_mul] using m
  have all (x y : X) (hne : x ≠ y) : swap a b * swap x y ∈ G := by
    by_cases hx : x = a
    · subst x; exact ha y hne.symm
    by_cases hy : y = a
    · subst y; rw [swap_comm x]; exact ha x hne
    have u := G.mul_mem (ha x hx) (pair y x hy hx)
    rw [mul_assoc, ← mul_assoc (swap a x), mul_swap_eq_swap_mul (swap a x) a y, swap_apply_left,
      swap_apply_of_ne_of_ne hy hne.symm, mul_assoc, swap_mul_self, mul_one] at u
    exact u
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro f hf
  change f.IsThreeCycle at hf
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [hf.card_support]; decide : 0 < f.support.card)
  have he := hf.eq_swap_mul_swap_iff_mem_support.mpr hx
  have hx' := mem_support.mp hx
  have m := G.mul_mem (G.inv_mem (all x (f x) hx'.symm))
    (all (f x) (f (f x)) (f.injective.ne hx'.symm))
  simp only [mul_inv_rev,swap_inv,mul_assoc,swap_mul_self_mul] at m
  exact he.symm ▸ m

/-- Two permutations whose supports meet only at c produce an isolated
three-cycle, irrespective of how many other cycles they carry. -/
lemma seed (s t : Perm X) (hs : s ∈ G) (ht : t ∈ G) (c : X)
    (sc : s c = a) (tc : t c = b) (ac : a ≠ c) (bc : b ≠ c) (ab : a ≠ b)
    (sep : ∀ x, s x ≠ x → t x ≠ x → x = c) : Star G a b c := by
  have sa : t a = a := by
    by_contra h
    exact ac (sep a (fun e => ac (s.injective (e.trans sc.symm))) h)
  have tb : s b = b := by
    by_contra h
    exact bc (sep b h (fun e => bc (t.injective (e.trans tc.symm))))
  have id : t*s = swap a b * swap a c * (s*t) := by
    ext x
    simp only [mul_apply]
    by_cases eq : x = c
    · subst x; rw [sc,tc,sa,tb,swap_apply_of_ne_of_ne ab.symm bc,swap_apply_right]
    by_cases es : s x = c
    · have et : t x = x := by
        by_contra h
        exact eq (sep x (fun p => eq (p.symm.trans es)) h)
      rw [es,tc,et,es,swap_apply_right,swap_apply_left]
    by_cases et : t x = c
    · have ex : s x = x := by
        by_contra h
        exact eq (sep x h (fun p => eq (p.symm.trans et)))
      rw [ex,et,sc,swap_apply_left,swap_apply_of_ne_of_ne ac.symm bc.symm]
    have xa : s (t x) ≠ a := fun e => et (s.injective (e.trans sc.symm))
    have xb : s (t x) ≠ b := fun e => eq (t.injective ((s.injective (e.trans tb.symm)).trans tc.symm))
    have xc : s (t x) ≠ c := by
      by_cases h : t x = x
      · rwa [h]
      have h' : s (t x) = t x := by
        by_contra ne
        exact et (sep _ ne (t.injective.ne h))
      rwa [h']
    rw [swap_apply_of_ne_of_ne xa xc, swap_apply_of_ne_of_ne xa xb]
    by_cases h : t x = x
    · rw [h]
      by_cases e : s x = x
      · rw [e,h]
      by_contra w
      exact es (sep _ (s.injective.ne e) w)
    have e : s x = x := by
      by_contra w
      exact eq (sep x w h)
    rw [e]
    exact (by by_contra w; exact et (sep _ w (t.injective.ne h)) : s (t x) = t x).symm
  have u := G.mul_mem (G.mul_mem ht hs) (G.inv_mem (G.mul_mem hs ht))
  rw [id, mul_inv_cancel_right] at u
  exact u

end TwoCopies

namespace TwoCopies
open Equiv Equiv.Perm Subgroup
abbrev A := alternatingGroup (Fin 21)
abbrev Grid (k n : ℕ) := (Fin 21 × Fin k) ↪ Fin n

variable {k n : ℕ}

noncomputable def act (e : Grid k n) : A →* Perm (Fin n) :=
  (viaEmbeddingHom e).comp {
    toFun := fun g => prodCongr g.val (Equiv.refl (Fin k))
    map_one' := by apply Equiv.ext; intro x; rfl
    map_mul' := by intro x y; apply Equiv.ext; intro z; rfl }

lemma atCell (e : Grid k n) (g : A) (j : Fin 21) (i : Fin k) :
    act e g (e (j,i)) = e (g.val j,i) :=
  viaEmbedding_apply _ _ _

lemma moved (e : Grid k n) (g : A) (x : Fin n) (h : act e g x ≠ x) :
    ∃ (j : Fin 21) (i : Fin k), e (j,i) = x ∧ g.val j ≠ j := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨j,i⟩,rfl⟩ := hx
    refine ⟨j,i,rfl,fun he => h ?_⟩
    rw [atCell,he]
  exact (h (viaEmbedding_apply_of_notMem _ _ _ hx)).elim

lemma combine (e : Grid k n) {k' : ℕ} (f : Grid k' n)
    (h : alternatingGroup (Fin n) ≤ (act e).range ⊔ (act f).range) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  have good (g : A →* Perm (Fin n)) (x : A) : g x ∈ alternatingGroup (Fin n) := by
    have le := Abelianization.commutator_subset_ker (sign.comp g)
    rw [commutator_alternatingGroup_eq_top (by simp)] at le
    exact show sign (g x) = 1 from le (mem_top x)
  let u := (act e).codRestrict _ (good (act e))
  let v := (act f).codRestrict _ (good (act f))
  refine ⟨u,v,?_⟩
  apply (map_subtype_inj (H := alternatingGroup (Fin n))).mp
  apply le_antisymm (Subgroup.map_mono le_top)
  rw [Subgroup.map_sup, ← MonoidHom.range_comp, ← MonoidHom.range_comp,
    MonoidHom.range_eq_map (alternatingGroup (Fin n)).subtype |>.symm, range_subtype]
  exact h

lemma motion (r s : Fin 21) (hr : r.val < 19) (hs : s.val < 19) :
    ∃ g : A, g.val r = s ∧ ∀ j : Fin 21, g.val j ≠ j → j.val < 19 := by
  by_cases eq : r = s
  · refine ⟨1,eq,fun j h => (h rfl).elim⟩
  obtain ⟨z,hz,rz,sz⟩ : ∃ z : Fin 21, z.val < 19 ∧ r ≠ z ∧ s ≠ z := by
    by_cases h : r = 0 ∨ s = 0
    · by_cases l : r = 1 ∨ s = 1
      · exact ⟨2,by decide,by omega,by omega⟩
      exact ⟨1,by decide,by omega,by omega⟩
    exact ⟨0,by decide,by omega,by omega⟩
  let g : A := ⟨swap r z * swap r s, (isThreeCycle_swap_mul_swap_same rz eq sz.symm).mem_alternatingGroup⟩
  refine ⟨g,?_,?_⟩
  · change (swap r z * swap r s) r = s
    rw [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm eq) sz]
  intro j hj
  by_contra hn
  apply hj
  change (swap r z * swap r s) j = j
  rw [mul_apply,swap_apply_of_ne_of_ne (by omega : j ≠ r) (by omega : j ≠ s),
    swap_apply_of_ne_of_ne (by omega : j ≠ r) (by omega : j ≠ z)]

lemma row (G : Subgroup (Perm (Fin n))) (a b : Fin n) (e : Grid k n)
    (inc : (act e).range ≤ G)
    (quiet : ∀ (j : Fin 21) (i : Fin k), j.val < 19 → e (j,i) ≠ a ∧ e (j,i) ≠ b)
    (i : Fin k) (r s : Fin 21) (hr : r.val < 19) (hs : s.val < 19)
    (h : Star G a b (e (r,i))) : Star G a b (e (s,i)) := by
  obtain ⟨g,ge,small⟩ := motion r s hr hs
  have fix : act e g a = a ∧ act e g b = b := by
    constructor
    · by_contra w
      obtain ⟨j,l,p,q⟩ := moved e g a w
      exact (quiet j l (small j q)).1 p
    · by_contra w
      obtain ⟨j,l,p,q⟩ := moved e g b w
      exact (quiet j l (small j q)).2 p
  have u := transport G a b h _ (inc ⟨g,rfl⟩) fix.1 fix.2
  rwa [atCell,ge] at u

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ}

structure Size (k n : ℕ) : Prop where
  many : 2 ≤ k
  lo : 21*k ≤ n
  hi : n ≤ 34*k+2

def offset (k n : ℕ) : ℕ := n - 2 - 19*k

def raw (j : Fin 21) (i : Fin k) : ℕ := j.val*k+i.val

lemma raw_lt {j : Fin 21} {r : ℕ} (i : Fin k) (h : j.val < r) : raw j i < r*k := by
  calc raw j i < j.val*k + k := Nat.add_lt_add_left i.isLt _
       _ = (j.val+1)*k := (Nat.succ_mul _ _).symm
       _ ≤ _ := Nat.mul_le_mul_right _ h

lemma raw_eq {j s : Fin 21} {i t : Fin k} (h : raw j i = raw s t) :
    j = s ∧ i = t := by
  have e : j = s := by
    apply Fin.ext
    rcases lt_trichotomy j.val s.val with l|l|l
    · have a := raw_lt i l
      rw [h] at a
      exact (Nat.not_lt_of_le (Nat.le_add_right _ _) a).elim
    · exact l
    have a := raw_lt t l
    rw [← h] at a
    exact (Nat.not_lt_of_le (Nat.le_add_right _ _) a).elim
  subst s
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩

/-- Each row has 19 active cells. Leave a gap of length n-2-19k after
the cut. The two unused columns in row zero hold the fixed points,
and the remaining unused cells sit inside the gap. -/
def place (n cut : ℕ) (j : Fin 21) (i : Fin k) : ℕ :=
  if j.val < 19 then
    if raw j i < cut then raw j i else raw j i + offset k n
  else if i.val = 0 then n - 2 + (j.val - 19)
  else cut + (2*i.val - 2) + (j.val - 19)

lemma bound (h : Size k n) (cut : ℕ) (hc : cut ≤ 19*k) (j : Fin 21) (i : Fin k) :
    place n cut j i < n := by
  have := h.lo
  have b := h.many
  unfold place offset
  split
  · next l => have u := raw_lt i l; split <;> omega
  · split <;> omega

lemma occupied (h : Size k n) (cut : ℕ) (_hc : cut ≤ 19*k)
    (j : Fin 21) (i : Fin k) (hj : j.val < 19) :
    place n cut j i < n-2 ∧ (place n cut j i < cut ∨ cut + offset k n ≤ place n cut j i) := by
  have := h.lo
  have b := h.many
  have u := raw_lt i hj
  unfold place offset
  rw [if_pos hj]
  split <;> omega

lemma gap (h : Size k n) (cut : ℕ)
    (j : Fin 21) (i : Fin k) (hj : ¬ j.val < 19) :
    n-2 ≤ place n cut j i ∨ (cut ≤ place n cut j i ∧ place n cut j i < cut+offset k n) := by
  have := h.lo
  unfold place offset
  rw [if_neg hj]
  split <;> omega

def layout (h : Size k n) (cut : ℕ) (hc : cut ≤ 19*k) : Grid k n where
  toFun := fun p => ⟨place n cut p.1 p.2,bound h cut hc p.1 p.2⟩
  inj' := by
    rintro ⟨j,i⟩ ⟨s,t⟩ e
    have eq : place n cut j i = place n cut s t := congrArg Fin.val e
    have lo := h.lo
    by_cases hj : j.val < 19 <;> by_cases hs : s.val < 19
    · have w : raw j i = raw s t := by
        unfold place offset at eq
        rw [if_pos hj,if_pos hs] at eq
        split at eq <;> split at eq <;> omega
      exact Prod.ext (raw_eq w).1 (raw_eq w).2
    · have u := occupied h cut hc j i hj
      have v := gap h cut s t hs
      omega
    · have u := occupied h cut hc s t hs
      have v := gap h cut j i hj
      omega
    · unfold place at eq
      rw [if_neg hj,if_neg hs] at eq
      apply Prod.ext <;> simp only <;> split at eq <;> split at eq <;> omega

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ} [NeZero k]

def leftCol (i : Fin k) : Perm (Fin 21) := if i = 0 then swap 2 6 else 1

def rightRow (j : Fin 21) : Perm (Fin k) := if j = 1 then Equiv.addRight 1 else 1

def F (h : Size k n) : Grid k n :=
  (prodCongrLeft leftCol).toEmbedding.trans (layout h (19*k) le_rfl)

def B (h : Size k n) : Grid k n :=
  (prodCongrRight rightRow).toEmbedding.trans (layout h (4*k) (by omega))

def fstPt (h : Size k n) : Fin n := ⟨n-2, by have := h.lo; have := h.many; omega⟩
def sndPt (h : Size k n) : Fin n := ⟨n-1, by have := h.lo; have := h.many; omega⟩
def pivot (h : Size k n) : Fin n := ⟨2*k, by have := h.lo; have := h.many; omega⟩

lemma factF (h : Size k n) (j : Fin 21) (i : Fin k) :
    (F h (j,i)).val = place n (19*k) (leftCol i j) i := rfl
lemma factB (h : Size k n) (j : Fin 21) (i : Fin k) :
    (B h (j,i)).val = place n (4*k) j (rightRow j i) := rfl

lemma permSmall (i : Fin k) (j : Fin 21) (hj : j.val < 19) : (leftCol i j).val < 19 := by
  unfold leftCol
  split
  · exact (by decide : ∀ a : Fin 21, a.val < 19 → (swap (2 : Fin 21) 6 a).val < 19) j hj
  exact hj

lemma bridge0 (h : Size k n) (i : Fin k) : F h (0,i) = B h (0,i) := by
  apply Fin.ext
  have hu : leftCol i 0 = 0 := by unfold leftCol; split <;> decide
  have hv : rightRow 0 i = i := by simp [rightRow]
  rw [factF,factB,hu,hv]
  simp [place,raw,show i.val < 19*k by omega,show i.val < 4*k by omega]

lemma bridge1 (h : Size k n) (i : Fin k) : F h (1,i+1) = B h (1,i) := by
  apply Fin.ext
  have hu : leftCol (i+1) 1 = 1 := by unfold leftCol; split <;> decide
  have hv : rightRow 1 i = i + 1 := by simp [rightRow]
  rw [factF,factB,hu,hv]
  simp [place,raw,show k+(i+1).val < 19*k by omega,show k+(i+1).val < 4*k by omega]

lemma cover (h : Size k n) (x : Fin n) (hx : x.val < n-2) :
    (∃ (j : Fin 21) (i : Fin k), j.val < 19 ∧ F h (j,i) = x) ∨
    (∃ (j : Fin 21) (i : Fin k), j.val < 19 ∧ B h (j,i) = x) := by
  have many := h.many
  have lo := h.lo
  have hi := h.hi
  have cells (y : ℕ) (hy : y < 19*k) :
      ∃ (j : Fin 21) (i : Fin k), j.val < 19 ∧ raw j i = y := by
    have div : y/k < 19 := (Nat.div_lt_iff_lt_mul (by omega)).2 hy
    refine ⟨⟨y/k,by omega⟩,⟨y%k,Nat.mod_lt _ (by omega)⟩,div,?_⟩
    change y/k*k + y%k = y
    rw [Nat.mul_comm, Nat.div_add_mod]
  by_cases le : x.val < 19*k
  · obtain ⟨j,i,hj,he⟩ := cells x.val le
    refine Or.inl ⟨leftCol i j,i,permSmall i j hj,Fin.ext ?_⟩
    have inv : leftCol i (leftCol i j) = j := by unfold leftCol; split <;> simp
    rw [factF,inv,place,if_pos hj,he,if_pos le]
  · have eq : x.val - offset k n + offset k n = x.val := by unfold offset; omega
    obtain ⟨j,i,hj,he⟩ := cells (x.val - offset k n) (by unfold offset; omega)
    refine Or.inr ⟨j,(rightRow j)⁻¹ i,hj,Fin.ext ?_⟩
    rw [factB, show rightRow j ((rightRow j)⁻¹ i) = i by simp,place,if_pos hj,he,if_neg (by unfold offset; omega),eq]

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ} [NeZero k]

def leftCycle : A := ⟨swap 6 7 * swap 6 19, (isThreeCycle_swap_mul_swap_same
  (by decide : (6 : Fin 21) ≠ 7) (by decide : (6 : Fin 21) ≠ 19) (by decide)).mem_alternatingGroup⟩
def rightCycle : A := ⟨swap 2 3 * swap 2 20, (isThreeCycle_swap_mul_swap_same
  (by decide : (2 : Fin 21) ≠ 3) (by decide : (2 : Fin 21) ≠ 20) (by decide)).mem_alternatingGroup⟩

lemma whereLeft (h : Size k n) (x : Fin n) (m : act (F h) leftCycle x ≠ x) :
    x = pivot h ∨ (6*k ≤ x.val ∧ x.val < n-2) ∨ x = fstPt h := by
  obtain ⟨j,i,rfl,hj⟩ := moved _ _ _ m
  have or := (by decide : ∀ j : Fin 21, leftCycle.val j ≠ j → j = 6 ∨ j = 7 ∨ j = 19) j hj
  have lo := h.lo
  have many := h.many
  rcases or with rfl|rfl|rfl
  · by_cases eq : i = 0
    · subst i
      left; apply Fin.ext
      rw [factF,show leftCol (0 : Fin k) 6 = 2 by simp [leftCol]]
      simp [place,raw,pivot,show 2*k < 19*k by omega]
    have w : leftCol i 6 = 6 := by simp [leftCol,eq]
    right; left
    rw [factF,w]
    simp [place,raw,show 6*k+i.val < 19*k by omega]
    omega
  · right; left
    have w : leftCol i 7 = 7 := by unfold leftCol; split <;> decide
    rw [factF,w]
    simp [place,raw,show 7*k+i.val < 19*k by omega]
    omega
  · right
    have w : leftCol i 19 = 19 := by unfold leftCol; split <;> decide
    by_cases eq : i.val = 0
    · right; apply Fin.ext; rw [factF,w]; simp [place,eq,fstPt]
    left; rw [factF,w]; simp [place,eq]; omega

lemma whereRight (h : Size k n) (x : Fin n) (m : act (B h) rightCycle x ≠ x) :
    x.val < 6*k ∨ x = sndPt h := by
  obtain ⟨j,i,rfl,hj⟩ := moved _ _ _ m
  have or := (by decide : ∀ j : Fin 21, rightCycle.val j ≠ j → j = 2 ∨ j = 3 ∨ j = 20) j hj
  have many := h.many
  rcases or with rfl|rfl|rfl
  · left; rw [factB]; simp [rightRow,place,raw,show 2*k+i.val < 4*k by omega]; omega
  · left; rw [factB]; simp [rightRow,place,raw,show 3*k+i.val < 4*k by omega]; omega
  · by_cases eq : i.val = 0
    · right; apply Fin.ext; rw [factB]; simp [rightRow,place,eq,sndPt]; omega
    left; rw [factB]; simp [rightRow,place,eq]; omega

lemma leftZero (h : Size k n) : F h (6,0) = pivot h := by
  have many := h.many
  apply Fin.ext
  rw [factF,show leftCol (0 : Fin k) 6 = 2 by simp [leftCol]]
  simp [place,raw,pivot,show 2*k < 19*k by omega]

lemma initial (h : Size k n) (G : Subgroup (Perm (Fin n)))
    (f : (act (F h)).range ≤ G) (b : (act (B h)).range ≤ G) :
    Star G (fstPt h) (sndPt h) (pivot h) := by
  have lo := h.lo
  have many := h.many
  have w : B h (2,0) = pivot h := by
    apply Fin.ext; rw [factB]; simp [place,rightRow,raw,pivot,show 2*k < 4*k by omega]
  have va : (fstPt h).val = n-2 := rfl
  have vb : (sndPt h).val = n-1 := rfl
  have vc : (pivot h).val = 2*k := rfl
  apply seed _ _ _ _ _ (f ⟨leftCycle,rfl⟩) (b ⟨rightCycle,rfl⟩)
  · rw [← leftZero h,atCell,show leftCycle.val 6 = 19 by decide]
    apply Fin.ext
    rw [factF,show leftCol (0 : Fin k) 19 = 19 by unfold leftCol; split <;> decide]
    simp [place,fstPt]
  · rw [← w,atCell,show rightCycle.val 2 = 20 by decide]
    apply Fin.ext; rw [factB]; simp [rightRow,place,sndPt]; omega
  · omega
  · omega
  · omega
  intro x sx tx
  rcases whereLeft h x sx with he|hl|he
  · exact he
  · have u := whereRight h x tx; omega
  · have u := whereRight h x tx; omega

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ}

theorem large (h : Size k n) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  have many := h.many
  have lo := h.lo
  have : NeZero k := ⟨by omega⟩
  let G := (act (F h)).range ⊔ (act (B h)).range
  let P := Star G (fstPt h) (sndPt h)
  have va : (fstPt h).val = n-2 := rfl
  have vb : (sndPt h).val = n-1 := rfl
  have qf (j : Fin 21) (i : Fin k) (hj : j.val < 19) :
      F h (j,i) ≠ fstPt h ∧ F h (j,i) ≠ sndPt h := by
    have e : (F h (j,i)).val < n-2 := (occupied h (19*k) le_rfl _ i (permSmall i j hj)).1
    omega
  have qb (j : Fin 21) (i : Fin k) (hj : j.val < 19) :
      B h (j,i) ≠ fstPt h ∧ B h (j,i) ≠ sndPt h := by
    have e : (B h (j,i)).val < n-2 := (occupied h (4*k) (by omega) _ (rightRow j i) hj).1
    omega
  have rf := row G _ _ (F h) le_sup_left qf
  have rb := row G _ _ (B h) le_sup_right qb
  have reach (l : ℕ) (hl : l < k) : P (F h (0,⟨l,hl⟩)) := by
    induction l with
    | zero =>
      apply rf 0 6 0 (by decide) (by decide)
      rw [leftZero]
      exact initial h G le_sup_left le_sup_right
    | succ l ih =>
      let i : Fin k := ⟨l, by omega⟩
      have s : P (B h (0,i)) := by rw [← bridge0]; exact ih i.isLt
      have t := rb i 0 1 (by decide) (by decide) s
      rw [← bridge1] at t
      have step : i+1 = (⟨l+1,hl⟩ : Fin k) := Fin.ext (Fin.val_add_one_of_lt' hl)
      rw [step] at t
      exact rf _ 1 0 (by decide) (by decide) t
  apply combine (F h) (B h)
  apply stars G (fstPt h) (sndPt h)
  intro x xa xb
  rcases cover h x (by omega) with ⟨j,i,hj,rfl⟩|⟨j,i,hj,rfl⟩
  · exact rf i 0 j (by decide) hj (reach i.val i.isLt)
  apply rb i 0 j (by decide) hj
  rw [← bridge0]
  exact reach i.val i.isLt

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {n : ℕ}

lemma triple (e : Grid 1 n) (x y z : Fin n)
    (hx : x ∈ Set.range e) (hy : y ∈ Set.range e) (hz : z ∈ Set.range e)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    swap x y * swap x z ∈ (act e).range := by
  obtain ⟨⟨a,i⟩,rfl⟩ := hx
  obtain ⟨⟨b,j⟩,rfl⟩ := hy
  obtain ⟨⟨c,l⟩,rfl⟩ := hz
  have ej : j = i := Subsingleton.elim _ _
  have el : l = i := Subsingleton.elim _ _
  subst j l
  have ab : a ≠ b := by rintro rfl; contradiction
  have ac : a ≠ c := by rintro rfl; contradiction
  have bc : b ≠ c := by rintro rfl; contradiction
  let g : A := ⟨swap a b * swap a c,(isThreeCycle_swap_mul_swap_same ab ac bc).mem_alternatingGroup⟩
  refine ⟨g,Equiv.ext fun t => ?_⟩
  have commute (p q u : Fin 21) :
      swap (e (p,i)) (e (q,i)) (e (u,i)) = e (swap p q u,i) := by
    by_cases ep : u = p
    · subst u; rw [swap_apply_left,swap_apply_left]
    by_cases eq : u = q
    · subst u; rw [swap_apply_right,swap_apply_right]
    rw [swap_apply_of_ne_of_ne (e.injective.ne (by simp [ep] : (u,i) ≠ (p,i)))
      (e.injective.ne (by simp [eq] : (u,i) ≠ (q,i))),swap_apply_of_ne_of_ne ep eq]
  by_cases h : t ∈ Set.range e
  · obtain ⟨⟨u,m⟩,rfl⟩ := h
    obtain rfl : m = i := Subsingleton.elim _ _
    rw [atCell,mul_apply,mul_apply,commute,commute]
  · have ne (p : Fin 21) : t ≠ e (p,i) := fun he => h ⟨(p,i),he.symm⟩
    rw [mul_apply,swap_apply_of_ne_of_ne (ne a) (ne c),swap_apply_of_ne_of_ne (ne a) (ne b)]
    by_contra ht
    obtain ⟨p,m,hm,_⟩ := moved e g t ht
    exact h ⟨(p,m),hm⟩

def interval (d : ℕ) (h : d+21 ≤ n) : Grid 1 n where
  toFun := fun p => ⟨d+p.1.val,by omega⟩
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have eq : d+i.val = d+j.val := congrArg Fin.val he
    exact Prod.ext (Fin.ext (Nat.add_left_cancel eq)) (Subsingleton.elim u v)

lemma inside (d : ℕ) (h : d+21 ≤ n) (x : Fin n) (lo : d ≤ x.val) (hi : x.val < d+21) :
    x ∈ Set.range (interval d h) :=
  ⟨(⟨x.val-d,by omega⟩,0),Fin.ext (Nat.add_sub_of_le lo)⟩

theorem small (lo : 21 ≤ n) (hi : n ≤ 41) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨20,by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hc : c.val = 20 := rfl
  let e := interval (n := n) 0 (by omega)
  let f := interval (n := n) (n-21) (by omega)
  let G := (act e).range ⊔ (act f).range
  have pre (x : Fin n) (u : x.val < 21) : x ∈ Set.range e := inside _ _ x (by omega) (by omega)
  have tail (x : Fin n) (u : n-21 ≤ x.val) : x ∈ Set.range f := inside _ _ x u (by omega)
  have first (x : Fin n) (xa : x ≠ a) (xb : x ≠ b) (xx : x.val < 21) : Star G a b x :=
    (show (act e).range ≤ G from le_sup_left) (triple e a b x (pre a (by omega))
      (pre b (by omega)) (pre x xx) (by omega) xa.symm xb.symm)
  apply combine e f
  apply stars G a b
  intro x xa xb
  by_cases xx : x.val < 21
  · exact first x xa xb xx
  obtain ⟨y,hy,yl,yc,yx⟩ : ∃ y : Fin n, n-21 ≤ y.val ∧ 2 ≤ y.val ∧ y ≠ c ∧ y ≠ x := by
    by_cases hn : n ≤ 40
    · refine ⟨⟨19,by omega⟩,?_,?_,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff] <;> omega
    by_cases ex : x.val = 21
    · refine ⟨⟨22,by omega⟩,?_,?_,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff] <;> omega
    refine ⟨⟨21,by omega⟩,?_,?_,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff] <;> omega
  have mem : swap c y * swap c x ∈ G := (show (act f).range ≤ G from le_sup_right)
    (triple f c y x (tail c (by omega)) (tail y hy) (tail x (by omega)) yc.symm (by omega) yx)
  have fix (t : Fin n) (ht : t.val < 2) : (swap c y * swap c x) t = t := by
    rw [mul_apply,swap_apply_of_ne_of_ne (by omega : t ≠ c) (by omega : t ≠ x),
      swap_apply_of_ne_of_ne (by omega : t ≠ c) (by omega : t ≠ y)]
  have w := transport G a b (first c (by omega) (by omega) (by omega)) _ mem
    (fix a (by omega)) (fix b (by omega))
  rwa [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (by omega : x ≠ c) yx.symm] at w

theorem generate (n : ℕ) (hn : 21 ≤ n) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  by_cases h : n ≤ 41
  · exact small hn h
  exact large (k := n/21) ⟨by omega,by omega,by omega⟩

end TwoCopies

theorem UniformFamily.generationProof : FamilyInput.H2 :=
  TwoCopies.generate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2309.16252.R3.H2.R1.H3.R1.lean#L106-L193
-- The independent-factor and simple-conjugation lemmas are due to @Ethant35.
namespace UniformFamily
open Function
variable {G Q : Type} [Group G] [Group Q]
section Product

variable {I : Type} {S : I → Type} [∀ i, Group (S i)]

/-- Intersecting other coordinate kernels preserves a full projection:
the intersection contains their commutator, whose image is still full. -/
theorem independent_factor (π : ∀ i, G →* S i)
    (hp : ∀ i, commutator (S i) = ⊤)
    (hs : ∀ i, Surjective (π i))
    (hsep : ∀ i j, i ≠ j → (π j).ker.map (π i) = ⊤)
    (i : I) (s : Finset I) (hi : i ∉ s) :
    (⨅ j ∈ s, (π j).ker).map (π i) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Subgroup.map_top_of_surjective (π i) (hs i)
  | @insert j s _ ih =>
    have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self j s)
    have hnot : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    let K := ⨅ k ∈ s, (π k).ker
    have hK : K.map (π i) = ⊤ := ih hnot
    have hn : K.Normal :=
      Subgroup.normal_iInf_normal fun k => Subgroup.normal_iInf_normal fun _ => inferInstance
    have h := Subgroup.map_mono (f := π i) (Subgroup.commutator_le_inf (π j).ker K)
    rw [Subgroup.map_commutator, hsep i j hij, hK, ← commutator_def, hp] at h
    simpa only [Finset.iInf_insert] using top_unique h

theorem independent_onto (π : ∀ i, G →* S i)
    (hp : ∀ i, commutator (S i) = ⊤)
    (hs : ∀ i, Surjective (π i))
    (hsep : ∀ i j, i ≠ j → (π j).ker.map (π i) = ⊤)
    (s : Finset I) (x : ∀ i, S i) :
    ∃ g, ∀ i ∈ s, π i g = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg⟩ := ih
    have hx : x i * (π i g)⁻¹ ∈ (⨅ j ∈ s, (π j).ker).map (π i) := by
      rw [independent_factor π hp hs hsep i s hi]
      exact Subgroup.mem_top _
    obtain ⟨a, ha, he⟩ := hx
    refine ⟨a * g, fun j hj => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [he, inv_mul_cancel_right]
    · have hj' : a ∈ (π j).ker := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha j) hj
      rw [MonoidHom.mem_ker.mp hj', one_mul, hg j hj]

theorem full_product [Finite I] [∀ i, IsSimpleGroup (S i)]
    (π : ∀ i, G →* S i)
    (hp : ∀ i, commutator (S i) = ⊤)
    (hs : ∀ i, Surjective (π i))
    (hsep : ∀ i j, i ≠ j → ¬ (π j).ker ≤ (π i).ker) :
    Surjective (MonoidHom.pi π) := by
  classical
  let _ := Fintype.ofFinite I
  have sep (i j : I) (h : i ≠ j) : (π j).ker.map (π i) = ⊤ := by
    have hn : (π j).ker.Normal := inferInstance
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (hn.map _ (hs i))).resolve_left
      (fun e => hsep i j h ((Subgroup.map_eq_bot_iff _).mp e))
  intro x
  obtain ⟨g, hg⟩ := independent_onto π hp hs sep Finset.univ x
  exact ⟨g, funext fun i => hg i (Finset.mem_univ _)⟩

end Product
theorem simple_conjugation [IsSimpleGroup Q] (hp : commutator Q = ⊤) {a b : Q}
    (h : ∀ x : Q, a * x * a⁻¹ = b * x * b⁻¹) : a = b := by
  have hz : Subgroup.center Q = ⊥ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right
    intro ht
    exact top_ne_bot (hp.symm.trans ((commutator_eq_bot_iff_center_eq_top Q).mpr ht))
  have hc : b⁻¹ * a ∈ Subgroup.center Q := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    have e := congrArg (fun z => b⁻¹ * z * a) (h x)
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using e.symm
  rw [hz, Subgroup.mem_bot, inv_mul_eq_one] at hc
  exact hc.symm

end UniformFamily
namespace UniformFamily
open Function Monoid Subgroup
open OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2
open FamilyInput

/-- Eliminate diagonal identifications without sorting simple factors into
isomorphism classes. Neither the chosen subgroup nor the simple factors
are required to have generating pairs. -/
theorem removeDiagonals {G : Type} [Group G] {I : Type} [Finite I]
    {S : I → Type} [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (hp : ∀ i, commutator (S i) = ⊤)
    (p : G →* (∀ i, S i)) (onto : Surjective p)
    (K : Subgroup G) (s : Set G) (gen : closure s = ⊤)
    (hd : ∀ i, ∀ x : S i, ∃ t ∈ K, p t i = x ∧ ∀ u ∈ s, u*t*u⁻¹ ∈ K) :
    K.map p = ⊤ := by
  classical
  let π (i : I) := (Pi.evalMonoidHom S i).comp p
  let ψ (i : I) := (π i).comp K.subtype
  have sur (i : I) : Surjective (ψ i) := by
    intro x
    obtain ⟨t,ht,he,_⟩ := hd i x
    exact ⟨⟨t,ht⟩,he⟩
  have sep (i j : I) (hij : i ≠ j) (hk : (ψ j).ker ≤ (ψ i).ker) : False := by
    let a : S j →* S i := (ψ j).liftOfSurjective (sur j) ⟨ψ i,hk⟩
    let b := a.comp (π j)
    have agree (t : G) (ht : t ∈ K) : b t = π i t :=
      (ψ j).liftOfRightInverse_comp_apply (surjInv (sur j))
        (rightInverse_surjInv (sur j)) ⟨ψ i,hk⟩ ⟨t,ht⟩
    have ext : b = π i := by
      apply MonoidHom.eq_of_eqOn_dense gen
      intro u hu
      apply simple_conjugation (hp i)
      intro x
      obtain ⟨t,ht,he,m⟩ := hd i x
      change π i t = x at he
      have e := agree _ (m u hu)
      rwa [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,agree t ht,he] at e
    obtain ⟨x,hx⟩ := exists_ne (1 : S i)
    obtain ⟨g,hg⟩ := onto (Pi.mulSingle i x)
    have bad : a (p g j) = p g i := DFunLike.congr_fun ext g
    rw [hg,Pi.mulSingle_eq_same,Pi.mulSingle_eq_of_ne hij.symm,map_one] at bad
    exact hx bad.symm
  have hfull : Surjective (p.comp K.subtype) := full_product ψ hp sur sep
  rw [← range_subtype K, ← MonoidHom.range_comp]
  exact MonoidHom.range_eq_top.mpr hfull

theorem amplify {G P : Type} [Group G] [Group P] [Finite G]
    {I : Type} [Finite I] {S : I → Type} [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (hp : ∀ i, commutator (S i) = ⊤)
    (p : G →* (∀ i, S i)) (onto : Surjective p) (ker : p.ker ≤ frattini G)
    {d : ℕ} (s : Finset G) (hs : s.card ≤ d) (gen : closure (s : Set G) = ⊤)
    (f : P →* G) (hf : ∀ i, Surjective (fun t => p (f t) i)) :
    ∃ q : CoprodI (fun _ : Fin (d+1) => P) →* G, Surjective q := by
  classical
  let t := insert (1 : G) s
  have ht : t.card ≤ d+1 := (Finset.card_insert_le ..).trans (Nat.succ_le_succ hs)
  have one : 1 ∈ t := Finset.mem_insert_self ..
  obtain ⟨e : t ↪ Fin (d+1)⟩ := Embedding.nonempty_of_card_le
    (by simpa using ht : Fintype.card t ≤ Fintype.card (Fin (d+1)))
  let w := extend e (fun x : t => x.val) (fun _ => 1)
  let a (i : Fin (d+1)) := (MulAut.conj (w i)).toMonoidHom.comp f
  let q := CoprodI.lift (M := fun _ : Fin (d+1) => P) a
  have mem (u : G) (hu : u ∈ t) (v : P) : u * f v * u⁻¹ ∈ q.range := by
    dsimp only [q]
    rw [CoprodI.range_eq_iSup]
    apply (le_iSup (fun i => (a i).range) (e ⟨u,hu⟩))
    refine ⟨v,?_⟩
    change w (e ⟨u,hu⟩) * f v * (w (e ⟨u,hu⟩))⁻¹ = _
    rw [show w (e ⟨u,hu⟩) = u from e.injective.extend_apply _ _ _]
  have span : q.range.map p = ⊤ := by
    apply removeDiagonals hp p onto _ s gen
    intro i x
    obtain ⟨v,hv⟩ := hf i x
    exact ⟨f v,by simpa using mem 1 one v,hv,fun u hu => mem u (Finset.mem_insert_of_mem hu) v⟩
  have top : q.range ⊔ p.ker = ⊤ := by rw [← comap_map_eq,span,comap_top]
  refine ⟨q,MonoidHom.range_eq_top.mp ?_⟩
  exact frattini_nongenerating (top_unique (top ▸ (sup_le_sup_left ker q.range :
    q.range ⊔ p.ker ≤ q.range ⊔ frattini G)))

end UniformFamily
namespace UniformFamily
open Function Monoid Subgroup
open OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2
open FamilyInput

/-- All d-generated finite groups admitting a Frattini epimorphism to
a product of alternating groups of degrees at least 21, repetitions allowed,
are quotients of one finitely generated perfect discrete group. -/
theorem alternatingCovers (lift : FamilyInput.H1) (two : FamilyInput.H2) (d : ℕ) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∀ (G : Type) [Group G] [Finite G],
      (∃ s : Finset G, s.card ≤ d ∧ closure (s : Set G) = ⊤) →
      ∀ (I : Type) [Finite I] (n : I → ℕ), (∀ i, 21 ≤ n i) →
      ∀ p : G →* (∀ i, alternatingGroup (Fin (n i))),
      Surjective p → p.ker ≤ frattini G → ∃ q : P →* G, Surjective q := by
  classical
  obtain ⟨A,ga,fg,pf,f,hf,hl⟩ := lift
  refine ⟨CoprodI (fun _ : Fin (d+1) => CoprodI (fun _ : Fin 2 => A)), inferInstance,
    copies_fg _ (copies_fg _ fg), copies_perfect _ (copies_perfect _ pf), ?_⟩
  rintro G gG fG ⟨s,hs,gen⟩ I fi n hn p onto ker
  have simple (i : I) : IsSimpleGroup (alternatingGroup (Fin (n i))) :=
    alternatingGroup.isSimpleGroup (by simp; have := hn i; omega)
  have perf (i : I) : commutator (alternatingGroup (Fin (n i))) = ⊤ :=
    commutator_alternatingGroup_eq_top (by simp; have := hn i; omega)
  choose u v huv using fun i => two (n i) (hn i)
  let w (k : Fin 2) := MonoidHom.pi fun i => if k = 0 then u i else v i
  choose a ha using fun k => pull f hl p onto (w k)
  let b := CoprodI.lift (M := fun _ : Fin 2 => A) a
  apply amplify perf p onto ker s hs gen b
  intro i
  let r := (Pi.evalMonoidHom (fun i => alternatingGroup (Fin (n i))) i).comp (p.comp b)
  change Surjective r
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← huv i]
  have sub (k : Fin 2) : (if k = 0 then u i else v i).range ≤ r.range := by
    rintro y ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := hf x
    have mem : a k z ∈ b.range := by
      dsimp only [b]
      rw [CoprodI.range_eq_iSup]
      exact (le_iSup (fun j => (a j).range) k) ⟨z,rfl⟩
    obtain ⟨c,hc⟩ := mem
    refine ⟨c,?_⟩
    change p (b c) i = _
    rw [hc]
    exact congrFun (DFunLike.congr_fun (ha k) z) i
  exact sup_le (by simpa using sub 0) (by simpa using sub 1)

end UniformFamily
namespace UniformFamily
open Function Subgroup

theorem result (d : ℕ) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∀ (G : Type) [Group G] [Finite G],
      (∃ s : Finset G, s.card ≤ d ∧ closure (s : Set G) = ⊤) →
      ∀ (I : Type) [Finite I] (n : I → ℕ), (∀ i, 21 ≤ n i) →
      ∀ p : G →* (∀ i, alternatingGroup (Fin (n i))),
      Surjective p → p.ker ≤ frattini G → ∃ q : P →* G, Surjective q :=
  alternatingCovers liftingProof generationProof d

end UniformFamily

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2.H1 :=
  UniformFamily.result
