import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1

/-!
# Centerless quotients detecting a nonterminating mixed Engel orbit

Credit: @ordinarybob. The abelian-layer theorem used below is due to @witeg4
in the parent reduction. A quotient maximal among those preserving every
nonidentity term has centerless intersection. Every nontrivial ambient normal
subgroup inside that intersection contains a tail of the orbit. If the orbit
repeats, each point of its cycle belongs to every such subgroup.
-/

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H1_R1

open Kourovka.«1.40» Subgroup OMA.R_Kourovka_1_40_kourovka_1_40_R2
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem engel_add (x y : G) (a b : ℕ) :
    engelCommutator x y (a+b) = engelCommutator (engelCommutator x y a) y b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun w => ⁅w,y⁆) ih

private theorem stay (D : Subgroup G) [D.Normal] {x : G} (hx : x ∈ D) (y : G) :
    ∀ n, engelCommutator x y n ∈ D
  | 0 => hx
  | n+1 => commutator_le_left D (⊤ : Subgroup G)
      (commutator_mem_commutator (stay D hx y n) (mem_top y))

private theorem ambient (H : Subgroup G) [H.Normal] (eH : IsEngelGroup H)
    {h : G} (hh : h ∈ H) : IsEngelElement h := by
  intro x
  have hx : ⁅x,h⁆ ∈ H := commutator_le_right (⊤ : Subgroup G) H
    (commutator_mem_commutator (mem_top x) hh)
  obtain ⟨n,hn⟩ := eH ⟨h,hh⟩ ⟨⁅x,h⁆,hx⟩
  refine ⟨1+n, ?_⟩
  rw [engel_add]
  exact (engel_map H.subtype ⟨⁅x,h⁆,hx⟩ ⟨h,hh⟩ n).symm.trans (by rw [hn,map_one])

private theorem image_engel {Q : Type*} [Group Q] (f : G →* Q) (P : Subgroup G)
    (eP : IsEngelGroup P) : IsEngelGroup (P.map f) := by
  intro y x
  obtain ⟨v,rfl⟩ := f.subgroupMap_surjective P y
  obtain ⟨u,rfl⟩ := f.subgroupMap_surjective P x
  obtain ⟨n,hn⟩ := eP v u
  exact ⟨n,(engel_map (f.subgroupMap P) u v n).symm.trans (by rw [hn,map_one])⟩

/-- The quotient can preserve countably many nonidentity tests at once. -/
theorem maximal_avoiding (I : Subgroup G) (u : ℕ → G) (hu : ∀ n, u n ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ N ≤ I ∧ (∀ n, u n ∉ N) ∧
      ∀ D : Subgroup G, D.Normal → N < D → D ≤ I → ∃ n, u n ∈ D := by
  classical
  let S : Set (Subgroup G) := {D | D.Normal ∧ D ≤ I ∧ ∀ n, u n ∉ D}
  have initial : (⊥ : Subgroup G) ∈ S := ⟨inferInstance,bot_le,by simpa using hu⟩
  obtain ⟨N,_,hN⟩ := zorn_le_nonempty₀ S (fun c hc chain x hx => by
    refine ⟨sSup c, ⟨sSup_normal c (fun D hD => (hc hD).1),
      sSup_le (fun D hD => (hc hD).2.1), ?_⟩, fun _ hD => le_sSup hD⟩
    intro n hn
    obtain ⟨D,hD,hm⟩ := (mem_sSup_of_directedOn ⟨x,hx⟩ chain.directedOn).mp hn
    exact (hc hD).2.2 n hm) ⊥ initial
  refine ⟨N,hN.1.1,hN.1.2.1,hN.1.2.2,?_⟩
  intro D normal larger inside
  by_contra! avoids
  exact larger.not_ge (hN.2 ⟨normal,inside,avoids⟩ larger.le)

theorem center_eq_bot_of_hits (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K) {h k z : G}
    (hh : h ∈ H) (hk : k ∈ K)
    (survives : ∀ n, engelCommutator z (h*k) n ≠ 1)
    (hits : ∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ →
      ∃ n, engelCommutator z (h*k) n ∈ D) :
    center (H ⊓ K : Subgroup G) = ⊥ := by
  let I := H ⊓ K
  let Z := (center I).map I.subtype
  have hc : ⁅h,k⁆ ∈ I := ⟨commutator_le_left H K (commutator_mem_commutator hh hk),
    commutator_le_right H K (commutator_mem_commutator hh hk)⟩
  have comm : ⁅h,k⁆ ∈ centralizer (Z : Set G) := by
    apply mem_centralizer_iff.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact congrArg Subtype.val ((mem_center_iff.mp ha ⟨_,hc⟩).symm)
  have hZ : Z = ⊥ := by
    by_contra hne
    obtain ⟨n,hn⟩ := hits Z inferInstance (by rintro _ ⟨a,_,rfl⟩; exact a.property) hne
    obtain ⟨m,hm⟩ := OMA.EngelCentralLayer.kills_on_layer Z
      (ambient H eH hh) (ambient K eK hk) comm ⟨_,hn⟩
    exact survives (n+m) (by rw [engel_add]; exact hm)
  apply le_antisymm _ bot_le
  intro w hw
  have hw' : (w : G) ∈ Z := ⟨w,hw,rfl⟩
  rw [hZ] at hw'
  exact Subtype.ext (mem_bot.mp hw')

/-- Collision of two iterates gives a periodic point. In a quotient where
every nontrivial normal subgroup in I meets the orbit, that point lies in all of them. -/
theorem resolve_recurrence (I : Subgroup G) (z y : G)
    (hits : ∀ D : Subgroup G, D.Normal → D ≤ I → D ≠ ⊥ → ∃ n, engelCommutator z y n ∈ D)
    (collision : ¬ Function.Injective (engelCommutator z y))
    (kill : ∀ a p : ℕ, 0 < p → let w := engelCommutator z y a
      engelCommutator w y p = w →
      (∀ D : Subgroup G, D.Normal → D ≤ I → D ≠ ⊥ → w ∈ D) → w = 1) :
    ∃ n, engelCommutator z y n = 1 := by
  classical
  let u := engelCommutator z y
  have add (n d : ℕ) : u (n+d) = engelCommutator (u n) y d := engel_add ..
  obtain ⟨a,b,hab,he⟩ : ∃ a b, a < b ∧ u a = u b := by
    by_contra! unique
    apply collision
    intro i j same
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (unique i j lt same).elim
    · exact eq
    · exact (unique j i gt same.symm).elim
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hab.le
  have pos : 0 < p := by omega
  have period : engelCommutator (u a) y p = u a := by rw [← add,← hp,he]
  refine ⟨a,kill a p pos period ?_⟩
  intro D norm inside nonzero
  let _ := norm
  obtain ⟨n,hn⟩ := hits D norm inside nonzero
  have repeats (j : ℕ) : u (a+p*j) = u a := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,add,ih,period]
  have bound : n ≤ a+p*n := by
    have hmul := Nat.mul_le_mul_right n (show 1 ≤ p by omega)
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le bound
  have later : u (a + p*n) ∈ D := by rw [hd,add]; exact stay D hn y d
  rwa [repeats] at later

/-- Rule out an injective mixed orbit in the centerless quotient. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal] (h k z : G),
    IsEngelGroup H → IsEngelGroup K → h ∈ H → k ∈ K → z ∈ H ⊓ K →
    closure ({h,k,z} : Set G) = ⊤ → H.FG → K.FG → (H ⊓ K : Subgroup G).FG →
    (∀ v : (H ⊓ K : Subgroup G), IsOfFinOrder v) → ¬ Group.IsNilpotent (H ⊓ K : Subgroup G) →
    center (H ⊓ K : Subgroup G) = ⊥ →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ → ∃ n, engelCommutator z (h*k) n ∈ D) →
    ¬ Function.Injective (engelCommutator z (h*k))

/-- Rule out a nonidentity periodic point in the common intersection of
all nontrivial ambient normal subgroups contained in the torsion intersection. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal] (h k z : G),
    IsEngelGroup H → IsEngelGroup K → h ∈ H → k ∈ K → z ∈ H ⊓ K →
    closure ({h,k,z} : Set G) = ⊤ → H.FG → K.FG → (H ⊓ K : Subgroup G).FG →
    (∀ v : (H ⊓ K : Subgroup G), IsOfFinOrder v) → ¬ Group.IsNilpotent (H ⊓ K : Subgroup G) →
    center (H ⊓ K : Subgroup G) = ⊥ →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ → ∃ n, engelCommutator z (h*k) n ∈ D) →
    ∀ a p : ℕ, 0 < p → let w := engelCommutator z (h*k) a
    engelCommutator w (h*k) p = w →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ → w ∈ D) → w = 1

theorem main : H1 → H2 → OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1.H1 := by
  intro one two G _ H K _ _ eH eK h hh k hk z hz gen fgH fgK fgI _ tor
  classical
  by_contra! survives
  let I := H ⊓ K
  let u := engelCommutator z (h*k)
  obtain ⟨N,normN,inside,miss,maximal⟩ := maximal_avoiding I u survives
  let _ := normN
  let q := QuotientGroup.mk' N
  let Q := G ⧸ N
  let A := H.map q
  let B := K.map q
  have surj := QuotientGroup.mk'_surjective N
  have ker : q.ker = N := QuotientGroup.ker_mk' N
  let _ : A.Normal := Subgroup.Normal.map (inferInstance : H.Normal) q surj
  let _ : B.Normal := Subgroup.Normal.map (inferInstance : K.Normal) q surj
  have pre : (A ⊓ B).comap q = I := by
    have kH : q.ker ≤ H := by rw [ker]; exact inside.trans inf_le_left
    have kK : q.ker ≤ K := by rw [ker]; exact inside.trans inf_le_right
    rw [comap_inf,show A.comap q = H from comap_map_eq_self kH,
      show B.comap q = K from comap_map_eq_self kK]
  have imageI : I.map q = A ⊓ B := by
    rw [← pre,map_comap_eq_self_of_surjective surj]
  have imageTerm (n) : q (u n) = engelCommutator (q z) (q h*q k) n := by
    rw [show u n = engelCommutator z (h*k) n from rfl,engel_map,map_mul]
  have alive (n) : engelCommutator (q z) (q h*q k) n ≠ 1 := by
    rw [← imageTerm]; exact fun he => miss n ((QuotientGroup.eq_one_iff _).mp he)
  have hits : ∀ D : Subgroup Q, D.Normal → D ≤ A ⊓ B → D ≠ ⊥ →
      ∃ n, engelCommutator (q z) (q h*q k) n ∈ D := by
    intro D normD sub nonzero
    have larger : N < D.comap q := by
      refine lt_of_le_of_ne (ker.ge.trans (D.ker_le_comap q)) ?_
      intro he
      apply nonzero
      apply le_antisymm _ bot_le
      intro v hv
      obtain ⟨g,rfl⟩ := surj v
      have hg : g ∈ D.comap q := hv
      rw [← he] at hg
      exact (QuotientGroup.eq_one_iff g).mpr hg
    obtain ⟨n,hn⟩ := maximal (D.comap q) (normD.comap q) larger
      (by rw [← pre]; exact comap_mono sub)
    exact ⟨n,by rw [← imageTerm]; exact hn⟩
  have ea := image_engel q H eH
  have eb := image_engel q K eK
  have ha : q h ∈ A := ⟨h,hh,rfl⟩
  have hb : q k ∈ B := ⟨k,hk,rfl⟩
  have htest : q z ∈ A ⊓ B := ⟨⟨z,hz.1,rfl⟩,⟨z,hz.2,rfl⟩⟩
  have generates : closure ({q h,q k,q z} : Set Q) = ⊤ := by
    simpa only [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton] using
      (congrArg (fun P : Subgroup G => P.map q) gen).trans (map_top_of_surjective q surj)
  have full : A ⊔ B = ⊤ := by
    apply top_unique
    rw [← generates,closure_le]
    intro t ht
    rcases (show t = q h ∨ t = q k ∨ t = q z from ht) with rfl | rfl | rfl
    · exact mem_sup_left ha
    · exact mem_sup_right hb
    · exact mem_sup_left htest.1
  have torsion : ∀ w : (A ⊓ B : Subgroup Q), IsOfFinOrder w := by
    rw [← imageI]
    intro w
    obtain ⟨v,rfl⟩ := q.subgroupMap_surjective I w
    obtain ⟨n,pos,hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (tor v)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [← map_pow,hn,map_one]⟩
  have nonnil : ¬ Group.IsNilpotent (A ⊓ B : Subgroup Q) := by
    intro nil
    obtain ⟨n,hn⟩ := OMA.EngelIntersection.nilpotent_intersection A B ea eb full nil (q h*q k) (q z)
    exact alive n hn
  have imageFG (P : Subgroup G) (fg : P.FG) : (P.map q).FG := by
    obtain ⟨s,rfl⟩ := fg
    exact ⟨s.image q, by rw [Finset.coe_image,MonoidHom.map_closure]⟩
  have fgAB : (A ⊓ B : Subgroup Q).FG := by rw [← imageI]; exact imageFG I fgI
  have centerless := center_eq_bot_of_hits A B ea eb ha hb alive hits
  have collision := one Q A B (q h) (q k) (q z) ea eb ha hb htest generates
    (imageFG H fgH) (imageFG K fgK) fgAB torsion nonnil centerless hits
  have kill := two Q A B (q h) (q k) (q z) ea eb ha hb htest generates
    (imageFG H fgH) (imageFG K fgK) fgAB torsion nonnil centerless hits
  obtain ⟨n,hn⟩ := resolve_recurrence (A ⊓ B) (q z) (q h*q k) hits collision kill
  exact alive n hn

end OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H1_R1
