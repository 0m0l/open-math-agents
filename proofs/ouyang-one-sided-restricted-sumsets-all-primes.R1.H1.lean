import OMAReductions.R_ouyang_one_sided_restricted_sumsets_all_primes_R1
import Mathlib

/-! Critical pairs in the three-valued case of the one-sided restricted sumset bound. -/
open Finset
open scoped Pointwise
namespace SmallSum
variable {p : ℕ} (hp : p.Prime)
private abbrev F (p : ℕ) := Finset (ZMod p)
private def tr (S : F p) (d : ZMod p) := S.image (· + d)

private theorem trmem {S : F p} {d x : ZMod p} :
    x ∈ tr S d ↔ x-d ∈ S := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨_,h,sub_add_cancel x d⟩

private theorem trcard (S : F p) (d : ZMod p) : (tr S d).card = S.card :=
  card_image_of_injective S (add_left_injective d)

private theorem trsub {S T : F p} {d : ZMod p} (hd : d ∈ T) :
    tr S d ⊆ S + T := by
  intro z hz
  exact mem_add.mpr ⟨_,trmem.mp hz,d,hd,sub_add_cancel _ _⟩

private theorem trunion (S T : F p) (d : ZMod p) :
    (S ∪ tr S d) + T = (S+T) ∪ tr (S+T) d := by
  ext z
  simp only [mem_union,trmem,mem_add]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rcases ha with h | h
    · exact .inl ⟨a,h,b,hb,rfl⟩
    · exact .inr ⟨_,h,b,hb,by abel⟩
  · rintro (⟨a,ha,b,hb,rfl⟩ | ⟨a,ha,b,hb,h⟩)
    · exact ⟨a,.inl ha,b,hb,rfl⟩
    · exact ⟨a+d,.inr (by simpa),b,hb,by rw [add_right_comm,h,sub_add_cancel]⟩

private theorem trinter (S T : F p) (d : ZMod p) :
    (S ∩ tr S d) + T ⊆ (S+T) ∩ tr (S+T) d := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  exact mem_inter.mpr ⟨mem_add.mpr ⟨a,ha,b,hb,rfl⟩,
    trmem.mpr (mem_add.mpr ⟨_,trmem.mp ha',b,hb,by abel⟩)⟩

private theorem balance (S : F p) (d : ZMod p) :
    (S ∪ tr S d).card + (S ∩ tr S d).card = S.card + S.card := by
  rw [card_union_add_card_inter,trcard]

private def Tight (S T : F p) := (S+T).card + 1 = S.card + T.card
private def Atom (S T : F p) :=
  2 ≤ S.card ∧ Tight S T ∧ ∀ W ⊆ S, 2 ≤ W.card → Tight W T → S.card ≤ W.card

private theorem takeAtom {S T : F p} (h : Tight S T) (hs : 2 ≤ S.card) :
    ∃ X ⊆ S, Atom X T := by
  classical
  let R := S.powerset.filter (fun X => 2 ≤ X.card ∧ Tight X T)
  have hR : S ∈ R := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs,h⟩
  obtain ⟨X,hx,hmin⟩ := exists_min_image R card ⟨_,hR⟩
  obtain ⟨hx',hx2,ht⟩ := mem_filter.mp hx
  have sub := mem_powerset.mp hx'
  exact ⟨X,sub,hx2,ht,fun W hw hw2 hw' => hmin W
    (mem_filter.mpr ⟨mem_powerset.mpr (hw.trans sub),hw2,hw'⟩)⟩

private theorem diffCard (S : F p) (x y : ZMod p) :
    (S ∪ tr S (y-x)).card = (tr S x ∪ tr S y).card := by
  rw [← trcard (S ∪ tr S (y-x)) x]
  congr 1
  ext z
  rw [trmem,mem_union,trmem,mem_union,trmem,trmem]
  rw [show z-x-(y-x) = z-y by abel]

include hp in
private theorem grows {S : F p} (hs : S.Nonempty) (hs' : S.card < p)
    {d : ZMod p} (hd : d ≠ 0) : S.card < (S ∪ tr S d).card := by
  have cd := ZMod.cauchy_davenport hp hs (show ({d,0} : F p).Nonempty from ⟨d,by simp⟩)
  rw [card_pair hd] at cd
  have sub : S + {d,0} ⊆ S ∪ tr S d := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp hy with rfl | h
    · exact mem_union_right _ (mem_image.mpr ⟨_,hx,rfl⟩)
    · rw [mem_singleton.mp h,add_zero]
      exact mem_union_left _ hx
  have := card_le_card sub
  omega

-- Any two translates of an atom intersect in at most one point as
-- long as there is room to apply Cauchy-Davenport to the union.
include hp in
private theorem separated {S T : F p} (hm : Atom S T) (ht : T.Nonempty)
    {x y : ZMod p} (hne : x ≠ y) (hspace : (tr S x ∪ tr S y).card + T.card ≤ p) :
    (tr S x ∩ tr S y).card ≤ 1 := by
  let d := y-x
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have eq : (S ∪ tr S d).card = (tr S x ∪ tr S y).card := diffCard S x y
  have eq' := card_union_add_card_inter (tr S x) (tr S y)
  rw [trcard,trcard] at eq'
  have b := balance S d
  obtain ⟨hs,hst,hmin⟩ := hm
  have hs0 : S.Nonempty := card_pos.mp (by omega)
  have sub : S ⊆ S ∪ tr S d := subset_union_left
  have le := card_le_card sub
  have ht' := card_pos.mpr ht
  have inc := grows hp hs0 (by omega) hd
  by_contra! e
  have hi : 2 ≤ (S ∩ tr S d).card := by omega
  have uc := ZMod.cauchy_davenport hp (hs0.mono sub) ht
  rw [trunion] at uc
  have ic := ZMod.cauchy_davenport hp (card_pos.mp (by omega : 0 < (S ∩ tr S d).card)) ht
  have lim := card_le_card (trinter S T d)
  have tot := balance (S+T) d
  have ist : Tight (S ∩ tr S d) T := by
    unfold Tight at hst ⊢
    omega
  have := hmin _ inter_subset_left hi ist
  omega


private theorem tightFlip {X Y : F p} (h : Tight X Y) : Tight Y X := by
  unfold Tight at *
  rw [add_comm Y X,add_comm Y.card]
  exact h

private theorem triple {A B D T : F p} (ha : A ⊆ T) (hb : B ⊆ T) (hd : D ⊆ T)
    (ab : (A ∩ B).card ≤ 1) (ad : (A ∩ D).card ≤ 1) (bd : (B ∩ D).card ≤ 1) :
    A.card + B.card + D.card ≤ T.card + 3 := by
  have sub : (A ∪ B) ∩ D ⊆ A ∩ D ∪ B ∩ D := by
    intro z hz
    simp only [mem_inter,mem_union] at *
    tauto
  have u := (card_le_card sub).trans (card_union_le _ _)
  have ub := card_le_card (union_subset (union_subset ha hb) hd)
  have m := card_union_add_card_inter A B
  have n := card_union_add_card_inter (A ∪ B) D
  omega

-- Minimise first inside B and then inside U. If the first atom has
-- size at least three, the two- and three-translate counts conflict.
include hp in
private theorem pairAtom {B U : F p} (ht : Tight B U)
    (hb : 2 ≤ B.card) (hu : 2 ≤ U.card) (space : U.card + 2*B.card ≤ p) :
    ∃ X ⊆ B, X.card = 2 ∧ Tight X U := by
  obtain ⟨X,xb,ax⟩ := takeAtom ht hb
  obtain ⟨Y,yu,ay⟩ := takeAtom (tightFlip ax.2.1) hu
  have hx := ax.1
  have hy := ay.1
  have c := card_le_card xb
  have d := card_le_card yu
  have e := ay.2.1
  unfold Tight at e
  by_cases hx2 : X.card = 2
  · exact ⟨X,xb,hx2,ax.2.1⟩
  obtain ⟨a,ha,b,hb',ne⟩ := one_lt_card.mp hy
  have lim := card_le_card (union_subset (trsub (S := X) ha) (trsub hb'))
  rw [add_comm X Y] at lim
  have total := card_union_le (tr X a) (tr X b)
  rw [trcard,trcard] at total
  have sep := separated hp ax (card_pos.mp (by omega)) ne (by omega)
  have id := card_union_add_card_inter (tr X a) (tr X b)
  rw [trcard,trcard] at id
  have hxy : X.card ≤ Y.card := by omega
  have pair (s t : ZMod p) (hs : s ∈ X) (ht : t ∈ X) (h : s ≠ t) :
      (tr Y s ∩ tr Y t).card ≤ 1 := by
    have f := card_le_card (union_subset (trsub (S := Y) hs) (trsub ht))
    exact separated hp ay (card_pos.mp (by omega)) h (by omega)
  obtain ⟨W,hw,hw3⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
  obtain ⟨u,v,w,uv,uw,vw,rfl⟩ := card_eq_three.mp hw3
  have ux : u ∈ X := hw (by simp)
  have vx : v ∈ X := hw (by simp)
  have wx : w ∈ X := hw (by simp)
  have cnt := triple (trsub (S := Y) ux) (trsub vx) (trsub wx)
    (pair u v ux vx uv) (pair u w ux wx uw) (pair v w vx wx vw)
  rw [trcard,trcard,trcard] at cnt
  omega

-- A tight sum U + B has a translate differing in just one place.
include hp in
private theorem oneStep {U B C : F p} (hu : 2 ≤ U.card) (hb : 2 ≤ B.card)
    (space : U.card + 2*B.card ≤ p) (hc : U+B ⊆ C)
    (hcard : C.card + 1 ≤ U.card + B.card) :
    ∃ d : ZMod p, d ≠ 0 ∧ (C ∪ tr C d).card ≤ C.card + 1 := by
  have u0 : U.Nonempty := card_pos.mp (by omega)
  have b0 : B.Nonempty := card_pos.mp (by omega)
  have cd := ZMod.cauchy_davenport hp u0 b0
  have le := card_le_card hc
  have eq : Tight U B := by unfold Tight; omega
  obtain ⟨X,_,hx,t⟩ := pairAtom hp (tightFlip eq) hb hu space
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hx
  let d := y-x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  refine ⟨d,hd,?_⟩
  have bound : (U ∪ tr U d).card ≤ U.card + 1 := by
    rw [diffCard]
    have lim := card_le_card (union_subset (trsub (S := U) (show x ∈ ({x,y} : F p) by simp))
      (trsub (show y ∈ ({x,y} : F p) by simp)))
    unfold Tight at t
    rw [add_comm _ U,card_pair hxy] at t
    omega
  have bal := balance U d
  have big : (U ∩ tr U d).Nonempty := card_pos.mp (by omega)
  have low := ZMod.cauchy_davenport hp big b0
  have sub := card_le_card (trinter U B d)
  have bc := balance C d
  rw [eq_of_subset_of_card_le hc (by omega)] at sub
  omega


private def term (a d : ZMod p) (i : ℕ) := a + (i : ZMod p) * d

private theorem indexEq [Fact p.Prime] {a d : ZMod p} (hd : d ≠ 0) {i j : ℕ}
    (hi : i < p) (hj : j < p) (e : term a d i = term a d j) : i = j := by
  have eq : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hd (add_left_cancel e)
  exact (ZMod.val_natCast_of_lt hi).symm.trans
    ((congrArg ZMod.val eq).trans (ZMod.val_natCast_of_lt hj))

-- The unique starting point forces one interval in the cyclic order of d.
include hp in
private theorem interval {C : F p} (h0 : C.Nonempty) (hsmall : C.card < p)
    {d : ZMod p} (hd : d ≠ 0) (h : (C ∪ tr C d).card ≤ C.card+1) :
    ∃ a : ZMod p, C = (range C.card).image (term a d) := by
  letI : Fact p.Prime := ⟨hp⟩
  have inc := grows hp h0 hsmall hd
  have bal := balance C d
  have del := card_sdiff_add_card_inter C (tr C d)
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (C \ tr C d).card = 1 by omega)
  refine ⟨a, eq_of_subset_of_card_le ?_ (card_image_le.trans (card_range _).le)⟩
  intro x hx
  by_contra hmiss
  let g := fun i : ℕ => x - (i : ZMod p)*d
  have all (i : ℕ) (hi : i ≤ C.card) : g i ∈ C := by
    induction i with
    | zero => simpa [g]
    | succ i ih =>
      have mem := ih (by omega)
      have ht : g i ∈ tr C d := by
        by_contra absent
        have h0' := mem_sdiff.mpr ⟨mem,absent⟩
        rw [ha,mem_singleton] at h0'
        apply hmiss
        exact mem_image.mpr ⟨i,mem_range.mpr hi, by rw [← h0']; simp [term,g]⟩
      rw [show g (i+1) = g i - d by simp [g,add_mul,sub_add_eq_sub_sub]]
      exact trmem.mp ht
  have sub : (range (C.card+1)).image g ⊆ C := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact all _ (Nat.le_of_lt_succ (mem_range.mp hi))
  have inj : Set.InjOn g (↑(range (C.card+1)) : Set ℕ) := by
    intro i hi j hj e
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    exact indexEq (a := x) (d := -d) (neg_ne_zero.mpr hd)
      (by omega : i < p) (by omega : j < p) (by simpa [g,term,sub_eq_add_neg] using e)
  have le := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at le
  omega

-- If the step-coordinate r is far from zero on both sides, translating
-- an interval by r sends an entire block of length k outside it.
private theorem lost [Fact p.Prime] {C : F p} {a d : ZMod p} (hd : d ≠ 0)
    (hc : C = (range C.card).image (term a d)) {k r : ℕ}
    (hk : k ≤ C.card) (hspace : C.card + k ≤ p) (hl : k ≤ r) (hr : r+k ≤ p) :
    (C ∩ tr C ((r : ZMod p)*d)).card + k ≤ C.card := by
  let j := C.card - r
  let f := fun i => term a d (j+i+r)
  have sub : (range k).image f ⊆ tr C ((r : ZMod p)*d) \ C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have low : j+i < C.card := by unfold j; omega
    have high : C.card ≤ j+i+r := by unfold j; omega
    have bound : j+i+r < p := by unfold j; omega
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · apply trmem.mpr
      rw [show f i - (r : ZMod p)*d = term a d (j+i) by unfold f term; push_cast; ring]
      rw [hc]
      exact mem_image.mpr ⟨_,mem_range.mpr low,rfl⟩
    · intro e
      rw [hc] at e
      obtain ⟨t,ht,he⟩ := mem_image.mp e
      have ht' := mem_range.mp ht
      have he' := indexEq hd (show t < p by omega) bound he
      omega
  have inj : Set.InjOn f (↑(range k) : Set ℕ) := by
    intro u hu v hv e
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    have he := indexEq hd (show j+u+r < p by unfold j; omega)
      (show j+v+r < p by unfold j; omega) e
    omega
  have b := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at b
  have c := card_sdiff_add_card_inter (tr C ((r : ZMod p)*d)) C
  rw [trcard, inter_comm] at c
  omega


-- Cauchy-Davenport on B-B supplies a shift whose coordinate is
-- outside the two short end intervals.
include hp in
private theorem far {B : F p} (hb : B.Nonempty) (hspace : 2*B.card ≤ p)
    {d : ZMod p} (hd : d ≠ 0) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ r : ℕ, B.card-1 ≤ r ∧ r+(B.card-1) ≤ p ∧
      x-y = (r : ZMod p)*d := by
  letI : Fact p.Prime := ⟨hp⟩
  have bpos := card_pos.mpr hb
  have neg : (-B).Nonempty := card_pos.mp (by rw [card_neg]; omega)
  have cd := ZMod.cauchy_davenport hp hb neg
  rw [card_neg] at cd
  let k := B.card-1
  let bad := (range k) ∪ Ico (p-k) p
  have small : bad.card ≤ 2*k := by
    have h := card_union_le (range k) (Ico (p-k) p)
    rw [card_range,Nat.card_Ico] at h
    unfold bad
    omega
  let f := fun i : ℕ => (i : ZMod p) * d
  have size : (bad.image f).card < (B + -B).card := by
    have := card_image_le (s := bad) (f := f)
    unfold k at small
    omega
  obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card size
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hw
  obtain ⟨y,hy,rfl⟩ := mem_neg.mp hz
  let r := ((x + -y) / d).val
  have val : r < p := ZMod.val_lt _
  have hr : f r = x + -y := by
    unfold f r
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hd]
  have notin : r ∉ bad := fun e => hn (mem_image.mpr ⟨r,e,hr⟩)
  simp only [bad,mem_union,mem_range,mem_Ico,k] at notin
  exact ⟨x,hx,y,hy,r,by omega,by omega,by rw [sub_eq_add_neg]; exact hr.symm⟩

private theorem twoRows {A C : F p} {x y u w : ZMod p}
    (hx : ∀ z ∈ A, z ≠ u → z+x ∈ C) (hy : ∀ z ∈ A, z ≠ w → z+y ∈ C) :
    A.card ≤ (C ∩ tr C (x-y)).card + 2 := by
  let V := A \ {u,w}
  have sub : tr V x ⊆ C ∩ tr C (x-y) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,avoid⟩ := mem_sdiff.mp ha
    simp only [mem_insert,mem_singleton,not_or] at avoid
    refine mem_inter.mpr ⟨hx _ ha avoid.1,trmem.mpr ?_⟩
    rw [show a+x-(x-y) = a+y by abel]
    exact hy _ ha avoid.2
  have h := card_le_card sub
  rw [trcard] at h
  have bound : A.card ≤ V.card + ({u,w} : F p).card := card_le_card_sdiff_add_card
  have n := card_insert_le u ({w} : F p)
  rw [card_singleton] at n
  omega


open OMA.S_ouyang_one_sided_restricted_sumsets_all_primes
open OMA.R_ouyang_one_sided_restricted_sumsets_all_primes_R1

include hp in
private theorem endgame (A B : F p) (hA : A.Nonempty) (hB : B.Nonempty)
    (hba : B.card ≤ A.card) (hsize : A.card + 2*B.card ≤ p) (f : B → A)
    (hf : (univ.image fun b : B => ((f b : A) : ZMod p)).card = 3) :
    (A.card : ℤ) + B.card - 3 ≤ ((restrictedSumset A B f).card : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  let C := restrictedSumset A B f
  let g := fun b : B => ((f b : A) : ZMod p)
  let I := univ.image g
  have hi : I.card = 3 := hf
  have hb3 : 3 ≤ B.card := by
    have aux : I.card ≤ (univ : Finset B).card := card_image_le
    rw [card_univ,Fintype.card_coe] at aux
    omega
  have row (b : ZMod p) (hb : b ∈ B) (a : ZMod p) (ha : a ∈ A) (ne : a ≠ g ⟨b,hb⟩) :
      a + b ∈ C := sub_mem A B f a b ha hb ne
  obtain ⟨b,hb⟩ := hB
  have low : A.card-1 ≤ C.card := row_bound A B f b hb
  have c0 : C.Nonempty := card_pos.mp (by omega)
  by_contra! fail
  have bad : C.card + 4 ≤ A.card + B.card := by unfold C; omega
  -- With only three columns each row must fill all of C.
  by_cases h3 : B.card = 3
  · have sub : C + -B ⊆ A := by
      intro z hz
      obtain ⟨c,hc,y,hy,rfl⟩ := mem_add.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_neg.mp hy
      let T := A.erase (g ⟨x,hx⟩)
      have sub' : tr T x ⊆ C := by
        intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact row _ hx a (mem_erase.mp ha).2 (mem_erase.mp ha).1
      have eq : tr T x = C := by
        apply eq_of_subset_of_card_le sub'
        rw [trcard]
        have size : A.card - 1 ≤ T.card := pred_card_le_card_erase
        omega
      rw [← eq] at hc
      simpa only [sub_eq_add_neg] using (mem_erase.mp (trmem.mp hc)).2
    have hn : (-B).Nonempty := card_pos.mp (by rw [card_neg]; omega)
    have cd := ZMod.cauchy_davenport hp c0 hn
    rw [card_neg] at cd
    have := card_le_card sub
    omega
  have step : ∃ d : ZMod p, d ≠ 0 ∧ (C ∪ tr C d).card ≤ C.card + 1 := by
    by_cases a4 : A.card = 4
    · -- A repeated forbidden value gives three columns using at most
      -- two forbidden values. They still force a critical pair.
      have pigeon : (univ.image g).card < (univ : Finset B).card := by
        rw [card_univ,Fintype.card_coe]
        change I.card < B.card
        omega
      obtain ⟨x,_,y,_,hne,eq⟩ := exists_ne_map_eq_of_card_image_lt pigeon
      have xy : (x : ZMod p) ≠ (y : ZMod p) := fun e => hne (Subtype.ext e)
      obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x.val,y.val} : F p).card < B.card by rw [card_pair xy]; omega)
      simp only [mem_insert,mem_singleton,not_or] at out
      let U := A \ {g x, g ⟨z,hz⟩}
      let T : F p := {z,x.val,y.val}
      have ut : U + T ⊆ C := by
        intro w hw
        obtain ⟨u,hu,t,ht,rfl⟩ := mem_add.mp hw
        obtain ⟨ha,avoid⟩ := mem_sdiff.mp hu
        simp only [mem_insert,mem_singleton,not_or] at avoid
        simp only [T,mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact row _ hz u ha avoid.2
        · exact row _ x.property u ha avoid.1
        · exact row _ y.property u ha (by rw [show (⟨y.val,y.property⟩ : B) = y from rfl,← eq]; exact avoid.1)
      have ts : T.card = 3 := by
        dsimp [T]
        rw [card_insert_of_notMem (by simp [out.1,out.2]),card_pair xy]
      have us : U.card ≤ A.card := card_le_card sdiff_subset
      have us' : A.card ≤ U.card + ({g x,g ⟨z,hz⟩} : F p).card := card_le_card_sdiff_add_card
      have lim := card_insert_le (g x) ({g ⟨z,hz⟩} : F p)
      rw [card_singleton] at lim
      exact oneStep hp (by omega) (by omega) (by omega) ut (by omega)
    · have sub : I ⊆ A := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact (f i).property
      have eq := card_sdiff_of_subset sub
      have inc : (A \ I) + B ⊆ C := rest_subset A B f
      exact oneStep hp (by omega) (by omega) (by omega) inc (by omega)
  obtain ⟨d,hd,hstep⟩ := step
  obtain ⟨a,ha⟩ := interval hp c0 (by omega) hd hstep
  obtain ⟨x,hx,y,hy,r,hl,hr,eq⟩ :=
    far hp (show B.Nonempty from ⟨b,hb⟩) (by omega) hd
  have lower := twoRows (row x hx) (row y hy)
  rw [eq] at lower
  have upper := lost hd ha (by omega) (by omega) hl hr
  omega

end SmallSum

theorem OMA.solution : OMA.R_ouyang_one_sided_restricted_sumsets_all_primes_R1.H1 := by
  intro p hp A B hA hB hba hs f hf
  exact SmallSum.endgame hp A B hA hB hba hs f hf
