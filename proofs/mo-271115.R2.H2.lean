import OMAReductions.R_mo_271115_R2

-- Credit: @vavo
open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shift (H : Finset G) (a : G) := H.image (fun x => x-a)

@[simp] lemma shift_size (H : Finset G) (a : G) : (shift H a).card = H.card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

@[simp] lemma shift_mem (H : Finset G) (a x : G) : x ∈ shift H a ↔ x+a ∈ H := by
  simp [shift, sub_eq_iff_eq_add]

variable [Fintype G]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def hit (S H : Finset G) (d : G) := S.filter fun x => x+d ∈ H
lemma hit_le (S H : Finset G) (d : G) : (hit S H d).card ≤ S.card :=
  card_filter_le _ _

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma total_hits (S H : Finset G) :
    ∑ d : G, (hit S H d).card = S.card * H.card := by
  simp only [hit, card_filter]
  rw [sum_comm]
  have aux (x : G) : ∑ d : G, (if x+d ∈ H then 1 else 0 : ℕ) = H.card := by
    have h := Equiv.sum_comp (Equiv.addLeft x) (fun z => (if z ∈ H then 1 else 0 : ℕ))
    refine h.trans ?_
    simp
  simp [aux]

variable {I : Type*} [Fintype I] [DecidableEq I]

end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

def loadAt (A : Finset I) (V : I → Finset G) (x : G) := (A.filter fun i => x ∈ V i).card
def pairsAt (A : Finset I) (V : I → Finset G) := ∑ x, loadAt A V x * (loadAt A V x - 1)

omit [AddCommGroup G] [DecidableEq I] in
lemma atotal (A : Finset I) (V : I → Finset G) :
    ∑ x, loadAt A V x = ∑ i ∈ A, (V i).card := by
  simp only [loadAt,card_filter]
  rw [sum_comm]
  simp

omit [AddCommGroup G] in
lemma grow (A : Finset I) (V : I → Finset G) (i : I) (hi : i ∉ A) :
    pairsAt (insert i A) V = pairsAt A V + 2 * ∑ x ∈ V i, loadAt A V x := by
  have e (x : G) : loadAt (insert i A) V x = loadAt A V x + if x ∈ V i then 1 else 0 := by
    simp only [loadAt,filter_insert]
    split
    · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
    · simp
  have h (x : G) : loadAt (insert i A) V x * (loadAt (insert i A) V x - 1) =
      loadAt A V x * (loadAt A V x - 1) + 2 * (if x ∈ V i then loadAt A V x else 0) := by
    rw [e]
    split
    · cases loadAt A V x <;> simp; ring
    · simp
  unfold pairsAt
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,←sum_filter]
  simp
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem anchor_count (S H : Finset G) (f : G → ℕ) :
    ∑ x ∈ S, ∑ y ∈ H, f (y-x) = ∑ d, (hit S H d).card * f d := by
  have aux (x : G) : ∑ d, (if x+d ∈ H then f d else 0) = ∑ y ∈ H, f (y-x) := by
    have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ H then f (y-x) else 0)
    simpa [← sum_filter] using e
  simp only [hit,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun x _ => (aux x).symm

end Gap

namespace Gap
def wt944 (j : ℕ) := if j ≤ 1 then 0 else 4*j-2+(if 6 ≤ j then 1 else 0)+(if 10 ≤ j then 1 else 0)
def tri944 (j : ℕ) := if j ≤ 2 then 0 else if j < 6 then 21*(j-1) else 18*j
end Gap
open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

def placed (V : I → Finset G) (A : Finset I) (v : I → G) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (shift (V i) (v i)) (shift (V j) (v j))

omit [Fintype G] [DecidableEq I] in
lemma used_size (V : I → Finset G) (A : Finset I) (v : I → G) (ok : placed V A v) :
    (A.biUnion fun i => shift (V i) (v i)).card = ∑ i ∈ A, (V i).card := by
  rw [card_biUnion (show Set.PairwiseDisjoint (A : Set I) (fun i => shift (V i) (v i))
      from fun _ hi _ hj neq => ok _ hi _ hj neq)]
  simp

theorem extend_small (V : I → Finset G) (A B : Finset I)
    (small : ∀ i ∈ B, (V i).card ≤ 1) (total : ∑ i ∈ A ∪ B, (V i).card ≤ Fintype.card G)
    (p : ∃ v, placed V A v) : ∃ v, placed V (A ∪ B) v := by
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert i B hi ih =>
    rw [union_insert] at total ⊢
    obtain ⟨v,hv⟩ := ih (fun j hj => small j (mem_insert_of_mem hj))
      ((sum_le_sum_of_subset (subset_insert i _)).trans total)
    by_cases mem : i ∈ A ∪ B
    · rw [insert_eq_of_mem mem]; exact ⟨v,hv⟩
    let W := (A ∪ B).biUnion fun j => shift (V j) (v j)
    have sum : (V i).card + W.card ≤ Fintype.card G := by
      rw [sum_insert mem] at total
      simpa only [W,used_size V _ v hv] using total
    obtain ⟨d,hd⟩ : ∃ d : G, Disjoint (shift (V i) d) W := by
      by_cases z : V i = ∅
      · exact ⟨0,by simp [z,shift]⟩
      obtain ⟨x,hx⟩ := card_eq_one.mp
        (le_antisymm (small i (mem_insert_self _ _)) (card_pos.mpr (nonempty_iff_ne_empty.mpr z)))
      obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
        (show W.card < (univ : Finset G).card by rw [hx,card_singleton] at sum; rw [card_univ]; omega)
      exact ⟨x-y,by simpa [shift,hx] using hy⟩
    have away (j) (hj : j ∈ A ∪ B) : Disjoint (shift (V i) d) (shift (V j) (v j)) :=
      hd.mono_right (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩)
    refine ⟨Function.update v i d,?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a
    · have b := (mem_insert.mp hy).resolve_left ne.symm
      simpa only [Function.update_self,Function.update_of_ne ne.symm] using
        (show Disjoint (shift (V x) d) (shift (V y) (v y)) from away y b)
    have u : x ≠ i := fun e => mem (e ▸ a)
    rcases mem_insert.mp hy with rfl|b
    · simpa only [Function.update_self,Function.update_of_ne u] using (away x a).symm
    have t : y ≠ i := fun e => mem (e ▸ b)
    simpa only [Function.update_of_ne u,Function.update_of_ne t] using hv x a y b ne

end Gap

namespace Gap
def big953 (j : ℕ) := if 3 ≤ j then j else 0
def pair953 (j : ℕ) := if j = 2 then 1 else 0
def middle953 (j : ℕ) := if 4 ≤ j ∧ j ≤ 9 then 1 else 0
def extra953 (j : ℕ) := if j = 5 ∨ j = 8 ∨ j = 9 then 1 else 0
def stage953 (k j : ℕ) := if k ≤ j then k*j-(if j=k then 2 else 0) else 0

def budget953 {n : ℕ} (f : Fin n → ℕ) : Prop :=
  let B := ∑ x, big953 (f x)
  let p := ∑ x, pair953 (f x)
  let U := ∑ x, extra953 (f x)
  let T := ∑ x, middle953 (f x)
  let w := ∑ x, wt944 (f x)
  3*(B+2*p) < 2*n ∧ 2*(B+p) < n ∧ 250*w < 500*n+17*p ∧
  50*B+56*p+100*w+50*U < 225*n ∧ 10*B+11*p+10*w+10*T < 25*n ∧
  2*B+2*p+3*w+T+2*U < 7*n ∧ (∑ x, tri944 (f x)) < 6*n ∧
  ∀ k ≥ 4, (∑ x, stage953 k (f x)) < n
end Gap
namespace Gap
def horizontal955 (n : ℕ) [NeZero n] : Prop :=
  ∀ R : Fin n → Finset (Fin n), (∑ x, (R x).card) = n → budget953 (fun x => (R x).card) →
    ∃ w, placed R (univ.filter fun x => 2 ≤ (R x).card) w

end Gap
open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def tight (S O T : Finset G) : Prop :=
  ∀ v, (∀ x ∈ S, x+v ∉ O) → ∀ a, (∀ t ∈ T, a+t ∉ O) →
    ∃ t ∈ T, ∃ y ∈ S, a+t = y+v

def cross (S O T : Finset G) : Finset G :=
  ((S ×ˢ T).image (fun z => z.1 - z.2)).filter (fun a => ∃ t ∈ T, a+t ∈ O)

lemma cross_ge_two {S O T : Finset G} (hs : Disjoint S O) (ht : 3 ≤ T.card)
    (lock : tight S O T) (a : G) (bad : a ∈ cross S O T) :
    2 ≤ (cross S O T).card := by
  by_contra! h
  have uniq := card_le_one.mp (show (cross S O T).card ≤ 1 by omega)
  obtain ⟨hit,u,hu,ho⟩ := mem_filter.mp bad
  obtain ⟨⟨x,t⟩,mem,e⟩ := mem_image.mp hit
  obtain ⟨hx,ht'⟩ := mem_product.mp mem
  change x-t=a at e
  have ax : a+t=x := by rw [←e,sub_add_cancel]
  have ne : u ≠ t := by
    intro he
    rw [he,ax] at ho
    exact disjoint_left.mp hs hx ho
  have only (z i j) (hz : z ∈ S) (hi : i ∈ T) (hj : j ∈ T) (hz' : z-i+j ∈ O) :
      z-i = a := by
    apply uniq (z-i) _ a bad
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(z,i),mem_product.mpr ⟨hz,hi⟩,rfl⟩,j,hj,hz'⟩
  have can (z) (hz : z ∈ S) : z+(t-u) ∉ O := by
    rw [show z+(t-u)=z-u+t by abel]
    intro h
    have hh := only z u t hz hu ht' h
    rw [←hh,sub_add_cancel] at ho
    exact disjoint_left.mp hs hz ho
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T \ {t,u}).card by
    have l := card_le_card_sdiff_add_card (s:=T) (t:={t,u})
    rw [card_insert_of_notMem (by simpa using ne.symm),card_singleton] at l
    omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hw
  obtain ⟨hw,wt,wu⟩ := hw
  have free (j) (hj : j ∈ T) : x-w+j ∉ O := by
    intro h
    exact wt (sub_right_inj.mp ((only x w j hx hw hj h).trans e.symm))
  obtain ⟨i,hi,y,hy,eq⟩ := lock _ can _ free
  have he : y-i+w=a+u := by
    rw [show y=x-w+i-(t-u) by rw [eq]; abel,←e]
    abel
  have hh := only y i w hy hi hw (he.symm ▸ ho)
  rw [hh] at he
  exact wu (add_left_cancel he)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def diffSet (A T : Finset G) := (A ×ˢ T).image (fun z => z.1 - z.2)
def privateShifts (A O T : Finset G) := diffSet A T \ diffSet O T

lemma in_diff {A T : Finset G} {x : G} :
    x ∈ diffSet A T ↔ ∃ t ∈ T, x + t ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨y,t⟩,m,e⟩ := mem_image.mp h
    obtain ⟨hy,ht⟩ := mem_product.mp m
    change y-t=x at e
    exact ⟨t,ht,by rwa [← e, sub_add_cancel]⟩
  · rintro ⟨t,ht,h⟩
    exact mem_image.mpr ⟨(x+t,t),mem_product.mpr ⟨h,ht⟩,add_sub_cancel_right _ _⟩

lemma cover_private {A O T : Finset G} (h : tight A O T) (v : G)
    (free : ∀ x ∈ A, x+v ∉ O) (R : Finset G)
    (same : ∀ x ∈ A, x+v ∈ R) :
    privateShifts A O T ⊆ diffSet R T := by
  intro x hx
  have he := (mem_sdiff.mp hx).2
  obtain ⟨t,ht,y,hy,eq⟩ := h v free x
    (fun t ht hit => he (in_diff.mpr ⟨t,ht,hit⟩))
  exact in_diff.mpr ⟨t,ht,eq.symm ▸ same y hy⟩

end Gap

namespace Gap
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shifts (S O T : Finset G) :=
  (diffSet T T).filter (fun d => ∀ s ∈ S, s+d ∉ O)

theorem private_minus_shifts {S O T : Finset G} (h : tight S O T) :
    diffSet (privateShifts S O T) (shifts S O T) ⊆ diffSet S T := by
  intro x hx
  obtain ⟨d,hd,hp⟩ := in_diff.mp hx
  have he := (mem_sdiff.mp hp).2
  obtain ⟨t,ht,y,hy,eq⟩ := h d (mem_filter.mp hd).2 (x+d)
    (fun t ht hit => he (in_diff.mpr ⟨t,ht,hit⟩))
  rw [add_right_comm] at eq
  exact in_diff.mpr ⟨t,ht,(add_right_cancel eq).symm ▸ hy⟩

theorem clean_shifts {S O T : Finset G} {t : G} (ht : t ∈ T)
    (clean : ∀ s ∈ S, s-t ∉ cross S O T) :
    ∀ u ∈ T, u-t ∈ shifts S O T := by
  intro u hu
  refine mem_filter.mpr ⟨in_diff.mpr ⟨t,ht,by rwa [sub_add_cancel]⟩,?_⟩
  intro s hs ho
  apply clean s hs
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,rfl⟩,u,hu,?_⟩
  rwa [show s-t+u=s+(u-t) by abel]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem grow958 (A B X : Finset G) (ne : B.Nonempty)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X) :
    ∃ C D : Finset G, A ⊆ C ∧ D ⊆ B ∧ D.Nonempty ∧ A.card+B.card = C.card+D.card ∧
      (∀ a ∈ C, ∀ b ∈ D, a-b ∈ X) ∧ (∀ b ∈ D, ∀ d ∈ D, shift C b = shift C d) := by
  generalize eq : B.card = k
  induction k using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    by_cases part : ∃ t : G, (A ∩ B.image (fun b => t-b)).Nonempty ∧ ¬ B.image (fun b => t-b) ⊆ A
    · obtain ⟨t,mt,nt⟩ := part
      let F := B.image fun b => t-b
      let E := B.filter fun b => t-b ∈ A
      have image : E.image (fun b => t-b) = A ∩ F := by
        ext x
        constructor
        · intro hx
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          exact mem_inter.mpr ⟨(mem_filter.mp hb).2,mem_image_of_mem _ (mem_filter.mp hb).1⟩
        intro hx
        obtain ⟨a,hx⟩ := mem_inter.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,a⟩,rfl⟩
      have inj : Function.Injective (fun b : G => t-b) := fun _ _ e => sub_right_inj.mp e
      have fs : F.card = k := (card_image_of_injective B inj).trans eq
      have es : E.card = (A ∩ F).card := (card_image_of_injective E inj).symm.trans (congrArg card image)
      have small : (A ∩ F).card < F.card := card_lt_card ⟨inter_subset_right,
        fun h => nt (h.trans inter_subset_left)⟩
      have good : ∀ a ∈ A ∪ F, ∀ b ∈ E, a-b ∈ X := by
        intro a ha b hb
        obtain ⟨mb,eb⟩ := mem_filter.mp hb
        rcases mem_union.mp ha with m|m
        · exact sub a m b mb
        obtain ⟨c,hc,rfl⟩ := mem_image.mp m
        rw [sub_right_comm]
        exact sub _ eb _ hc
      have pos : 0 < (A ∩ F).card := card_pos.mpr mt
      obtain ⟨C,D,hc,hd,dn,size,ub,closed⟩ := ih E.card (by omega) (A ∪ F) E
        (card_pos.mp (by omega)) good rfl
      have := card_union_add_card_inter A F
      exact ⟨C,D,subset_union_left.trans hc,hd.trans (filter_subset _ _),dn,by omega,ub,closed⟩
    refine ⟨A,B,Subset.rfl,Subset.rfl,ne,by omega,sub,?_⟩
    intro b hb d hd
    apply eq_of_subset_of_card_le _ (by simp)
    intro x hx
    rw [shift_mem] at hx ⊢
    let t := x+b+d
    have mem : x+b ∈ B.image (fun u => t-u) :=
      mem_image.mpr ⟨d,hd,add_sub_cancel_right _ _⟩
    have all : B.image (fun u => t-u) ⊆ A := by
      by_contra fail
      exact part ⟨t,⟨_,mem_inter.mpr ⟨hx,mem⟩⟩,fail⟩
    exact all (mem_image.mpr ⟨b,hb,by dsimp [t]; abel⟩)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fixes (A : Finset G) := univ.filter (fun d => shift A d = A)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma fixed959 (C : Finset G) (d : G) : d ∈ fixes C ↔ ∀ x, x+d ∈ C ↔ x ∈ C := by
  simp only [fixes,mem_filter,mem_univ,true_and,Finset.ext_iff,shift_mem]

lemma dvd959 (C : Finset G) : (fixes C).card ∣ C.card := by
  let H := fixes C
  have zero : 0 ∈ H := (fixed959 C 0).mpr (by simp)
  have stab (d : G) (hd : d ∈ H) (x : G) : x+d ∈ H ↔ x ∈ H := by
    unfold H
    rw [fixed959,fixed959]
    simp only [← add_assoc, (fixed959 C d).mp hd]
  suffices ∀ Y : Finset G, (∀ d ∈ H, ∀ x, x+d ∈ Y ↔ x ∈ Y) → H.card ∣ Y.card from
    this C fun d hd => (fixed959 C d).mp hd
  intro Y
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro hy
    rcases Y.eq_empty_or_nonempty with h|⟨y,hy0⟩
    · simp [h]
    let W := shift H (-y)
    have sub : W ⊆ Y := by
      intro x hx
      rw [show W = shift H (-y) from rfl,shift_mem] at hx
      simpa [add_comm y] using (hy _ hx y).mpr hy0
    have yw : y ∈ W := by simpa [W] using zero
    have ss : Y \ W ⊂ Y := ⟨sdiff_subset, fun bad => (mem_sdiff.mp (bad hy0)).2 yw⟩
    have smaller := ih (Y \ W) ss (by
      intro d hd x
      simp only [W,mem_sdiff,shift_mem,hy d hd,add_right_comm x d (-y),stab d hd])
    have eq := card_sdiff_add_card_eq_card sub
    rw [← eq,show W=shift H (-y) from rfl,shift_size]
    exact dvd_add smaller dvd_rfl

lemma leave959 (C : Finset G) (b d : G) (ne : shift C b ≠ shift C d) :
    (fixes C).card ≤ (shift C b \ shift C d).card := by
  have bad : ¬shift C b ⊆ shift C d := fun h => ne (eq_of_subset_of_card_le h (by simp))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp bad
  rw [shift_mem] at hx hx'
  refine card_le_card_of_injOn (fun a => x+a) ?_ (fun _ _ _ _ e => add_left_cancel e)
  intro a ha
  have f := (fixed959 C a).mp ha
  simp only [mem_coe,mem_sdiff,shift_mem,add_right_comm x a b,
    add_right_comm x a d,f,hx,hx',not_false_eq_true,and_self]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem stable960 (A B X : Finset G) (z : 0 ∈ B)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X) (few : X.card ≤ A.card+3)
    (wide : (X.card ≤ A.card+2 ∧ 5 ≤ B.card) ∨ 7 ≤ B.card ∨ (6 ≤ B.card ∧ ¬3 ∣ X.card)) :
    ∃ C : Finset G, A ⊆ C ∧ C ⊆ X ∧ ∀ b ∈ B, shift C b = C := by
  obtain ⟨C,D,ac,db,⟨d,hd⟩,size,bound,fix⟩ := grow958 A B X ⟨0,z⟩ sub
  have inside : shift C d ⊆ X := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact bound y hy d hd
  have cx := card_le_card inside
  rw [shift_size] at cx
  have small : shift D d ⊆ fixes C := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    refine (fixed959 C _).mpr fun x => ?_
    have e : x-d ∈ shift C b ↔ x-d ∈ shift C d := by rw [fix b hb d hd]
    simpa only [shift_mem,sub_add_cancel,show x-d+b=x+(b-d) by abel] using e
  have low := card_le_card small
  rw [shift_size] at low
  have high : X.card < A.card + (fixes C).card := by
    by_contra! h
    rcases wide with ⟨u,w⟩|u|⟨u,v⟩
    · omega
    · omega
    apply v
    rw [show X.card = C.card by omega,show 3 = (fixes C).card by omega]
    exact dvd959 C
  have all (b : G) (hb : b ∈ B) : shift C b = shift C d := by
    by_contra ne
    have big := leave959 C b d ne
    have subA : shift A b ⊆ shift C b := image_mono (fun x => x-b) ac
    have subX : shift A b ⊆ X := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact sub y hy b hb
    have un := card_le_card (union_subset subX inside)
    have cnt := card_union_add_card_inter (shift A b) (shift C d)
    have le := card_le_card (inter_subset_inter subA (Subset.refl (shift C d)))
    have eq := card_sdiff_add_card_inter (shift C b) (shift C d)
    simp only [shift_size] at cnt eq
    omega
  have eq : C = shift C d := by simpa [shift] using all 0 z
  exact ⟨C,ac,eq.symm ▸ inside,fun b hb => (all b hb).trans eq.symm⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem private70 (S O T : Finset G) (busy : (cross S O T).card ≤ 3) :
    (diffSet S T).card ≤ (privateShifts S O T).card + 3 := by
  have sub : diffSet S T ⊆ privateShifts S O T ∪ cross S O T := by
    intro x hx
    by_cases h : x ∈ diffSet O T
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,in_diff.mp h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left busy _))

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem isolate961 (S O T : Finset G) (lock : tight S O T)
    (ht : 4 ≤ T.card) (busy : (cross S O T).card ≤ 3) (t : G) (mt : t ∈ T)
    (clean : ∀ s ∈ S, s-t ∉ cross S O T)
    (wide : ((diffSet S T).card ≤ (privateShifts S O T).card+2 ∧ 5 ≤ (shifts S O T).card) ∨
      7 ≤ (shifts S O T).card ∨ (6 ≤ (shifts S O T).card ∧ ¬3 ∣ (diffSet S T).card)) :
    cross S O T = ∅ := by
  have move := clean_shifts mt clean
  have z : 0 ∈ shifts S O T := by simpa using move t mt
  obtain ⟨C,ac,cx,stab⟩ := stable960 (privateShifts S O T) _ _ z
    (fun a ha b hb => private_minus_shifts lock (in_diff.mpr ⟨b,hb,by simpa using ha⟩))
    (private70 S O T busy) wide
  have same (u : G) (hu : u ∈ T) (x : G) : x+(u-t) ∈ C ↔ x ∈ C := by
    rw [← shift_mem,stab _ (move u hu)]
  have all : diffSet S T ⊆ C := by
    intro x hx
    obtain ⟨u,hu,h⟩ := in_diff.mp hx
    have mem : x+u-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using h⟩
    apply (same u hu x).mp
    rw [← add_sub_assoc]
    exact ac (mem_sdiff.mpr ⟨mem,fun bad => clean _ h (mem_filter.mpr ⟨mem,in_diff.mp bad⟩)⟩)
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx',u,hu,ho⟩ := mem_filter.mp hx
  have bound : T.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun a => x+u-a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    refine mem_filter.mpr ⟨cx ?_,a,ha,by simpa using ho⟩
    apply (same a ha _).mp
    rw [show x+u-a+(a-t) = x+(u-t) by abel]
    exact (same u hu _).mpr (all hx')
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def clean962 (S O T : Finset G) :=
  T.filter (fun t => ∀ s ∈ S, s-t ∉ cross S O T)

lemma many962 (S O T : Finset G) (busy : (cross S O T).card ≤ 3)
    (full : (diffSet S T).card = S.card*T.card) :
    T.card ≤ (clean962 S O T).card+3 := by
  let D := T \ clean962 S O T
  have bad (t : G) (ht : t ∈ D) : ∃ s ∈ S, s-t ∈ cross S O T := by
    obtain ⟨m,h⟩ := mem_sdiff.mp ht
    by_contra! no
    exact h (mem_filter.mpr ⟨m,no⟩)
  have pick (t : G) : ∃ s, t ∈ D → s ∈ S ∧ s-t ∈ cross S O T := by
    by_cases h : t ∈ D
    · obtain ⟨s,a,b⟩ := bad _ h
      exact ⟨s,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using pick
  have inj := card_image_iff.mp (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have le : D.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun t => f t-t) (fun t ht => (hf t ht).2) ?_
    intro x hx y hy e
    have m (t) (ht : t ∈ D) : (f t,t) ∈ S ×ˢ T :=
      mem_product.mpr ⟨(hf t ht).1,(mem_sdiff.mp ht).1⟩
    exact congrArg Prod.snd (inj (m x hx) (m y hy) e)
  have eq : D.card + (clean962 S O T).card = T.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

lemma limited962 (S O T : Finset G) (h : (shifts S O T).card ≤ T.card)
    (t : G) (ht : t ∈ clean962 S O T) : (clean962 S O T).card ≤ (fixes T).card := by
  have eq (a : G) (ha : a ∈ clean962 S O T) : shift T a = shifts S O T := by
    obtain ⟨ma,clean⟩ := mem_filter.mp ha
    apply eq_of_subset_of_card_le _ (by simpa using h)
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact clean_shifts ma clean u hu
  have sub : shift (clean962 S O T) t ⊆ fixes T := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    refine (fixed959 T _).mpr fun a => ?_
    have e : a-t ∈ shift T u ↔ a-t ∈ shift T t := by rw [eq u hu,eq t ht]
    simpa only [shift_mem,sub_add_cancel,show a-t+u=a+(u-t) by abel] using e
  simpa using card_le_card sub

lemma shared962 (S O T : Finset G) (ne : (cross S O T).Nonempty) :
    (fixes T).card ≤ (cross S O T).card := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨m,u,hu,ho⟩ := mem_filter.mp hx
  obtain ⟨v,hv,hs⟩ := in_diff.mp m
  refine card_le_card_of_injOn (fun d => x-d) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
  intro d hd
  have f := (fixed959 T d).mp hd
  refine mem_filter.mpr ⟨in_diff.mpr ⟨v+d,(f v).mpr hv,?_⟩,u+d,(f u).mpr hu,?_⟩
  · rwa [show x-d+(v+d)=x+v by abel]
  · rwa [show x-d+(u+d)=x+u by abel]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem saving963 (S O T : Finset G) (ht : 5 ≤ T.card) (hs : S.card = T.card)
    (dis : Disjoint S O) (lock : tight S O T) (share : (cross S O T).Nonempty) :
    2*(diffSet S T).card + 4 ≤ 2*(S.card*T.card) + (cross S O T).card ∨
      (T.card = 6 ∧ (fixes T).card = 3 ∧ (cross S O T).card = 3 ∧ (diffSet S T).card = 36) := by
  obtain ⟨x,hx⟩ := share
  have two := cross_ge_two dis (by omega : 3 ≤ T.card) lock x hx
  have le : (diffSet S T).card ≤ S.card*T.card := by
    rw [← card_product]
    exact card_image_le
  by_cases a : 2*(diffSet S T).card + 4 ≤ 2*(S.card*T.card) + (cross S O T).card
  · exact .inl a
  right
  have full : (diffSet S T).card = S.card*T.card := by omega
  have few : (cross S O T).card ≤ 3 := by omega
  have many := many962 S O T few full
  obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (clean962 S O T).card by omega)
  have limit : (shifts S O T).card ≤ T.card := by
    by_contra! h
    obtain ⟨m,c⟩ := mem_filter.mp mt
    have eq := isolate961 S O T lock (by omega) few t m c (.inr (by
      by_cases k : T.card = 5
      · right
        rw [full,hs,k]
        exact ⟨by omega,by decide⟩
      left; omega))
    rw [eq] at hx
    exact notMem_empty _ hx
  have bound := limited962 S O T limit t mt
  have low := shared962 S O T ⟨x,hx⟩
  have div := dvd959 T
  have six : T.card = 6 := by
    by_contra h
    rw [show T.card=5 by omega] at div
    rcases (show (fixes T).card=2 ∨ (fixes T).card=3 by omega) with e|e <;> rw [e] at div <;> omega
  exact ⟨six,by omega,by omega,by rw [full,hs,six]⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma split964 (S O T : Finset G) :
    (diffSet S T).card = (privateShifts S O T).card + (cross S O T).card := by
  have eq : cross S O T = diffSet S T ∩ diffSet O T := by
    ext x
    rw [cross,mem_filter,mem_inter,in_diff (A:=O)]
    rfl
  rw [eq,privateShifts,card_sdiff_add_card_inter]

theorem near964 (S O T : Finset G) (ht : 5 ≤ T.card) (lock : tight S O T)
    (share : (cross S O T).Nonempty) (full : S.card*T.card ≤ (diffSet S T).card+1) :
    3 ≤ (cross S O T).card := by
  by_contra! h
  have eq := split964 S O T
  have clean : ∃ t ∈ T, ∀ s ∈ S, s-t ∉ cross S O T := by
    by_contra! bad
    let P := (S ×ˢ T).filter fun z => z.1-z.2 ∈ cross S O T
    have le : T.card ≤ P.card := by
      refine le_trans (card_le_card (t:=P.image Prod.snd) ?_) card_image_le
      intro t mt
      obtain ⟨s,ms,hx⟩ := bad t mt
      exact mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr ⟨ms,mt⟩,hx⟩,rfl⟩
    have up : (privateShifts S O T).card ≤ ((S ×ˢ T) \ P).card := by
      refine le_trans (card_le_card (t:=((S ×ˢ T) \ P).image (fun z => z.1-z.2)) ?_) card_image_le
      intro x hx
      obtain ⟨m,free⟩ := mem_sdiff.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp m
      refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,rfl⟩
      intro hc
      exact free (in_diff.mpr (mem_filter.mp (mem_filter.mp hc).2).2)
    have count : ((S ×ˢ T) \ P).card + P.card = S.card*T.card := by
      rw [card_sdiff_add_card_eq_card (filter_subset _ _),card_product]
    omega
  obtain ⟨t,mt,free⟩ := clean
  have sub : shift T t ⊆ shifts S O T := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact clean_shifts mt free u hu
  have enough := card_le_card sub
  rw [shift_size] at enough
  have none := isolate961 S O T lock (by omega) (by omega) t mt free (.inl ⟨by omega,by omega⟩)
  exact share.ne_empty none

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem six965 (S O T : Finset G) (lock : tight S O T)
    (ht : T.card = 6) (hs : S.card = T.card) (per : (fixes T).card = 3)
    (busy : (cross S O T).card = 3) (full : (diffSet S T).card = 36)
    (x : G) (hx : x ∈ cross S O T) : 2 ≤ (hit T O x).card := by
  obtain ⟨mx,u,hu,ho⟩ := mem_filter.mp hx
  obtain ⟨v,hv,ms⟩ := in_diff.mp mx
  have inj := card_image_iff.mp (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,hs,ht])
  have unique (w : G) (hw : w ∈ T) (h : x+w ∈ S) : w = v := by
    have le : (x+w,w) ∈ S ×ˢ T := mem_product.mpr ⟨h,hw⟩
    have ri : (x+v,v) ∈ S ×ˢ T := mem_product.mpr ⟨ms,hv⟩
    exact congrArg Prod.snd (inj le ri (by simp))
  have coset : (fixes T).image (fun a => x-a) = cross S O T := by
    apply eq_of_subset_of_card_le _ (by
      rw [card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h),per,busy])
    intro y hy
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hy
    have f := (fixed959 T a).mp ma
    refine mem_filter.mpr ⟨in_diff.mpr ⟨v+a,(f v).mpr hv,?_⟩,u+a,(f u).mpr hu,?_⟩
    · rwa [show x-a+(v+a)=x+v by abel]
    · rwa [show x-a+(u+a)=x+u by abel]
  obtain ⟨d,hd,dne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (fixes T).card by rw [per,card_singleton];decide)
  have pd := (fixed959 T d).mp hd
  let e := u+d-v
  by_contra! h
  have free (z : G) (hz : z ∈ S) : z+e ∉ O := by
    intro collision
    have mem : z-v ∈ cross S O T := mem_filter.mpr
      ⟨in_diff.mpr ⟨v,hv,by simpa using hz⟩,u+d,(pd u).mpr hu,by
        rw [show z-v+(u+d)=z+e by unfold e; abel]; exact collision⟩
    rw [← coset] at mem
    obtain ⟨a,ha,eq⟩ := mem_image.mp mem
    have vw : v-a ∈ T := ((fixed959 T a).mp ha (v-a)).mp (by simpa using hv)
    have ez : x+(v-a) = z := by rw [show x+(v-a)=x-a+v by abel,eq,sub_add_cancel]
    have w := unique _ vw (ez.symm ▸ hz)
    rw [w] at ez
    rw [← ez,show x+v+e=x+(u+d) by unfold e; abel] at collision
    have eqd := card_le_one.mp (show (hit T O x).card ≤ 1 by omega)
      _ (show u+d ∈ hit T O x from mem_filter.mpr ⟨(pd u).mpr hu,by rwa [add_comm]⟩)
      _ (show u ∈ hit T O x from mem_filter.mpr ⟨hu,by rwa [add_comm]⟩)
    exact dne (mem_singleton.mpr (add_left_cancel (eqd.trans (add_zero u).symm)))
  let R := S.image fun a => a+e
  have sub := cover_private lock e free R fun a ha => mem_image_of_mem _ ha
  have rsize : R.card = S.card := card_image_of_injective _ (fun _ _ p => add_right_cancel p)
  have more : T.card ≤ (cross R O T).card := by
    refine card_le_card_of_injOn (fun a => x+u-a) ?_ (fun _ _ _ _ h => sub_right_inj.mp h)
    intro a ha
    refine mem_filter.mpr ⟨in_diff.mpr ⟨a+d,(pd a).mpr ha,?_⟩,a,ha,by simpa using ho⟩
    exact mem_image.mpr ⟨x+v,ms,by change x+v+(u+d-v)=x+u-a+(a+d); abel⟩
  have le : (privateShifts S O T).card ≤ (privateShifts R O T).card :=
    card_le_card (fun _ h => mem_sdiff.mpr ⟨sub h,(mem_sdiff.mp h).2⟩)
  have ub : (diffSet R T).card ≤ 36 := by
    rw [← show R.card*T.card = 36 by rw [rsize,hs,ht],← card_product]
    exact card_image_le
  have p := split964 S O T
  have q := split964 R O T
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def share966 (w z : ℕ) := min 6 (if w+z ≤ 1 then 6*w else if w+z = 2 then 3*w else 2*w)
def charge966 (S O T : Finset G) := ∑ x, share966 (hit T S x).card (hit T O x).card

omit [Fintype G] in
lemma positive966 (T S : Finset G) (x : G) : 0 < (hit T S x).card ↔ x ∈ diffSet S T := by
  simp only [card_pos,Finset.Nonempty,hit,mem_filter,in_diff,add_comm x]

theorem cost966 (S O T : Finset G) (r : ℕ) (hr : 1 ≤ r) (rr : r ≤ 2)
    (many : ∀ x ∈ cross S O T, r ≤ (hit T O x).card) :
    charge966 S O T + (2+r)*(cross S O T).card ≤
      4*(diffSet S T).card + 2*(S.card*T.card) := by
  have b (x : G) :
      share966 (hit T S x).card (hit T O x).card + (2+r)*(if x ∈ cross S O T then 1 else 0) ≤
      4*(if x ∈ diffSet S T then 1 else 0)+2*(hit T S x).card := by
    have pos := positive966 T S x
    unfold share966
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (mem_filter.mp h).1
      have m := many x h
      rw [if_pos h,if_pos h',mul_one,mul_one]
      have := pos.mpr h'
      split_ifs <;> omega
    simp only [if_neg h,mul_zero,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter]; simp
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  simp only [sum_add_distrib,← mul_sum,count,mass] at le
  exact le

theorem charge_bound966 (S O T : Finset G) (ht : 5 ≤ T.card) (hs : S.card = T.card)
    (dis : Disjoint S O) (lock : tight S O T) (share : (cross S O T).Nonempty) :
    charge966 S O T + 12 ≤ 6*(S.card*T.card) := by
  have basic := cost966 S O T 1 le_rfl (by decide) (fun x hx =>
    (positive966 T O x).mpr (in_diff.mpr (mem_filter.mp hx).2))
  have plain : charge966 S O T ≤ 6*(diffSet S T).card := by
    have red (x : G) : share966 (hit T S x).card (hit T O x).card ≤
        6*(if x ∈ diffSet S T then 1 else 0) := by
      have p := positive966 T S x
      unfold share966
      simp only [← p]
      split_ifs <;> omega
    have eq : (∑ x, if x ∈ diffSet S T then 1 else 0 : ℕ) = (diffSet S T).card := by
      rw [← card_filter];simp
    exact (sum_le_sum (s:=univ) (fun x _ => red x)).trans (by rw [← mul_sum,eq])
  rcases saving963 S O T ht hs dis lock share with ok|⟨six,per,busy,full⟩
  · by_cases near : S.card*T.card ≤ (diffSet S T).card+1
    · have := near964 S O T ht lock share near
      have le : (diffSet S T).card ≤ S.card*T.card := by rw [← card_product]; exact card_image_le
      omega
    omega
  have more := cost966 S O T 2 (by decide) le_rfl (six965 S O T lock six hs per busy full)
  rw [hs,six] at more ⊢
  omega
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma votes967 (A : Finset I) (w z : I → ℕ) (u : ℕ) (pos : 0 < u)
    (many : u ≤ ∑ i ∈ A, w i) (same : ∀ i ∈ A, w i + z i = u) :
    6 ≤ ∑ i ∈ A, share966 (w i) (z i) := by
  by_contra! h
  let c := if u ≤ 1 then 6 else if u = 2 then 3 else 2
  have enough : 6 ≤ c*u := by unfold c;split_ifs <;> omega
  have eq : ∑ i ∈ A, share966 (w i) (z i) = c * ∑ i ∈ A, w i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have lt := lt_of_le_of_lt (single_le_sum (f:=fun i => share966 (w i) (z i))
      (fun _ _ => Nat.zero_le _) hi) h
    unfold share966 at lt ⊢
    rw [same i hi] at lt ⊢
    rw [min_eq_right (by omega)]
    unfold c
    split_ifs <;> rfl
  exact (not_lt_of_ge (enough.trans (Nat.mul_le_mul_left c many))) (eq ▸ h)

theorem covered967 (A : Finset I) (R : I → Finset G) (U B T : Finset G)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (fail : ∀ x, x ∈ diffSet U T) :
    6 * Fintype.card G ≤ 6*(B.card*T.card) + ∑ i ∈ A, charge966 (R i) (U \ R i) T := by
  have atx (x : G) : 6 ≤ 6*(hit T B x).card +
      ∑ i ∈ A, share966 (hit T (R i) x).card (hit T (U \ R i) x).card := by
    by_cases b : 0 < (hit T B x).card
    · omega
    have pos := (positive966 T U x).mpr (fail x)
    refine Nat.le_add_left_of_le (votes967 A _ _ _ pos ?_ ?_)
    · refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun i => hit T (R i) x))
      intro y hy
      obtain ⟨my,h⟩ := mem_filter.mp hy
      rcases mem_union.mp (cover h) with e|e
      · exact (b (card_pos.mpr ⟨y,mem_filter.mpr ⟨my,e⟩⟩)).elim
      obtain ⟨i,hi,ri⟩ := mem_biUnion.mp e
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨my,ri⟩⟩
    intro i hi
    have eq : hit T (U \ R i) x = hit T U x \ hit T (R i) x := by
      ext y
      simp only [hit,mem_filter,mem_sdiff]
      tauto
    rw [eq,add_comm]
    apply card_sdiff_add_card_eq_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,sub i hi (mem_filter.mp hy).2⟩
  have le := sum_le_sum (s:=univ) (fun x _ => atx x)
  have mass : (∑ x, (hit T B x).card) = B.card*T.card := by
    simpa [mul_comm] using (anchor_count T B fun _ => 1).symm
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,mass,sum_comm] at le
  exact le
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem plain968 (S O T : Finset G) : charge966 S O T ≤ 6*(diffSet S T).card := by
  have red (x : G) : share966 (hit T S x).card (hit T O x).card ≤
      6*(if x ∈ diffSet S T then 1 else 0) := by
    have p := positive966 T S x
    unfold share966
    simp only [← p]
    split_ifs <;> omega
  have eq : (∑ x, if x ∈ diffSet S T then 1 else 0 : ℕ) = (diffSet S T).card := by
    rw [← card_filter];simp
  exact (sum_le_sum (s:=univ) (fun x _ => red x)).trans (by rw [← mul_sum,eq])

def costly968 (S O T : Finset G) : Prop :=
  cross S O T = ∅ ∧ T.card*T.card ≤ (diffSet S T).card + 1

theorem obstruction968 (A : Finset I) (R : I → Finset G) (U B T : Finset G)
    (ht : 5 ≤ T.card) (size : ∀ i ∈ A, (R i).card = T.card)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ Fintype.card G) :
    ∃ D : Finset I, D ⊆ A ∧ T.card+1 < D.card ∧ ∀ i ∈ D, costly968 (R i) (U \ R i) T := by
  classical
  let D := A.filter fun i => costly968 (R i) (U \ R i) T
  refine ⟨D,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  have large := Nat.mul_le_mul ht ht
  have point (i : I) (hi : i ∈ A) :
      charge966 (R i) (U \ R i) T ≤ 6*(T.card*T.card-2) + 12*(if i ∈ D then 1 else 0) := by
    have le : (diffSet (R i) T).card ≤ T.card*T.card := by
      refine le_trans card_image_le ?_
      rw [card_product,size i hi]
    have cap := plain968 (R i) (U \ R i) T
    by_cases h : i ∈ D
    · rw [if_pos h];omega
    rw [if_neg h]
    rcases (cross (R i) (U \ R i) T).eq_empty_or_nonempty with e|e
    · have small : ¬ T.card*T.card ≤ (diffSet (R i) T).card + 1 :=
        fun q => h (mem_filter.mpr ⟨hi,e,q⟩)
      omega
    have b := charge_bound966 _ _ _ ht (size i hi) (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h) (locked i hi) e
    rw [size i hi] at b
    omega
  have eq : (∑ i ∈ A, if i ∈ D then 1 else 0 : ℕ) = D.card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
  have sum := (covered967 A R U B T sub cover fail).trans
    (Nat.add_le_add_left (sum_le_sum point) _)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,eq,
    show A.card*(6*(T.card*T.card-2))=6*(A.card*(T.card*T.card-2)) by ac_rfl] at sum
  rw [Nat.add_mul,one_mul] at room
  have q := Nat.mul_le_mul_right T.card (show 5 ≤ T.card from ht)
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma torsion974 (X : Finset G) (d : G) (h : ∀ x ∈ X, x+d ∈ X) :
    X.card • d = 0 := by
  have eq : X.image (fun x => x+d) = X := eq_of_subset_of_card_le
    (by intro y hy;obtain ⟨x,hx,rfl⟩ := mem_image.mp hy;exact h x hx)
    (card_image_of_injective X (fun _ _ e => add_right_cancel e)).symm.le
  have s := sum_image (f:=fun a : G => a) (s:=X) (g:=fun x => x+d)
    (fun _ _ _ _ e => add_right_cancel e)
  rw [eq,sum_add_distrib,sum_const] at s
  exact add_left_cancel (s.symm.trans (add_zero _).symm)

lemma isolated974 (S O T : Finset G) (lock : tight S O T) (clear : cross S O T = ∅)
    (u : G) (hu : u ∈ T) (t : G) (ht : t ∈ T) :
    (diffSet S T).card • (u-t) = 0 := by
  apply torsion974
  intro x hx
  have p : x ∈ privateShifts S O T := by
    refine mem_sdiff.mpr ⟨hx,fun bad => ?_⟩
    have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,in_diff.mp bad⟩
    simp [clear] at m
  have free := clean_shifts (S:=S) (O:=O) hu (by simp [clear]) t ht
  exact private_minus_shifts lock (in_diff.mpr ⟨_,free,by rwa [show x+(u-t)+(t-u) = x by abel]⟩)

variable {n : ℕ} [NeZero n]

lemma val974 (x : Fin n) (k : ℕ) : (k • x).val = (k*x.val)%n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,Fin.val_add,ih,Nat.succ_mul,Nat.mod_add_mod]

def kernel974 (n q : ℕ) [NeZero n] := univ.filter (fun x : Fin n => q • x = 0)

lemma small974 (q : ℕ) (hq : 0 < q) : (kernel974 n q).card ≤ q := by
  have pos := NeZero.pos n
  refine le_trans (b := (range q).card) ?_ (card_range q).le
  refine card_le_card_of_injOn (fun x => q*x.val/n) ?_ ?_
  · intro x _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_lt_mul_of_pos_left x.isLt hq))
  intro x hx y hy e
  have eq (a : Fin n) (ha : a ∈ kernel974 n q) : q*a.val = n*(q*a.val/n) := by
    have h := (mem_filter.mp ha).2
    have z : q*a.val % n = 0 := by rw [← val974,h];rfl
    simpa [z] using (Nat.mod_add_div (q*a.val) n).symm
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq ((eq x hx).trans
    ((congrArg (n*·) e).trans (eq y hy).symm)))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def rigid975 (X : Finset G) (q : ℕ) := ∀ a ∈ X, ∀ b ∈ X, q • (a-b) = 0

lemma diff975 {S T : Finset G} {q : ℕ} (a : rigid975 S q) (b : rigid975 T q) :
    rigid975 (diffSet S T) q := by
  intro x hx y hy
  obtain ⟨t,mt,ms⟩ := in_diff.mp hx
  obtain ⟨u,mu,mr⟩ := in_diff.mp hy
  rw [show x-y = ((x+t)-(y+u))-(t-u) by abel,smul_sub,a _ ms _ mr,b _ mt _ mu,sub_zero]

lemma stuck975 {S O T : Finset G} (lock : tight S O T) (clear : cross S O T = ∅)
    (e : G) (free : ∀ s ∈ S, s+e ∉ O) : (diffSet S T).card • e = 0 := by
  have neg : (diffSet S T).card • (-e) = 0 := by
    apply torsion974
    intro x hx
    obtain ⟨u,hu,y,hy,eq⟩ := lock e free x (fun t ht h => by
      have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,t,ht,h⟩
      simp [clear] at m)
    apply in_diff.mpr
    exact ⟨u,hu,by rw [add_right_comm,eq,add_neg_cancel_right]; exact hy⟩
  simpa using neg

lemma clear975 {S O T : Finset G} (cs : cross S O T = ∅) {d : G} (hd : d ∈ diffSet S T)
    {t : G} (ht : t ∈ T) : d+t ∉ O := by
  intro ho
  have m : d ∈ cross S O T := mem_filter.mpr ⟨hd,t,ht,ho⟩
  simp [cs] at m

variable {n : ℕ} [NeZero n]

lemma filled975 {X : Finset (Fin n)} {q : ℕ} (h : rigid975 X q) (size : X.card = q)
    {x y : Fin n} (hx : x ∈ X) (same : q • (y-x) = 0) : y ∈ X := by
  have pos := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
  have eq : shift X x = kernel974 n q := by
    apply eq_of_subset_of_card_le _ (by rw [shift_size,size];exact small974 _ (by omega))
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,h _ hw _ hx⟩
  have m : y-x ∈ shift X x := eq.symm ▸ (show y-x ∈ kernel974 n q from mem_filter.mpr ⟨mem_univ _,same⟩)
  simpa using m

theorem stack975 (S R T O P : Finset (Fin n)) (q : ℕ)
    (xs : (diffSet S T).card = q) (xr : (diffSet R T).card = q)
    (cs : cross S O T = ∅) (cr : cross R P T = ∅) (lock : tight R P T)
    (ro : R ⊆ O) (ps : P ⊆ S ∪ O)
    (a : rigid975 S q) (b : rigid975 R q) (c : rigid975 T q)
    (r : Fin n) (hr : r ∈ R) (t : Fin n) (ht : t ∈ T) :
    q ≤ (diffSet S R).card := by
  have empty (d : Fin n) (hd : d ∈ diffSet S T) : d+t ∉ O := clear975 cs hd ht
  rw [← xs]
  refine card_le_card_of_injOn (fun d => d+t-r) ?_ (fun _ _ _ _ h => add_right_cancel (sub_left_inj.mp h))
  intro d hd
  by_contra fail
  have free (u : Fin n) (hu : u ∈ R) : u+(d+t-r) ∉ P := by
    intro hp
    rcases mem_union.mp (ps hp) with m|m
    · exact fail (in_diff.mpr ⟨u,hu,by rwa [add_comm]⟩)
    have h := filled975 (diff975 a c) xs hd
      (show q • ((d+(u-r))-d) = 0 by rw [add_sub_cancel_left];exact b _ hu _ hr)
    exact empty _ h (by rwa [show d+(u-r)+t = u+(d+t-r) by abel])
  have e := stuck975 lock cr _ free
  rw [xr] at e
  have h := filled975 (diff975 a c) xs hd (show q • ((r-t)-d) = 0 by
    rw [show r-t-d = -(d+t-r) by abel,smul_neg,e,neg_zero])
  exact empty _ h (by rw [sub_add_cancel]; exact ro hr)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def reps976 (S T : Finset G) (x : G) := ∑ s ∈ S, if s-x ∈ T then 1 else 0

omit [Fintype G] in
lemma positive976 (S T : Finset G) (x : G) : 0 < reps976 S T x ↔ x ∈ diffSet S T := by
  unfold reps976
  rw [← card_filter,card_pos,in_diff]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact ⟨s-x,e,by simpa using m⟩
  rintro ⟨t,m,h⟩
  exact ⟨x+t,mem_filter.mpr ⟨h,by simpa using m⟩⟩

lemma mass976 (S T : Finset G) : ∑ x ∈ diffSet S T, reps976 S T x = S.card*T.card := by
  have eq : diffSet S T = univ.filter (fun x => x ∈ diffSet S T) := by simp
  rw [eq,sum_filter_of_ne (by intro x _ h;exact (positive976 S T x).mp (Nat.pos_of_ne_zero h))]
  unfold reps976
  rw [sum_comm]
  have count (s : G) : (∑ x : G, if s-x ∈ T then 1 else 0 : ℕ) = T.card := by
    let e : Equiv.Perm G := ⟨fun x => s-x, fun x => s-x, by intro x; simp, by intro x; simp⟩
    have q := Equiv.sum_comp e (fun x => if x ∈ T then (1:ℕ) else 0)
    refine q.trans ?_
    rw [← card_filter];simp
  simp [count]

lemma double976 (S T : Finset G) (near : S.card*T.card = (diffSet S T).card + 1) :
    ∃ a ∈ diffSet S T, ∀ x ∈ diffSet S T, reps976 S T x = 1 + if x=a then 1 else 0 := by
  let D := diffSet S T
  have more : ∃ a ∈ D, 1 < reps976 S T a := by
    by_contra! h
    have le := sum_le_sum h
    simp only [D,mass976,sum_const,smul_eq_mul,mul_one] at le
    omega
  obtain ⟨a,ma,large⟩ := more
  let f := fun x => 1 + if x=a then 1 else 0
  have le (x : G) (hx : x ∈ D) : f x ≤ reps976 S T x := by
    have := (positive976 S T x).mpr hx
    by_cases h : x=a
    · subst x; simp [f];omega
    simp [f,h];omega
  have eq : ∑ x ∈ D, f x = ∑ x ∈ D, reps976 S T x := by
    rw [show (∑ x ∈ D, reps976 S T x) = D.card+1 from (mass976 S T).trans near]
    simp [f,sum_add_distrib,ma]
  refine ⟨a,ma,fun x hx => ?_⟩
  exact ((sum_eq_sum_iff_of_le le).mp eq x hx).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem near977 (S R T : Finset (Fin n)) (q : ℕ)
    (xs : (diffSet S T).card = q) (xr : (diffSet R T).card = q)
    (one : S.card*T.card = q+1) (same : S.card=R.card) (st : S.card=T.card)
    (large : 4 ≤ T.card) (c : rigid975 T q) (m : rigid975 S q) (p : rigid975 R q) :
    (diffSet S R).card < q := by
  obtain ⟨a,ma,da⟩ := double976 S T (by omega)
  obtain ⟨b,mb,db⟩ := double976 R T (by rw [← same,xr,one])
  have move (s : Fin n) (hs : s ∈ S) : s+b-a ∈ R := by
    let x := s+b
    have left (u : Fin n) (hu : u ∈ S) :
        reps976 R T (x-u) = 1 + if u=s then 1 else 0 := by
      have mi : x-u ∈ diffSet R T := filled975 (diff975 p c) xr mb (by
        rw [show x-u-b=s-u by unfold x; abel]; exact m _ hs _ hu)
      simp only [db _ mi,show x-u=b ↔ u=s by rw [sub_eq_iff_eq_add];simp [x,add_comm,eq_comm]]
    have right (v : Fin n) (hv : v ∈ R) :
        reps976 S T (x-v) = 1 + if v=x-a then 1 else 0 := by
      obtain ⟨u,mu,h⟩ := in_diff.mp mb
      have m0 : s-u ∈ diffSet S T := in_diff.mpr ⟨u,mu,by simpa using hs⟩
      have mi : x-v ∈ diffSet S T := filled975 (diff975 m c) xs m0 (by
        rw [show x-v-(s-u)=b+u-v by unfold x; abel]; exact p _ h _ hv)
      simp only [da _ mi,show x-v=a ↔ v=x-a by rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add];simp [add_comm,eq_comm]]
    have count : (∑ u ∈ S, reps976 R T (x-u)) = ∑ v ∈ R, reps976 S T (x-v) := by
      unfold reps976
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [show v-(x-u)=u-(x-v) by abel]
    rw [sum_congr rfl left,sum_congr rfl right] at count
    by_contra fail
    change x-a ∉ R at fail
    simp [sum_add_distrib,hs,fail,same] at count
  have high : reps976 S R (a-b) = S.card := by
    have all (s) (hs : s ∈ S) : s-(a-b) ∈ R := by rw [show s-(a-b)=s+b-a by abel]; exact move _ hs
    unfold reps976
    rw [← card_filter,filter_true_of_mem all]
  have pos : 0 < reps976 S R (a-b) := by omega
  have mem := (positive976 S R _).mp pos
  have bound : (∑ x ∈ (diffSet S R).erase (a-b), 1 : ℕ) ≤
      ∑ x ∈ (diffSet S R).erase (a-b), reps976 S R x :=
    sum_le_sum fun x hx => (positive976 S R x).mpr (mem_of_mem_erase hx)
  have total := mass976 S R
  rw [← add_sum_erase _ _ mem,high,← same,st] at total
  rw [sum_const,smul_eq_mul,mul_one] at bound
  rw [st] at one
  have e := card_erase_add_one mem
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open scoped Classical in
noncomputable def rank978 (S : Finset G) :=
  if rigid975 S (S.card*S.card) then 0 else if rigid975 S (S.card*S.card-1) then 1 else 2

omit [DecidableEq G] in
lemma opposite978 (T : Finset G) (ht : 2 ≤ T.card) (q : ℕ)
    (lo : rigid975 T q) (hi : rigid975 T (q+1)) : False := by
  obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp ht
  have h := hi a ma b mb
  rw [succ_nsmul,lo _ ma _ mb,zero_add] at h
  exact ne (sub_eq_zero.mp h)

lemma product978 (S T : Finset G) (q : ℕ)
    (a : rigid975 S (q+1)) (b : rigid975 T q) :
    (diffSet S T).card = S.card*T.card := by
  rw [← card_product]
  apply card_image_of_injOn
  rintro ⟨x,u⟩ mx ⟨y,v⟩ my e
  obtain ⟨hx,hu⟩ := mem_product.mp mx
  obtain ⟨hy,hv⟩ := mem_product.mp my
  change x-u=y-v at e
  have eq : x-y=u-v := by rw [show x-y=x-u-(y-v)+(u-v) by abel,e,sub_self,zero_add]
  have z := a _ hx _ hy
  rw [eq,succ_nsmul,b _ hu _ hv,zero_add] at z
  exact Prod.ext (sub_eq_zero.mp (eq.trans z)) (sub_eq_zero.mp z)

lemma rank_rigid978 (S T : Finset G) (hs : S.card=T.card)
    (ord : rank978 S ≤ rank978 T) (q : ℕ) (size : (diffSet S T).card = q)
    (hi : q ≤ T.card*T.card) (lo : T.card*T.card ≤ q+1)
    (t : rigid975 T q) : rigid975 S q := by
  by_cases e : q=T.card*T.card
  · rw [e] at t ⊢
    unfold rank978 at ord
    rw [hs,if_pos t] at ord
    split at ord
    · assumption
    split at ord <;> omega
  have lt : T.card*T.card = q+1 := by omega
  unfold rank978 at ord
  rw [hs,lt,Nat.add_sub_cancel,if_pos t] at ord
  by_cases h : rigid975 S (q+1)
  · have := product978 S T q h t
    rw [hs,lt] at this
    omega
  by_contra no
  rw [if_neg h,if_neg no] at ord
  split at ord <;> omega

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem bound979 (D : Finset I) (R : I → Finset (Fin n)) (k : ℕ) (large : 4 ≤ k)
    (size : ∀ i ∈ D, (R i).card = k)
    (rigid : ∀ i ∈ D, rigid975 (R i) (k*k))
    (crossing : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → k*k ≤ (diffSet (R i) (R j)).card) :
    D.card ≤ k+1 := by
  let V := fun i => (diffSet (R i) (R i)).erase 0
  have count (i : I) (hi : i ∈ D) : k-1 ≤ (V i).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R i).card by rw [size _ hi];omega)
    have sub : shift (R i) x ⊆ diffSet (R i) (R i) := by
      intro y hy
      exact in_diff.mpr ⟨x,hx,(shift_mem _ _ _).mp hy⟩
    have le := card_le_card sub
    rw [shift_size,size _ hi] at le
    unfold V
    have := card_erase_add_one (show 0 ∈ diffSet (R i) (R i) from in_diff.mpr ⟨x,hx,by simpa using hx⟩)
    omega
  have pair : Set.PairwiseDisjoint (D : Set I) V := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨nz,h⟩ := mem_erase.mp h
    obtain ⟨a,ma,mx⟩ := in_diff.mp h
    obtain ⟨b,mb,my⟩ := in_diff.mp (mem_erase.mp g).2
    have le := crossing _ hi _ hj ne
    have eq : (diffSet (R i) (R j)).card = (R i ×ˢ R j).card :=
      le_antisymm card_image_le (by rw [card_product,size _ hi,size _ hj];exact le)
    have inj := card_image_iff.mp eq
    have e : (x+a,x+b) = (a,b) := inj
      (show (x+a,x+b) ∈ R i ×ˢ R j from mem_product.mpr ⟨mx,my⟩)
      (show (a,b) ∈ R i ×ˢ R j from mem_product.mpr ⟨ma,mb⟩)
      (show x+a-(x+b)=a-b by abel)
    exact nz (add_right_cancel ((Prod.mk.inj e).1.trans (zero_add a).symm))
  have sub : D.biUnion V ⊆ (kernel974 n (k*k)).erase 0 := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨nz,m⟩ := mem_erase.mp hx
    obtain ⟨a,ma,mx⟩ := in_diff.mp m
    have eq := rigid i hi _ mx _ ma
    rw [add_sub_cancel_right] at eq
    exact mem_erase.mpr ⟨nz,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have nonzero : 0 ∈ kernel974 n (k*k) := mem_filter.mpr ⟨mem_univ _,smul_zero _⟩
  have b := card_le_card sub
  rw [card_biUnion pair] at b
  have low := (sum_le_sum count).trans b
  rw [sum_const,smul_eq_mul] at low
  have up := small974 (n:=n) (k*k) (by have := Nat.mul_le_mul large large;omega)
  have := card_erase_add_one nonzero
  by_contra! h
  have ge := Nat.mul_le_mul_right (k-1) (show k+2 ≤ D.card by omega)
  have e : (k+2)*(k-1)+(k+2)=(k+2)*k := by
    rw [← Nat.mul_succ, show (k-1).succ=k by omega]
  rw [Nat.add_mul k 2 k] at e
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem insert980 (A : Finset I) (R : I → Finset (Fin n)) (U B T : Finset (Fin n))
    (ht : 5 ≤ T.card) (size : ∀ i ∈ A, (R i).card = T.card)
    (ord : ∀ i ∈ A, rank978 (R i) ≤ rank978 T)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ n) : False := by
  obtain ⟨D,da,big,rows⟩ := obstruction968 A R U B T ht size sub cover fail locked (by simpa using room)
  let k := T.card
  have info (i : I) (hi : i ∈ D) :
      let q := (diffSet (R i) T).card
      q ≤ k*k ∧ k*k ≤ q+1 ∧ rigid975 T q ∧ rigid975 (R i) q := by
    obtain ⟨clear,lo⟩ := rows i hi
    have le : (diffSet (R i) T).card ≤ k*k := by
      refine le_trans card_image_le ?_
      rw [card_product,size _ (da hi)]
    have t : rigid975 T (diffSet (R i) T).card := isolated974 _ _ _ (locked i (da hi)) clear
    exact ⟨le,lo,t,rank_rigid978 _ _ (size _ (da hi)) (ord _ (da hi)) _ rfl le lo t⟩
  obtain ⟨i0,m0⟩ := card_pos.mp (show 0 < D.card by omega)
  let q := (diffSet (R i0) T).card
  obtain ⟨high,low,tt,_⟩ := info i0 m0
  change q ≤ k*k at high
  change k*k ≤ q+1 at low
  change rigid975 T q at tt
  have same (i : I) (hi : i ∈ D) : (diffSet (R i) T).card = q := by
    obtain ⟨u,v,r,_⟩ := info i hi
    rcases lt_trichotomy (diffSet (R i) T).card q with a|a|a
    · exact (opposite978 T (by omega) _ r (by rwa [show (diffSet (R i) T).card + 1 = q by omega])).elim
    · exact a
    exact (opposite978 T (by omega) q tt (by rwa [show q+1 = (diffSet (R i) T).card by omega])).elim
  have rigidity (i : I) (hi : i ∈ D) : rigid975 (R i) q := by
    rw [← same i hi]; exact (info i hi).2.2.2
  have apart (i : I) (hi : i ∈ D) (j : I) (hj : j ∈ D) (ne : i ≠ j) :
      q ≤ (diffSet (R i) (R j)).card := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (R j).card by rw [size _ (da hj)];omega)
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < T.card by omega)
    refine stack975 _ _ T _ _ q (same i hi) (same j hj) (rows i hi).1 (rows j hj).1
      (locked j (da hj)) ?_ ?_ (rigidity i hi) (rigidity j hj) tt r hr t mt
    · intro x hx
      exact mem_sdiff.mpr ⟨sub j (da hj) hx,disjoint_left.mp (dis (da hj) (da hi) ne.symm) hx⟩
    intro x hx
    by_cases h : x ∈ R i
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  by_cases full : q=k*k
  · rw [full] at rigidity apart
    exact (not_le_of_gt big) (bound979 D R k (by omega) (fun i hi => size i (da hi)) rigidity apart)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have a := size i (da hi)
  have b := size j (da hj)
  have e : (R i).card*T.card=q+1 := by rw [a]; change k*k=q+1;omega
  exact (not_lt_of_ge (apart i hi j hj ne)) (near977 _ _ T q (same i hi) (same j hj)
    e (a.trans b.symm) a (by omega) tt (rigidity i hi) (rigidity j hj))
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

lemma rank981 (S : Finset G) (d : G) : rank978 (shift S d) = rank978 S := by
  have eq (q : ℕ) : rigid975 (shift S d) q ↔ rigid975 S q := by
    constructor
    · intro h a ma b mb
      simpa only [sub_sub_sub_cancel_right] using h (a-d) (mem_image_of_mem _ ma)
        (b-d) (mem_image_of_mem _ mb)
    intro h a ma b mb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
    rw [sub_sub_sub_cancel_right]
    exact h _ hx _ hy
  unfold rank978
  split_ifs with h g j k <;> simp only [shift_size,eq] at * <;> first | rfl | contradiction

def used981 (V : I → Finset G) (A : Finset I) (w : I → G) :=
  A.biUnion fun i => shift (V i) (w i)

lemma add981 (V : I → Finset G) (A : Finset I) (w : I → G) (old : placed V A w)
    (i : I) (d : G) (free : ∀ s ∈ V i, s+d ∉ used981 V A w) :
    placed V (insert i A) (Function.update w i (-d)) := by
  have away (j) (hj : j ∈ A) : Disjoint (shift (V i) (-d)) (shift (V j) (w j)) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact free s hs (mem_biUnion.mpr ⟨j,hj,by simpa using h⟩)
  intro x hx y hy ne
  by_cases a : x=i
  · subst x
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact away _ ((mem_insert.mp hy).resolve_left ne.symm)
  by_cases b : y=i
  · subst y
    rw [Function.update_self,Function.update_of_ne a]
    exact (away _ ((mem_insert.mp hx).resolve_left a)).symm
  rw [Function.update_of_ne a,Function.update_of_ne b]
  exact old _ ((mem_insert.mp hx).resolve_left a) _ ((mem_insert.mp hy).resolve_left b) ne

theorem stuck981 (V : I → Finset G) (A : Finset I) (w : I → G) (old : placed V A w)
    (t : I) (bad : ¬∃ g, placed V (insert t A) g) :
    (∀ x, x ∈ diffSet (used981 V A w) (V t)) ∧
    ∀ i ∈ A, tight (shift (V i) (w i)) (used981 V A w \ shift (V i) (w i)) (V t) := by
  have fail (g : I → G) (p : placed V A g) (a : G) : ∃ u ∈ V t, u+a ∈ used981 V A g := by
    by_contra! h
    exact bad ⟨_,add981 V A g p t a h⟩
  constructor
  · intro x
    obtain ⟨u,hu,h⟩ := fail w old x
    exact in_diff.mpr ⟨u,hu,by rwa [add_comm]⟩
  intro i hi d free a miss
  let R := shift (V i) (w i)
  let O := used981 V A w \ R
  have inside (j) (hj : j ∈ A) (ne : j ≠ i) : shift (V j) (w j) ⊆ O :=
    fun x hx => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,hx⟩,disjoint_left.mp (old _ hj _ hi ne) hx⟩
  have prev : placed V (A.erase i) w := fun x hx y hy => old x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have f (s) (hs : s ∈ V i) : s+(d-w i) ∉ used981 V (A.erase i) w := by
    intro h
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    exact free (s-w i) (mem_image_of_mem _ hs)
      (by rw [show s-w i+d=s+(d-w i) by abel]; exact inside _ m ne hx)
  have next := add981 V (A.erase i) w prev i (d-w i) f
  rw [insert_erase hi] at next
  obtain ⟨u,hu,h⟩ := fail _ next a
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
  by_cases e : j=i
  · subst j
    rw [Function.update_self] at hx
    obtain ⟨s,hs,eq⟩ := mem_image.mp hx
    refine ⟨u,hu,s-w i,mem_image_of_mem _ hs,?_⟩
    rw [add_comm a,← eq];abel
  rw [Function.update_of_ne e] at hx
  exact (miss u hu (by rw [add_comm]; exact inside _ hj e hx)).elim
end Gap

open Finset
namespace Gap

def layer983 (n : ℕ) [NeZero n] (j : ℕ) : Prop :=
  ∀ R : Fin n → Finset (Fin n), (∑ x, (R x).card) = n → budget953 (fun x => (R x).card) →
    (∃ w, placed R (univ.filter fun x => j+1 ≤ (R x).card) w) →
    ∃ w, placed R (univ.filter fun x => j ≤ (R x).card) w

end Gap
open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def exit989 (C : Finset G) (d b : G) := C.filter fun x => x-b+d ∉ C

lemma sz989 (C : Finset G) (d b : G) (e : shift C b ≠ shift C d) :
    (fixes C).card ≤ (exit989 C d b).card := by
  refine (leave959 C b d e).trans ?_
  apply card_le_card_of_injOn (fun a => a+b) _ (fun _ _ _ _ h => add_right_cancel h)
  intro x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨(shift_mem _ _ _).mp m,by simpa using n⟩

lemma common989 (C : Finset G) (d b c : G)
    (miss : (exit989 C d b \ exit989 C d c).card < (fixes C).card) :
    exit989 C d b ⊆ exit989 C d c := by
  intro x hx
  by_contra bad
  have move (t : G) (ht : t ∈ fixes C) (a : G) :
      x+t ∈ exit989 C d a ↔ x ∈ exit989 C d a := by
    simp only [exit989,mem_filter,show x+t-a+d=x-a+d+t by abel,(fixed959 C t).mp ht]
  apply (not_le_of_gt miss)
  refine card_le_card_of_injOn (fun t => x+t) ?_ (fun _ _ _ _ eq => add_left_cancel eq)
  intro t ht
  exact mem_sdiff.mpr ⟨(move t ht _).mpr hx,mt (move t ht _).mp bad⟩

set_option maxHeartbeats 800000 in
theorem reach989 (A B X C : Finset G) (d : G)
    (ac : A ⊆ C) (cx : shift C d ⊆ X)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X)
    (fill : ∀ x ∈ X, ∃ a ∈ A, ∃ b ∈ B, x=a-b)
    (few : X.card ≤ A.card+3) (lo : 2 ≤ (fixes C).card)
    (shape : (fixes C).card=2 ∧ X.card=C.card ∨ (fixes C).card=3 ∧ X.card=C.card+1)
    (wide : 5 ≤ B.card) : ∀ b ∈ B, shift C b = shift C d := by
  let L := B.filter fun b => shift C b ≠ shift C d
  have off (b : G) (hb : b ∈ L) := (mem_filter.mp hb).2
  have lb : L ⊆ B := filter_subset _ _
  have small : (B \ L).card ≤ (fixes C).card := by
    refine card_le_card_of_injOn (fun b => b-d) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
    intro b hb
    obtain ⟨h,n⟩ := mem_sdiff.mp hb
    have eq : shift C b = shift C d := by
      by_contra bad
      exact n (mem_filter.mpr ⟨h,bad⟩)
    refine (fixed959 C _).mpr fun x => ?_
    have e : x-d ∈ shift C b ↔ x-d ∈ shift C d := by rw [eq]
    simpa only [shift_mem,sub_add_cancel,show x-d+b=x+(b-d) by abel] using e
  have count := card_sdiff_add_card_eq_card lb
  have cap := card_sdiff_add_card_eq_card cx
  rw [shift_size] at cap
  have r := card_sdiff_add_card_eq_card ac
  let E := exit989 C d
  have part (b : G) (hb : b ∈ B) : (E b ∩ A).card ≤ (X \ shift C d).card := by
    refine card_le_card_of_injOn (fun x => x-b) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
    intro x hx
    obtain ⟨ex,ax⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨sub _ ax _ hb,mt (shift_mem _ _ _).mp (mem_filter.mp ex).2⟩
  have bound (b : G) (hb : b ∈ B) : (E b).card ≤ 3 := by
    have left := card_le_card (sdiff_subset_sdiff (show E b ⊆ C from filter_subset _ _) (Subset.refl A))
    have p := part b hb
    have := card_sdiff_add_card_inter (E b) A
    omega
  have same (b : G) (hb : b ∈ B) (c : G) (hc : c ∈ L) : E b ⊆ E c := by
    apply common989
    have p := part b hb
    have pc := part c (lb hc)
    have lower : (fixes C).card ≤ (E c).card := sz989 C d c (off c hc)
    have ub : (E b ∪ E c).card ≤ (C \ A).card + ((E b ∩ A).card+(E c ∩ A).card) := by
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      intro x hx
      by_cases m : x ∈ A
      · apply mem_union_right
        exact (mem_union.mp hx).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h,m⟩))
          (fun h => mem_union_right _ (mem_inter.mpr ⟨h,m⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨union_subset (filter_subset _ C) (filter_subset _ C) hx,m⟩)
    have s := card_sdiff_add_card_inter (E b) (E c)
    have u := card_union_add_card_inter (E b) (E c)
    change (E b \ E c).card < _
    omega
  intro c hc
  by_contra ne
  have mc : c ∈ L := mem_filter.mpr ⟨hc,ne⟩
  have lower : (fixes C).card ≤ (E c).card := sz989 C d c ne
  have hca : Disjoint (E c) A := by
    refine disjoint_left.mpr fun x hx ax => ?_
    have card : L.card ≤ (X \ shift C d).card := by
      refine card_le_card_of_injOn (fun a => x-a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
      intro a ha
      exact mem_sdiff.mpr ⟨sub _ ax _ (lb ha),mt (shift_mem _ _ _).mp (mem_filter.mp (same c hc a ha hx)).2⟩
    omega
  have le := card_le_card (show E c ⊆ C \ A from fun _ h => mem_sdiff.mpr
    ⟨(mem_filter.mp h).1,disjoint_left.mp hca h⟩)
  have two : (fixes C).card=2 := by omega
  have eq : shift C d = X := eq_of_subset_of_card_le cx (by rw [shift_size];omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (E c).card by omega)
  obtain ⟨a,ma,b,mb,e⟩ := fill (w-d) (cx (mem_image_of_mem _ (mem_filter.mp hw).1))
  have card : L.card ≤ (E c).card := by
    refine card_le_card_of_injOn (fun y => a-y+d) ?_ (fun _ _ _ _ h => sub_right_inj.mp (add_right_cancel h))
    intro y hy
    apply same b mb c mc
    refine mem_filter.mpr ⟨(shift_mem _ _ _).mp (eq.symm ▸ sub a ma y (lb hy)),?_⟩
    have ew : w=a-b+d := by rw [← e, sub_add_cancel]
    rw [show a-y+d-b+d=w-y+d by rw [ew];abel]
    exact (mem_filter.mp (same c hc y hy hw)).2
  have extra : 2 < (E c).card := by omega
  have bnd := bound c hc
  obtain ⟨t,ht,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (fixes C).card by rw [card_singleton]; omega)
  have z : 0 ∈ fixes C := (fixed959 C 0).mpr (by simp)
  have both (x : G) : x+t ∈ E c ↔ x ∈ E c := by
    simp only [E,exit989,mem_filter,show x+t-c+d=x-c+d+t by abel,(fixed959 C t).mp ht]
  have neigh : t+t ∈ fixes C := by
    apply (fixed959 C _).mpr
    intro x
    rw [← add_assoc,(fixed959 _ _).mp ht,(fixed959 _ _).mp ht]
  have tt : t+t=0 := by
    have sub : ({0,t} : Finset G) ⊆ fixes C := by
      intro a ha
      rw [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
    have eq := eq_of_subset_of_card_le sub (by rw [two,card_pair (Ne.symm (show t ≠ 0 by simpa using nt))])
    rw [← eq,mem_insert,mem_singleton] at neigh
    exact neigh.resolve_right (fun h => nt (mem_singleton.mpr (add_left_cancel (h.trans (add_zero _).symm))))
  have m : ({w,w+t} : Finset G) ⊆ E c := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rcases ha with h|h
    · exact h.symm ▸ hw
    · rw [h,both]; exact hw
  have ctr := card_sdiff_add_card_eq_card m
  have nn : w ≠ w+t := fun h => nt (mem_singleton.mpr (add_left_cancel (h.symm.trans (add_zero _).symm)))
  rw [card_pair nn] at ctr
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (E c \ {w,w+t}).card by omega)
  obtain ⟨my,ny⟩ := mem_sdiff.mp hy
  have y' : y+t ∈ E c \ {w,w+t} := by
    refine mem_sdiff.mpr ⟨(both y).mpr my,?_⟩
    simp only [mem_insert,mem_singleton] at ny ⊢
    rintro (h|h)
    · exact ny (.inr (by rw [← h,add_assoc,tt,add_zero]))
    exact ny (.inl (add_right_cancel h))
  have f := card_le_one.mp (show (E c \ {w,w+t}).card ≤ 1 by omega) _ y' _ hy
  exact nt (mem_singleton.mpr (add_left_cancel (f.trans (add_zero _).symm)))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem stable990 (A B X : Finset G) (z : 0 ∈ B)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X) 
    (fill : ∀ x ∈ X, ∃ a ∈ A, ∃ b ∈ B, x=a-b)
    (lo : 13 ≤ A.card) (hi : X.card ≤ 16) (wide : 5 ≤ B.card) :
    ∃ C : Finset G, A ⊆ C ∧ C ⊆ X ∧ ∀ b ∈ B, shift C b = C := by
  obtain ⟨C,D,ac,db,⟨d,hd⟩,size,bound,fix⟩ := grow958 A B X ⟨0,z⟩ sub
  have inside : shift C d ⊆ X := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact bound y hy d hd
  have cx := card_le_card inside
  rw [shift_size] at cx
  have small : shift D d ⊆ fixes C := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    refine (fixed959 C _).mpr fun x => ?_
    have e : x-d ∈ shift C b ↔ x-d ∈ shift C d := by rw [fix b hb d hd]
    simpa only [shift_mem,sub_add_cancel,show x-d+b=x+(b-d) by abel] using e
  have low := card_le_card small
  rw [shift_size] at low
  have all (b : G) (hb : b ∈ B) : shift C b = shift C d := by
    by_contra ne
    have ub : A.card+(fixes C).card ≤ X.card := by
      have big := leave959 C b d ne
      have subA : shift A b ⊆ shift C b := image_mono (fun x => x-b) ac
      have subX : shift A b ⊆ X := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact sub y hy b hb
      have un := card_le_card (union_subset subX inside)
      have cnt := card_union_add_card_inter (shift A b) (shift C d)
      have le := card_le_card (inter_subset_inter subA (Subset.refl (shift C d)))
      have eq := card_sdiff_add_card_inter (shift C b) (shift C d)
      simp only [shift_size] at cnt eq
      omega
    have dvd := dvd959 C
    have cases : (fixes C).card = 2 ∧ X.card=C.card ∨ (fixes C).card=3 ∧ X.card=C.card+1 := by
      by_cases h : (fixes C).card=3
      · rw [h] at dvd;omega
      omega
    exact ne (reach989 A B X C d ac inside sub fill (by omega) (by omega) cases wide b hb)
  have eq : C = shift C d := by simpa [shift] using all 0 z
  exact ⟨C,ac,eq.symm ▸ inside,fun b hb => (all b hb).trans eq.symm⟩
theorem isolate990 (S O T : Finset G) (lock : tight S O T)
    (ht : 4 ≤ T.card) (busy : (cross S O T).card ≤ 3) (t : G) (mt : t ∈ T)
    (clean : ∀ s ∈ S, s-t ∉ cross S O T)
    (rich : 13 ≤ (privateShifts S O T).card)
    (small : (diffSet S T).card ≤ 16)
    (wide : 5 ≤ (shifts S O T).card) :
    cross S O T = ∅ := by
  have move := clean_shifts mt clean
  have z : 0 ∈ shifts S O T := by simpa using move t mt
  obtain ⟨C,ac,cx,stab⟩ := stable990 (privateShifts S O T) _ _ z
    (fun a ha b hb => private_minus_shifts lock (in_diff.mpr ⟨b,hb,by simpa using ha⟩))
    (by
      intro x hx
      obtain ⟨u,hu,h⟩ := in_diff.mp hx
      have m : x+u-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using h⟩
      exact ⟨_,mem_sdiff.mpr ⟨m,fun bad => clean _ h (mem_filter.mpr ⟨m,in_diff.mp bad⟩)⟩,
        _,move u hu,by abel⟩) rich small wide
  have same (u : G) (hu : u ∈ T) (x : G) : x+(u-t) ∈ C ↔ x ∈ C := by
    rw [← shift_mem,stab _ (move u hu)]
  have all : diffSet S T ⊆ C := by
    intro x hx
    obtain ⟨u,hu,h⟩ := in_diff.mp hx
    have mem : x+u-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using h⟩
    apply (same u hu x).mp
    rw [← add_sub_assoc]
    exact ac (mem_sdiff.mpr ⟨mem,fun bad => clean _ h (mem_filter.mpr ⟨mem,in_diff.mp bad⟩)⟩)
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx',u,hu,ho⟩ := mem_filter.mp hx
  have bound : T.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun a => x+u-a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    refine mem_filter.mpr ⟨cx ?_,a,ha,by simpa using ho⟩
    apply (same a ha _).mp
    rw [show x+u-a+(a-t) = x+(u-t) by abel]
    exact (same u hu _).mpr (all hx')
  omega
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def share991 (w z : ℕ) := min 6 (if w+z ≤ 1 then 6*w else if w+z = 2 then 3*w else
  if w+z = 3 then 2*w else (3*w+1)/2)
def charge991 (S O T : Finset G) := ∑ x, share991 (hit T S x).card (hit T O x).card

lemma votes991 (A : Finset I) (w z : I → ℕ) (u : ℕ) (pos : 0 < u)
    (many : u ≤ ∑ i ∈ A, w i) (same : ∀ i ∈ A, w i + z i = u) :
    6 ≤ ∑ i ∈ A, share991 (w i) (z i) := by
  by_contra! h
  let c := if u ≤ 1 then 12 else if u = 2 then 6 else if u=3 then 4 else 3
  have enough : 12 ≤ c*u := by unfold c;split_ifs <;> omega
  have le : c * (∑ i ∈ A, w i) ≤ 2 * ∑ i ∈ A, share991 (w i) (z i) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have lt := lt_of_le_of_lt (single_le_sum (f:=fun i => share991 (w i) (z i))
      (fun _ _ => Nat.zero_le _) hi) h
    unfold share991 at lt ⊢
    rw [same i hi] at lt ⊢
    rw [min_eq_right (by omega)]
    unfold c
    split_ifs <;> omega
  have := enough.trans ((Nat.mul_le_mul_left c many).trans le)
  omega

theorem covered991 (A : Finset I) (R : I → Finset G) (U B T : Finset G)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (fail : ∀ x, x ∈ diffSet U T) :
    6 * Fintype.card G ≤ 6*(B.card*T.card) + ∑ i ∈ A, charge991 (R i) (U \ R i) T := by
  have atx (x : G) : 6 ≤ 6*(hit T B x).card +
      ∑ i ∈ A, share991 (hit T (R i) x).card (hit T (U \ R i) x).card := by
    by_cases b : 0 < (hit T B x).card
    · omega
    have pos := (positive966 T U x).mpr (fail x)
    refine Nat.le_add_left_of_le (votes991 A _ _ _ pos ?_ ?_)
    · refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun i => hit T (R i) x))
      intro y hy
      obtain ⟨my,h⟩ := mem_filter.mp hy
      rcases mem_union.mp (cover h) with e|e
      · exact (b (card_pos.mpr ⟨y,mem_filter.mpr ⟨my,e⟩⟩)).elim
      obtain ⟨i,hi,ri⟩ := mem_biUnion.mp e
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨my,ri⟩⟩
    intro i hi
    have eq : hit T (U \ R i) x = hit T U x \ hit T (R i) x := by
      ext y
      simp only [hit,mem_filter,mem_sdiff]
      tauto
    rw [eq,add_comm]
    apply card_sdiff_add_card_eq_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,sub i hi (mem_filter.mp hy).2⟩
  have le := sum_le_sum (s:=univ) (fun x _ => atx x)
  have mass : (∑ x, (hit T B x).card) = B.card*T.card := by
    simpa [mul_comm] using (anchor_count T B fun _ => 1).symm
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,mass,sum_comm] at le
  exact le
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def heavy992 (S O T : Finset G) := (cross S O T).filter fun x => 2 ≤ (hit T O x).card

lemma cost992 (S O T : Finset G) (ht : T.card = 4) (dis : Disjoint S O) :
    charge991 S O T + 3*(cross S O T).card + (heavy992 S O T).card ≤
      5*(diffSet S T).card + S.card*T.card := by
  have b (x : G) :
      share991 (hit T S x).card (hit T O x).card + 3*(if x ∈ cross S O T then 1 else 0) +
        (if x ∈ heavy992 S O T then 1 else 0) ≤
      5*(if x ∈ diffSet S T then 1 else 0)+(hit T S x).card := by
    have pos := positive966 T S x
    unfold share991
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (mem_filter.mp h).1
      have m := (positive966 T O x).mpr (in_diff.mpr (mem_filter.mp h).2)
      have sum : (hit T S x).card + (hit T O x).card ≤ 4 := by
        have sep : Disjoint (hit T S x) (hit T O x) :=
          disjoint_left.mpr fun _ a b => disjoint_left.mp dis (mem_filter.mp a).2 (mem_filter.mp b).2
        rw [← card_union_of_disjoint sep,← ht]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have := pos.mpr h'
      simp only [heavy992,mem_filter,h,true_and,if_true,h']
      split_ifs <;> omega
    simp only [heavy992,mem_filter,h,false_and,if_false,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter]; simp
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  simp only [sum_add_distrib,← mul_sum,count,mass] at le
  exact le

theorem profile992 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) :
    13 ≤ (privateShifts S O T).card ∧ 2 ≤ (cross S O T).card ∧
    (cross S O T).card ≤ 3 ∧ charge991 S O T ≤ 90 ∧
    ((diffSet S T).card = 16 ∨
      (diffSet S T).card=15 ∧ (cross S O T).card=2 ∧ heavy992 S O T = ∅) ∧
    ((cross S O T).card=3 → ∃ x ∈ cross S O T, (hit T O x).card ≤ 1) := by
  obtain ⟨x,hx⟩ := share
  have two := cross_ge_two dis (by omega : 3 ≤ T.card) lock x hx
  have le : (diffSet S T).card ≤ 16 := by
    refine le_trans card_image_le ?_
    rw [card_product,ht,hs]
  have eq := split964 S O T
  have b := cost992 S O T ht dis
  rw [ht,hs] at b
  refine ⟨by omega, two, by omega, by omega,?_,?_⟩
  · rw [← card_eq_zero]; omega
  intro h
  obtain ⟨y,hy,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (heavy992 S O T).card < (cross S O T).card by omega)
  exact ⟨y,hy,by by_contra! p; exact n (mem_filter.mpr ⟨hy,p⟩)⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def dirt993 (S O T : Finset G) := (S ×ˢ T).filter fun z => z.1-z.2 ∈ cross S O T

omit [Fintype G] in
lemma dirt_count993 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (room : 13 ≤ (privateShifts S O T).card) : (dirt993 S O T).card ≤ 3 := by
  let P := dirt993 S O T
  have up : (privateShifts S O T).card ≤ ((S ×ˢ T) \ P).card := by
    refine le_trans (card_le_card (t:=((S ×ˢ T) \ P).image (fun z => z.1-z.2)) ?_) card_image_le
    intro x hx
    obtain ⟨m,free⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,rfl⟩
    intro hc
    exact free (in_diff.mpr (mem_filter.mp (mem_filter.mp hc).2).2)
  have count : ((S ×ˢ T) \ P).card + P.card = 16 := by
    rw [card_sdiff_add_card_eq_card (show P ⊆ S ×ˢ T from filter_subset _ _),card_product,ht,hs]
  change P.card ≤ 3
  omega

lemma clean993 (S O T : Finset G) :
    T = clean962 S O T ∪ (dirt993 S O T).image Prod.snd := by
  ext t
  rw [mem_union]
  constructor
  · intro ht
    by_cases h : ∀ s ∈ S, s-t ∉ cross S O T
    · exact .inl (mem_filter.mpr ⟨ht,h⟩)
    push Not at h
    obtain ⟨s,hs,m⟩ := h
    exact .inr (mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,m⟩,rfl⟩)
  rintro (m|m)
  · exact (mem_filter.mp m).1
  obtain ⟨p,hp,rfl⟩ := mem_image.mp m
  exact (mem_product.mp (mem_filter.mp hp).1).2

lemma narrow993 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) :
    ∃ t ∈ clean962 S O T, shift T t = shifts S O T ∧
      (∀ a ∈ clean962 S O T, shift T a = shift T t) ∧
      ((clean962 S O T).card ≤ 1 →
        Set.InjOn Prod.snd (dirt993 S O T : Set (G × G))) := by
  obtain ⟨priv,_,busy,_,_⟩ := profile992 S O T ht hs dis lock exp share
  have n := dirt_count993 S O T ht hs priv
  have le := card_union_le (clean962 S O T) ((dirt993 S O T).image Prod.snd)
  rw [← clean993] at le
  have i : ((dirt993 S O T).image Prod.snd).card ≤ (dirt993 S O T).card := card_image_le
  obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (clean962 S O T).card by omega)
  have eq (a : G) (ha : a ∈ clean962 S O T) : shift T a = shifts S O T := by
    obtain ⟨m,c⟩ := mem_filter.mp ha
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact clean_shifts m c u hu
    rw [shift_size,ht]
    by_contra! h
    have ub : (diffSet S T).card ≤ 16 := by
      refine le_trans card_image_le ?_
      rw [card_product,ht,hs]
    exact share.ne_empty (isolate990 S O T lock ht.ge busy _ m c priv ub h)
  exact ⟨t,mt,eq _ mt,fun a ma => (eq a ma).trans (eq t mt).symm,
    fun h => card_image_iff.mp (by omega)⟩

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma repeat994 (S T : Finset G)
    (ht : T.card=4) (hs : S.card=4)
    (move : ∀ a ∈ T, ∀ b ∈ T, ∃ d : G, d ≠ 0 ∧ a+d ∈ T ∧ b+d ∈ T) :
    (diffSet S T).card ≠ 15 := by
  intro size
  obtain ⟨x,hx,only⟩ := double976 S T (by rw [ht,hs,size])
  have two : 1 < (S.filter fun s => s-x ∈ T).card := by
    rw [card_filter]
    change 1 < reps976 S T x
    rw [only x hx,if_pos rfl];decide
  obtain ⟨s,ms,y,my,ne⟩ := one_lt_card.mp two
  obtain ⟨a,u⟩ := mem_filter.mp ms
  obtain ⟨b,v⟩ := mem_filter.mp my
  obtain ⟨d,nd,sd,yd⟩ := move _ u _ v
  have more : 1 < reps976 S T (x-d) := by
    unfold reps976
    rw [← card_filter]
    refine one_lt_card.mpr ⟨s,mem_filter.mpr ⟨a,?_⟩,y,mem_filter.mpr ⟨b,?_⟩,ne⟩
    · rwa [show s-(x-d)=s-x+d by abel]
    · rwa [show y-(x-d)=y-x+d by abel]
  have z := only _ ((positive976 _ _ _).mp (by omega : 0 < reps976 S T (x-d)))
  rw [if_neg (show x-d ≠ x from fun h => nd (sub_right_inj.mp (h.trans (sub_zero x).symm)))] at z
  omega

omit [Fintype G] in
lemma missing994 (S O T : Finset G) (a : G) (ha : a ∈ T) (d : G)
    (hd : d ∈ shift T a \ shifts S O T) :
    ∃ s ∈ S, (s,a) ∈ dirt993 S O T ∧ d+a ∈ hit T O (s-a) := by
  obtain ⟨m,h⟩ := mem_sdiff.mp hd
  rw [shift_mem] at m
  have p : ∃ s ∈ S, s+d ∈ O := by
    by_contra! no
    exact h (mem_filter.mpr ⟨in_diff.mpr ⟨a,ha,m⟩,no⟩)
  obtain ⟨s,ms,ho⟩ := p
  refine ⟨s,ms,mem_filter.mpr ⟨mem_product.mpr ⟨ms,ha⟩,?_⟩,mem_filter.mpr ⟨m,?_⟩⟩
  · exact mem_filter.mpr ⟨in_diff.mpr ⟨a,ha,by simpa using ms⟩,d+a,m,
      by rw [show s-a+(d+a)=s+d by abel]; exact ho⟩
  · rw [show d+a+(s-a)=s+d by abel]
    exact ho

omit [Fintype G] in
lemma one994 (S O T : Finset G) (a : G) (ha : a ∈ T)
    (inj : Set.InjOn Prod.snd (dirt993 S O T : Set (G × G)))
    (bound : ∀ s ∈ S, (s,a) ∈ dirt993 S O T → (hit T O (s-a)).card ≤ 1) :
    (shift T a \ shifts S O T).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨s,ms,p,h⟩ := missing994 _ _ _ _ ha _ hx
  obtain ⟨r,_,q,l⟩ := missing994 _ _ _ _ ha _ hy
  have eq : (s,a)=(r,a) := inj p q rfl
  have := (Prod.mk.inj eq).1
  subst r
  exact add_right_cancel (card_le_one.mp (bound _ ms p) _ h _ l)

theorem noNear994 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) : (diffSet S T).card = 16 := by
  obtain ⟨_,_,_,_,full,_⟩ := profile992 S O T ht hs dis lock exp share
  rcases full with yes|⟨size,_,empty⟩
  · exact yes
  obtain ⟨t,mt,eq,all,inj⟩ := narrow993 S O T ht hs dis lock exp share
  exfalso
  refine repeat994 _ _ ht hs ?_ size
  intro a ma b mb
  by_cases h : 1 < (clean962 S O T).card
  · obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp h
    have move (y : G) (my : y ∈ T) : y+(u-v) ∈ T := by
      have z : y-v ∈ shift T v := mem_image_of_mem _ my
      rw [all _ hv,← all _ hu,shift_mem] at z
      rwa [show y+(u-v)=y-v+u by abel]
    exact ⟨u-v,sub_ne_zero.mpr ne,move _ ma,move _ mb⟩
  have low (w : G) (mw : w ∈ T) : 3 ≤ (shift T w ∩ shifts S O T).card := by
    have q := one994 S O T w mw (inj (by omega)) (by
      intro s _ p
      by_contra! high
      have m : s-w ∈ heavy992 S O T := mem_filter.mpr ⟨(mem_filter.mp p).2,high⟩
      simp [empty] at m)
    have z := card_sdiff_add_card_inter (shift T w) (shifts S O T)
    rw [shift_size,ht] at z
    omega
  let A := shift T a ∩ shifts S O T
  let B := shift T b ∩ shifts S O T
  have za : 3 ≤ A.card := low _ ma
  have zb : 3 ≤ B.card := low _ mb
  have q := card_union_add_card_inter A B
  have u : (A ∪ B).card ≤ 4 := by
    rw [← ht,← shift_size T t,eq]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  obtain ⟨d,hd,nd⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (A ∩ B).card by rw [card_singleton];omega)
  obtain ⟨xa,xb⟩ := mem_inter.mp hd
  exact ⟨d,by simpa using nd,by rw [add_comm];exact (shift_mem _ _ _).mp (mem_inter.mp xa).1,
    by rw [add_comm];exact (shift_mem _ _ _).mp (mem_inter.mp xb).1⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma step995 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) (sm : (fixes T).card ≤ 1) :
    ∃ a ∈ shifts S O T, a ≠ 0 ∧ ∃ y ∈ T, y-a ∉ T ∧ ∀ z ∈ T, z-a ∉ T → z=y := by
  obtain ⟨_,_,busy,_,_,one⟩ := profile992 S O T ht hs dis lock exp share
  obtain ⟨t,mt,eq,_,inj⟩ := narrow993 S O T ht hs dis lock exp share
  have full := noNear994 S O T ht hs dis lock exp share
  have l := (limited962 S O T (by rw [← eq,shift_size]) t mt).trans sm
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  have d : (dirt993 S O T).card ≤ (cross S O T).card :=
    card_le_card_of_injOn (fun p => p.1-p.2) (fun _ m => (mem_filter.mp m).2)
      (fun _ m _ n h => k (mem_filter.mp m).1 (mem_filter.mp n).1 h)
  have size := card_union_le (clean962 S O T) ((dirt993 S O T).image Prod.snd)
  rw [← clean993] at size
  have ii : ((dirt993 S O T).image Prod.snd).card ≤ (dirt993 S O T).card := card_image_le
  obtain ⟨x,hx,low⟩ := one (by omega)
  obtain ⟨u,hu,mu⟩ := in_diff.mp (mem_filter.mp hx).1
  have dirty : (x+u,u) ∈ dirt993 S O T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mu,hu⟩,by simpa using hx⟩
  have b := one994 S O T u hu (inj l) (by
    intro s _ h
    have e : (s,u)=(x+u,u) := inj l h dirty rfl
    rwa [(Prod.mk.inj e).1,add_sub_cancel_right])
  have ne : u ≠ t := by
    rintro rfl
    exact (mem_filter.mp mt).2 _ mu (by simpa using hx)
  let a := u-t
  have nz : a ≠ 0 := sub_ne_zero.mpr ne
  have bad (z : G) (mz : z ∈ T) (h : z-a ∉ T) :
      z-u ∈ shift T u \ shifts S O T := by
    rw [← eq,mem_sdiff,shift_mem,shift_mem,sub_add_cancel,show z-u+t=z-a by unfold a;abel]
    exact ⟨mz,h⟩
  have ex : ∃ y ∈ T, y-a ∉ T := by
    by_contra! no
    have sub : T ⊆ shift T (-a) := fun z mz => (shift_mem _ _ _).mpr (by
      rw [← sub_eq_add_neg]; exact no z mz)
    have h : -a ∈ fixes T := mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le sub
      (by rw [shift_size])).symm⟩
    have e := card_le_one.mp sm _ h 0 ((fixed959 T 0).mpr (by simp))
    exact nz (neg_eq_zero.mp e)
  obtain ⟨y,my,out⟩ := ex
  exact ⟨a,by rw [← eq];exact mem_image_of_mem _ hu,nz,y,my,out,fun z mz hz =>
    sub_left_inj.mp (card_le_one.mp b _ (bad z mz hz) _ (bad y my out))⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma edge996 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (a : G) (ha : a ∈ shifts S O T) (nz : a ≠ 0)
    (y : G) (my : y ∈ T) (only : ∀ z ∈ T, z-a ∉ T → z=y) : y+a ∈ T := by
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  obtain ⟨s,ms,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (cross S O T).card < (shift S y).card by rw [shift_size,hs];omega)
  rw [shift_mem] at ms
  have p : s ∈ privateShifts S O T :=
    mem_sdiff.mpr ⟨in_diff.mpr ⟨y,my,ms⟩,fun h => n
      (mem_filter.mpr ⟨in_diff.mpr ⟨y,my,ms⟩,in_diff.mp h⟩)⟩
  obtain ⟨v,mv,r⟩ := in_diff.mp (private_minus_shifts lock
    (in_diff.mpr ⟨a,ha,by rw [sub_add_cancel]; exact p⟩ : s-a ∈ diffSet _ _))
  by_contra out
  have eq := only v mv (by
    intro w
    have e : (s-a+v,v-a)=(s+y,y) := k (mem_product.mpr ⟨r,w⟩) (mem_product.mpr ⟨ms,my⟩)
      (show s-a+v-(v-a)=s+y-y by abel)
    exact out (by rw [← sub_eq_iff_eq_add.mp (Prod.mk.inj e).2];exact mv))
  subst v
  obtain ⟨t,mt,u⟩ := in_diff.mp (mem_filter.mp ha).1
  have e : (s-a+y,t)=(s+y,a+t) := k (mem_product.mpr ⟨r,mt⟩) (mem_product.mpr ⟨ms,u⟩)
    (show s-a+y-t=s+y-(a+t) by abel)
  exact nz (add_right_cancel (((Prod.mk.inj e).2).symm.trans (zero_add t).symm))

lemma line996 (T : Finset G) (ht : T.card=4) (a y : G) (nz : a ≠ 0)
    (my : y ∈ T) (out : y-a ∉ T) (b : y+a ∈ T)
    (only : ∀ z ∈ T, z-a ∉ T → z=y) :
    T = {y,y+a,y+a+a,y+a+a+a} := by
  have ne : y+a ≠ y := by simpa using nz
  have two : y+a+a ≠ y := fun e => out (by rw [← eq_sub_iff_add_eq.mpr e]; exact b)
  let R := (T.erase y).erase (y+a)
  have size : R.card=2 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,b⟩),card_erase_of_mem my,ht]
  have prev (z) (m : z ∈ R) : z-a ∈ T.erase y := by
    obtain ⟨n,h⟩ := mem_erase.mp m
    obtain ⟨q,v⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨fun e => n (sub_eq_iff_eq_add.mp e),by_contra fun p => q (only z v p)⟩
  have c : y+a+a ∈ R := by
    by_contra no
    have v := torsion974 R (-a) (by
      intro z m
      rw [← sub_eq_add_neg]
      exact mem_erase.mpr ⟨fun e => no (by rw [← sub_eq_iff_eq_add.mp e];exact m),prev z m⟩)
    rw [size,two_smul,← neg_add,neg_eq_zero] at v
    exact two (by rw [add_assoc,v,add_zero])
  obtain ⟨z,m,w⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y+a+a} : Finset G).card < R.card by rw [size,card_singleton];decide)
  rw [mem_singleton] at w
  have eq : R = {y+a+a,z} := (eq_of_subset_of_card_le
    (insert_subset c (singleton_subset_iff.mpr m)) (by simp [size,Ne.symm w])).symm
  have p : z-a ∈ R := mem_erase.mpr ⟨fun e => w (sub_eq_iff_eq_add.mp e),prev z m⟩
  rw [eq,mem_insert,mem_singleton] at p
  have e := sub_eq_iff_eq_add.mp (p.resolve_right (by simpa using nz))
  rw [e] at eq
  rw [← eq,show insert (y+a) R=T.erase y from insert_erase (mem_erase.mpr ⟨ne,b⟩),insert_erase my]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def form997 (T : Finset G) : Prop :=
  (∃ y a : G, T = {y,y+a,y+a+a,y+a+a+a}) ∨
  (∃ y a h : G, h+h=0 ∧ T = {y,y+h,y+a,y+a+h})

lemma pair997 (T : Finset G) (ht : T.card=4) (two : (fixes T).card = 2) :
    ∃ y a h : G, h+h=0 ∧ T = {y,y+h,y+a,y+a+h} := by
  obtain ⟨h,mh,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (fixes T).card by rw [two,card_singleton];decide)
  rw [mem_singleton] at nz
  have hh := torsion974 (fixes T) h (by
    intro x hx
    rw [fixed959] at hx ⊢
    intro z
    rw [← add_assoc,(fixed959 T h).mp mh,hx])
  rw [two,two_smul] at hh
  obtain ⟨y,my⟩ := card_pos.mp (by omega : 0 < T.card)
  have f := (fixed959 T h).mp mh
  have yn : y ≠ y+h := Ne.symm (by simpa using nz)
  obtain ⟨x,mx,e⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,y+h} : Finset G).card < T.card by simp [yn,ht])
  simp only [mem_insert,mem_singleton,not_or] at e
  have g : y ≠ x+h := by
    intro eq
    exact e.2 (by rw [eq,add_assoc,hh,add_zero])
  have d : y+h ≠ x+h := fun eq => e.1 (add_right_cancel eq).symm
  have j : x ≠ x+h := Ne.symm (by simpa using nz)
  refine ⟨y,x-y,h,hh,?_⟩
  rw [add_sub_cancel]
  exact (eq_of_subset_of_card_le (by
    simp [my,mx,(f x).mpr mx,(f y).mpr my,insert_subset_iff])
    (by simp [ht,yn,g,d,j,Ne.symm e.1,Ne.symm e.2])).symm

theorem form_of_cost997 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) : form997 T := by
  obtain ⟨_,_,busy,_⟩ := profile992 S O T ht hs dis lock exp share
  by_cases sm : (fixes T).card ≤ 1
  · obtain ⟨a,ma,nz,y,my,out,only⟩ := step995 S O T ht hs dis lock exp share sm
    have b := edge996 S O T ht hs (noNear994 S O T ht hs dis lock exp share)
      lock busy a ma nz y my only
    exact .inl ⟨y,a,line996 T ht a y nz my out b only⟩
  have l := (shared962 S O T share).trans busy
  have z := dvd959 T
  rw [ht] at z
  exact .inr (pair997 T ht (by
    by_contra no
    rw [show (fixes T).card=3 by omega] at z
    exact absurd z (by decide)))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def ends998 (S : Finset G) (d h : G) := S.filter fun s => s+d ∉ S ∧ s+d+h ∉ S

lemma twin998 (S T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (s : G) (ms : s ∈ S)
    (v : G) (mv : v ∈ T) (w : G) (mw : w ∈ T) (ne : w ≠ v) :
    s-v+w ∉ S := by
  intro m
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  have e : (s-v+w,w)=(s,v) := k (mem_product.mpr ⟨m,mw⟩) (mem_product.mpr ⟨ms,mv⟩)
    (show s-v+w-w=s-v by abel)
  exact ne (Prod.mk.inj e).2

lemma ends_bound998 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (t : G) (eq : shift T t = shifts S O T)
    (d h b u v : G) (mu : u ∈ T) (mv : v ∈ T) (ne : u ≠ v)
    (fu : t-u-b ∈ T) (fv : t-v-b ∈ T)
    (out : ∀ s ∈ ends998 S d h, s+b ∉ diffSet S T) :
    (ends998 S d h).card ≤ 1 := by
  let W : Finset G := {u,v}
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  have sub : ends998 S d h ×ˢ W ⊆ S ×ˢ T :=
    product_subset_product (filter_subset _ _) (by simp [W,insert_subset_iff,mu,mv])
  have z : (ends998 S d h ×ˢ W).card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun p => p.1-p.2) ?_ (fun _ m _ n e => k (sub m) (sub n) e)
    rintro ⟨s,w⟩ m
    obtain ⟨ms,mw⟩ := mem_product.mp m
    have inX : s-w ∈ diffSet S T := mem_image_of_mem (fun p : G × G => p.1-p.2) (sub m)
    refine mem_filter.mpr ⟨inX,?_⟩
    change ∃ x ∈ T, s-w+x ∈ O
    rw [← in_diff]
    by_contra no
    apply out s ms
    apply private_minus_shifts lock
    refine in_diff.mpr ⟨-w-b,?_,?_⟩
    · rw [← eq,shift_mem,show -w-b+t=t-w-b by abel]
      simp only [W,mem_insert,mem_singleton] at mw
      rcases mw with rfl|rfl <;> assumption
    · rw [show s+b+(-w-b)=s-w by abel]
      exact mem_sdiff.mpr ⟨inX,no⟩
  rw [card_product,show W.card=2 by simp [W,ne]] at z
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma edge999 (S T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (d h a y : G) (my : y ∈ T)
    (edge : ∀ v ∈ T, (v+a ∈ T ∧ v+a ≠ y) ∨ v+a=y+d ∨ v+a=y+d+h) :
    ∀ s ∈ ends998 S d h, s+(a-y) ∉ diffSet S T := by
  intro s ms hit
  obtain ⟨v,mv,r⟩ := in_diff.mp hit
  obtain ⟨m,e,f⟩ := mem_filter.mp ms
  rw [show s+(a-y)+v=s-y+(v+a) by abel] at r
  rcases edge v mv with ⟨l,ne⟩|l|l
  · exact twin998 S T ht hs full s m y my _ l ne r
  · exact e (by rw [l,show s-y+(y+d)=s+d by abel] at r;exact r)
  · exact f (by rw [l,show s-y+(y+d+h)=s+d+h by abel] at r;exact r)

omit [AddCommGroup G] in
lemma distinct999 (y a b c : G) (size : ({y,a,b,c} : Finset G).card=4) :
    a ≠ y ∧ b ≠ y ∧ c ≠ y := by
  have up : ({a,b,c} : Finset G).card ≤ 3 := by
    have := card_insert_le a ({b,c} : Finset G)
    have := card_insert_le b ({c} : Finset G)
    rw [card_singleton] at this
    omega
  have out : y ∉ ({a,b,c} : Finset G) := fun h => by rw [insert_eq_of_mem h] at size;omega
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨Ne.symm out.1,Ne.symm out.2.1,Ne.symm out.2.2⟩

lemma forward999 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (t : G) (eq : shift T t = shifts S O T)
    (y a : G) (line : T = {y,y+a,y+a+a,y+a+a+a}) (top : t=y+a+a ∨ t=y+a+a+a) :
    (ends998 S (4 • a) 0).card ≤ 1 := by
  obtain ⟨n,m,k⟩ := distinct999 y (y+a) (y+a+a) (y+a+a+a) (by rwa [← line])
  refine ends_bound998 S O T ht hs full lock busy t eq _ _ (a-y) y (y+a)
    (by simp [line]) (by simp [line]) (Ne.symm n) ?_ ?_ ?_
  · rcases top with rfl|rfl
    · rw [show y+a+a-y-(a-y)=y+a by abel];simp [line]
    · rw [show y+a+a+a-y-(a-y)=y+a+a by abel];simp [line]
  · rcases top with rfl|rfl
    · rw [show y+a+a-(y+a)-(a-y)=y by abel];simp [line]
    · rw [show y+a+a+a-(y+a)-(a-y)=y+a by abel];simp [line]
  apply edge999 S T ht hs full _ _ _ _ (by simp [line])
  intro v mv
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with rfl|rfl|rfl|rfl
  · exact .inl ⟨by simp [line],n⟩
  · exact .inl ⟨by simp [line],m⟩
  · exact .inl ⟨by simp [line],k⟩
  · exact .inr (.inl (by abel))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma double1000 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (t : G) (eq : shift T t = shifts S O T)
    (y a h : G) (hh : h+h=0) (line : T = {y,y+h,y+a,y+a+h}) (top : t=y+a ∨ t=y+a+h) :
    (ends998 S (2 • a) h).card ≤ 1 := by
  obtain ⟨n,m,k⟩ := distinct999 y (y+h) (y+a) (y+a+h) (by rwa [← line])
  refine ends_bound998 S O T ht hs full lock busy t eq _ _ (a-y) y (y+h)
    (by simp [line]) (by simp [line]) (Ne.symm n) ?_ ?_ ?_
  · rcases top with rfl|rfl
    · rw [show y+a-y-(a-y)=y by abel];simp [line]
    · rw [show y+a+h-y-(a-y)=y+h by abel];simp [line]
  · rcases top with rfl|rfl
    · rw [show y+a-(y+h)-(a-y)=y+h-(h+h) by abel,hh,sub_zero];simp [line]
    · rw [show y+a+h-(y+h)-(a-y)=y by abel];simp [line]
  apply edge999 S T ht hs full _ _ _ _ (by simp [line])
  intro v mv
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with rfl|rfl|rfl|rfl
  · exact .inl ⟨by simp [line],m⟩
  · rw [show y+h+a=y+a+h by abel]; exact .inl ⟨by simp [line],k⟩
  · exact .inr (.inl (by abel))
  · exact .inr (.inr (by abel))

lemma turn1000 (S : Finset G) (d h : G) (hh : h+h=0)
    (sep : ∀ x ∈ S, x+h ∈ S → h=0) :
    (ends998 S d h).card ≤ (ends998 S (-d) h).card := by
  let A := S \ ends998 S (-d) h
  let f := fun x => if x-d ∈ S then x-d else x-d+h
  have move (x) (hx : x ∈ A) : f x ∈ S ∧ (f x+d=x ∨ f x+d+h=x) := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    dsimp [f]
    split
    · exact ⟨by assumption,.inl (sub_add_cancel _ _)⟩
    next w =>
      refine ⟨?_,.inr (by rw [show x-d+h+d+h=x+(h+h) by abel,hh,add_zero])⟩
      by_contra no
      exact n (mem_filter.mpr ⟨m,by simpa only [← sub_eq_add_neg] using And.intro w no⟩)
  have le : A.card ≤ (S \ ends998 S d h).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      obtain ⟨m,p⟩ := move x hx
      have n := (mem_sdiff.mp hx).1
      refine mem_sdiff.mpr ⟨m,fun b => ?_⟩
      obtain ⟨_,q,r⟩ := mem_filter.mp b
      rcases p with e|e
      · exact q (e.symm ▸ n)
      · exact r (e.symm ▸ n)
    · intro x hx y hy e
      have p := (move _ hx).2
      have q := (move _ hy).2
      rw [e] at p
      have b : f y+d ∈ S → f y+d+h ∈ S → f y+d+h=f y+d := fun m n => by
        rw [sep _ m n,add_zero]
      have l := (mem_sdiff.mp hx).1
      have r := (mem_sdiff.mp hy).1
      rcases p with p|p <;> rcases q with q|q
      · exact p.symm.trans q
      · exact p.symm.trans ((b (by rwa [p]) (by rwa [q])).symm.trans q)
      · exact p.symm.trans ((b (by rwa [q]) (by rwa [p])).trans q)
      · exact p.symm.trans q
  have p := card_sdiff_add_card_eq_card (show ends998 S d h ⊆ S from filter_subset _ _)
  have q : A.card + (ends998 S (-d) h).card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def track1001 (T : Finset G) (y a h : G) (k : ℕ) : Prop :=
  (k=4 ∧ h=0 ∧ T={y,y+a,y+a+a,y+a+a+a}) ∨
  (k=2 ∧ h+h=0 ∧ T={y,y+h,y+a,y+a+h})

omit [Fintype G] in
lemma track_of_form1001 (T : Finset G) (f : form997 T) :
    ∃ y a h k, track1001 T y a h k := by
  rcases f with ⟨y,a,e⟩|⟨y,a,h,q,e⟩
  · exact ⟨y,a,0,4,.inl ⟨rfl,rfl,e⟩⟩
  · exact ⟨y,a,h,2,.inr ⟨rfl,q,e⟩⟩

omit [Fintype G] in
lemma apart1001 (S T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (y a h : G) (k : ℕ) (tr : track1001 T y a h k) :
    ∀ x ∈ S, x+h ∈ S → h=0 := by
  intro x mx p
  rcases tr with ⟨_,q,_⟩|⟨_,_,line⟩
  · exact q
  by_contra ne
  exact twin998 S T ht hs full x mx y (by simp [line]) (y+h) (by simp [line])
    (by simpa using ne) (by rwa [show x-y+(y+h)=x+h by abel])

theorem atMost1001 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) (y a h : G) (k : ℕ) (tr : track1001 T y a h k) :
    (ends998 S (k • a) h).card ≤ 1 := by
  obtain ⟨_,_,busy,_⟩ := profile992 S O T ht hs dis lock exp share
  obtain ⟨t,mt,eq,_⟩ := narrow993 S O T ht hs dis lock exp share
  have full := noNear994 S O T ht hs dis lock exp share
  have m := (mem_filter.mp mt).1
  have sep := apart1001 S T ht hs full y a h k tr
  rcases tr with ⟨rfl,rfl,line⟩|⟨rfl,hh,line⟩
  · by_cases top : t=y+a+a ∨ t=y+a+a+a
    · exact forward999 S O T ht hs full lock busy t eq y a line top
    apply (turn1000 S _ 0 (by simp) sep).trans
    rw [← smul_neg]
    apply forward999 S O T ht hs full lock busy t eq (y+a+a+a) (-a)
    · simp only [← sub_eq_add_neg,add_sub_cancel_right,line]
      ext x
      simp only [mem_insert,mem_singleton,or_comm,or_assoc]
    · simp only [← sub_eq_add_neg,add_sub_cancel_right]
      simp only [line,mem_insert,mem_singleton] at m
      rcases m with e|e|q
      · exact .inr e
      · exact .inl e
      · exact (top q).elim
  · by_cases top : t=y+a ∨ t=y+a+h
    · exact double1000 S O T ht hs full lock busy t eq y a h hh line top
    apply (turn1000 S _ h hh sep).trans
    rw [← smul_neg]
    apply double1000 S O T ht hs full lock busy t eq (y+a) (-a) h hh
    · simp only [← sub_eq_add_neg,add_sub_cancel_right,line]
      ext x
      simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
    · simp only [← sub_eq_add_neg,add_sub_cancel_right]
      simp only [line,mem_insert,mem_singleton] at m
      rcases m with e|e|q
      · exact .inl e
      · exact .inr e
      · exact (top q).elim
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma tail1002 (T : Finset G) (y a h : G) (k : ℕ) (tr : track1001 T y a h k) :
    (∀ v ∈ T, v+h ∈ T) ∧ (∀ v ∈ T, v-a ∈ T ∨ v-a+k • a ∈ T) := by
  rcases tr with ⟨rfl,rfl,line⟩|⟨rfl,hh,line⟩
  · refine ⟨by simp,?_⟩
    intro v mv
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with rfl|rfl|rfl|rfl
    · exact .inr (by rw [show v-a+4 • a=v+a+a+a by abel];simp [line])
    all_goals left;rw [add_sub_cancel_right];simp [line]
  · constructor
    · intro v mv
      simp only [line,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl <;> simp [line,add_assoc,hh]
    intro v mv
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with rfl|rfl|rfl|rfl
    · exact .inr (by rw [show v-a+2 • a=v+a by abel];simp [line])
    · exact .inr (by rw [show y+h-a+2 • a=y+a+h by abel];simp [line])
    · exact .inl (by rw [add_sub_cancel_right];simp [line])
    · exact .inl (by rw [show y+a+h-a=y+h by abel];simp [line])

lemma closed1002 (U T : Finset G) (y a h : G) (k : ℕ) (tr : track1001 T y a h k)
    (cycle : ∀ s ∈ U, s+k • a ∈ U ∨ s+k • a+h ∈ U) :
    ∀ x ∈ diffSet U T, ∀ v ∈ T, ∀ w ∈ T, x+(v-w) ∈ diffSet U T := by
  let X := diffSet U T
  obtain ⟨per,tail⟩ := tail1002 T y a h k tr
  have move (d : G) (p : ∀ x ∈ X, x+d ∈ X) (x : G) : x+d ∈ X ↔ x ∈ X := by
    have e : X = shift X d := eq_of_subset_of_card_le
      (fun z hz => (shift_mem _ _ _).mpr (p z hz)) (by rw [shift_size])
    exact (fixed959 X d).mp (mem_filter.mpr ⟨mem_univ _,e.symm⟩) x
  have ph := move (-h) (by
    intro x hx
    obtain ⟨v,mv,s⟩ := in_diff.mp hx
    exact in_diff.mpr ⟨v+h,per v mv,by rwa [show x+ -h+(v+h)=x+v by abel]⟩)
  have pa := move a (by
    intro x hx
    obtain ⟨v,mv,s⟩ := in_diff.mp hx
    rcases tail v mv with q|q
    · exact in_diff.mpr ⟨v-a,q,by rwa [show x+a+(v-a)=x+v by abel]⟩
    rcases cycle _ s with e|e
    · exact in_diff.mpr ⟨_,q,by rwa [show x+a+(v-a+k • a)=x+v+k • a by abel]⟩
    exact in_diff.mpr ⟨_,per _ q,by rwa [show x+a+(v-a+k • a+h)=x+v+k • a+h by abel]⟩)
  have all (v) (mv : v ∈ T) (x : G) : x+(v-y) ∈ X ↔ x ∈ X := by
    have p (z) : z+h ∈ X ↔ z ∈ X := by simpa using (ph (z+h)).symm
    rw [show x+(v-y)=x-y+v by abel]
    rcases tr with ⟨_,_,line⟩|⟨_,_,line⟩ <;> simp only [line,mem_insert,mem_singleton] at mv <;>
      rcases mv with rfl|rfl|rfl|rfl <;> simp only [← add_assoc,sub_add_cancel,pa,p]
  intro x hx v mv w mw
  apply (all w mw _).mp
  rw [show x+(v-w)+(w-y)=x+(v-y) by abel]
  exact (all v mv x).mpr hx
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

open scoped Classical in
noncomputable def rank1003 (S : Finset (Fin n)) :=
  if rigid975 S 16 then 0 else if rigid975 S 12 then 1 else if rigid975 S 15 then 2 else 3

lemma cross1003 {G : Type*} [AddCommGroup G] [DecidableEq G] {S O T : Finset G} {x : G} :
    x ∈ cross S O T ↔ x ∈ diffSet S T ∧ ∃ t ∈ T, x+t ∈ O := mem_filter

lemma ban1003 (S O T : Finset (Fin n)) (ht : T.card=4)
    (full : (diffSet S T).card = 16) (busy : (cross S O T).card ≤ 3)
    (share : (cross S O T).Nonempty) (ord : rank1003 S ≤ rank1003 T) :
    ¬rigid975 T 16 := by
  intro t
  have r : rigid975 S 16 := by
    unfold rank1003 at ord
    rw [if_pos t] at ord
    split_ifs at ord <;> first | assumption | omega
  obtain ⟨x,hx⟩ := share
  obtain ⟨m,u,mu,p⟩ := cross1003.mp hx
  have l : T.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun v => x+u-v) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro v mv
    refine cross1003.mpr ⟨filled975 (diff975 r t) full m ?_,v,mv,by simpa using p⟩
    rw [show x+u-v-x=u-v by abel]
    exact t _ mu _ mv
  omega

lemma lift1003 (T : Finset (Fin n)) (y a h : Fin n) (k : ℕ) (tr : track1001 T y a h k)
    (t : rigid975 T 12) (e : 16 • (k • a) = 0) : rigid975 T 16 := by
  have q : 12 • a = 0 := by
    have m : y+a ∈ T ∧ y ∈ T := by
      rcases tr with ⟨_,_,l⟩|⟨_,_,l⟩ <;> simp [l]
    simpa using t _ m.1 _ m.2
  have v : 64 • a = 0 := by
    rw [← mul_smul] at e
    rcases tr with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact e
    change 32 • a = 0 at e
    rw [show 64=2*32 by decide,mul_smul,e,smul_zero]
  have z : 16 • a = 0 := by
    rw [show 64=16+4*12 by decide,add_smul,mul_smul,q,smul_zero,add_zero] at v
    exact v
  have w : 16 • h = 0 := by
    have hh : h+h=0 := by
      rcases tr with ⟨_,rfl,_⟩|⟨_,u,_⟩
      · simp
      · exact u
    rw [show 16=8*2 by decide,mul_smul,two_smul,hh,smul_zero]
  have same (x) (mx : x ∈ T) : 16 • x = 16 • y := by
    rcases tr with ⟨_,_,l⟩|⟨_,_,l⟩ <;> simp only [l,mem_insert,mem_singleton] at mx <;>
      rcases mx with rfl|rfl|rfl|rfl <;> simp only [smul_add,z,w,add_zero]
  intro x mx u mu
  rw [smul_sub,same x mx,same u mu,sub_self]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem loose1004 (S O T : Finset (Fin n)) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) (ord : rank1003 S ≤ rank1003 T)
    (y a h : Fin n) (k : ℕ) (tr : track1001 T y a h k) :
    ∀ U ⊆ S, U.Nonempty → (ends998 U (k • a) h).Nonempty := by
  intro U sub ne
  by_contra no
  have cycle (s) (m : s ∈ U) : s+k • a ∈ U ∨ s+k • a+h ∈ U := by
    by_contra! p
    exact no ⟨s,mem_filter.mpr ⟨m,p⟩⟩
  have full := noNear994 S O T ht hs dis lock exp share
  obtain ⟨_,_,busy,_⟩ := profile992 S O T ht hs dis lock exp share
  have ban := ban1003 S O T ht full busy share ord
  have z : (diffSet U T).card = U.card * 4 := by
    have inj := card_image_iff.mp
      (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
    rw [← ht,← card_product]
    have q : U ×ˢ T ⊆ S ×ˢ T := product_subset_product sub (Finset.Subset.refl _)
    apply card_image_of_injOn
    intro x hx b hb e
    exact inj (q hx) (q hb) e
  have t : rigid975 T (U.card * 4) := by
    rw [← z]
    intro x mx v mv
    exact torsion974 _ _ (fun r mr => closed1002 U T y a h k tr cycle r mr x mx v mv)
  have size := card_le_card sub
  have pos := card_pos.mpr ne
  have three : U.card = 3 := by
    by_contra e
    apply ban
    intro x mx v mv
    have p := t x mx v mv
    rcases (by omega : U.card=1 ∨ U.card=2 ∨ U.card=4) with r|r|r
    · change 16 • (x-v)=0
      rw [show 16=4*(U.card*4) by omega,mul_smul,p,smul_zero]
    · rw [show 16=2*(U.card*4) by omega,mul_smul,p,smul_zero]
    · rwa [show 16=U.card*4 by omega]
  rw [three] at t
  change rigid975 T 12 at t
  have r : rigid975 S 16 ∨ rigid975 S 12 := by
    unfold rank1003 at ord
    rw [if_neg ban,if_pos t] at ord
    split_ifs at ord <;> first | exact .inl (by assumption) | exact .inr (by assumption) | omega
  obtain ⟨s,ms⟩ := ne
  rcases r with r|r
  · apply ban
    apply lift1003 T y a h k tr t
    rcases cycle s ms with p|p
    · simpa using r _ (sub p) _ (sub ms)
    have hh : h+h=0 := by
      rcases tr with ⟨_,rfl,_⟩|⟨_,q,_⟩
      · simp
      · exact q
    have wh : 16 • h = 0 := by rw [show 16=8*2 by decide,mul_smul,two_smul,hh,smul_zero]
    have w := r _ (sub p) _ (sub ms)
    rwa [show s+k • a+h-s=k • a+h by abel,smul_add,wh,add_zero] at w
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (diffSet S T).card by omega)
  have l : shift (diffSet S T) x ⊆ kernel974 n 12 := by
    intro z mz
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mz
    exact mem_filter.mpr ⟨mem_univ _,diff975 r t v mv x mx⟩
  have q := (card_le_card l).trans (small974 12 (by decide))
  rw [shift_size,full] at q
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def walk1005 (S : Finset G) (d h : G) :=
  ∀ U ⊆ S, U.Nonempty → (ends998 U d h).Nonempty

lemma peel1005 (S : Finset G) (d h : G)
    (sep : ∀ x ∈ S, x+h ∈ S → h=0)
    (walk : walk1005 S d h) (le : (ends998 S d h).card ≤ 1) (x : G) (mx : x ∈ ends998 S d h) :
    walk1005 (S.erase x) d h ∧ (ends998 (S.erase x) d h).card ≤ 1 ∧
    ∀ z ∈ ends998 (S.erase x) d h, ∃ b : Bool, z+d+(if b then h else 0)=x := by
  have step (z) (m : z ∈ ends998 (S.erase x) d h) : z+d=x ∨ z+d+h=x := by
    obtain ⟨v,a,b⟩ := mem_filter.mp m
    obtain ⟨ne,w⟩ := mem_erase.mp v
    by_contra! p
    exact ne (card_le_one.mp le z (mem_filter.mpr ⟨w,
      fun i => a (mem_erase.mpr ⟨p.1,i⟩),fun i => b (mem_erase.mpr ⟨p.2,i⟩)⟩) x mx)
  refine ⟨fun U sub => walk U (sub.trans (erase_subset _ _)),?_,?_⟩
  · have unique (z) (m : z ∈ ends998 (S.erase x) d h)
        (w) (n : w ∈ ends998 (S.erase x) d h) (eq : z+d=x) (e : w+d+h=x) : z=w := by
      have l := (mem_erase.mp (mem_filter.mp m).1).2
      have r := (mem_erase.mp (mem_filter.mp n).1).2
      have g : w+h=z := add_right_cancel (show w+h+d=z+d by rw [add_right_comm,e,eq])
      have u := sep _ r (by rwa [g])
      rw [u,add_zero] at g
      exact g.symm
    apply card_le_one.mpr
    intro z m w n
    rcases step z m with p|p <;> rcases step w n with q|q
    · exact add_right_cancel (p.trans q.symm)
    · exact unique _ m _ n p q
    · exact (unique _ n _ m q p).symm
    · exact add_right_cancel (add_right_cancel (p.trans q.symm))
  · intro z m
    rcases step z m with p|p
    · exact ⟨false,by simpa using p⟩
    · exact ⟨true,p⟩

def path1005 (d h : G) (b : Bool × Bool × Bool) (x : G) : Finset G :=
  let u := x-d-(if b.1 then h else 0)
  let v := u-d-(if b.2.1 then h else 0)
  let w := v-d-(if b.2.2 then h else 0)
  {x,u,v,w}

lemma shape1005 (S : Finset G) (hs : S.card=4) (d h : G)
    (sep : ∀ x ∈ S, x+h ∈ S → h=0)
    (walk : walk1005 S d h) (le : (ends998 S d h).card ≤ 1) :
    ∃ b x, S = path1005 d h b x := by
  have link (u x f : G) (e : u+d+f=x) : x-d-f=u := by rw [← e];abel
  obtain ⟨x,mx⟩ := walk S (Finset.Subset.refl S) (card_pos.mp (by omega))
  have sx := (mem_filter.mp mx).1
  obtain ⟨p,q,r⟩ := peel1005 S d h sep walk le x mx
  let A := S.erase x
  have ha : A.card=3 := by unfold A;rw [card_erase_of_mem sx,hs]
  obtain ⟨u,mu⟩ := p A (Finset.Subset.refl A) (card_pos.mp (by omega))
  have su := (mem_filter.mp mu).1
  have sa : A ⊆ S := erase_subset _ _
  obtain ⟨p',q',r'⟩ := peel1005 A d h (fun _ m n => sep _ (sa m) (sa n)) p q u mu
  let B := A.erase u
  have hb : B.card=2 := by unfold B;rw [card_erase_of_mem su,ha]
  obtain ⟨v,mv⟩ := p' B (Finset.Subset.refl B) (card_pos.mp (by omega))
  have sv := (mem_filter.mp mv).1
  have sb : B ⊆ S := (erase_subset _ _).trans sa
  obtain ⟨p'',_,r''⟩ := peel1005 B d h (fun _ m n => sep _ (sb m) (sb n)) p' q' v mv
  have hc : (B.erase v).card=1 := by rw [card_erase_of_mem sv,hb]
  obtain ⟨w,mw⟩ := p'' _ (Finset.Subset.refl _) (card_pos.mp (by omega))
  have sw := (mem_filter.mp mw).1
  obtain ⟨b,e⟩ := r u mu
  obtain ⟨c,f⟩ := r' v mv
  obtain ⟨i,g⟩ := r'' w mw
  refine ⟨(b,c,i),x,?_⟩
  simp only [path1005,link _ _ _ e,link _ _ _ f,link _ _ _ g]
  have z : {w} = B.erase v := eq_of_subset_of_card_le (singleton_subset_iff.mpr sw)
    (by rw [hc,card_singleton])
  rw [z,insert_erase sv,insert_erase su,insert_erase sx]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma move1006 (d h : G) (b : Bool × Bool × Bool) (x y : G) :
    ∀ z ∈ path1005 d h b x, z+(y-x) ∈ path1005 d h b y := by
  intro z mz
  simp only [path1005,mem_insert,mem_singleton] at mz ⊢
  rcases mz with e|e|e|e <;> rw [e]
  · left;abel
  · right;left;abel
  · right;right;left;abel
  · right;right;right;abel

def excess1006 (S U T : Finset G) :=
  tight S (U \ S) T ∧ 84 < charge991 S (U \ S) T ∧ (cross S (U \ S) T).Nonempty

omit [Fintype G] in
lemma avoid1006 {S O T : Finset G} {d : G} (p : d ∈ shifts S O T) :
    ∀ x ∈ S, x+d ∉ O := (mem_filter.mp p).2

omit [Fintype G] [AddCommGroup G] in
lemma dis1006 {S U : Finset G} : Disjoint S (U \ S) :=
  disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m

lemma free1006 (S U T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (e : excess1006 S U T) : ∃ d : G, ∀ s ∈ S, s+d ∉ U := by
  obtain ⟨lock,exp,share⟩ := e
  have dis : Disjoint S (U \ S) := dis1006
  have full := noNear994 S _ T ht hs dis lock exp share
  obtain ⟨t,mt,eq,_⟩ := narrow993 S _ T ht hs dis lock exp share
  obtain ⟨v,mv,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset G).card < T.card by rw [ht,card_singleton];decide)
  rw [mem_singleton] at ne
  have p : v-t ∈ shifts S (U \ S) T := by rw [← eq]; exact mem_image_of_mem _ mv
  refine ⟨v-t,fun s ms m => avoid1006 p _ ms (mem_sdiff.mpr ⟨m,?_⟩)⟩
  rw [show s+(v-t)=s-t+v by abel]
  exact twin998 S T ht hs full s ms t (mem_filter.mp mt).1 v mv ne

lemma apart1006 (A B U T : Finset G) (ht : T.card=4) (ha : A.card=4) (hb : B.card=4)
    (ea : excess1006 A U T) (eb : excess1006 B U T)
    (sub : B ⊆ U) (dis : Disjoint A B) (d : G) (eq : ∀ a ∈ A, a+d ∈ B) : False := by
  obtain ⟨v,free⟩ := free1006 B U T ht hb eb
  have pa := (profile992 A _ T ht ha dis1006 ea.1 ea.2.1 ea.2.2).1
  have pb := (profile992 B _ T ht hb dis1006 eb.1 eb.2.1 eb.2.2).1
  let R := B.image (fun x => x+v)
  have f (x) (mx : x ∈ B) : x+v ∈ R := mem_image_of_mem _ mx
  have ca := cover_private ea.1 (d+v) (by
    intro x m h
    rw [← add_assoc] at h
    exact free _ (eq _ m) (mem_sdiff.mp h).1) R (by
      intro x m;rw [← add_assoc];exact f _ (eq _ m))
  have cb := cover_private eb.1 v (fun x m h => free _ m (mem_sdiff.mp h).1) R f
  have sep : Disjoint (privateShifts A (U \ A) T) (privateShifts B (U \ B) T) := by
    refine disjoint_left.mpr fun x m n => (mem_sdiff.mp m).2 ?_
    obtain ⟨t,mt,h⟩ := in_diff.mp (mem_sdiff.mp n).1
    exact in_diff.mpr ⟨t,mt,mem_sdiff.mpr ⟨sub h,fun u => disjoint_left.mp dis u h⟩⟩
  have l := (card_le_card (union_subset ca cb)).trans
    (show (diffSet R T).card ≤ (R ×ˢ T).card from card_image_le)
  rw [card_union_of_disjoint sep,card_product,ht] at l
  have r : R.card ≤ B.card := card_image_le
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem eight1007 (D : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=4) (size : ∀ i ∈ D, (R i).card=4)
    (ord : ∀ i ∈ D, rank1003 (R i) ≤ rank1003 T)
    (sub : ∀ i ∈ D, R i ⊆ U) (dis : Set.PairwiseDisjoint (D : Set I) R)
    (cost : ∀ i ∈ D, excess1006 (R i) U T) :
    D.card ≤ 8 := by
  by_cases ne : D.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];decide
  obtain ⟨j,mj⟩ := ne
  obtain ⟨q,r,z⟩ := cost j mj
  obtain ⟨y,a,h,k,tr⟩ := track_of_form1001 T
    (form_of_cost997 (R j) _ T ht (size j mj) dis1006 q r z)
  have pick (i : I) : ∃ (b : Bool × Bool × Bool) (x : Fin n), i ∈ D →
      R i = path1005 (k • a) h b x := by
    by_cases m : i ∈ D
    · obtain ⟨u,v,w⟩ := cost i m
      have l := size i m
      have full := noNear994 (R i) _ T ht l dis1006 u v w
      obtain ⟨b,x,e⟩ := shape1005 (R i) l (k • a) h
        (apart1001 _ _ ht l full y a h k tr)
        (loose1004 _ _ _ ht l dis1006 u v w (ord i m) y a h k tr)
        (atMost1001 _ _ _ ht l dis1006 u v w y a h k tr)
      exact ⟨b,x,fun _ => e⟩
    exact ⟨(false,false,false),0,fun c => (m c).elim⟩
  choose b x eq using pick
  have bound : D.card ≤ (univ : Finset (Bool × Bool × Bool)).card := by
    refine card_le_card_of_injOn b (fun _ _ => mem_univ _) ?_
    intro u mu v mv p
    by_contra diff
    apply apart1006 _ _ _ _ ht (size _ mu) (size _ mv) (cost _ mu) (cost _ mv)
      (sub _ mv) (dis mu mv diff) (x v-x u)
    rw [eq u mu,eq v mv,p]
    exact move1006 _ _ _ _ _
  exact bound.trans (by decide)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma isolated1009 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (lock : tight S O T) (clear : cross S O T = ∅)
    (size : (diffSet S T).card = 15) : rigid975 S 15 := by
  let X := diffSet S T
  have move (t) (mt : t ∈ T) : shift T t ⊆ fixes X := by
    intro d md
    obtain ⟨u,mu,rfl⟩ := mem_image.mp md
    have le : X ⊆ shift X (u-t) := by
      intro x hx
      rw [shift_mem]
      have p : x ∈ privateShifts S O T := by
        refine mem_sdiff.mpr ⟨hx,fun bad => ?_⟩
        have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,in_diff.mp bad⟩
        simp [clear] at m
      have free := clean_shifts (S:=S) (O:=O) mu (by simp [clear]) t mt
      exact private_minus_shifts lock (in_diff.mpr ⟨_,free,by rwa [show x+(u-t)+(t-u) = x by abel]⟩)
    exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le le (by rw [shift_size])).symm⟩
  have large : 5 < (fixes X).card := by
    by_contra! h
    apply repeat994 S T ht hs _ size
    intro a ma b mb
    have l := (card_le_card (union_subset (move _ ma) (move _ mb))).trans h
    have q := card_union_add_card_inter (shift T a) (shift T b)
    rw [shift_size,shift_size,ht] at q
    obtain ⟨d,m,e⟩ := exists_mem_notMem_of_card_lt_card
      (show ({0} : Finset G).card < (shift T a ∩ shift T b).card by rw [card_singleton];omega)
    rw [mem_inter,shift_mem,shift_mem] at m
    exact ⟨d,by simpa using e,by rw [add_comm];exact m.1,by rw [add_comm];exact m.2⟩
  have full : (fixes X).card = 15 := by
    have q := dvd959 X
    change X.card=15 at size
    rw [size] at q
    obtain ⟨k,e⟩ := q
    have one : k ≤ 2 := by
      have := Nat.mul_le_mul_right k large
      omega
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl <;> omega
  intro a ma b mb
  obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < T.card)
  have p (s) (m : s ∈ S) : s-t ∈ X := in_diff.mpr ⟨t,mt,by simpa using m⟩
  have eq : fixes X = shift X (b-t) := eq_of_subset_of_card_le (by
    intro d md
    rw [shift_mem,add_comm]
    exact ((fixed959 X d).mp md _).mpr (p b mb)) (by rw [shift_size,full];exact size.le)
  have m : a-b ∈ fixes X := by rw [eq,shift_mem,show a-b+(b-t)=a-t by abel];exact p _ ma
  rw [← size]
  exact torsion974 X _ (fun x mx => ((fixed959 X _).mp m x).mpr mx)
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem plain1012 (S O T : Finset G) : charge991 S O T ≤ 6*(diffSet S T).card := by
  have red (x : G) : share991 (hit T S x).card (hit T O x).card ≤
      6*(if x ∈ diffSet S T then 1 else 0) := by
    have p := positive966 T S x
    unfold share991
    simp only [← p]
    split_ifs <;> omega
  have eq : (∑ x, if x ∈ diffSet S T then 1 else 0 : ℕ) = (diffSet S T).card := by
    rw [← card_filter];simp
  exact (sum_le_sum (s:=univ) (fun x _ => red x)).trans (by rw [← mul_sum,eq])

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem obstruction1012 (A : Finset I) (R : I → Finset (Fin n)) (U B T : Finset (Fin n))
    (ht : T.card=4) (size : ∀ i ∈ A, (R i).card = T.card)
    (ord : ∀ i ∈ A, rank1003 (R i) ≤ rank1003 T)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ n) :
    ∃ D ⊆ A, 1 < D.card ∧ (rigid975 T 16 → 5 < D.card) ∧
      ∀ i ∈ D, costly968 (R i) (U \ R i) T := by
  classical
  let D := A.filter fun i => costly968 (R i) (U \ R i) T
  let E := A.filter fun i => excess1006 (R i) U T
  have ea : E ⊆ A := filter_subset _ _
  have small := eight1007 E R U T ht (fun i m => (size i (ea m)).trans ht)
    (fun i m => ord i (ea m)) (fun i m => sub i (ea m))
    (fun i m j p e => dis (ea m) (ea p) e) (fun _ m => (mem_filter.mp m).2)
  have point (i) (hi : i ∈ A) : charge991 (R i) (U \ R i) T ≤ 84 +
      12*(if i ∈ D then 1 else 0) + 6*(if i ∈ E then 1 else 0) := by
    have le : (diffSet (R i) T).card ≤ 16 := by
      refine le_trans card_image_le ?_
      rw [card_product,size i hi,ht]
    have cap := plain1012 (R i) (U \ R i) T
    by_cases h : i ∈ D
    · rw [if_pos h];omega
    by_cases l : 84 < charge991 (R i) (U \ R i) T
    swap
    · omega
    rcases (cross (R i) (U \ R i) T).eq_empty_or_nonempty with e|e
    · exact (h (mem_filter.mpr ⟨hi,e,by rw [ht];omega⟩)).elim
    have m : i ∈ E := mem_filter.mpr ⟨hi,locked _ hi,l,e⟩
    rw [if_pos m]
    have p := (profile992 _ _ _ ht ((size _ hi).trans ht) dis1006 (locked _ hi) l e).2.2.2.1
    omega
  have count (V : Finset I) (p : V ⊆ A) :
      (∑ i ∈ A, if i ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr p]
  have da : D ⊆ A := filter_subset _ _
  have sum := (covered991 A R U B T sub cover fail).trans
    (Nat.add_le_add_left (sum_le_sum point) _)
  rw [Fintype.card_fin,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
    ← mul_sum,count D da,count E ea] at sum
  rw [ht] at room sum
  refine ⟨D,da,by omega,?_,fun _ m => (mem_filter.mp m).2⟩
  intro t
  have z : E = ∅ := by
    by_contra e
    obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr e
    obtain ⟨w,l,p⟩ := (mem_filter.mp m).2
    have s := (size _ (ea m)).trans ht
    have full := noNear994 _ _ _ ht s dis1006 w l p
    have busy := (profile992 _ _ _ ht s dis1006 w l p).2.2.1
    exact ban1003 _ _ _ ht full busy p (ord _ (ea m)) t
  rw [z,card_empty] at sum
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem insert1013 (A : Finset I) (R : I → Finset (Fin n)) (U B T : Finset (Fin n))
    (ht : T.card=4) (size : ∀ i ∈ A, (R i).card = T.card)
    (ord : ∀ i ∈ A, rank1003 (R i) ≤ rank1003 T)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ n) : False := by
  obtain ⟨D,da,big,more,rows⟩ := obstruction1012 A R U B T ht size ord sub cover dis fail locked room
  let k := T.card
  have info (i : I) (hi : i ∈ D) :
      let q := (diffSet (R i) T).card
      q ≤ k*k ∧ k*k ≤ q+1 ∧ rigid975 T q ∧ rigid975 (R i) q := by
    obtain ⟨clear,lo⟩ := rows i hi
    have le : (diffSet (R i) T).card ≤ k*k := by
      refine le_trans card_image_le ?_
      rw [card_product,size _ (da hi)]
    have t : rigid975 T (diffSet (R i) T).card := isolated974 _ _ _ (locked i (da hi)) clear
    refine ⟨le,lo,t,?_⟩
    change (diffSet (R i) T).card ≤ T.card*T.card at le
    rw [ht] at le lo
    rcases (by omega : (diffSet (R i) T).card=15 ∨ (diffSet (R i) T).card=16) with e|e
    · rw [e]
      exact isolated1009 _ _ _ ht ((size _ (da hi)).trans ht) (locked _ (da hi)) clear e
    rw [e] at t ⊢
    have o := ord _ (da hi)
    unfold rank1003 at o
    rw [if_pos t] at o
    split_ifs at o <;> first | assumption | omega
  obtain ⟨i0,m0⟩ := card_pos.mp (show 0 < D.card by omega)
  let q := (diffSet (R i0) T).card
  obtain ⟨high,low,tt,_⟩ := info i0 m0
  change q ≤ k*k at high
  change k*k ≤ q+1 at low
  change rigid975 T q at tt
  have same (i : I) (hi : i ∈ D) : (diffSet (R i) T).card = q := by
    obtain ⟨u,v,r,_⟩ := info i hi
    rcases lt_trichotomy (diffSet (R i) T).card q with a|a|a
    · exact (opposite978 T (by omega) _ r (by rwa [show (diffSet (R i) T).card + 1 = q by omega])).elim
    · exact a
    exact (opposite978 T (by omega) q tt (by rwa [show q+1 = (diffSet (R i) T).card by omega])).elim
  have rigidity (i : I) (hi : i ∈ D) : rigid975 (R i) q := by
    rw [← same i hi]; exact (info i hi).2.2.2
  have apart (i : I) (hi : i ∈ D) (j : I) (hj : j ∈ D) (ne : i ≠ j) :
      q ≤ (diffSet (R i) (R j)).card := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (R j).card by rw [size _ (da hj)];omega)
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < T.card by omega)
    refine stack975 _ _ T _ _ q (same i hi) (same j hj) (rows i hi).1 (rows j hj).1
      (locked j (da hj)) ?_ ?_ (rigidity i hi) (rigidity j hj) tt r hr t mt
    · intro x hx
      exact mem_sdiff.mpr ⟨sub j (da hj) hx,disjoint_left.mp (dis (da hj) (da hi) ne.symm) hx⟩
    intro x hx
    by_cases h : x ∈ R i
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  by_cases full : q=k*k
  · rw [full] at rigidity apart
    have n4 : k=4 := ht
    have g := more (by rwa [← show q=16 by rw [full,n4]] : rigid975 T 16)
    exact (not_le_of_gt (show k+1 < D.card by omega)) (bound979 D R k ht.ge (fun i hi => size i (da hi)) rigidity apart)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have a := size i (da hi)
  have b := size j (da hj)
  have e : (R i).card*T.card=q+1 := by rw [a]; change k*k=q+1;omega
  exact (not_lt_of_ge (apart i hi j hj ne)) (near977 _ _ T q (same i hi) (same j hj)
    e (a.trans b.symm) a ht.ge tt (rigidity i hi) (rigidity j hj))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

noncomputable def order1014 (S : Finset (Fin n)) :=
  if S.card=4 then rank1003 S else rank978 S

lemma move1014 (S : Finset (Fin n)) (d : Fin n) : order1014 (shift S d) = order1014 S := by
  have eq (q : ℕ) : rigid975 (shift S d) q ↔ rigid975 S q := by
    constructor
    · intro h a ma b mb
      simpa only [sub_sub_sub_cancel_right] using h (a-d) (mem_image_of_mem _ ma)
        (b-d) (mem_image_of_mem _ mb)
    intro h a ma b mb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
    rw [sub_sub_sub_cancel_right]
    exact h _ hx _ hy
  simp only [order1014,shift_size,rank981,rank1003]
  split_ifs <;> simp only [eq] at * <;> first | rfl | contradiction

theorem all1014 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (L : Finset (Fin n)) (big : ∀ i ∈ L, 4 ≤ (V i).card) : ∃ w, placed V L w := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with h|ne
    · subst L;exact ⟨fun _ => 0,by simp [placed]⟩
    obtain ⟨m,hm,least⟩ := exists_min_image L (fun i => (V i).card) ne
    obtain ⟨t,mt,top⟩ := exists_max_image (L.filter fun i => (V i).card = (V m).card)
      (fun i => order1014 (V i)) ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
    obtain ⟨ht,eq⟩ := mem_filter.mp mt
    let k := (V t).card
    have low : 4 ≤ k := big t ht
    let E := L.erase t
    obtain ⟨w,ok⟩ := ih E (erase_ssubset ht) (fun i hi => big _ (mem_of_mem_erase hi))
    by_contra fail
    have no : ¬∃ g, placed V (insert t E) g := by rwa [show E=L.erase t from rfl,insert_erase ht]
    obtain ⟨miss,locked⟩ := stuck981 V E w ok t no
    let R := fun i => shift (V i) (w i)
    let A := E.filter fun i => (V i).card = k
    let C := E \ A
    have sub : A ⊆ E := filter_subset _ _
    have csub : C ⊆ E := sdiff_subset
    have split : C ∪ A = E := sdiff_union_of_subset sub
    have am (i) (hi : i ∈ A) : (V i).card = k := (mem_filter.mp hi).2
    have cm (i) (hi : i ∈ C) : k < (V i).card := by
      have m := csub hi
      have z := least i (mem_of_mem_erase m)
      have bad : (V i).card ≠ k := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨m,e⟩)
      unfold k at bad ⊢
      omega
    let B := C.biUnion R
    have ck : B.card = ∑ i ∈ C, (V i).card :=
      used_size V C w fun i hi j hj => ok i (csub hi) j (csub hj)
    have cover : used981 V E w ⊆ B ∪ A.biUnion R := by
      rw [show B = C.biUnion R from rfl,← union_biUnion,split]
      exact Subset.rfl
    have room := budget.2.2.2.2.2.2.2 k (by omega)
    have subcost := (sum_le_sum_of_subset (subset_univ L) :
      ∑ i ∈ L, stage953 k (V i).card ≤ ∑ i, stage953 k (V i).card)
    have max := lt_of_le_of_lt subcost room
    have total : ∑ i ∈ L, stage953 k (V i).card =
        B.card*k+(A.card+1)*(k*k-2) := by
      have part : ∑ i ∈ C, stage953 k (V i).card = B.card*k := by
        rw [ck,sum_mul]
        apply sum_congr rfl
        intro i hi
        have h := cm i hi
        simp [stage953,h.le,ne_of_gt h,mul_comm]
      have same : ∑ i ∈ A, stage953 k (V i).card = A.card*(k*k-2) := by
        rw [sum_congr rfl (fun i hi => show stage953 k (V i).card = k*k-2 by simp [am i hi,stage953])]
        simp
      have e : ∑ i ∈ E, stage953 k (V i).card = B.card*k + A.card*(k*k-2) := by
        rw [← split,sum_union (show Disjoint C A from disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2),part,same]
      rw [← add_sum_erase _ _ ht,show L.erase t=E from rfl,e,
        show stage953 k (V t).card=k*k-2 by simp [stage953,k],Nat.add_mul,one_mul]
      omega
    rw [total] at max
    have sizes (i) (hi : i ∈ A) : (R i).card = (V t).card := by
      rw [show R i=shift (V i) (w i) from rfl,shift_size,am i hi]
    have ord (i) (hi : i ∈ A) : order1014 (R i) ≤ order1014 (V t) := by
      rw [show R i=shift (V i) (w i) from rfl,move1014]
      exact top i (mem_filter.mpr ⟨mem_of_mem_erase (sub hi),(am i hi).trans eq⟩)
    have inside (i) (hi : i ∈ A) : R i ⊆ used981 V E w :=
      fun x hx => mem_biUnion.mpr ⟨i,sub hi,hx⟩
    have sep : Set.PairwiseDisjoint (A : Set (Fin n)) R :=
      fun i hi j hj => ok i (sub hi) j (sub hj)
    by_cases four : (V t).card = 4
    · exact insert1013 A R (used981 V E w) B (V t) four sizes
        (fun i hi => by simpa only [order1014,sizes i hi,if_pos four] using ord i hi)
        inside cover sep miss (fun i hi => locked i (sub hi)) max.le
    exact insert980 A R (used981 V E w) B (V t) (by unfold k at low;omega) sizes
      (fun i hi => by simpa only [order1014,sizes i hi,if_neg four] using ord i hi)
      inside cover sep miss (fun i hi => locked i (sub hi)) max.le

theorem four1014 : layer983 n 4 := by
  intro V _ budget _
  exact all1014 V budget _ fun _ m => (mem_filter.mp m).2
end Gap

namespace Gap
theorem horizontal983 {n : ℕ} [NeZero n] (b : layer983 n 3)
    (c : layer983 n 2) : horizontal955 n := by
  intro V size h
  apply c V size h
  apply b V size h
  exact all1014 V h _ fun i hi => (mem_filter.mp hi).2
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma repeat1019 (S T : Finset G)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (move : ∀ a ∈ T, ∀ b ∈ T, ∃ d : G, d ≠ 0 ∧ a+d ∈ T ∧ b+d ∈ T) :
    False := by
  obtain ⟨x,hx,only⟩ := double976 S T near
  have two : 1 < (S.filter fun s => s-x ∈ T).card := by
    rw [card_filter]
    change 1 < reps976 S T x
    rw [only x hx,if_pos rfl];decide
  obtain ⟨s,ms,y,my,ne⟩ := one_lt_card.mp two
  obtain ⟨a,u⟩ := mem_filter.mp ms
  obtain ⟨b,v⟩ := mem_filter.mp my
  obtain ⟨d,nd,sd,yd⟩ := move _ u _ v
  have more : 1 < reps976 S T (x-d) := by
    unfold reps976
    rw [← card_filter]
    refine one_lt_card.mpr ⟨s,mem_filter.mpr ⟨a,?_⟩,y,mem_filter.mpr ⟨b,?_⟩,ne⟩
    · rwa [show s-(x-d)=s-x+d by abel]
    · rwa [show y-(x-d)=y-x+d by abel]
  have z := only _ ((positive976 _ _ _).mp (by omega : 0 < reps976 S T (x-d)))
  rw [if_neg (show x-d ≠ x from fun h => nd (sub_right_inj.mp (h.trans (sub_zero x).symm)))] at z
  omega

lemma invariant1019 (S O T : Finset G) (lock : tight S O T) (clear : cross S O T = ∅)
    (t : G) (mt : t ∈ T) : shift T t ⊆ fixes (diffSet S T) := by
    let X := diffSet S T
    intro d md
    obtain ⟨u,mu,rfl⟩ := mem_image.mp md
    have le : X ⊆ shift X (u-t) := by
      intro x hx
      rw [shift_mem]
      have p : x ∈ privateShifts S O T := by
        refine mem_sdiff.mpr ⟨hx,fun bad => ?_⟩
        have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,in_diff.mp bad⟩
        simp [clear] at m
      have free := clean_shifts (S:=S) (O:=O) mu (by simp [clear]) t mt
      exact private_minus_shifts lock (in_diff.mpr ⟨_,free,by rwa [show x+(u-t)+(t-u) = x by abel]⟩)
    exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le le (by rw [shift_size])).symm⟩

lemma near1019 (S O T : Finset G)
    (lock : tight S O T) (clear : cross S O T = ∅)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (bound : (diffSet S T).card = 8 ∨ (diffSet S T).card = 11)
    (ht : T.card=3) : rigid975 S (diffSet S T).card := by
  let X := diffSet S T
  have move := invariant1019 S O T lock clear
  have large : 4 < (fixes X).card := by
    by_contra! h
    apply repeat1019 S T near
    intro a ma b mb
    have l := (card_le_card (union_subset (move _ ma) (move _ mb))).trans h
    have q := card_union_add_card_inter (shift T a) (shift T b)
    rw [shift_size,shift_size,ht] at q
    obtain ⟨d,m,e⟩ := exists_mem_notMem_of_card_lt_card
      (show ({0} : Finset G).card < (shift T a ∩ shift T b).card by rw [card_singleton];omega)
    rw [mem_inter,shift_mem,shift_mem] at m
    exact ⟨d,by simpa using e,by rw [add_comm];exact m.1,by rw [add_comm];exact m.2⟩
  have full : (fixes X).card = X.card := by
    obtain ⟨k,e⟩ := dvd959 X
    change X.card = 8 ∨ X.card = 11 at bound
    have one : k ≤ 2 := by
      have := Nat.mul_le_mul_right k large
      omega
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl <;> omega
  intro a ma b mb
  obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < T.card)
  have p (s) (m : s ∈ S) : s-t ∈ X := in_diff.mpr ⟨t,mt,by simpa using m⟩
  have eq : fixes X = shift X (b-t) := eq_of_subset_of_card_le (by
    intro d md
    rw [shift_mem,add_comm]
    exact ((fixed959 X d).mp md _).mpr (p b mb)) (by rw [shift_size,full])
  have m : a-b ∈ fixes X := by rw [eq,shift_mem,show a-b+(b-t)=a-t by abel];exact p _ ma
  exact torsion974 X _ (fun x mx => ((fixed959 X _).mp m x).mpr mx)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma exchange1020 (A B U T : Finset G)
    (ea : tight A (U \ A) T) (eb : tight B (U \ B) T)
    (sub : B ⊆ U) (dis : Disjoint A B) (d : G) (eq : ∀ a ∈ A, a+d ∈ B)
    (v : G) (free : ∀ s ∈ B, s+v ∉ U) :
    (privateShifts A (U \ A) T).card + (privateShifts B (U \ B) T).card ≤ B.card*T.card := by
  let R := B.image (fun x => x+v)
  have f (x) (mx : x ∈ B) : x+v ∈ R := mem_image_of_mem _ mx
  have ca := cover_private ea (d+v) (by
    intro x m h
    rw [← add_assoc] at h
    exact free _ (eq _ m) (mem_sdiff.mp h).1) R (by
      intro x m;rw [← add_assoc];exact f _ (eq _ m))
  have cb := cover_private eb v (fun x m h => free _ m (mem_sdiff.mp h).1) R f
  have sep : Disjoint (privateShifts A (U \ A) T) (privateShifts B (U \ B) T) := by
    refine disjoint_left.mpr fun x m n => (mem_sdiff.mp m).2 ?_
    obtain ⟨t,mt,h⟩ := in_diff.mp (mem_sdiff.mp n).1
    exact in_diff.mpr ⟨t,mt,mem_sdiff.mpr ⟨sub h,fun u => disjoint_left.mp dis u h⟩⟩
  have l := (card_le_card (union_subset ca cb)).trans
    (show (diffSet R T).card ≤ (R ×ˢ T).card from card_image_le)
  rw [card_union_of_disjoint sep,card_product] at l
  exact l.trans (Nat.mul_le_mul_right _ card_image_le)

omit [Fintype G] in
lemma all1020 {S O T : Finset G} (clear : cross S O T = ∅) :
    privateShifts S O T = diffSet S T := by
  apply Finset.Subset.antisymm sdiff_subset
  intro x hx
  refine mem_sdiff.mpr ⟨hx,fun b => ?_⟩
  have m : x ∈ cross S O T := cross1003.mpr ⟨hx,in_diff.mp b⟩
  simp [clear] at m

lemma vacant1020 (S U T : Finset G) (ht : T.card=3)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (clear : cross S (U \ S) T = ∅) :
    ∃ d : G, ∀ s ∈ S, s+d ∉ U := by
  obtain ⟨x,hx,only⟩ := double976 S T near
  have count : (T.filter fun t => x+t ∈ S).card ≤ 2 := by
    have le : (T.filter fun t => x+t ∈ S).card ≤ (S.filter fun s => s-x ∈ T).card := by
      refine card_le_card_of_injOn (fun t => x+t) ?_ (fun _ _ _ _ h => add_left_cancel h)
      intro t m
      exact mem_filter.mpr ⟨(mem_filter.mp m).2,by simpa using (mem_filter.mp m).1⟩
    rw [card_filter (p:=fun s => s-x ∈ T)] at le
    change _ ≤ reps976 S T x at le
    rw [only x hx,if_pos rfl] at le
    exact le
  obtain ⟨t,mt,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.filter fun t => x+t ∈ S).card < T.card by omega)
  obtain ⟨u,mu,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset G).card < T.card by rw [ht,card_singleton];decide)
  rw [mem_singleton] at ne
  refine ⟨u-t,fun s ms bad => ?_⟩
  have m : s-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using ms⟩
  have z : s-t ≠ x := fun e => out (mem_filter.mpr ⟨mt,by rwa [← e,sub_add_cancel]⟩)
  rw [show s+(u-t)=s-t+u by abel] at bad
  have hit : s-t+u ∈ S := by
    by_contra no
    exact clear975 clear m mu (mem_sdiff.mpr ⟨bad,no⟩)
  have two : 1 < (S.filter fun r => r-(s-t) ∈ T).card := by
    refine one_lt_card.mpr ⟨s-t+u,mem_filter.mpr ⟨hit,by simpa using mu⟩,
      s,mem_filter.mpr ⟨ms,by simpa using mt⟩,fun e => ne ?_⟩
    exact add_left_cancel (e.trans (sub_add_cancel s t).symm)
  rw [card_filter] at two
  change 1 < reps976 S T (s-t) at two
  rw [only _ m,if_neg z] at two
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem aligned1021 (S R T : Finset (Fin n)) (q : ℕ)
    (xs : (diffSet S T).card = q) (xr : (diffSet R T).card = q)
    (one : S.card*T.card = q+1) (same : S.card=R.card)
    (c : rigid975 T q) (m : rigid975 S q) (p : rigid975 R q) :
    ∃ d, ∀ s ∈ S, s+d ∈ R := by
  obtain ⟨a,ma,da⟩ := double976 S T (by omega)
  obtain ⟨b,mb,db⟩ := double976 R T (by rw [← same,xr,one])
  have move (s : Fin n) (hs : s ∈ S) : s+b-a ∈ R := by
    let x := s+b
    have left (u : Fin n) (hu : u ∈ S) :
        reps976 R T (x-u) = 1 + if u=s then 1 else 0 := by
      have mi : x-u ∈ diffSet R T := filled975 (diff975 p c) xr mb (by
        rw [show x-u-b=s-u by unfold x; abel]; exact m _ hs _ hu)
      simp only [db _ mi,show x-u=b ↔ u=s by rw [sub_eq_iff_eq_add];simp [x,add_comm,eq_comm]]
    have right (v : Fin n) (hv : v ∈ R) :
        reps976 S T (x-v) = 1 + if v=x-a then 1 else 0 := by
      obtain ⟨u,mu,h⟩ := in_diff.mp mb
      have m0 : s-u ∈ diffSet S T := in_diff.mpr ⟨u,mu,by simpa using hs⟩
      have mi : x-v ∈ diffSet S T := filled975 (diff975 m c) xs m0 (by
        rw [show x-v-(s-u)=b+u-v by unfold x; abel]; exact p _ h _ hv)
      simp only [da _ mi,show x-v=a ↔ v=x-a by rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add];simp [add_comm,eq_comm]]
    have count : (∑ u ∈ S, reps976 R T (x-u)) = ∑ v ∈ R, reps976 S T (x-v) := by
      unfold reps976
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [show v-(x-u)=u-(x-v) by abel]
    rw [sum_congr rfl left,sum_congr rfl right] at count
    by_contra fail
    change x-a ∉ R at fail
    simp [sum_add_distrib,hs,fail,same] at count
  exact ⟨b-a,fun s m => by rw [← add_sub_assoc];exact move s m⟩

theorem single1021 (S R T U : Finset (Fin n)) (ht : T.card = 3)
    (hs : S.card=3 ∨ S.card=4) (same : S.card=R.card)
    (left : tight S (U \ S) T) (right : tight R (U \ R) T)
    (sub : R ⊆ U) (dis : Disjoint S R)
    (c : cross S (U \ S) T=∅) (b : cross R (U \ R) T=∅)
    (xs : S.card*T.card = (diffSet S T).card + 1)
    (xr : R.card*T.card = (diffSet R T).card + 1) : False := by
  have eq : (diffSet R T).card = (diffSet S T).card := by rw [same] at xs;omega
  have bound : (diffSet S T).card = 8 ∨ (diffSet S T).card = 11 := by rw [ht] at xs;omega
  have m := near1019 S _ T left c xs bound ht
  have p := near1019 R _ T right b xr (by rwa [eq]) ht
  rw [eq] at p
  have t : rigid975 T (diffSet S T).card := isolated974 S _ T left c
  obtain ⟨d,h⟩ := aligned1021 S R T _ rfl eq xs same t m p
  obtain ⟨v,f⟩ := vacant1020 R U T ht xr b
  have l := exchange1020 S R U T left right sub dis d h v f
  rw [all1020 c,all1020 b] at l
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] [AddCommGroup G] in
lemma third1022 (T : Finset G) (ht : T.card=3) (t u : G) (mt : t ∈ T) (mu : u ∈ T)
    (ne : u ≠ t) : ∃ v, T = {t,u,v} ∧ v ≠ t ∧ v ≠ u := by
  have m := mem_erase.mpr (And.intro ne mu)
  have e : ((T.erase t).erase u).card = 1 := by rw [card_erase_of_mem m,card_erase_of_mem mt,ht]
  obtain ⟨v,q⟩ := card_eq_one.mp e
  have w : v ∈ (T.erase t).erase u := by simp [q]
  refine ⟨v,?_,(mem_erase.mp (mem_erase.mp w).2).1,(mem_erase.mp w).1⟩
  rw [← q,insert_erase m,insert_erase mt]

omit [Fintype G] in
lemma separate1022 (S T : Finset G) (full : (diffSet S T).card = S.card*T.card)
    (x : G) (u : G) (mu : u ∈ T) (v : G) (mv : v ∈ T) (a : x+u ∈ S) (b : x+v ∈ S) :
    u = v := by
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have e : (x+u,u)=(x+v,v) := k (mem_product.mpr ⟨a,mu⟩) (mem_product.mpr ⟨b,mv⟩)
    (show x+u-u=x+v-v by abel)
  exact (Prod.mk.inj e).2

def mark1022 (S : Finset G) (x : G) := if x ∈ S then 1 else 0

omit [Fintype G] in
lemma tile1022 (S T : Finset G) (full : (diffSet S T).card = S.card*T.card)
    (t u v : G) (line : T = {t,u,v}) (ne : u ≠ t) (p : v ≠ t) (q : v ≠ u)
    (x : G) (m : x ∈ diffSet S T) :
    mark1022 S (x+t)+mark1022 S (x+u)+mark1022 S (x+v)=1 := by
  have mt : t ∈ T := by simp [line]
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have one := separate1022 S T full x
  have a (h : x+u ∈ S) (l : x+t ∈ S) := ne (one _ mu _ mt h l)
  have b (h : x+v ∈ S) (l : x+t ∈ S) := p (one _ mv _ mt h l)
  have c (h : x+v ∈ S) (l : x+u ∈ S) := q (one _ mv _ mu h l)
  have d : x+t ∈ S ∨ x+u ∈ S ∨ x+v ∈ S := by
    obtain ⟨y,my,h⟩ := in_diff.mp m
    simp only [line,mem_insert,mem_singleton] at my
    rcases my with rfl|rfl|rfl <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
  unfold mark1022
  by_cases z : x+t ∈ S
  · rw [if_pos z,if_neg (fun h => a h z),if_neg (fun h => b h z)]
  rw [if_neg z]
  by_cases w : x+u ∈ S
  · rw [if_pos w,if_neg (fun h => c h w)]
  rw [if_neg w,if_pos ((d.resolve_left z).resolve_left w)]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma period1023 (S O T : Finset G) (ht : T.card=3) (lock : tight S O T)
    (clear : cross S O T=∅) (full : (diffSet S T).card=S.card*T.card)
    (u : G) (mu : u ∈ T) (t : G) (mt : t ∈ T) :
    3 • (u-t) ∈ fixes S := by
  by_cases ne : u=t
  · rw [ne,sub_self,smul_zero,fixed959]
    simp
  obtain ⟨v,line,p,q⟩ := third1022 T ht t u mt mu ne
  have mv : v ∈ T := by simp [line]
  let a := u-t
  let b := v-t
  let X := diffSet S T
  have go (y : G) (m : y-t ∈ X) (w : G) (mw : w ∈ T) : y+(w-t)-t ∈ X := by
    have d := invariant1019 S O T lock clear t mt (mem_image_of_mem (fun z => z-t) mw)
    rw [show y+(w-t)-t=y-t+(w-t) by abel]
    exact ((fixed959 X _).mp d _).mpr m
  have step (x : G) (m : x-t ∈ X) :
      mark1022 S x + mark1022 S (x+a) + mark1022 S (x+b)=1 := by
    have f := tile1022 S T full t u v line ne p q (x-t) m
    rwa [sub_add_cancel,show x-t+u=x+a by unfold a;abel,
      show x-t+v=x+b by unfold b;abel] at f
  have sub : S ⊆ shift S (3 • (u-t)) := by
    intro x hx
    have m : x-t ∈ X := in_diff.mpr ⟨t,mt,by simpa using hx⟩
    have ha := go _ m _ mu
    have hb := go _ m _ mv
    have h0 := step x m
    have h1 := step (x+a) ha
    have h2 := step (x+b) hb
    have h3 := step (x+a+a) (go _ ha _ mu)
    have h4 := step (x+a+b) (go _ ha _ mv)
    have h5 := step (x+b+b) (go _ hb _ mv)
    rw [show x+b+a=x+a+b by abel] at h2
    rw [show x+a+b+a=x+a+a+b by abel] at h4
    rw [show x+b+b+a=x+a+b+b by abel] at h5
    have e : mark1022 S x = 1 := if_pos hx
    have r : mark1022 S (x+a+a+a)=1 := by omega
    rw [shift_mem,show x+3 • (u-t)=x+a+a+a by unfold a;abel]
    by_contra no
    simp [mark1022,no] at r
  exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le sub (by rw [shift_size])).symm⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def polar1024 (T : Finset G) := ∃ u ∈ T, ∃ t ∈ T, u ≠ t ∧ 2 • (u-t)=0
def late1024 (T : Finset G) := ¬rigid975 T 6 ∨ polar1024 T

lemma spread1024 (S O T : Finset G) (ht : T.card=3) (lo : 3 ≤ S.card) (hi : S.card ≤ 5)
    (late : late1024 T) (lock : tight S O T) (clear : cross S O T=∅)
    (full : (diffSet S T).card=S.card*T.card) :
    ¬rigid975 T 6 ∧ rigid975 S S.card := by
  have move := period1023 S O T ht lock clear full
  have big : ¬rigid975 T 6 := by
    rcases late with p|⟨u,mu,t,mt,ne,h⟩
    · exact p
    have d := move u mu t mt
    rw [show (3:ℕ)=2+1 by decide,succ_nsmul,h,zero_add] at d
    obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < S.card)
    have w := ((fixed959 S _).mp d x).mpr m
    apply False.elim
    apply ne
    apply separate1022 S T full (x-t) u mu t mt
    · rwa [show x-t+u=x+(u-t) by abel]
    · simpa using m
  refine ⟨big,?_⟩
  have kills (d : G) (md : d ∈ fixes S) : (fixes S).card • d = 0 := by
    apply torsion974
    intro x hx
    rw [fixed959] at hx ⊢
    intro z
    rw [← add_assoc,(fixed959 S d).mp md,hx]
  have e : (fixes S).card = S.card := by
    have high : 2 < (fixes S).card := by
      by_contra! h
      have z : 0 ∈ fixes S := (fixed959 S 0).mpr (by simp)
      have p := card_pos.mpr (show (fixes S).Nonempty from ⟨0,z⟩)
      apply big
      intro u mu t mt
      have q := kills _ (move u mu t mt)
      rw [← mul_smul] at q
      rcases (by omega : (fixes S).card=1 ∨ (fixes S).card=2) with r|r
      · rw [r] at q
        rw [show 6=2*(1*3) by decide,mul_smul,q,smul_zero]
      rw [r] at q
      exact q
    obtain ⟨k,g⟩ := dvd959 S
    have := Nat.mul_le_mul_right k high
    rcases (by omega : k=0 ∨ k=1) with rfl|rfl <;> omega
  intro u mu t mt
  have eq : fixes S = shift S t := eq_of_subset_of_card_le (by
    intro d md
    rw [shift_mem,add_comm]
    exact ((fixed959 S _).mp md _).mpr mt) (by rw [shift_size,e])
  rw [← e]
  exact kills _ (by rw [eq,shift_mem,sub_add_cancel];exact mu)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma gcd1025 (T : Finset (Fin n)) (a b : ℕ) (u : rigid975 T a) (v : rigid975 T b) :
    rigid975 T (Nat.gcd a b) := by
  intro x mx y my
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (u x mx y my))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (v x mx y my)))

lemma small1025 (S T : Finset (Fin n)) (ht : T.card=3)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (k : ℕ) (lo : 0 < k) (hi : k ≤ 4) (t : rigid975 T k) : False := by
  have move (v) (mv : v ∈ T) : shift T v ⊆ kernel974 n k := by
    intro x hx
    obtain ⟨u,mu,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,t u mu v mv⟩
  apply repeat1019 S T near
  intro a ma b mb
  have l := (card_le_card (union_subset (move _ ma) (move _ mb))).trans (small974 k lo)
  have q := card_union_add_card_inter (shift T a) (shift T b)
  rw [shift_size,shift_size,ht] at q
  obtain ⟨d,m,e⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset (Fin n)).card < (shift T a ∩ shift T b).card by rw [card_singleton];omega)
  rw [mem_inter,shift_mem,shift_mem] at m
  exact ⟨d,by simpa using e,by rw [add_comm];exact m.1,by rw [add_comm];exact m.2⟩

lemma free1025 (S U T : Finset (Fin n)) (ht : T.card=3)
    (clear : cross S (U \ S) T=∅) (full : (diffSet S T).card=S.card*T.card) :
    ∃ d : Fin n, ∀ s ∈ S, s+d ∉ U := by
  obtain ⟨u,mu,t,mt,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  refine ⟨u-t,fun s m bad => ?_⟩
  rw [show s+(u-t)=s-t+u by abel] at bad
  have p : s-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using m⟩
  exact clear975 clear p mu (mem_sdiff.mpr ⟨bad,
    fun h => ne (separate1022 S T full (s-t) u mu t mt h (by simpa using m))⟩)

lemma full1025 (S R T U : Finset (Fin n)) (ht : T.card=3) (late : late1024 T)
    (lo : 3 ≤ S.card) (hi : S.card ≤ 5) (same : S.card=R.card)
    (left : tight S (U \ S) T) (right : tight R (U \ R) T)
    (sub : R ⊆ U) (dis : Disjoint S R)
    (c : cross S (U \ S) T=∅) (b : cross R (U \ R) T=∅)
    (xs : (diffSet S T).card=S.card*T.card)
    (xr : (diffSet R T).card=R.card*T.card) : False := by
  have a := (spread1024 S _ T ht lo hi late left c xs).2
  have p := (spread1024 R _ T ht (by omega) (by omega) late right b xr).2
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y,h⟩ := card_pos.mp (by omega : 0 < R.card)
  have move (s) (ms : s ∈ S) : s+(y-x) ∈ R := by
    apply filled975 p rfl h
    rw [show s+(y-x)-y=s-x by abel,← same]
    exact a s ms x m
  obtain ⟨v,f⟩ := free1025 R U T ht b xr
  have e := exchange1020 S R U T left right sub dis _ move v f
  rw [all1020 c,all1020 b,xs,xr,ht] at e
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def cases1026 (q : ℕ) := q=8 ∨ q=9 ∨ q=11 ∨ q=12 ∨ q=15

lemma diff1026 (q r : ℕ) (a : cases1026 q) (b : cases1026 r) (ne : q ≠ r) :
    (Nat.gcd q r ≤ 4) ∧ (q=9 ∨ q=12 ∨ q=15 → r=9 ∨ r=12 ∨ r=15 → Nat.gcd q r ∣ 6) := by
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | decide

def high1026 (S U T : Finset (Fin n)) :=
  tight S (U \ S) T ∧ cross S (U \ S) T=∅ ∧ 3 ≤ S.card ∧ S.card ≤ 5 ∧
  ((diffSet S T).card=S.card*T.card ∨
    S.card ≤ 4 ∧ S.card*T.card=(diffSet S T).card+1)

lemma cases_of1026 (S U T : Finset (Fin n)) (ht : T.card=3) (a : high1026 S U T) :
    cases1026 (diffSet S T).card := by
  obtain ⟨_,_,l,h,e⟩ := a
  rw [ht] at e
  unfold cases1026
  omega

theorem single1026 (S R T U : Finset (Fin n)) (ht : T.card=3) (late : late1024 T)
    (a : high1026 S U T) (b : high1026 R U T)
    (sub : R ⊆ U) (dis : Disjoint S R) : False := by
  have p := cases_of1026 _ _ _ ht a
  have q := cases_of1026 _ _ _ ht b
  obtain ⟨left,c,lo,hi,xs⟩ := a
  obtain ⟨right,e,lr,hr,xr⟩ := b
  have eq : (diffSet S T).card=(diffSet R T).card := by
    by_contra ne
    obtain ⟨l,d⟩ := diff1026 _ _ p q ne
    have old : rigid975 T (diffSet S T).card := isolated974 S _ T left c
    have new : rigid975 T (diffSet R T).card := isolated974 R _ T right e
    have g := gcd1025 T _ _ old new
    have pos := Nat.gcd_pos_of_pos_left (diffSet R T).card
      (show 0 < (diffSet S T).card by unfold cases1026 at p;omega)
    rcases xs with xs|⟨_,xs⟩
    swap
    · exact small1025 S T ht xs _ pos l g
    rcases xr with xr|⟨_,xr⟩
    swap
    · exact small1025 R T ht xr _ pos l g
    apply (spread1024 S _ T ht lo hi late left c xs).1
    rw [ht] at xs xr
    have div := d (by omega) (by omega)
    intro x mx y my
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (g x mx y my)) div)
  have f := xs
  have g := xr
  rw [ht] at f g
  have same : S.card=R.card := by omega
  rcases xs with u|⟨l,u⟩
  · exact full1025 S R T U ht late lo hi same left right sub dis c e u (by rw [← eq,← same,u])
  exact single1021 S R T U ht (by omega) same left right sub dis c e u (by rw [← same,← eq,u])
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma cost1027 (S O T : Finset G) (ht : T.card = 3) (dis : Disjoint S O) :
    charge991 S O T + 3*(cross S O T).card + (heavy992 S O T).card ≤
      5*(diffSet S T).card + S.card*T.card := by
  have b (x : G) :
      share991 (hit T S x).card (hit T O x).card + 3*(if x ∈ cross S O T then 1 else 0) +
        (if x ∈ heavy992 S O T then 1 else 0) ≤
      5*(if x ∈ diffSet S T then 1 else 0)+(hit T S x).card := by
    have pos := positive966 T S x
    unfold share991
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (mem_filter.mp h).1
      have m := (positive966 T O x).mpr (in_diff.mpr (mem_filter.mp h).2)
      have sum : (hit T S x).card + (hit T O x).card ≤ 3 := by
        have sep : Disjoint (hit T S x) (hit T O x) :=
          disjoint_left.mpr fun _ a b => disjoint_left.mp dis (mem_filter.mp a).2 (mem_filter.mp b).2
        rw [← card_union_of_disjoint sep,← ht]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have := pos.mpr h'
      simp only [heavy992,mem_filter,h,true_and,if_true,h']
      split_ifs <;> omega
    simp only [heavy992,mem_filter,h,false_and,if_false,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter]; simp
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  simp only [sum_add_distrib,← mul_sum,count,mass] at le
  exact le

def exception1027 (S U T : Finset G) (k : ℕ) :=
  S.card=k ∧ (cross S (U \ S) T).Nonempty ∧ tri944 k < charge991 S (U \ S) T

lemma shared1027 (S U T : Finset G) (ht : T.card=3) (lock : tight S (U \ S) T)
    (share : (cross S (U \ S) T).Nonempty) :
    let O := U \ S
    charge991 S O T ≤ 18*S.card - 6 ∧
    (exception1027 S U T 4 → (diffSet S T).card=12 ∧ (cross S O T).card=2 ∧
      (privateShifts S O T).card=10) ∧
    (exception1027 S U T 3 → 6 ≤ (privateShifts S O T).card ∧
      ((diffSet S T).card=9 ∧ (cross S O T).card ≤ 3 ∨
       (diffSet S T).card=8 ∧ (cross S O T).card=2 ∧ heavy992 S O T=∅)) := by
  obtain ⟨x,hx⟩ := share
  have two := cross_ge_two dis1006 (by omega : 3 ≤ T.card) lock x hx
  have cap : (diffSet S T).card ≤ S.card*3 :=
    card_image_le.trans (by rw [card_product,ht])
  have b := cost1027 S _ T ht (dis1006 (U:=U))
  rw [ht] at b
  have sp := split964 S (U \ S) T
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨h,_,c⟩
    change 63 < _ at c
    omega
  rintro ⟨h,_,c⟩
  change 42 < _ at c
  refine ⟨by omega,?_⟩
  by_cases e : (diffSet S T).card=9
  · exact .inl ⟨e,by omega⟩
  exact .inr ⟨by omega,by omega,card_eq_zero.mp (by omega)⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

open scoped Classical in
theorem cost1028 (S U T : Finset (Fin n)) (ht : T.card=3) (lo : 3 ≤ S.card)
    (lock : tight S (U \ S) T) :
    charge991 S (U \ S) T ≤ tri944 S.card + 12*(if high1026 S U T then 1 else 0)
      + 6*(if exception1027 S U T 3 then 1 else 0)
      + 3*(if exception1027 S U T 4 then 1 else 0) := by
  have cap := plain1012 S (U \ S) T
  have le : (diffSet S T).card ≤ S.card*3 :=
    card_image_le.trans (by rw [card_product,ht])
  by_cases large : 6 ≤ S.card
  · rw [show tri944 S.card=18*S.card by simp [tri944,not_lt.mpr large,show ¬S.card ≤ 2 by omega]]
    omega
  by_cases ok : charge991 S (U \ S) T ≤ tri944 S.card
  · omega
  have eq : tri944 S.card=21*(S.card-1) := by simp [tri944,show ¬S.card ≤ 2 by omega,show S.card < 6 by omega]
  rcases (cross S (U \ S) T).eq_empty_or_nonempty with c|c
  · have h : high1026 S U T := by
      refine ⟨lock,c,lo,by omega,?_⟩
      rw [ht]
      omega
    rw [if_pos h]
    omega
  have b := (shared1027 S U T ht lock c).1
  by_cases h : S.card=3
  · have w : exception1027 S U T 3 := ⟨h,c,by rw [← h];omega⟩
    rw [if_pos w]
    omega
  have k : S.card=4 := by omega
  have w : exception1027 S U T 4 := ⟨k,c,by rw [← k];omega⟩
  rw [if_pos w]
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem obstruction1029 (A : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (late : late1024 T) (size : ∀ i ∈ A, 3 ≤ (R i).card)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n) :
    ∃ D ⊆ A, ∃ E ⊆ A, 10 < 2*D.card+E.card ∧
      (∀ i ∈ D, exception1027 (R i) U T 3) ∧ (∀ i ∈ E, exception1027 (R i) U T 4) := by
  classical
  let C := A.filter fun i => high1026 (R i) U T
  let D := A.filter fun i => exception1027 (R i) U T 3
  let E := A.filter fun i => exception1027 (R i) U T 4
  have one : C.card ≤ 1 := by
    refine card_le_one.mpr fun i m j p => ?_
    obtain ⟨a,u⟩ := mem_filter.mp m
    obtain ⟨b,v⟩ := mem_filter.mp p
    by_contra ne
    exact single1026 (R i) (R j) T U ht late u v (sub _ b) (dis a b ne)
  have point (i) (hi : i ∈ A) :
      charge991 (R i) (U \ R i) T ≤ tri944 (R i).card + 12*(if i ∈ C then 1 else 0)
      + 6*(if i ∈ D then 1 else 0) + 3*(if i ∈ E then 1 else 0) := by
    simpa only [C,D,E,mem_filter,hi,true_and] using cost1028 (R i) U T ht (size i hi) (locked i hi)
  have count (V : Finset I) (p : V ⊆ A) :
      (∑ i ∈ A, if i ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr p]
  have sum := (covered991 A R U ∅ T sub (by simpa using cover) fail).trans
    (Nat.add_le_add_left (sum_le_sum point) _)
  have ca : C ⊆ A := filter_subset _ _
  have da : D ⊆ A := filter_subset _ _
  have ea : E ⊆ A := filter_subset _ _
  rw [Fintype.card_fin,card_empty,zero_mul,mul_zero,zero_add,sum_add_distrib,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,count C ca,count D da,count E ea] at sum
  exact ⟨D,da,E,ea,by omega,fun _ m => (mem_filter.mp m).2,fun _ m => (mem_filter.mp m).2⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma load1031 (w z : ℕ) (h : w+z ≤ 3) :
    share991 w z + 2*(w*(w+z-1)) ≤ 6*w := by
  unfold share991
  rcases (by omega : w=0 ∨ w=1 ∨ w=2 ∨ w=3) with rfl|rfl|rfl|rfl <;>
    split_ifs <;> omega

lemma slack1031 (T U S : Finset G) (ht : T.card=3) (sub : S ⊆ U) :
    charge991 S (U \ S) T + 2*(∑ t ∈ T, ∑ s ∈ S, ((hit T U (s-t)).card-1)) ≤ 18*S.card := by
  have point (x) : share991 (hit T S x).card (hit T (U \ S) x).card +
      2*((hit T S x).card*((hit T U x).card-1)) ≤ 6*(hit T S x).card := by
    have eq : hit T (U \ S) x = hit T U x \ hit T S x := by
      ext y
      simp only [hit,mem_filter,mem_sdiff]
      tauto
    have le : hit T S x ⊆ hit T U x :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
    have add : (hit T S x).card+(hit T (U \ S) x).card=(hit T U x).card := by
      rw [eq,add_comm,card_sdiff_add_card_eq_card le]
    have z := load1031 _ _ (add.le.trans ((card_le_card (filter_subset _ _)).trans ht.le))
    rwa [add] at z
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have b := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass,ht] at b
  rw [anchor_count T S (fun x => (hit T U x).card-1)]
  unfold charge991
  exact b.trans (by omega)

lemma free1031 (T U S : Finset G) (ht : T.card=3) (sub : S ⊆ U)
    (price : 18*S.card < charge991 S (U \ S) T + 12) :
    ∃ t ∈ T, ∃ u ∈ T, u ≠ t ∧ ∀ s ∈ S, s+(u-t) ∉ U := by
  by_contra! no
  have point (t) (mt : t ∈ T) : 2 ≤ ∑ s ∈ S, ((hit T U (s-t)).card-1) := by
    let V := fun s => (hit T U (s-t)).erase t
    have v (s) (m : s ∈ S) : (V s).card = (hit T U (s-t)).card-1 :=
      card_erase_of_mem (mem_filter.mpr ⟨mt,by simpa using sub m⟩)
    have le : T.erase t ⊆ S.biUnion V := by
      intro u mu
      obtain ⟨ne,h⟩ := mem_erase.mp mu
      obtain ⟨s,m,k⟩ := no _ mt _ h ne
      refine mem_biUnion.mpr ⟨s,m,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨h,?_⟩⟩⟩
      rwa [show u+(s-t)=s+(u-t) by abel]
    have b := (card_le_card le).trans card_biUnion_le
    rw [card_erase_of_mem mt,ht,sum_congr rfl v] at b
    exact b
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul,ht] at b
  have z := slack1031 T U S ht sub
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def over1032 (S U T : Finset G) :=
  tight S (U \ S) T ∧ (exception1027 S U T 3 ∨ exception1027 S U T 4)

lemma info1032 (S U T : Finset G) (ht : T.card=3) (a : over1032 S U T) :
    3 ≤ S.card ∧ S.card ≤ 4 ∧ 18*S.card < charge991 S (U \ S) T+12 ∧
    3*S.card ≤ (privateShifts S (U \ S) T).card + 3 := by
  obtain ⟨lock,e|e⟩ := a
  · have b := (shared1027 S U T ht lock e.2.1).2.2 e
    have z := e.2.2
    change 42 < _ at z
    rw [e.1]
    omega
  have b := (shared1027 S U T ht lock e.2.1).2.1 e
  have z := e.2.2
  change 63 < _ at z
  rw [e.1]
  omega

lemma avoid1032 (S R T U : Finset G) (ht : T.card=3)
    (a : over1032 S U T) (b : over1032 R U T) (sub : R ⊆ U) (dis : Disjoint S R)
    (d : G) (move : ∀ s ∈ S, s+d ∈ R) : False := by
  obtain ⟨lo,_,_,p⟩ := info1032 S U T ht a
  obtain ⟨_,_,bound,q⟩ := info1032 R U T ht b
  obtain ⟨u,_,t,_,_,f⟩ := free1031 T U R ht sub bound
  have e := exchange1020 S R U T a.1 b.1 sub dis d move (t-u) f
  rw [ht] at e
  omega

omit [Fintype G] in
lemma allow1032 {S O T : Finset G} {d : G} (m : d ∈ diffSet T T)
    (w : ∀ s ∈ S, s+d ∉ O) : d ∈ shifts S O T := mem_filter.mpr ⟨m,w⟩

lemma repeat1032 (S U T : Finset G) (ht : T.card=3) (a : over1032 S U T)
    (sub : S ⊆ U) :
    ∃ t ∈ T, ∃ u ∈ T, u ≠ t ∧ ∀ x ∈ privateShifts S (U \ S) T,
      x-(u-t) ∈ diffSet S T := by
  obtain ⟨t,mt,u,mu,ne,f⟩ := free1031 T U S ht sub (info1032 S U T ht a).2.2.1
  have m : u-t ∈ shifts S (U \ S) T := by
    refine allow1032 (in_diff.mpr ⟨t,mt,by simpa using mu⟩) ?_
    exact fun s ms h => f _ ms (mem_sdiff.mp h).1
  exact ⟨t,mt,u,mu,ne,fun x mx => private_minus_shifts a.1
    (in_diff.mpr ⟨_,m,by simpa using mx⟩)⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma singleton1033 (S T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (u t z : G) (line : T={t,u,z}) (ne : u ≠ t) (p : z ≠ t) (q : z ≠ u)
    (h : 2 • (u-t)=0) (s) (m : s ∈ S) : s-z+(u-t) ∉ diffSet S T := by
  intro hit
  have mt : t ∈ T := by simp [line]
  have mu : u ∈ T := by simp [line]
  have mz : z ∈ T := by simp [line]
  obtain ⟨v,mv,w⟩ := in_diff.mp hit
  rw [two_smul] at h
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with e|e|e
  · rw [e,show s-z+(u-t)+t=s-z+u by abel] at w
    exact q (separate1022 S T full (s-z) z mz u mu (by simpa using m) w)
  · rw [e,show s-z+(u-t)+u=s-z+t+((u-t)+(u-t)) by abel,h,add_zero] at w
    exact p (separate1022 S T full (s-z) z mz t mt (by simpa using m) w)
  · rw [e,show s-z+(u-t)+z=s-t+u by abel] at w
    exact ne (separate1022 S T full (s-t) u mu t mt w (by simpa using m))

omit [Fintype G] in
lemma double1033 (S T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (u t z : G) (line : T={t,u,z}) (ne : u ≠ t) (p : z ≠ t) (q : z ≠ u)
    (h : 2 • (u-t)=0) (s) (m : s ∈ S)
    (a : s-t-(u-z) ∈ diffSet S T) (b : s-t-(t-z) ∈ diffSet S T) : False := by
  have mt : t ∈ T := by simp [line]
  have mu : u ∈ T := by simp [line]
  have mz : z ∈ T := by simp [line]
  obtain ⟨v,mv,w⟩ := in_diff.mp a
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with e|e|e
  · rw [e,show s-t-(u-z)+t=s-u+z by abel] at w
    exact q (separate1022 S T full (s-u) z mz u mu w (by simpa using m))
  · rw [e,show s-t-(u-z)+u=s-t+z by abel] at w
    exact p (separate1022 S T full (s-t) z mz t mt w (by simpa using m))
  · rw [e] at w
    apply singleton1033 S T full u t z line ne p q h _ w
    rwa [show s-t-(u-z)+z-z+(u-t)=s-t-(t-z) by abel]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma many1034 (S O T : Finset G)
    (full : (diffSet S T).card = S.card*T.card) :
    T.card ≤ (clean962 S O T).card+(cross S O T).card := by
  let D := T \ clean962 S O T
  have bad (t : G) (ht : t ∈ D) : ∃ s ∈ S, s-t ∈ cross S O T := by
    obtain ⟨m,h⟩ := mem_sdiff.mp ht
    by_contra! no
    exact h (mem_filter.mpr ⟨m,no⟩)
  have pick (t : G) : ∃ s, t ∈ D → s ∈ S ∧ s-t ∈ cross S O T := by
    by_cases h : t ∈ D
    · obtain ⟨s,a,b⟩ := bad _ h
      exact ⟨s,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using pick
  have inj := card_image_iff.mp (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have le : D.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun t => f t-t) (fun t ht => (hf t ht).2) ?_
    intro x hx y hy e
    have m (t) (ht : t ∈ D) : (f t,t) ∈ S ×ˢ T :=
      mem_product.mpr ⟨(hf t ht).1,(mem_sdiff.mp ht).1⟩
    exact congrArg Prod.snd (inj (m x hx) (m y hy) e)
  have eq : D.card + (clean962 S O T).card = T.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

lemma noPolar1034 (S T U : Finset G) (ht : T.card=3) (polar : polar1024 T)
    (lock : tight S (U \ S) T) (exp : exception1027 S U T 4) : False := by
  obtain ⟨size,busy,_⟩ := (shared1027 S U T ht lock exp.2.1).2.1 exp
  have full : (diffSet S T).card=S.card*T.card := by rw [size,ht,exp.1]
  have low := many1034 S (U \ S) T full
  obtain ⟨c,mc⟩ := card_pos.mp (show 0 < (clean962 S (U \ S) T).card by omega)
  obtain ⟨l,clr⟩ := mem_filter.mp mc
  have move (v) (mv : v ∈ T) : ∃ s ∈ S, ∀ b ∈ T, s-v-(b-c) ∈ diffSet S T := by
    obtain ⟨x,m,n⟩ := exists_mem_notMem_of_card_lt_card
      (show (cross S (U \ S) T).card < (shift S v).card by rw [shift_size,exp.1];omega)
    rw [shift_mem] at m
    have d : x ∈ diffSet S T := in_diff.mpr ⟨v,mv,m⟩
    have p : x ∈ privateShifts S (U \ S) T :=
      mem_sdiff.mpr ⟨d,fun h => n (cross1003.mpr ⟨d,in_diff.mp h⟩)⟩
    refine ⟨x+v,m,fun b mb => private_minus_shifts lock
      (in_diff.mpr ⟨_,clean_shifts l clr b mb,by simpa using p⟩)⟩
  obtain ⟨u,mu,t,mt,ne,h⟩ := polar
  obtain ⟨z,line,p,q⟩ := third1022 T ht t u mt mu ne
  have mz : z ∈ T := by simp [line]
  simp only [line,mem_insert,mem_singleton] at l
  rcases l with e|e|e
  · obtain ⟨s,m,b⟩ := move z mz
    have a := b u mu
    rw [e,show s-z-(u-t)=s-z+(u-t) by
      rw [two_smul] at h
      rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right h]] at a
    exact singleton1033 S T full u t z line ne p q h s m a
  · obtain ⟨s,m,b⟩ := move z mz
    have a := b t mt
    rw [e,show s-z-(t-u)=s-z+(u-t) by abel] at a
    exact singleton1033 S T full u t z line ne p q h s m a
  · obtain ⟨s,m,b⟩ := move t mt
    rw [e] at b
    exact double1033 S T full u t z line ne p q h s m (b u mu) (b t mt)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma avoidPair1036 (S T U : Finset G) (ht : T.card=3) (a : exception1027 S U T 3)
    (lock : tight S (U \ S) T) (u t : G) (mu : u ∈ T) (mt : t ∈ T) (ne : u ≠ t)
    (h : 2 • (u-t)=0) (s) (m : s ∈ S) : s+(u-t) ∉ S := by
  intro w
  have b := (shared1027 S U T ht lock a.2.1).2.2 a
  let R := ((S ×ˢ T).erase (s,t)).erase (s,u)
  have size : R.card=7 := by
    have q : (s,t) ∈ S ×ˢ T := mem_product.mpr ⟨m,mt⟩
    have p : (s,u) ∈ (S ×ˢ T).erase (s,t) :=
      mem_erase.mpr ⟨fun e => ne (Prod.mk.inj e).2,mem_product.mpr ⟨m,mu⟩⟩
    unfold R
    rw [card_erase_of_mem p,card_erase_of_mem q,card_product,ht,a.1]
  have next (v) (mv : v ∈ T) : (s+(u-t),v) ∈ R := by
    have n : s+(u-t) ≠ s := by simpa using (sub_ne_zero.mpr ne)
    exact mem_erase.mpr ⟨fun e => n (Prod.mk.inj e).1,mem_erase.mpr
      ⟨fun e => n (Prod.mk.inj e).1,mem_product.mpr ⟨w,mv⟩⟩⟩
  have sub : diffSet S T ⊆ R.image (fun z => z.1-z.2) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    by_cases e : p=(s,t)
    · subst p
      exact mem_image.mpr ⟨_,next u mu,show s+(u-t)-u=s-t by abel⟩
    by_cases f : p=(s,u)
    · subst p
      rw [two_smul] at h
      exact mem_image.mpr ⟨_,next t mt,show s+(u-t)-t=s-u by
        rw [show s+(u-t)-t=s-u+((u-t)+(u-t)) by abel,h,add_zero]⟩
    exact mem_image.mpr ⟨p,mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hp⟩⟩,rfl⟩
  have z := (card_le_card sub).trans card_image_le
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma pool1039 (D : Finset I) (V : I → Finset (Fin n)) (h : Fin n) (nz : h ≠ 0)
    (two : 2 • h = 0)
    (size : ∀ i ∈ D, (V i).card = 3)
    (zero : ∀ i ∈ D, 0 ∈ V i)
    (sub : ∀ i ∈ D, V i ⊆ kernel974 n 6)
    (avoid : ∀ i ∈ D, ∀ x ∈ V i, x+h ∉ V i)
    (inj : Set.InjOn V (D : Set I)) : D.card ≤ 5 := by
  let P := kernel974 n 6 \ {0,h}
  have hh : 6 • h = 0 := by rw [show 6=3*2 by decide,mul_smul,two,smul_zero]
  have low : ({0,h} : Finset (Fin n)) ⊆ kernel974 n 6 := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,smul_zero _⟩) ?_
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have sizeP : P.card ≤ 4 := by
    have z := card_sdiff_add_card_eq_card low
    rw [card_pair nz.symm] at z
    have := small974 (n:=n) 6 (by decide)
    unfold P
    omega
  have move (x) (m : x ∈ P) : x+h ∈ P := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    simp only [mem_insert,mem_singleton,not_or] at b
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [smul_add,(mem_filter.mp a).2,hh,add_zero]
    rw [two_smul] at two
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => b.2 (add_right_cancel (e.trans two.symm)),
      fun e => b.1 (add_right_cancel (e.trans (zero_add h).symm))⟩
  let F := fun i => (V i).erase 0
  have belongs (i) (m : i ∈ D) : F i ∈ P.powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_,by unfold F;rw [card_erase_of_mem (zero i m),size i m]⟩
    intro x hx
    obtain ⟨ne,a⟩ := mem_erase.mp hx
    have out := avoid i m _ (zero i m)
    rw [zero_add] at out
    exact mem_sdiff.mpr ⟨sub i m a,by simp [ne,show x ≠ h from fun e => out (e ▸ a)]⟩
  have f : Set.InjOn F (D : Set I) := by
    intro i m j p e
    apply inj m p
    have z := congrArg (fun s : Finset (Fin n) => insert 0 s) e
    simpa only [F,insert_erase (zero i m),insert_erase (zero j p)] using z
  rcases P.eq_empty_or_nonempty with e|⟨x,m⟩
  · have l := card_le_card_of_injOn F (fun i a => belongs i a) f
    rw [card_powersetCard,e,card_empty] at l
    exact l.trans (by decide)
  have pair : ({x,x+h} : Finset (Fin n)) ∈ P.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset m (singleton_subset_iff.mpr (move x m)),
      card_pair (Ne.symm (by simpa using nz))⟩
  have bound : D.card ≤ ((P.powersetCard 2).erase {x,x+h}).card := by
    refine card_le_card_of_injOn F ?_ f
    intro i a
    refine mem_erase.mpr ⟨fun eq => ?_,belongs i a⟩
    have j : x ∈ F i := by simp [eq]
    have k : x+h ∈ F i := by simp [eq]
    exact avoid i a x (mem_of_mem_erase j) (mem_of_mem_erase k)
  rw [card_erase_of_mem pair,card_powersetCard] at bound
  have z := Nat.choose_le_choose 2 sizeP
  change _ ≤ 6 at z
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma unique1040 (x y : Fin n) (nx : x ≠ 0) (ny : y ≠ 0)
    (a : 2 • x=0) (b : 2 • y=0) : x=y := by
  by_contra e
  have sub : ({x,y,0} : Finset (Fin n)) ⊆ kernel974 n 2 := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,a⟩) ?_
    exact insert_subset (mem_filter.mpr ⟨mem_univ _,b⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,smul_zero _⟩))
  have z := (card_le_card sub).trans (small974 _ (by decide))
  simp [nx,ny,e] at z

theorem limit1040 (D : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (polar : polar1024 T)
    (prev : ∀ i ∈ D, rigid975 (R i) 6 ∨ polar1024 (R i))
    (sub : ∀ i ∈ D, R i ⊆ U) (dis : Set.PairwiseDisjoint (D : Set I) R)
    (lock : ∀ i ∈ D, tight (R i) (U \ R i) T)
    (bad : ∀ i ∈ D, exception1027 (R i) U T 3) : D.card ≤ 5 := by
  obtain ⟨u,mu,t,mt,ne,h⟩ := polar
  have avoid (i) (m : i ∈ D) := avoidPair1036 _ _ _ ht (bad i m) (lock i m) u t mu mt ne h
  have rigid (i) (m : i ∈ D) : rigid975 (R i) 6 := by
    rcases prev i m with c|⟨x,mx,y,my,e,k⟩
    · exact c
    have q := unique1040 _ _ (sub_ne_zero.mpr ne) (sub_ne_zero.mpr e) h k
    exact (avoid i m _ my (by rw [q,add_sub_cancel];exact mx)).elim
  have pick (i : I) : ∃ x, i ∈ D → x ∈ R i := by
    by_cases m : i ∈ D
    · obtain ⟨x,p⟩ := card_pos.mp (show 0 < (R i).card by rw [(bad i m).1];decide)
      exact ⟨x,fun _ => p⟩
    exact ⟨0,fun c => (m c).elim⟩
  choose x hit using pick
  let V := fun i => shift (R i) (x i)
  apply pool1039 D V (u-t) (sub_ne_zero.mpr ne) h
  · intro i m;rw [show V i=shift (R i) (x i) from rfl,shift_size,(bad i m).1]
  · intro i m;exact (shift_mem _ _ _).mpr (by simpa using hit i m)
  · intro i m y a
    obtain ⟨z,p,rfl⟩ := mem_image.mp a
    exact mem_filter.mpr ⟨mem_univ _,rigid i m _ p _ (hit i m)⟩
  · intro i m y a b
    have g := (shift_mem _ _ _).mp b
    rw [add_right_comm] at g
    exact avoid i m _ ((shift_mem _ _ _).mp a) g
  intro i m j p e
  by_contra diff
  have cost (l) (q : l ∈ D) : over1032 (R l) U T := ⟨lock _ q,.inl (bad _ q)⟩
  apply avoid1032 _ _ _ _ ht (cost _ m) (cost _ p) (sub _ p) (dis m p diff) (x j-x i)
  intro z mz
  have w : z-x i ∈ V i := mem_image_of_mem _ mz
  rw [e] at w
  rw [show z+(x j-x i)=z-x i+x j by abel]
  exact (shift_mem _ _ _).mp w
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma shiftRigid1041 (S : Finset (Fin n)) (d : Fin n) (k : ℕ) (h : rigid975 S k) :
    rigid975 (shift S d) k := by
  intro a ma b mb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
  rw [sub_sub_sub_cancel_right]
  exact h _ hx _ hy

lemma shiftPolar1041 (S : Finset (Fin n)) (d : Fin n) (h : polar1024 S) :
    polar1024 (shift S d) := by
  obtain ⟨u,mu,t,mt,ne,e⟩ := h
  exact ⟨u-d,mem_image_of_mem _ mu,t-d,mem_image_of_mem _ mt,
    fun z => ne (sub_left_inj.mp z),by rwa [sub_sub_sub_cancel_right]⟩

theorem insert1041 (A : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (polar : polar1024 T) (size : ∀ i ∈ A, 3 ≤ (R i).card)
    (prev : ∀ i ∈ A, (R i).card=3 → rigid975 (R i) 6 ∨ polar1024 (R i))
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n) : False := by
  obtain ⟨D,da,E,ea,large,d,e⟩ :=
    obstruction1029 A R U T ht (.inr polar) size sub cover dis fail locked room
  have empty : E=∅ := eq_empty_of_forall_notMem fun i m =>
    noPolar1034 _ _ _ ht polar (locked i (ea m)) (e i m)
  have small := limit1040 D R U T ht polar (fun i m => prev _ (da m) (d i m).1)
    (fun i m => sub i (da m)) (fun _ m _ p => dis (da m) (da p)) (fun i m => locked i (da m)) d
  rw [empty,card_empty] at large
  omega

theorem polar1041 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (w : Fin n → Fin n) (old : placed V A w)
    (size : ∀ i ∈ A, 3 ≤ (V i).card)
    (prev : ∀ i ∈ A, (V i).card=3 → rigid975 (V i) 6 ∨ polar1024 (V i))
    (t : Fin n) (out : t ∉ A) (ht : (V t).card=3) (polar : polar1024 (V t)) :
    ∃ g, placed V (insert t A) g := by
  by_contra no
  obtain ⟨fail,locked⟩ := stuck981 V A w old t no
  let R := fun i => shift (V i) (w i)
  have eq (i) : (R i).card = (V i).card := shift_size _ _
  refine insert1041 A R (used981 V A w) (V t) ht polar (fun i m => by rw [eq];exact size _ m)
    ?_ (fun i m x p => mem_biUnion.mpr ⟨i,m,p⟩) (fun _ m => m)
    (fun _ m _ p => old _ m _ p) fail locked ?_
  · intro i m h
    rw [eq] at h
    exact (prev i m h).imp (shiftRigid1041 _ _ _) (shiftPolar1041 _ _)
  have b := budget.2.2.2.2.2.2.1
  have l := (sum_le_sum_of_subset (subset_univ (insert t A)) :
    ∑ i ∈ insert t A, tri944 (V i).card ≤ ∑ i, tri944 (V i).card)
  rw [sum_insert out,ht,show tri944 3=42 by rfl,add_comm] at l
  simp only [eq]
  exact l.trans_lt b
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def early1042 (S : Finset (Fin n)) := S.card=3 ∧ rigid975 S 6 ∧ ¬polar1024 S

lemma half1042 (x y : Fin n) (h : 6 • (x-y)=0) : 2 • (3 • x-3 • y)=0 := by
  rw [← smul_sub,← mul_smul]
  exact h

lemma other1042 (T : Finset (Fin n)) (early : early1042 T) (no : ¬rigid975 T 3) :
    ∃ x ∈ T, ∀ y ∈ T, y ≠ x → 3 • (y-x) ≠ 0 := by
  unfold rigid975 at no
  push Not at no
  obtain ⟨u,mu,t,mt,nz⟩ := no
  obtain ⟨v,line,p,q⟩ := third1022 T early.1 t u mt mu (by intro e;simp [e] at nz)
  rw [smul_sub,sub_ne_zero] at nz
  by_cases a : 3 • v=3 • t
  · refine ⟨u,mu,?_⟩
    intro y my ne
    rw [smul_sub,sub_ne_zero]
    simp only [line,mem_insert,mem_singleton] at my
    rcases my with e|e|e
    · rwa [e,ne_comm]
    · exact (ne e).elim
    · rw [e,a];exact nz.symm
  refine ⟨t,mt,?_⟩
  intro y my ne
  rw [smul_sub,sub_ne_zero]
  simp only [line,mem_insert,mem_singleton] at my
  rcases my with e|e|e
  · exact (ne e).elim
  · rwa [e]
  · rwa [e]

lemma antipode1042 (T : Finset (Fin n)) (early : early1042 T) (no : ¬rigid975 T 3) :
    ∃ h : Fin n, h ≠ 0 ∧ 2 • h=0 := by
  unfold rigid975 at no
  push Not at no
  obtain ⟨u,mu,t,mt,nz⟩ := no
  exact ⟨_,nz,by rw [← mul_smul];exact early.2.1 u mu t mt⟩

lemma shape1042 (T : Finset (Fin n)) (early : early1042 T) (no : ¬rigid975 T 3) (h : Fin n)
    (nz : h ≠ 0) (two : 2 • h=0) :
    ∃ x ∈ T, shift T x = insert 0 ((shift (kernel974 n 3) (-h)).erase h) := by
  obtain ⟨x,mx,a⟩ := other1042 T early no
  let V := shift (kernel974 n 3) (-h)
  have mh : h ∈ V := (shift_mem _ _ _).mpr (by
    rw [add_neg_cancel];exact mem_filter.mpr ⟨mem_univ _,smul_zero _⟩)
  refine ⟨x,mx,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z mz
    obtain ⟨y,my,rfl⟩ := mem_image.mp mz
    by_cases e : y=x
    · simp [e]
    have d := early.2.1 y my x mx
    have eq := unique1040 _ _ (a y my e) nz (by rw [← mul_smul];exact d) two
    refine mem_insert.mpr (.inr (mem_erase.mpr ⟨?_,?_⟩))
    · intro w
      exact early.2.2 ⟨y,my,x,mx,e,by rwa [w]⟩
    rw [shift_mem]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← sub_eq_add_neg,smul_sub,eq,show (3:ℕ)=2+1 by decide,succ_nsmul,two,zero_add,sub_self]
  · have z := card_insert_le 0 (V.erase h)
    rw [card_erase_of_mem mh,show V.card=(kernel974 n 3).card from shift_size _ _] at z
    rw [shift_size,early.1]
    have := small974 (n:=n) 3 (by decide)
    exact z.trans (by omega)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma bound1043 (S T : Finset (Fin n)) (k : ℕ) (pos : 0 < k)
    (a : rigid975 S k) (b : rigid975 T k) : (diffSet S T).card ≤ k := by
  rcases (diffSet S T).eq_empty_or_nonempty with e|⟨x,m⟩
  · rw [e,card_empty];omega
  have sub : shift (diffSet S T) x ⊆ kernel974 n k := by
    intro y my
    obtain ⟨z,mz,rfl⟩ := mem_image.mp my
    exact mem_filter.mpr ⟨mem_univ _,diff975 a b z mz x m⟩
  simpa using (card_le_card sub).trans (small974 k pos)

lemma joint1043 (S R T : Finset (Fin n)) :
    diffSet (S ∪ R) T = diffSet S T ∪ diffSet R T := by
  ext x
  simp only [in_diff,mem_union]
  constructor
  · rintro ⟨u,m,h|h⟩
    · exact .inl ⟨u,m,h⟩
    · exact .inr ⟨u,m,h⟩
  rintro (⟨u,m,h⟩|⟨u,m,h⟩)
  · exact ⟨u,m,.inl h⟩
  · exact ⟨u,m,.inr h⟩

lemma save1043 (U Y Z T : Finset (Fin n)) (ht : T.card=3) (t : rigid975 T 6)
    (r : rigid975 (Y ∪ Z) 6) (meet : ¬Disjoint Z U) :
    (diffSet (Y ∪ U) T).card ≤ (diffSet U T).card + 3 := by
  obtain ⟨x,m,p⟩ := not_disjoint_iff.mp meet
  let X := diffSet (Y ∪ Z) T
  have cap : X.card ≤ 6 := bound1043 _ _ _ (by decide) r t
  have sub : diffSet (Y ∪ U) T ⊆ X ∪ diffSet U T := by
    rw [joint1043]
    unfold X
    rw [joint1043]
    exact union_subset_union subset_union_left (Finset.Subset.refl _)
  have low : 3 ≤ (X ∩ diffSet U T).card := by
    rw [← ht]
    apply card_le_card_of_injOn (fun v => x-v) _ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro v mv
    exact mem_inter.mpr ⟨in_diff.mpr ⟨v,mv,by rw [sub_add_cancel];exact mem_union_right _ m⟩,
      in_diff.mpr ⟨v,mv,by simpa using p⟩⟩
  have := card_union_add_card_inter X (diffSet U T)
  have := card_le_card sub
  omega

lemma join1043 (U Y T : Finset (Fin n)) (k : ℕ) (pos : 0 < k)
    (a : rigid975 Y k) (b : rigid975 T k) :
    (diffSet (Y ∪ U) T).card ≤ (diffSet U T).card + k := by
  rw [joint1043,add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (bound1043 _ _ _ pos a b) _)

lemma available1043 (U T : Finset (Fin n)) (room : (diffSet U T).card < n) :
    ∃ d, Disjoint (shift T d) U := by
  obtain ⟨a,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (diffSet U T).card < (univ : Finset (Fin n)).card by simpa)
  refine ⟨-a,disjoint_left.mpr fun x mx m => miss (in_diff.mpr ⟨x+ -a,(shift_mem _ _ _).mp mx,?_⟩)⟩
  rwa [show a+(x+ -a)=x by abel]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma norm1044 (S : Finset (Fin n)) (size : S.card=3) (r : rigid975 S 3) :
    ∃ x, shift S x = kernel974 n 3 := by
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < S.card)
  refine ⟨x,eq_of_subset_of_card_le ?_ (by rw [shift_size,size];exact small974 _ (by decide))⟩
  intro z mz
  obtain ⟨u,mu,rfl⟩ := mem_image.mp mz
  exact mem_filter.mpr ⟨mem_univ _,r _ mu _ m⟩

lemma mate1044 (S R : Finset (Fin n)) (a : early1042 S) (b : early1042 R)
    (same : rigid975 S 3 ↔ rigid975 R 3) (h : Fin n) (nz : h ≠ 0) (two : 2 • h=0)
    (d : Fin n) : ∃ e, Disjoint (shift R e) (shift S d) ∧
      rigid975 (shift R e ∪ shift S d) 6 := by
  have eq : ∃ x y, shift S x=shift R y := by
    by_cases c : rigid975 S 3
    · obtain ⟨x,u⟩ := norm1044 S a.1 c
      obtain ⟨y,v⟩ := norm1044 R b.1 (same.mp c)
      exact ⟨x,y,u.trans v.symm⟩
    obtain ⟨x,_,u⟩ := shape1042 S a c h nz two
    obtain ⟨y,_,v⟩ := shape1042 R b (mt same.mpr c) h nz two
    exact ⟨x,y,u.trans v.symm⟩
  obtain ⟨x,y,g⟩ := eq
  let e := d+y-x-h
  have move (u) (m : u ∈ shift R e) : u+d-h ∈ S := by
    have z : u+e-y ∈ shift R y := mem_image_of_mem _ ((shift_mem _ _ _).mp m)
    rw [← g,shift_mem,show u+e-y+x=u+d-h by unfold e;abel] at z
    exact z
  refine ⟨e,disjoint_left.mpr ?_,?_⟩
  · intro u m p
    have q := (shift_mem _ _ _).mp p
    apply a.2.2
    exact ⟨u+d,q,u+d-h,move u m,by rw [← sub_ne_zero,sub_sub_cancel];exact nz,by simpa using two⟩
  have eqv (u) (m : u ∈ shift R e ∪ shift S d) :
      ∃ s ∈ S, 6 • (u+d)=6 • s := by
    rcases mem_union.mp m with p|p
    · refine ⟨_,move _ p,?_⟩
      have z : 6 • h=0 := by rw [show 6=3*2 by decide,mul_smul,two,smul_zero]
      rw [smul_sub,z,sub_zero]
    exact ⟨_,(shift_mem _ _ _).mp p,rfl⟩
  intro u m v p
  obtain ⟨s,ms,l⟩ := eqv u m
  obtain ⟨t,mt,k⟩ := eqv v p
  rw [← add_sub_add_right_eq_sub u v d,smul_sub,l,k,← smul_sub]
  exact a.2.1 s ms t mt

lemma match1044 (V : I → Finset (Fin n)) (A : Finset I) (big : 3 ≤ A.card) :
    ∃ i ∈ A, ∃ j ∈ A, j ≠ i ∧ (rigid975 (V i) 3 ↔ rigid975 (V j) 3) := by
  classical
  by_contra bad
  have no (i) (m : i ∈ A) (j) (p : j ∈ A) (ne : j ≠ i)
      (e : rigid975 (V i) 3 ↔ rigid975 (V j) 3) := bad ⟨i,m,j,p,ne,e⟩
  let B := A.filter fun i => rigid975 (V i) 3
  have l : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i m j p
    obtain ⟨u,r⟩ := mem_filter.mp m
    obtain ⟨v,s⟩ := mem_filter.mp p
    by_contra ne
    exact no i u j v (Ne.symm ne) (iff_of_true r s)
  have q : (A \ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro i m j p
    obtain ⟨u,r⟩ := mem_sdiff.mp m
    obtain ⟨v,s⟩ := mem_sdiff.mp p
    by_contra ne
    exact no i u j v (Ne.symm ne) (iff_of_false (fun a => r (mem_filter.mpr ⟨u,a⟩))
      (fun a => s (mem_filter.mpr ⟨v,a⟩)))
  have := card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset _ _)
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*} [DecidableEq I]

lemma put1045 (V : I → Finset (Fin n)) (B : Finset I) (w : I → Fin n) (ok : placed V B w)
    (i : I) (out : i ∉ B) (d : Fin n) (free : Disjoint (shift (V i) d) (used981 V B w)) :
    ∃ g, placed V (insert i B) g ∧ used981 V (insert i B) g = shift (V i) d ∪ used981 V B w := by
  have move (s) (m : s ∈ V i) : s+(-d) ∉ used981 V B w :=
    disjoint_left.mp free ((shift_mem _ _ _).mpr (by simpa using m))
  have p := add981 V B w ok i (-d) move
  rw [neg_neg] at p
  refine ⟨_,p,?_⟩
  unfold used981
  rw [Finset.biUnion_insert,Function.update_self]
  congr 1
  apply biUnion_congr rfl
  intro j m
  rw [Function.update_of_ne (show j ≠ i by intro e;exact out (e ▸ m))]

def reserve1045 (m : ℕ) := if m ≤ 1 then 0 else 3*m

lemma charge1045 (A : Finset I) (i : I) (m : i ∈ A)
    (p q n : ℕ) (b : p + reserve1045 A.card < n)
    (le : q ≤ p+3 ∨ A.card ≤ 2 ∧ q ≤ p+6) (ne : (A.erase i).Nonempty) :
    q + reserve1045 (A.erase i).card < n := by
  have := card_pos.mpr ne
  rw [card_erase_of_mem m] at this ⊢
  unfold reserve1045 at *
  split_ifs at * <;> omega

lemma earlyPack1045 (V : I → Finset (Fin n)) (A B : Finset I) (w : I → Fin n)
    (ok : placed V B w) (sep : Disjoint A B)
    (early : ∀ i ∈ A, early1042 (V i))
    (room : ∀ i ∈ A, (diffSet (used981 V B w) (V i)).card + reserve1045 A.card < n) :
    ∃ g, placed V (A ∪ B) g := by
  induction A using Finset.strongInductionOn generalizing B w with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|⟨t,mt⟩
    · exact ⟨w,by simpa [h] using ok⟩
    let U := used981 V B w
    have single (i) (m : i ∈ A) (d : Fin n) (f : Disjoint (shift (V i) d) U)
        (cost : ∀ j ∈ A.erase i,
          (diffSet (shift (V i) d ∪ U) (V j)).card ≤ (diffSet U (V j)).card+3 ∨
          A.card ≤ 2 ∧ (diffSet (shift (V i) d ∪ U) (V j)).card ≤ (diffSet U (V j)).card+6) :
        ∃ g, placed V (A ∪ B) g := by
      obtain ⟨v,p,e⟩ := put1045 V B w ok i (disjoint_left.mp sep m) d f
      have l : A.erase i ∪ insert i B=A ∪ B := by rw [union_insert,← insert_union,insert_erase m]
      rw [← l]
      refine ih _ (erase_ssubset m) _ _ p ?_ (fun _ q => early _ (mem_of_mem_erase q)) ?_
      · exact disjoint_left.mpr fun _ q r => disjoint_left.mp sep (mem_of_mem_erase q)
          ((mem_insert.mp r).resolve_left (mem_erase.mp q).1)
      intro j mj
      rw [e]
      exact charge1045 _ _ m _ _ _ (room j (mem_of_mem_erase mj)) (cost j mj) ⟨j,mj⟩
    have get (i) (m : i ∈ A) : ∃ d, Disjoint (shift (V i) d) U :=
      available1043 U (V i) ((Nat.le_add_right _ _).trans_lt (room _ m))
    by_cases small : A.card ≤ 2
    · obtain ⟨d,f⟩ := get _ mt
      exact single t mt d f fun j mj => .inr ⟨small,join1043 _ _ _ 6 (by decide)
        (shiftRigid1041 _ _ _ (early t mt).2.1) (early j (mem_of_mem_erase mj)).2.1⟩
    by_cases all : ∀ i ∈ A, rigid975 (V i) 3
    · obtain ⟨d,f⟩ := get _ mt
      exact single t mt d f fun j mj => .inl (join1043 _ _ _ 3 (by decide)
        (shiftRigid1041 _ _ _ (all t mt)) (all j (mem_of_mem_erase mj)))
    push Not at all
    obtain ⟨k,mk,r⟩ := all
    obtain ⟨h,nz,two⟩ := antipode1042 _ (early k mk) r
    obtain ⟨i,mi,j,mj,ne,e⟩ := match1044 V A (by omega)
    obtain ⟨d,f⟩ := get _ mi
    obtain ⟨b,dis,joint⟩ := mate1044 _ _ (early i mi) (early j mj) e h nz two d
    by_cases clear : Disjoint (shift (V j) b) U
    swap
    · rw [union_comm] at joint
      exact single i mi d f fun l ml => .inl
        (save1043 _ _ _ _ (early l (mem_of_mem_erase ml)).1
          (early l (mem_of_mem_erase ml)).2.1 joint clear)
    obtain ⟨v,p,eq⟩ := put1045 V B w ok i (disjoint_left.mp sep mi) d f
    have q : j ∉ insert i B := by simp [ne,disjoint_left.mp sep mj]
    obtain ⟨v',p',eq'⟩ := put1045 V _ v p j q b (by rw [eq]; exact disjoint_union_right.mpr ⟨dis,clear⟩)
    let D := (A.erase i).erase j
    have j' : j ∈ A.erase i := mem_erase.mpr ⟨ne,mj⟩
    have un : D ∪ insert j (insert i B) = A ∪ B := by
      unfold D
      rw [union_insert,← insert_union,insert_erase j',union_insert,← insert_union,insert_erase mi]
    rw [← un]
    have sub : D ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    refine ih D (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset mi))
      _ _ p' ?_ (fun l ml => early l (sub ml)) ?_
    · apply disjoint_left.mpr
      intro l ml mb
      exact disjoint_left.mp sep (sub ml)
        ((mem_insert.mp ((mem_insert.mp mb).resolve_left (mem_erase.mp ml).1)).resolve_left
          (mem_erase.mp (mem_of_mem_erase ml)).1)
    intro l ml
    rw [eq',eq,← union_assoc]
    have a := join1043 (used981 V B w) _ _ 6 (by decide) joint (early l (sub ml)).2.1
    have c := room l (sub ml)
    have count : D.card=A.card-2 := by
      unfold D
      rw [card_erase_of_mem j',card_erase_of_mem mi];omega
    unfold reserve1045 at *
    split_ifs at * <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma funds1046 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A B : Finset (Fin n)) (sep : Disjoint A B)
    (low : ∀ i ∈ A, (V i).card=3) (high : ∀ i ∈ B, 4 ≤ (V i).card) :
    3*(∑ i ∈ B, (V i).card) + 3*A.card < n := by
  let f := fun i => tri944 (V i).card + 8*stage953 4 (V i).card
  have highcost (i) (m : i ∈ B) : 42*(V i).card ≤ f i := by
    have := high i m
    unfold f tri944 stage953
    split_ifs <;> omega
  have l := sum_le_sum highcost
  rw [← mul_sum] at l
  have z : (∑ i ∈ A, f i)=A.card*42 := by
    rw [sum_congr rfl (fun i m => show f i=42 by unfold f;rw [low i m];rfl)]
    simp
  have p := sum_le_sum_of_subset (f:=f) (subset_univ (A ∪ B))
  rw [sum_union sep,z] at p
  have all : (∑ i, f i) < 14*n := by
    have a := budget.2.2.2.2.2.2.1
    have b := budget.2.2.2.2.2.2.2 4 (by decide)
    dsimp only at a b
    unfold f
    rw [sum_add_distrib,← mul_sum]
    omega
  omega

theorem initial1046 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A B : Finset (Fin n)) (sep : Disjoint A B)
    (early : ∀ i ∈ A, early1042 (V i)) (high : ∀ i ∈ B, 4 ≤ (V i).card) :
    ∃ g, placed V (A ∪ B) g := by
  obtain ⟨w,ok⟩ := all1014 V budget B high
  have bound := funds1046 V budget A B sep (fun i m => (early _ m).1) high
  apply earlyPack1045 V A B w ok sep early
  intro i mi
  have e : (used981 V B w).card = ∑ j ∈ B, (V j).card := used_size V B w ok
  have cap : (diffSet (used981 V B w) (V i)).card ≤ ((used981 V B w) ×ˢ (V i)).card :=
    card_image_le
  rw [card_product,e,(early i mi).1] at cap
  unfold reserve1045
  split <;> omega

def first1046 (S : Finset (Fin n)) := 3 ≤ S.card ∧
  (S.card=3 → rigid975 S 6 ∨ polar1024 S)

theorem prefix1046 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (L : Finset (Fin n)) (good : ∀ i ∈ L, first1046 (V i)) :
    ∃ w, placed V L w := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases p : ∃ t ∈ L, (V t).card=3 ∧ polar1024 (V t)
    · obtain ⟨t,m,ht,h⟩ := p
      have prior (i) (q : i ∈ L.erase t) := good i (mem_of_mem_erase q)
      obtain ⟨w,ok⟩ := ih _ (erase_ssubset m) prior
      have z := polar1041 V budget _ w ok (fun i q => (prior _ q).1) (fun i q => (prior _ q).2)
        t (notMem_erase _ _) ht h
      rwa [insert_erase m] at z
    let A := L.filter fun i => (V i).card=3
    have sub : A ⊆ L := filter_subset _ _
    have early (i) (m : i ∈ A) : early1042 (V i) := by
      obtain ⟨mi,e⟩ := mem_filter.mp m
      have no : ¬polar1024 (V i) := fun h => p ⟨i,mi,e,h⟩
      exact ⟨e,((good _ mi).2 e).resolve_right no,no⟩
    have high (i) (m : i ∈ L \ A) : 4 ≤ (V i).card := by
      obtain ⟨mi,out⟩ := mem_sdiff.mp m
      have a := (good _ mi).1
      have b : (V i).card ≠ 3 := fun e => out (mem_filter.mpr ⟨mi,e⟩)
      omega
    have z := initial1046 V budget A (L \ A) dis1006 early high
    rwa [union_comm,sdiff_union_of_subset sub] at z
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def load1048 (S U T : Finset G) (x : G) :=
  (hit T S x).card * ((hit T U x).card-1)

lemma slack1048 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T) :
    ∑ x, load1048 S U T x ≤ 5 := by
  have b := slack1031 T U S ht sub
  rw [anchor_count T S (fun x => (hit T U x).card-1)] at b
  have e := (info1032 S U T ht cost).2.2.1
  unfold load1048
  omega

lemma overlap1048 (S U T : Finset G) (ht : T.card=3) (lock : tight S (U \ S) T)
    (exc : exception1027 S U T 3) (size : (diffSet S T).card = 8) :
    ∃ x ∈ cross S (U \ S) T, 2 ≤ (hit T S x).card := by
  let O := U \ S
  by_contra! no
  have b (x : G) :
      share991 (hit T S x).card (hit T O x).card + 3*(if x ∈ cross S O T then 1 else 0) ≤
      6*(if x ∈ diffSet S T then 1 else 0) := by
    have pos := positive966 T S x
    unfold share991
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (cross1003.mp h).1
      have m := (positive966 T O x).mpr (in_diff.mpr (cross1003.mp h).2)
      have := no x h
      rw [if_pos h,if_pos h']
      split_ifs <;> omega
    simp only [h,if_false,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter];simp
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,count,count,size] at le
  have two := (shared1027 S U T ht lock exc.2.1).2.2 exc
  have z : 42 < charge991 S O T := exc.2.2
  unfold charge991 at z
  unfold O at le z
  omega

omit [Fintype G] in
lemma crowd1048 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U)
    (x : G) (mx : x ∈ cross S (U \ S) T) (m : 2 ≤ (hit T S x).card) :
    (∀ v ∈ T, v+x ∈ U) ∧ 4 ≤ load1048 S U T x := by
  obtain ⟨_,u,mu,h⟩ := cross1003.mp mx
  have l : insert u (hit T S x) ⊆ hit T U x := by
    refine insert_subset (mem_filter.mpr ⟨mu,by rw [add_comm];exact (mem_sdiff.mp h).1⟩) ?_
    exact fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,sub (mem_filter.mp a).2⟩
  have z := card_le_card l
  have n : u ∉ hit T S x := fun p => (mem_sdiff.mp h).2 (by rw [add_comm]; exact (mem_filter.mp p).2)
  rw [card_insert_of_notMem n] at z
  have e : hit T U x = T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨fun v mv => (mem_filter.mp (show v ∈ hit T U x by rwa [e])).2,?_⟩
  unfold load1048
  rw [e,ht]
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma neighbor1049 (S U T : Finset G) (ht : T.card=3) (x : G)
    (all : ∀ v ∈ T, v+x ∈ U) (m : 2 ≤ (hit T S x).card) (d p q : G)
    (mp : p ∈ T) (mq : q ∈ T) (ne : p ≠ q) (a : p+d ∈ T) (b : q+d ∈ T) :
    1 ≤ load1048 S U T (x+d) := by
  have two : 1 < (hit T U (x+d)).card := by
    refine one_lt_card.mpr ⟨p,mem_filter.mpr ⟨mp,?_⟩,q,mem_filter.mpr ⟨mq,?_⟩,ne⟩
    · rw [show p+(x+d)=p+d+x by abel]; exact all _ a
    · rw [show q+(x+d)=q+d+x by abel]; exact all _ b
  let V : Finset G := {p+d,q+d}
  have z := card_union_add_card_inter V (hit T S x)
  have size : V.card=2 := card_pair (fun e => ne (add_right_cancel e))
  have sub : V ∪ hit T S x ⊆ T := union_subset
    (insert_subset a (singleton_subset_iff.mpr b)) (filter_subset _ _)
  have := card_le_card sub
  obtain ⟨v,mv⟩ := card_pos.mp (by omega : 0 < (V ∩ hit T S x).card)
  obtain ⟨w,l⟩ := mem_inter.mp mv
  have ok := (mem_filter.mp l).2
  have one : 0 < (hit T S (x+d)).card := by
    simp only [V,mem_insert,mem_singleton] at w
    rcases w with r|r
    · exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mp,by rwa [r,add_right_comm,add_assoc] at ok⟩⟩
    · exact card_pos.mpr ⟨q,mem_filter.mpr ⟨mq,by rwa [r,add_right_comm,add_assoc] at ok⟩⟩
  exact Nat.mul_pos one (by omega)

lemma three1049 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x y z : G) (a : y ≠ x) (b : z ≠ x) (c : z ≠ y) :
    load1048 S U T z + load1048 S U T y + load1048 S U T x ≤ 5 := by
  have h := (sum_le_sum_of_subset (f:=load1048 S U T)
    (subset_univ ({z,y,x} : Finset G))).trans (slack1048 S U T ht sub cost)
  rwa [sum_insert (by simp [c,b]),sum_insert (by simp [a]),sum_singleton,← add_assoc] at h

lemma full1049 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (y a : G) (line : T={y,y+a,y+a+a}) :
    (diffSet S T).card=S.card*T.card := by
  obtain ⟨lock,exc|exc⟩ := cost
  swap
  · rw [exc.1,ht];exact (shared1027 S U T ht lock exc.2.1).2.1 exc |>.1
  have z := (shared1027 S U T ht lock exc.2.1).2.2 exc
  rw [exc.1,ht]
  rcases z with ⟨_,⟨size,_⟩|⟨size,_⟩⟩
  · exact size
  obtain ⟨x,mx,m⟩ := overlap1048 S U T ht lock exc size
  obtain ⟨all,l⟩ := crowd1048 S U T ht sub x mx m
  have my : y ∈ T := by simp [line]
  have mu : y+a ∈ T := by simp [line]
  have mv : y+a+a ∈ T := by simp [line]
  have nz : a ≠ 0 := by
    intro h
    simp [line,h] at ht
  have ne : -a ≠ a := by
    intro h
    have e : y+a+a=y := by rw [add_assoc,neg_eq_iff_add_eq_zero.mp h,add_zero]
    rw [line,e,insert_comm y (y+a),insert_eq_of_mem (mem_singleton_self y)] at ht
    have q := card_insert_le (y+a) ({y} : Finset G)
    rw [card_singleton] at q
    omega
  have u := neighbor1049 S U T ht x all m a y (y+a) my mu (Ne.symm (by simpa using nz)) mu mv
  have v := neighbor1049 S U T ht x all m (-a) (y+a) (y+a+a) mu mv (Ne.symm (by simpa using nz))
    (by simpa using my) (by simpa using mu)
  have b := three1049 S U T ht sub ⟨lock,.inl exc⟩ x (x+a) (x+ -a) (by simpa using nz)
    (by simpa using nz) (fun e => ne (add_left_cancel e))
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def face1050 (S O T : Finset G) (v : G) := (S.filter fun s => s-v ∈ cross S O T).card

lemma faces1050 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (y a : G) (line : T={y,y+a,y+a+a}) :
    face1050 S O T y + face1050 S O T (y+a) + face1050 S O T (y+a+a) ≤
      (cross S O T).card := by
  let V := fun t => (S.filter fun s => s-t ∈ cross S O T).image (fun s => s-t)
  have size (t) : (V t).card = face1050 S O T t :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have sep : Set.PairwiseDisjoint (T : Set G) V := by
    intro u mu v mv ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨s,m,rfl⟩ := mem_image.mp h
    obtain ⟨r,p,e⟩ := mem_image.mp g
    exact ne (separate1022 S T full (s-u) u mu v mv
      (by rw [sub_add_cancel]; exact (mem_filter.mp m).1)
      (by rw [← e,sub_add_cancel];exact (mem_filter.mp p).1))
  have sub : T.biUnion V ⊆ cross S O T := by
    intro x h
    obtain ⟨t,_,p⟩ := mem_biUnion.mp h
    obtain ⟨s,m,rfl⟩ := mem_image.mp p
    exact (mem_filter.mp m).2
  have b := card_le_card sub
  have ne : y ∉ ({y+a,y+a+a} : Finset G) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le (y+a) ({y+a+a} : Finset G)
    rw [card_singleton] at this
    omega
  have q : y+a ∉ ({y+a+a} : Finset G) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le y ({y+a+a} : Finset G)
    rw [card_singleton] at this
    omega
  rw [card_biUnion sep,line,sum_insert ne,sum_insert q,sum_singleton,← add_assoc] at b
  simpa only [size,line] using b

lemma clean1050 (S O T : Finset G) (v : G) (mv : v ∈ T)
    (h : face1050 S O T v=0) (u) (mu : u ∈ T) : u-v ∈ shifts S O T := by
  apply clean_shifts mv _ u mu
  intro s ms p
  have z : 0 < face1050 S O T v := card_pos.mpr ⟨s,mem_filter.mpr ⟨ms,p⟩⟩
  omega

lemma endpoints1050 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (lock : tight S O T) (y a : G) (line : T={y,y+a,y+a+a})
    (v : G) (mv : v ∈ T) (f : y-v-a ∈ shifts S O T) :
    (ends998 S (3 • a) 0).card ≤ face1050 S O T v := by
  have ne : y ∉ ({y+a,y+a+a} : Finset G) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le (y+a) ({y+a+a} : Finset G)
    rw [card_singleton] at this
    omega
  simp only [mem_insert,mem_singleton,not_or] at ne
  apply card_le_card
  intro s m
  obtain ⟨ms,out,_⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨ms,?_⟩
  by_contra no
  have d : s-v ∈ diffSet S T := in_diff.mpr ⟨v,mv,by simpa using ms⟩
  have p : s-v ∈ privateShifts S O T :=
    mem_sdiff.mpr ⟨d,fun h => no (cross1003.mpr ⟨d,in_diff.mp h⟩)⟩
  have e : s-y+a ∈ diffSet S T := private_minus_shifts lock
    (in_diff.mpr ⟨_,f,by rwa [show s-y+a+(y-v-a)=s-v by abel]⟩)
  obtain ⟨w,mw,z⟩ := in_diff.mp e
  have different (u) (mu : u ∈ T) (r : s-y+u ∈ S) : y=u :=
    separate1022 S T full _ y (by simp [line]) u mu (by simpa using ms) r
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with g|g|g
  · rw [g,show s-y+a+y=s-y+(y+a) by abel] at z
    exact ne.1 (different _ (by simp [line]) z)
  · rw [g,show s-y+a+(y+a)=s-y+(y+a+a) by abel] at z
    exact ne.2 (different _ (by simp [line]) z)
  exact out (by rwa [g,show s-y+a+(y+a+a)=s+3 • a by abel] at z)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma axis1051 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (lock : tight S O T) (y a : G) (line : T={y,y+a,y+a+a})
    (many : 1 < (ends998 S (3 • a) 0).card) :
    (-a ∈ shifts S O T → 2 ≤ face1050 S O T y) ∧
    (-(a+a) ∈ shifts S O T → 2 ≤ face1050 S O T (y+a)) := by
  constructor
  · intro h
    exact many.trans_le (endpoints1050 S O T full ht lock y a line y (by simp [line])
      (by simpa using h))
  intro h
  exact many.trans_le (endpoints1050 S O T full ht lock y a line (y+a) (by simp [line])
    (by rwa [show y-(y+a)-a= -(a+a) by abel]))

theorem chain1051 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (y a : G) (line : T={y,y+a,y+a+a}) :
    (ends998 S (3 • a) 0).card ≤ 1 := by
  let O := U \ S
  have full := full1049 S U T ht sub cost y a line
  have small : (cross S O T).card ≤ 3 := by
    rcases cost with ⟨lock,c|c⟩
    · have h := (shared1027 S U T ht lock c.2.1).2.2 c
      unfold O;omega
    have e := (shared1027 S U T ht lock c.2.1).2.1 c
    unfold O;omega
  have lim := (faces1050 S O T full ht y a line).trans small
  by_contra! many
  obtain ⟨l,m⟩ := axis1051 S O T full ht cost.1 y a line many
  have rev : T={y+a+a,y+a+a+ -a,y+a+a+ -a+ -a} := by
    simp only [← sub_eq_add_neg,add_sub_cancel_right,line]
    ext x; simp only [mem_insert,mem_singleton,or_comm,or_assoc]
  have z := turn1000 S (3 • a) 0 (by simp) (fun _ _ _ => rfl)
  rw [← smul_neg] at z
  obtain ⟨r,n⟩ := axis1051 S O T full ht cost.1 (y+a+a) (-a) rev (many.trans_le z)
  rw [neg_neg] at r
  rw [show -(-a+ -a)=a+a by abel,show y+a+a+ -a=y+a by abel] at n
  have A : y ∈ T := by simp [line]
  have B : y+a ∈ T := by simp [line]
  have C : y+a+a ∈ T := by simp [line]
  have lo : face1050 S O T y ≠ 0 := by
    intro e
    have p := r (by rw [show a=y+a-y by abel];exact clean1050 _ _ _ _ A e _ B)
    have q := n (by rw [show a+a=y+a+a-y by abel];exact clean1050 _ _ _ _ A e _ C)
    omega
  have mid : face1050 S O T (y+a) ≠ 0 := by
    intro e
    have p := l (by rw [show -a=y-(y+a) by abel];exact clean1050 _ _ _ _ B e _ A)
    have q := r (by rw [show a=y+a+a-(y+a) by abel];exact clean1050 _ _ _ _ B e _ C)
    omega
  have hi : face1050 S O T (y+a+a) ≠ 0 := by
    intro e
    have p := l (by rw [show -a=y+a-(y+a+a) by abel];exact clean1050 _ _ _ _ C e _ B)
    have q := m (by rw [show -(a+a)=y-(y+a+a) by abel];exact clean1050 _ _ _ _ C e _ A)
    omega
  obtain ⟨t,mt,u,mu,ne,f⟩ := free1031 T U S ht sub (info1032 S U T ht cost).2.2.1
  have k : u-t ∈ shifts S O T := allow1032 (in_diff.mpr ⟨t,mt,by simpa using mu⟩)
    (fun s ms h => f _ ms (mem_sdiff.mp h).1)
  have opts : u-t= -a ∨ u-t= -(a+a) ∨ u-t=a ∨ u-t=a+a := by
    simp only [line,mem_insert,mem_singleton] at mt mu
    rcases mt with e|e|e <;> rcases mu with g|g|g <;> rw [e,g]
    · exact (ne (g.trans e.symm)).elim
    · right;right;left;abel
    · right;right;right;abel
    · left;abel
    · exact (ne (g.trans e.symm)).elim
    · right;right;left;abel
    · right;left;abel
    · left;abel
    · exact (ne (g.trans e.symm)).elim
  rcases opts with w|w|w|w <;> rw [w] at k
  · have := l k;omega
  · have := m k;omega
  · have := r k;omega
  · have := n k;omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma destination1052 (U K : Finset (Fin n)) (nine : K.card=9) (room : 7*U.card+21 ≤ 3*n)
    (low : ∀ x, 3 ≤ (hit K U x).card) (c r : Fin n) :
    ∃ x, x-c ∉ K ∧ (hit K U x).card=3 ∧ (hit K U (x+(r-c))).card ≤ 5 := by
  let f := fun x => (hit K U x).card
  let heavy := fun x => if 6 ≤ f x then 1 else 0
  by_contra! h
  have point (x) : 4+heavy x ≤ f x+heavy (x+(r-c))+(if x-c ∈ K then 1 else 0) := by
    have l : 3 ≤ f x := low x
    have p : x-c ∉ K → f x=3 → 5 < f (x+(r-c)) := h x
    unfold heavy
    by_cases q : x-c ∈ K
    · rw [if_pos q];split_ifs <;> omega
    have := p q
    rw [if_neg q];split_ifs <;> omega
  have mass : (∑ x, f x)=U.card*9 := by
    simpa [f,mul_comm,nine] using (anchor_count K U fun _ => 1).symm
  have edge : (∑ x, if x-c ∈ K then 1 else 0 : ℕ) = 9 := by
    have e : (univ.filter fun x => x-c ∈ K)=shift K (-c) := by
      ext x; simp [sub_eq_add_neg]
    rw [← card_filter,e,shift_size,nine]
  have eq : ∑ x, heavy (x+(r-c))=∑ x, heavy x :=
    Equiv.sum_comp (Equiv.addRight (r-c)) heavy
  have b := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_add_distrib,sum_add_distrib,mass,eq,edge] at b
  omega

lemma nine1052 (U T : Finset (Fin n)) (ht : T.card=3) (y a : Fin n)
    (line : T={y,y+a,y+a+a}) (k : 9 • a=0) (nine : (kernel974 n 9).card=9)
    (fail : ∀ x, x ∈ diffSet U T) (x : Fin n) :
    let V := hit (kernel974 n 9) U x
    3 ≤ V.card ∧ (V.card=3 → ∀ v ∈ V, v+3 • a ∈ V) := by
  let K := kernel974 n 9
  let V := hit K U x
  have move (v) (mv : v ∈ K) : v+a ∈ K :=
    mem_filter.mpr ⟨mem_univ _,by rw [smul_add,(mem_filter.mp mv).2,k,add_zero]⟩
  have all (v) (mv : v ∈ K) : v ∈ V ∨ v+a ∈ V ∨ v+a+a ∈ V := by
    obtain ⟨t,mt,p⟩ := in_diff.mp (fail (v+x-y))
    simp only [line,mem_insert,mem_singleton] at mt
    rcases mt with e|e|e
    · exact .inl (mem_filter.mpr ⟨mv,by rwa [e,sub_add_cancel] at p⟩)
    · exact .inr (.inl (mem_filter.mpr ⟨move _ mv,by
        rwa [e,show v+x-y+(y+a)=v+a+x by abel] at p⟩))
    exact .inr (.inr (mem_filter.mpr ⟨move _ (move _ mv),by
      rwa [e,show v+x-y+(y+a+a)=v+a+a+x by abel] at p⟩))
  have sub : shift K y ⊆ diffSet V T := by
    intro z mz
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mz
    apply in_diff.mpr
    rcases all v mv with e|e|e
    · exact ⟨y,by simp [line],by simpa using e⟩
    · exact ⟨y+a,by simp [line],by rwa [show v-y+(y+a)=v+a by abel]⟩
    exact ⟨y+a+a,by simp [line],by rwa [show v-y+(y+a+a)=v+a+a by abel]⟩
  have l := card_le_card sub
  rw [shift_size,show K.card=9 from nine] at l
  have p : (diffSet V T).card ≤ V.card*T.card := card_image_le.trans (card_product _ _).le
  change 3 ≤ V.card ∧ (V.card=3 → ∀ v ∈ V, v+3 • a ∈ V)
  rw [ht] at p
  refine ⟨by omega,?_⟩
  intro size v mv
  have eq : (diffSet V T).card=V.card*T.card := by rw [ht];omega
  have z : a ≠ 0 := by intro e;simp [line,e] at ht
  have f := separate1022 V T eq (v-y) y (by simp [line])
  have w : y ≠ y+a+a := by
    intro e
    rw [line,← e,insert_comm y (y+a),insert_eq_of_mem (mem_singleton_self y)] at ht
    have q := card_insert_le (y+a) ({y} : Finset (Fin n))
    rw [card_singleton] at q
    omega
  rcases all (v+a) (move _ (mem_filter.mp mv).1) with r|r|r
  · have j := f (y+a) (by simp [line]) (by simpa using mv) (by rwa [show v-y+(y+a)=v+a by abel])
    exact (z (by simpa using j.symm)).elim
  · exact (w (f _ (by simp [line]) (by simpa using mv)
      (by rwa [show v-y+(y+a+a)=v+a+a by abel]))).elim
  rwa [show v+3 • a=v+a+a+a by abel]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma run1053 (C : Finset G) (d : G) (a : d ≠ 0) (b : 2 • d ≠ 0)
    (cycle : ∀ s ∈ C, s+d ∈ C) (x) (mx : x ∈ C) :
    {x,x+d,x+d+d} ⊆ C ∧ ({x,x+d,x+d+d} : Finset G).card=3 := by
  have p := cycle x mx
  have m : x ≠ x+d := Ne.symm (by simpa using a)
  have w : x ≠ x+d+d := Ne.symm (by rw [add_assoc];simpa [two_smul] using b)
  have v : x+d ≠ x+d+d := Ne.symm (by simpa using a)
  exact ⟨insert_subset mx (insert_subset p (singleton_subset_iff.mpr (cycle _ p))),
    by simp [m,w,v]⟩

lemma rigid1053 (C : Finset G) (size : C.card=3) (d : G) (a : d ≠ 0) (b : 2 • d ≠ 0)
    (cycle : ∀ s ∈ C, s+d ∈ C) : rigid975 C 3 := by
  have z := torsion974 C d cycle
  rw [size] at z
  intro u mu x mx
  obtain ⟨p,q⟩ := run1053 C d a b cycle x mx
  have eq := eq_of_subset_of_card_le p (by rw [size,q])
  rw [← eq,mem_insert,mem_insert,mem_singleton] at mu
  rcases mu with r|r|r
  · rw [r,sub_self,smul_zero]
  · rw [r,add_sub_cancel_left,z]
  rw [r,add_assoc,add_sub_cancel_left,smul_add,z,add_zero]

lemma line1053 (T : Finset G) (y a : G) (line : T={y,y+a,y+a+a})
    (q : ℕ) (h : q • a=0) : rigid975 T q := by
  have v (x) (m : x ∈ T) : q • x = q • y := by
    simp only [line,mem_insert,mem_singleton] at m
    rcases m with e|e|e <;> simp only [e,smul_add,h,add_zero]
  intro x mx z mz
  rw [smul_sub,v _ mx,v _ mz,sub_self]

lemma many1053 (S T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (C : Finset G) (sub : C ⊆ S) : (diffSet C T).card=C.card*T.card := by
  have h := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have q : C ×ˢ T ⊆ S ×ˢ T := product_subset_product sub (Finset.Subset.refl _)
  rw [← card_product]
  apply card_image_of_injOn
  intro x hx b hb e
  exact h (q hx) (q hb) e
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma times1054 {G : Type*} [AddCommGroup G] {x : G} (h : 3 • x=0) :
    9 • x=0 := by rw [show 9=3*3 by decide,mul_smul,h,smul_zero]

lemma size1054 (D : Finset (Fin n)) (size : D.card=9) (r : rigid975 D 9) :
    (kernel974 n 9).card=9 := by
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < D.card)
  have p : shift D x ⊆ kernel974 n 9 := by
    intro z mz
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mz
    exact mem_filter.mpr ⟨mem_univ _,r _ mv _ m⟩
  have b := card_le_card p
  rw [shift_size,size] at b
  exact le_antisymm (small974 _ (by decide)) b

lemma choose1054 (U C : Finset (Fin n)) (c r x : Fin n)
    (nine : (kernel974 n 9).card=9) (outside : x-c ∉ kernel974 n 9)
    (rigid : rigid975 C 3) (mc : c ∈ C)
    (three : (hit (kernel974 n 9) U x).card=3)
    (period : rigid975 (hit (kernel974 n 9) U x) 3)
    (five : (hit (kernel974 n 9) U (x+(r-c))).card ≤ 5) :
    ∃ e : Fin n, 9 • e ≠ 0 ∧ r+e ∉ U ∧ ∀ s ∈ C, s+e ∉ U := by
  let K := kernel974 n 9
  let V := hit K U x
  let W := hit K U (x+(r-c))
  have small : (V ∪ W).card < K.card := (card_union_le V W).trans_lt
    (by change V.card=3 at three;change W.card ≤ 5 at five;change K.card=9 at nine;omega)
  obtain ⟨z,mz,w⟩ := exists_mem_notMem_of_card_lt_card small
  have p : 9 • z=0 := (mem_filter.mp mz).2
  refine ⟨x-c+z,?_,?_,?_⟩
  · intro e
    rw [smul_add,p,add_zero] at e
    exact outside (mem_filter.mpr ⟨mem_univ _,e⟩)
  · intro h
    exact w (mem_union_right _ (mem_filter.mpr ⟨mz,by
      rwa [show z+(x+(r-c))=r+(x-c+z) by abel]⟩))
  intro s ms h
  have b : s-c+z ∈ V := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [smul_add,times1054 (rigid _ ms _ mc),p,zero_add]
    rwa [show s-c+z+x=s+(x-c+z) by abel]
  apply w
  apply mem_union_left
  apply filled975 period three b
  rw [show z-(s-c+z)=c-s by abel]
  exact rigid _ mc _ ms

lemma locked1054 (U S C T : Finset (Fin n)) (ht : T.card=3) (r e : Fin n)
    (shape : S=insert r C) (rigid : rigid975 C 3) (rt : rigid975 T 9)
    (lock : tight S (U \ S) T) (large : 7 ≤ (privateShifts S (U \ S) T).card)
    (outside : 9 • e ≠ 0) (single : r+e ∉ U) (rest : ∀ s ∈ C, s+e ∉ U)
    : False := by
  let P := privateShifts S (U \ S) T
  have f (s) (m : s ∈ S) : s+e ∉ U \ S := by
    rw [shape,mem_insert] at m
    rintro h
    rcases m with g|g
    · exact single (by rw [g] at h;exact (mem_sdiff.mp h).1)
    exact rest s g (mem_sdiff.mp h).1
  have sub : P ⊆ diffSet ({r+e} : Finset (Fin n)) T ∪ diffSet ({r} : Finset (Fin n)) T := by
    intro x mx
    obtain ⟨u,mu,m⟩ := in_diff.mp (mem_sdiff.mp mx).1
    rw [shape,mem_insert] at m
    rcases m with d|d
    · exact mem_union_right _ (in_diff.mpr ⟨u,mu,mem_singleton.mpr d⟩)
    obtain ⟨v,mv,s,ms,h⟩ := lock e f x (fun w mw a =>
      (mem_sdiff.mp mx).2 (in_diff.mpr ⟨w,mw,a⟩))
    rw [shape,mem_insert] at ms
    rcases ms with g|g
    · exact mem_union_left _ (in_diff.mpr ⟨v,mv,mem_singleton.mpr (by rw [h,g])⟩)
    apply False.elim
    apply outside
    rw [show e=(x+u-s)+(v-u) by rw [show x+u-s+(v-u)=x+v-s by abel,h,add_sub_cancel_left],
      smul_add,times1054 (rigid _ d _ g),rt v mv u mu,add_zero]
  have z (y : Fin n) : (diffSet ({y} : Finset (Fin n)) T).card ≤ 3 := by
    refine card_image_le.trans ?_
    rw [card_product,ht,card_singleton]
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (z _) (z _)))
  change 7 ≤ P.card at large
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma long1055 (S : Finset G) (d : G) (le : (ends998 S d 0).card ≤ 1) (k : ℕ)
    (room : k < S.card) : ∃ x ∈ S, ∀ j : ℕ, j ≤ k → x+j • d ∈ S := by
  let V := fun i : ℕ => S.filter fun x => ∀ j ∈ range (i+1), x+j • d ∈ S
  have inside (i) : V i ⊆ S := filter_subset _ _
  have bound (i : ℕ) : S.card ≤ (V i).card + i := by
    induction i with
    | zero =>
      have eq : V 0=S := by
        apply filter_true_of_mem
        intro x m j h
        have z : j=0 := by have := mem_range.mp h;omega
        simpa [z] using m
      rw [eq,add_zero]
    | succ i ih =>
      have loss : (V i \ V (i+1)).card ≤ (ends998 S d 0).card := by
        refine card_le_card_of_injOn (fun x => x+i • d) ?_ (fun _ _ _ _ e => add_right_cancel e)
        intro x m
        obtain ⟨p,q⟩ := mem_sdiff.mp m
        obtain ⟨r,h⟩ := mem_filter.mp p
        have out : x+i • d+d ∉ S := by
          intro w
          apply q
          refine mem_filter.mpr ⟨r,?_⟩
          intro j mj
          have := mem_range.mp mj
          by_cases b : j=i+1
          · rwa [b,add_smul,one_smul,← add_assoc]
          exact h j (mem_range.mpr (by omega))
        exact mem_filter.mpr ⟨h i (mem_range.mpr (by omega)),out,by simpa using out⟩
      have z := card_le_card (show V i ⊆ V i \ V (i+1) ∪ V (i+1) by
        intro x m
        by_cases p : x ∈ V (i+1)
        · exact mem_union_right _ p
        exact mem_union_left _ (mem_sdiff.mpr ⟨m,p⟩))
      have := card_union_le (V i \ V (i+1)) (V (i+1))
      omega
  have := bound k
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < (V k).card)
  exact ⟨x,inside _ m,fun j h => (mem_filter.mp m).2 j (mem_range.mpr (by omega))⟩

lemma shape1055 (S : Finset G) (d : G) (a : d ≠ 0) (b : 2 • d ≠ 0)
    (le : (ends998 S d 0).card ≤ 1) (low : 3 ≤ S.card) (hi : S.card ≤ 4) :
    (∃ x, S = if S.card=3 then {x,x+d,x+d+d} else {x,x+d,x+d+d,x+d+d+d}) ∨
    (S.card=4 ∧ 3 • d=0 ∧ ∃ x r, S=insert r {x,x+d,x+d+d}) := by
  obtain ⟨x,m,all⟩ := long1055 S d le (S.card-1) (by omega)
  have f : x+d ∈ S := by simpa using all 1 (by omega)
  have g : x+d+d ∈ S := by simpa only [two_smul,← add_assoc] using all 2 (by omega)
  have sub : ({x,x+d,x+d+d} : Finset G) ⊆ S :=
    insert_subset m (insert_subset f (singleton_subset_iff.mpr g))
  have p : x ≠ x+d := Ne.symm (by simpa using a)
  have q : x ≠ x+d+d := Ne.symm (by rw [add_assoc];simpa [two_smul] using b)
  have u : x+d ≠ x+d+d := Ne.symm (by simpa using a)
  have size : ({x,x+d,x+d+d} : Finset G).card=3 := by simp [p,q,u]
  by_cases three : S.card=3
  · exact .inl ⟨x,by rw [if_pos three]; exact (eq_of_subset_of_card_le sub (by omega)).symm⟩
  have four : S.card=4 := by omega
  by_cases small : 3 • d=0
  · obtain ⟨r,mr,nr⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,x+d,x+d+d} : Finset G).card < S.card by omega)
    exact .inr ⟨four,small,x,r,(eq_of_subset_of_card_le (insert_subset mr sub)
      (by rw [card_insert_of_notMem nr,size,four])).symm⟩
  have j : x+d+d+d ∈ S := by rw [show x+d+d+d=x+3 • d by abel]; exact all 3 (by omega)
  have w : x ≠ x+d+d+d := Ne.symm (by rw [show x+d+d+d=x+3 • d by abel];simpa using small)
  have r : x+d ≠ x+d+d+d := Ne.symm (by rw [add_assoc (x+d)];simpa [two_smul] using b)
  have t : x+d+d ≠ x+d+d+d := Ne.symm (by simpa using a)
  refine .inl ⟨x,?_⟩
  rw [if_neg three]
  exact (eq_of_subset_of_card_le
    (insert_subset m (insert_subset f (insert_subset g (singleton_subset_iff.mpr j))))
    (by simp [four,p,q,u,w,r,t])).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def ap1056 (T : Finset (Fin n)) := ∃ y a, T={y,y+a,y+a+a}

theorem form1056 (S U T : Finset (Fin n)) (ht : T.card=3) (far : ¬rigid975 T 6)
    (y a : Fin n) (line : T={y,y+a,y+a+a})
    (fail : ∀ x, x ∈ diffSet U T) (room : 7*U.card+21 ≤ 3*n)
    (sub : S ⊆ U) (cost : over1032 S U T) :
    ∃ x, let d := 3 • a
         S = if S.card=3 then {x,x+d,x+d+d} else {x,x+d,x+d+d,x+d+d+d} := by
  let d := 3 • a
  have b : 2 • d ≠ 0 := by
    intro w
    unfold d at w
    rw [← mul_smul] at w
    exact far (line1053 T y a line 6 w)
  have z : d ≠ 0 := fun e => b (by rw [e,smul_zero])
  obtain ⟨lo,hi,_,large⟩ := info1032 S U T ht cost
  rcases shape1055 S d z b (chain1051 S U T ht sub cost y a line) lo hi
    with h|⟨size,q,c,r,shape⟩
  · exact h
  exfalso
  let C : Finset (Fin n) := {c,c+d,c+d+d}
  have eq : S=insert r C := shape
  have mc : c ∈ C := by simp [C]
  have cycle (s) (m : s ∈ C) : s+d ∈ C := by
    simp only [C,mem_insert,mem_singleton] at m
    rcases m with e|e|e
    · simp [C,e]
    · simp [C,e]
    · rw [e,show c+d+d+d=c+3 • d by abel,q,add_zero];exact mc
  have cs : C.card=3 := (run1053 C d z b cycle c mc).2
  have rc := rigid1053 C cs d z b cycle
  have k : 9 • a=0 := by unfold d at q;rw [← mul_smul] at q;exact q
  have rt := line1053 T y a line 9 k
  have full := many1053 _ _ (full1049 S U T ht sub cost y a line) C
    (by rw [eq];exact subset_insert _ _)
  rw [cs,ht] at full
  have nine := size1054 _ full (diff975 (fun u m v p => times1054 (rc u m v p)) rt)
  have localInfo := nine1052 U T ht y a line k nine fail
  obtain ⟨x,out,three,five⟩ := destination1052 U _ nine room (fun w => (localInfo w).1) c r
  have period := rigid1053 _ three d z b ((localInfo x).2 three)
  obtain ⟨e,ne,one,rest⟩ := choose1054 U C c r x nine out rc mc three period five
  exact locked1054 U S C T ht r e eq rc rt cost.1 (by omega) ne one rest

lemma distinct1056 (S R T U : Finset (Fin n)) (ht : T.card=3) (far : ¬rigid975 T 6)
    (ap : ap1056 T) (fail : ∀ x, x ∈ diffSet U T) (room : 7*U.card+21 ≤ 3*n)
    (sub : S ⊆ U) (sub' : R ⊆ U) (cost : over1032 S U T) (cost' : over1032 R U T)
    (same : S.card=R.card) (dis : Disjoint S R) : False := by
  obtain ⟨y,a,line⟩ := ap
  obtain ⟨x,f⟩ := form1056 S U T ht far y a line fail room sub cost
  obtain ⟨w,g⟩ := form1056 R U T ht far y a line fail room sub' cost'
  dsimp only at f g
  rw [same] at f
  apply avoid1032 S R T U ht cost cost' sub' dis (w-x)
  intro z mz
  rw [f] at mz
  rw [g]
  by_cases e : R.card=3
  · rw [if_pos e,mem_insert,mem_insert,mem_singleton] at mz ⊢
    rcases mz with h|h|h <;> rw [h]
    · left;abel
    · right;left;abel
    · right;right;abel
  rw [if_neg e,mem_insert,mem_insert,mem_insert,mem_singleton] at mz ⊢
  rcases mz with h|h|h|h <;> rw [h]
  · left;abel
  · right;left;abel
  · right;right;left;abel
  · right;right;right;abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem insert1057 (A : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (far : ¬rigid975 T 6) (ap : ap1056 T)
    (size : ∀ i ∈ A, 3 ≤ (R i).card)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n) : False := by
  have cap : 7*U.card+21 ≤ 3*n := by
    have le := (card_le_card cover).trans card_biUnion_le
    have c := sum_le_sum (s:=A) (f:=fun i => 14*(R i).card) (g:=fun i => tri944 (R i).card)
      (by intro i m;have := size i m;unfold tri944;split_ifs <;> omega)
    rw [← mul_sum] at c
    omega
  have one (D : Finset I) (da : D ⊆ A) (k : ℕ) (kind : k=3 ∨ k=4)
      (bad : ∀ i ∈ D, exception1027 (R i) U T k) : D.card ≤ 1 := by
    have priorCost (i) (m : i ∈ D) : over1032 (R i) U T := by
      refine ⟨locked i (da m),?_⟩
      rcases kind with rfl|rfl
      · exact .inl (bad i m)
      · exact .inr (bad i m)
    apply card_le_one.mpr
    intro i p j q
    by_contra ne
    exact distinct1056 _ _ _ _ ht far ap fail cap (sub i (da p)) (sub j (da q))
      (priorCost i p) (priorCost j q) ((bad i p).1.trans (bad j q).1.symm) (dis (da p) (da q) ne)
  obtain ⟨D,da,E,ea,large,d,e⟩ :=
    obstruction1029 A R U T ht (.inl far) size sub cover dis fail locked room
  have l := one D da 3 (.inl rfl) d
  have r := one E ea 4 (.inr rfl) e
  omega

def middle1057 (n : ℕ) [NeZero n] : Prop :=
  ∀ V : Fin n → Finset (Fin n), budget953 (fun x => (V x).card) →
    ∀ A : Finset (Fin n), (∀ i ∈ A, 3 ≤ (V i).card ∧
      ((V i).card=3 → rigid975 (V i) 6 ∨ ¬ap1056 (V i))) → ∃ w, placed V A w

theorem layer1057 (m : middle1057 n) : layer983 n 3 := by
  classical
  intro V _ budget _
  suffices ∀ L : Finset (Fin n), (∀ i ∈ L, 3 ≤ (V i).card) → ∃ w, placed V L w from
    this _ fun i mi => (mem_filter.mp mi).2
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro big
    by_cases h : ∃ t ∈ L, (V t).card=3 ∧ ¬rigid975 (V t) 6 ∧ ap1056 (V t)
    swap
    · refine m V budget L fun i mi => ⟨big _ mi,fun e => ?_⟩
      by_cases r : rigid975 (V i) 6
      · exact .inl r
      exact .inr (fun ap => h ⟨i,mi,e,r,ap⟩)
    obtain ⟨t,mt,ht,far,ap⟩ := h
    let A := L.erase t
    obtain ⟨w,ok⟩ := ih A (erase_ssubset mt) (fun _ q => big _ (mem_of_mem_erase q))
    by_contra no
    have z : ¬∃ g, placed V (insert t A) g := by rwa [show A=L.erase t from rfl,insert_erase mt]
    obtain ⟨fail,locked⟩ := stuck981 V A w ok t z
    let R := fun i => shift (V i) (w i)
    have eq (i) : (R i).card = (V i).card := shift_size _ _
    refine insert1057 A R (used981 V A w) (V t) ht far ap
      (fun i mi => by rw [eq];exact big _ (mem_of_mem_erase mi))
      (fun i mi x p => mem_biUnion.mpr ⟨i,mi,p⟩) (fun _ p => p) (fun _ p _ q => ok _ p _ q)
      fail locked ?_
    have l := (sum_le_sum_of_subset (subset_univ (insert t A)) :
      ∑ i ∈ insert t A, tri944 (V i).card ≤ ∑ i, tri944 (V i).card)
    rw [sum_insert (show t ∉ A from notMem_erase _ _),ht,show tri944 3=42 by rfl,add_comm] at l
    simp only [eq]
    exact l.trans_lt budget.2.2.2.2.2.2.1
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def hard1058 (T : Finset (Fin n)) :=
  T.card=3 ∧ ¬rigid975 T 6 ∧ ¬polar1024 T ∧ ¬ap1056 T

lemma keep1058 (T : Finset (Fin n)) (d : Fin n) (no : ¬ap1056 T) : ¬ap1056 (shift T d) := by
  rintro ⟨y,a,e⟩
  apply no
  refine ⟨y+d,a,?_⟩
  ext x
  have eq : x-d ∈ shift T d ↔ x ∈ T := by simp
  rw [← eq,e,mem_insert,mem_insert,mem_singleton,mem_insert,mem_insert,mem_singleton,
    sub_eq_iff_eq_add,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_right_comm y a d,
    show y+a+a+d=y+d+a+a by abel]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def safe1063 (S O T : Finset G) := S \ (dirt993 S O T).image Prod.fst

omit [Fintype G] in
lemma core1063 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card) :
    S.card ≤ (safe1063 S O T).card+(cross S O T).card := by
  let D := dirt993 S O T
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have d : D.card ≤ (cross S O T).card :=
    card_le_card_of_injOn (fun p => p.1-p.2) (fun _ m => (mem_filter.mp m).2)
      (fun _ m _ n h => k (mem_filter.mp m).1 (mem_filter.mp n).1 h)
  have sub : D.image Prod.fst ⊆ S := by
    intro x h
    obtain ⟨p,m,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp m).1).1
  have eq : (safe1063 S O T).card+(D.image Prod.fst).card=S.card :=
    card_sdiff_add_card_eq_card sub
  have l : (D.image Prod.fst).card ≤ D.card := card_image_le
  omega

lemma force1063 (S O T : Finset G) (lock : tight S O T)
    (t : G) (mt : t ∈ clean962 S O T) (s : G) (m : s ∈ safe1063 S O T)
    (u : G) (mu : u ∈ T) (v : G) (mv : v ∈ T) :
    s-u-(v-t) ∈ diffSet S T := by
  obtain ⟨ms,no⟩ := mem_sdiff.mp m
  have x : s-u ∈ diffSet S T := in_diff.mpr ⟨u,mu,by simpa using ms⟩
  have p : s-u ∈ privateShifts S O T := by
    refine mem_sdiff.mpr ⟨x,fun h => no (mem_image.mpr ⟨(s,u),?_,rfl⟩)⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ms,mu⟩,cross1003.mpr ⟨x,in_diff.mp h⟩⟩
  obtain ⟨a,c⟩ := mem_filter.mp mt
  exact private_minus_shifts lock (in_diff.mpr ⟨_,clean_shifts a c _ mv,by simpa using p⟩)

lemma shape1063 (S O T : Finset G) (lock : tight S O T)
    (full : (diffSet S T).card=S.card*T.card)
    (t u v : G) (mt : t ∈ clean962 S O T) (line : T={t,u,v})
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) (s : G) (m : s ∈ safe1063 S O T) :
    s-((u-t)+(v-t)) ∈ S ∧ s-((u-v)+(u-t)) ∈ S := by
  have ms := (mem_sdiff.mp m).1
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have h := (mem_filter.mp mt).1
  have skip (w) (mw : w ∈ T) (ne : w ≠ t) : s-w+t ∉ S :=
    fun p => ne (separate1022 S T full (s-w) w mw t h (by simpa using ms) p)
  have first : s-((u-t)+(v-t)) ∈ S := by
    obtain ⟨w,mw,p⟩ := in_diff.mp (force1063 S O T lock t mt s m u mu v mv)
    simp only [line,mem_insert,mem_singleton] at mw
    rcases mw with e|e|e
    · rwa [e,show s-u-(v-t)+t=s-((u-t)+(v-t)) by abel] at p
    · exact (skip v mv b (by rwa [e,show s-u-(v-t)+u=s-v+t by abel] at p)).elim
    exact (skip u mu a (by rwa [e,show s-u-(v-t)+v=s-u+t by abel] at p)).elim
  refine ⟨first,?_⟩
  obtain ⟨w,mw,p⟩ := in_diff.mp (force1063 S O T lock t mt s m u mu u mu)
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with e|e|e
  · apply False.elim
    apply c
    apply separate1022 S T full (s-((u-t)+(v-t))-u) v mv u mu
    · rwa [e,show s-u-(u-t)+t=s-((u-t)+(v-t))-u+v by abel] at p
    · rwa [sub_add_cancel]
  · exact (skip u mu a (by rwa [e,show s-u-(u-t)+u=s-u+t by abel] at p)).elim
  rwa [e,show s-u-(u-t)+v=s-((u-v)+(u-t)) by abel] at p
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma twins1064 (S : Finset G) (size : S.card=4) (d : G)
    (a : d ≠ 0) (b : 2 • d ≠ 0) (c : 3 • d ≠ 0)
    (x y : G) (ne : x ≠ y) (m : x ∈ S) (p : x+d ∈ S) (q : x+d+d ∈ S)
    (l : y ∈ S) (u : y+d ∈ S) (v : y+d+d ∈ S) :
    ∃ r, S={r,r+d,r+d+d,r+d+d+d} := by
  let V := S \ ends998 S d 0
  have good (z) (w : z ∈ S) (h : z+d ∈ S) : z ∈ V :=
    mem_sdiff.mpr ⟨w,fun e => (mem_filter.mp e).2.1 h⟩
  have f : x ∈ V := good x m p
  have g : x+d ∈ V := good _ p q
  have j : y ∈ V := good y l u
  have k : y+d ∈ V := good _ u v
  have z : 3 ≤ V.card := by
    have xi : x+d ≠ x := by simpa using a
    by_cases h : y=x+d
    · have r : y+d ≠ x := by rw [h,add_assoc];simpa [two_smul] using b
      have t : y+d ≠ x+d := fun e => ne (add_right_cancel e).symm
      have w := card_le_card (insert_subset k (insert_subset g (singleton_subset_iff.mpr f)))
      simpa [r,t,xi] using w
    have w := card_le_card (insert_subset j (insert_subset g (singleton_subset_iff.mpr f)))
    simpa [h,ne.symm,xi] using w
  have l' : V.card + (ends998 S d 0).card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rcases shape1055 S d a b (by omega) (by omega) size.le with ⟨r,w⟩|⟨_,bad,_⟩
  · exact ⟨r,by simpa only [size,if_neg (by decide : ¬(4:ℕ)=3)] using w⟩
  exact (c bad).elim

lemma quad1064 (S : Finset G) (size : S.card=4) (d e : G)
    (a : d ≠ 0) (b : e ≠ 0) (c : d+e ≠ 0) (ne : d ≠ e)
    (s : G) (m : s ∈ S) (p : s+d ∈ S) (q : s+e ∈ S) (l : s+(d+e) ∈ S) :
    S={s,s+d,s+e,s+(d+e)} := by
  have f : s ≠ s+d := Ne.symm (by simpa using a)
  have g : s ≠ s+e := Ne.symm (by simpa using b)
  have w : s ≠ s+(d+e) := Ne.symm (by simpa using c)
  have k : s+d ≠ s+e := fun h => ne (add_left_cancel h)
  have r : s+d ≠ s+(d+e) := Ne.symm (by rw [← add_assoc];simpa using b)
  have t : s+e ≠ s+(d+e) := Ne.symm (by rw [add_comm d,← add_assoc];simpa using a)
  exact (eq_of_subset_of_card_le
    (insert_subset m (insert_subset p (insert_subset q (singleton_subset_iff.mpr l))))
    (by simp [size,f,g,w,k,r,t])).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def ray1065 (t u v : Fin n) := -((u-v)+(u-t))

lemma nonzero1065 (T : Finset (Fin n)) (hard : hard1058 T)
    (t u v : Fin n) (line : T={t,u,v}) : ray1065 t u v ≠ 0 := by
  intro e
  have q := neg_eq_zero.mp e
  apply hard.2.2.2
  refine ⟨t,u-t,?_⟩
  rw [show t+(u-t)+(u-t)=v by rw [show t+(u-t)+(u-t)=v+((u-v)+(u-t)) by abel,q,add_zero],
    add_sub_cancel,line]

lemma sum1065 (t u v : Fin n) : ray1065 t u v+ray1065 t v u = -((u-t)+(v-t)) := by
  unfold ray1065
  abel

lemma order1065 (T : Finset (Fin n)) (hard : hard1058 T)
    (t u v : Fin n) (line : T={t,u,v}) (e : ray1065 t u v=ray1065 t v u) :
    3 • ray1065 t u v ≠ 0 := by
  intro h
  have q : 3 • (u-v)=0 := by
    rw [show 3 • (u-v)=ray1065 t v u-ray1065 t u v by unfold ray1065;abel,e,sub_self]
  have p : 3 • (u-t)=0 := by
    rw [show (3 • (u-t) : Fin n)= -(3 • ray1065 t u v : Fin n)-3 • (u-v) by unfold ray1065;abel,h,q]
    simp
  have same (x) (m : x ∈ T) : 3 • x = 3 • t := by
    rw [smul_sub,sub_eq_zero] at p q
    simp only [line,mem_insert,mem_singleton] at m
    rcases m with l|l|l
    · rw [l]
    · rw [l,p]
    rw [l,← q,p]
  apply hard.2.1
  intro x mx y my
  rw [show 6=2*3 by decide,mul_smul,smul_sub,same x mx,same y my,sub_self,smul_zero]

def pattern1065 (d e : Fin n) :=
  if d=e then ({0,d,d+d,d+d+d} : Finset (Fin n)) else {0,d,e,d+e}

lemma normal1065 (S U T : Finset (Fin n)) (hard : hard1058 T)
    (lock : tight S (U \ S) T) (exp : exception1027 S U T 4)
    (t u v : Fin n) (mt : t ∈ clean962 S (U \ S) T) (line : T={t,u,v})
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) :
    ∃ r, shift S r = pattern1065 (ray1065 t u v) (ray1065 t v u) := by
  let d := ray1065 t u v
  let e := ray1065 t v u
  have da : d ≠ 0 := nonzero1065 T hard _ _ _ line
  have eb : e ≠ 0 := nonzero1065 T hard _ _ _ (by rw [line,pair_comm u v])
  have sum : d+e ≠ 0 := by
    intro w
    have q := neg_eq_zero.mp ((sum1065 t u v).symm.trans w)
    apply hard.2.2.2
    refine ⟨u,t-u,?_⟩
    rw [show u+(t-u)+(t-u)=v by rw [show u+(t-u)+(t-u)=v-((u-t)+(v-t)) by abel,q,sub_zero],
      add_sub_cancel,line,insert_comm u t]
  obtain ⟨size,busy,_⟩ := (shared1027 S U T hard.1 lock exp.2.1).2.1 exp
  have full : (diffSet S T).card=S.card*T.card := by rw [size,hard.1,exp.1]
  have h := core1063 S (U \ S) T full
  rw [exp.1,busy] at h
  obtain ⟨x,m,y,p,ne⟩ := one_lt_card.mp
    (show 1 < (safe1063 S (U \ S) T).card by omega)
  have f (s) (ms : s ∈ safe1063 S (U \ S) T) :
      s ∈ S ∧ s+d ∈ S ∧ s+e ∈ S ∧ s+(d+e) ∈ S := by
    obtain ⟨l,r⟩ := shape1063 S _ T lock full t u v mt line a b c s ms
    have w := (shape1063 S _ T lock full t v u mt (by rw [line,pair_comm u v]) b a c.symm s ms).2
    rw [show d+e= -((u-t)+(v-t)) from sum1065 _ _ _]
    rw [sub_eq_add_neg s] at r w l
    exact ⟨(mem_sdiff.mp ms).1,r,w,l⟩
  obtain ⟨mx,dx,ex,sx⟩ := f x m
  change ∃ r, shift S r = pattern1065 d e
  by_cases eq : d=e
  · obtain ⟨my,dy,_,sy⟩ := f y p
    rw [← eq,← add_assoc] at sx sy
    obtain ⟨r,z⟩ := twins1064 S exp.1 d da (by rw [two_smul];rwa [← eq] at sum)
      (order1065 T hard _ _ _ line eq) x y ne mx dx sx my dy sy
    refine ⟨r,?_⟩
    ext w
    rw [shift_mem,z,pattern1065,if_pos eq,show r+d+d+d=d+d+d+r by abel,
      show r+d+d=d+d+r by abel,show r+d=d+r by abel]
    simp
  refine ⟨x,?_⟩
  have z := quad1064 S exp.1 d e da eb sum eq x mx dx ex sx
  ext w
  rw [shift_mem,z,pattern1065,if_neg eq,show x+d=d+x by abel,
    show x+e=e+x by abel,show x+(d+e)=d+e+x by abel]
  simp
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma inside1066 {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {S O T : Finset G} {t : G} (m : t ∈ clean962 S O T) : t ∈ T := (mem_filter.mp m).1

theorem three1066 (T U : Finset (Fin n)) (R : I → Finset (Fin n)) (E : Finset I)
    (hard : hard1058 T) (sub : ∀ i ∈ E, R i ⊆ U) (dis : Set.PairwiseDisjoint (E : Set I) R)
    (lock : ∀ i ∈ E, tight (R i) (U \ R i) T)
    (bad : ∀ i ∈ E, exception1027 (R i) U T 4) : E.card ≤ 3 := by
  have pick (i : I) : ∃ t, i ∈ E → t ∈ clean962 (R i) (U \ R i) T := by
    by_cases m : i ∈ E
    · have h := bad i m
      obtain ⟨size,busy,_⟩ := (shared1027 (R i) U T hard.1 (lock i m) h.2.1).2.1 h
      have l := many1034 (R i) (U \ R i) T (by rw [size,h.1,hard.1])
      rw [hard.1,busy] at l
      obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < (clean962 (R i) (U \ R i) T).card)
      exact ⟨t,fun _ => mt⟩
    exact ⟨0,fun c => (m c).elim⟩
  choose t clean using pick
  have mem (i) (m : i ∈ E) := inside1066 (clean i m)
  apply le_trans _ hard.1.le
  refine card_le_card_of_injOn t (fun i m => mem i m) ?_
  intro i m j p e
  by_contra ne
  obtain ⟨u,mu,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t i} : Finset (Fin n)).card < T.card by rw [card_singleton,hard.1];decide)
  rw [mem_singleton] at nz
  obtain ⟨v,line,b,c⟩ := third1022 T hard.1 _ _ (mem i m) mu nz
  obtain ⟨x,l⟩ := normal1065 _ _ _ hard (lock _ m) (bad _ m) _ _ _ (clean _ m) line nz b c
  obtain ⟨y,r⟩ := normal1065 _ _ _ hard (lock _ p) (bad _ p) _ _ _
    (show t i ∈ clean962 (R j) (U \ R j) T by rw [e];exact clean _ p) line nz b c
  have cost (k) (q : k ∈ E) : over1032 (R k) U T := ⟨lock _ q,.inr (bad _ q)⟩
  apply avoid1032 _ _ _ _ hard.1 (cost i m) (cost j p) (sub _ p) (dis m p ne) (y-x)
  intro z mz
  have w : z-x ∈ shift (R i) x := mem_image_of_mem _ mz
  rw [l,← r,shift_mem,show z-x+y=z+(y-x) by abel] at w
  exact w
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma order1068 (T : Finset (Fin n)) (hard : hard1058 T)
    (t u v : Fin n) (line : T={t,u,v}) (e : ray1065 t u v=ray1065 t v u) :
    6 • ray1065 t u v ≠ 0 := by
  intro h
  have q : 6 • (u-v)=0 := by
    rw [show 6 • (u-v)=2 • (ray1065 t v u-ray1065 t u v) by unfold ray1065;abel,e,sub_self,smul_zero]
  have p : 6 • (u-t)=0 := by
    rw [show (6 • (u-t) : Fin n)= -(6 • ray1065 t u v : Fin n)-6 • (u-v) by unfold ray1065;abel,h,q]
    simp
  have same (x) (m : x ∈ T) : 6 • x = 6 • t := by
    rw [smul_sub,sub_eq_zero] at p q
    simp only [line,mem_insert,mem_singleton] at m
    rcases m with l|l|l
    · rw [l]
    · rw [l,p]
    rw [l,← q,p]
  apply hard.2.1
  intro x mx y my
  rw [smul_sub,same x mx,same y my,sub_self]

theorem loss1068 (S U T : Finset (Fin n)) (hard : hard1058 T)
    (lock : tight S (U \ S) T) (exp : exception1027 S U T 3)
    (ord : rigid975 S 6 ∨ ¬ap1056 S)
    (full : (diffSet S T).card=9) :
    (cross S (U \ S) T).card=3 := by
  have small := (shared1027 S U T hard.1 lock exp.2.1).2.2 exp
  by_contra no
  have low : (cross S (U \ S) T).card ≤ 2 := by omega
  have eq : (diffSet S T).card=S.card*T.card := by rw [full,exp.1,hard.1]
  have l := many1034 S (U \ S) T eq
  have r := core1063 S (U \ S) T eq
  rw [hard.1] at l
  rw [exp.1] at r
  obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < (clean962 S (U \ S) T).card)
  obtain ⟨x,mx⟩ := card_pos.mp (by omega : 0 < (safe1063 S (U \ S) T).card)
  obtain ⟨u,mu,a⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset (Fin n)).card < T.card by rw [card_singleton,hard.1];decide)
  rw [mem_singleton] at a
  obtain ⟨v,line,b,c⟩ := third1022 T hard.1 _ _ (inside1066 mt) mu a
  let d := ray1065 t u v
  let e := ray1065 t v u
  have da : d ≠ 0 := nonzero1065 T hard _ _ _ line
  have eb : e ≠ 0 := nonzero1065 T hard _ _ _ (by rw [line,pair_comm u v])
  have sum : d+e ≠ 0 := by
    intro w
    have q := neg_eq_zero.mp ((sum1065 t u v).symm.trans w)
    apply hard.2.2.2
    refine ⟨u,t-u,?_⟩
    rw [show u+(t-u)+(t-u)=v by rw [show u+(t-u)+(t-u)=v-((u-t)+(v-t)) by abel,q,sub_zero],
      add_sub_cancel,line,insert_comm u t]
  have m := (mem_sdiff.mp mx).1
  obtain ⟨h,p⟩ := shape1063 S _ T lock eq t u v mt line a b c x mx
  have q := (shape1063 S _ T lock eq t v u mt (by rw [line,pair_comm u v]) b a c.symm x mx).2
  rw [sub_eq_add_neg x] at h p q
  rw [← sum1065] at h
  change x+d ∈ S at p
  change x+e ∈ S at q
  change x+(d+e) ∈ S at h
  have i : x ≠ x+d := Ne.symm (by simpa using da)
  have j : x ≠ x+(d+e) := Ne.symm (by simpa using sum)
  have k : x+d ≠ x+(d+e) := Ne.symm (by rw [← add_assoc];simpa using eb)
  have shape : S={x,x+d,x+(d+e)} :=
    (eq_of_subset_of_card_le (insert_subset m (insert_subset p (singleton_subset_iff.mpr h)))
      (by simp [exp.1,i,j,k])).symm
  have same : d=e := by
    rw [shape,mem_insert,mem_insert,mem_singleton] at q
    rcases q with w|w|w
    · exact (eb (by simpa using w)).elim
    · exact (add_left_cancel w).symm
    · exact (da (add_right_cancel ((add_left_cancel w).symm.trans (zero_add e).symm))).elim
  have six := ord.resolve_right (fun nap => nap ⟨x,d,by rwa [← same,← add_assoc] at shape⟩)
  have z := six _ p _ m
  rw [add_sub_cancel_left] at z
  exact order1068 T hard _ _ _ line same z
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def fee1069 (S T : Finset (Fin n)) := if (diffSet S T).card=8 then 1 else 3

open scoped Classical in
theorem cost1069 (S U T : Finset (Fin n)) (hard : hard1058 T) (lo : 3 ≤ S.card)
    (lock : tight S (U \ S) T) (ord : S.card=3 → rigid975 S 6 ∨ ¬ap1056 S) :
    charge991 S (U \ S) T ≤ tri944 S.card + 12*(if high1026 S U T then 1 else 0)
      + (if exception1027 S U T 3 then fee1069 S T else 0)
      + 3*(if exception1027 S U T 4 then 1 else 0) := by
  by_cases c : exception1027 S U T 3
  swap
  · simpa only [if_neg c,mul_zero] using cost1028 S U T hard.1 lo lock
  have h := cost1027 S _ T hard.1 (dis1006 (U:=U))
  have p := (shared1027 S U T hard.1 lock c.2.1).2.2 c
  rw [hard.1,c.1] at h
  rw [if_pos c,c.1,show tri944 3=42 by rfl]
  unfold fee1069
  rcases p.2 with ⟨x,_⟩|⟨x,b,_⟩
  · have := loss1068 S U T hard lock c (ord c.1) x
    rw [if_neg (show (diffSet S T).card≠8 by omega)]
    omega
  rw [if_pos x]
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def bound1070 (n : ℕ) [NeZero n] : Prop :=
  ∀ (T U : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (D : Finset (Fin n)),
    hard1058 T → 7*U.card+21 ≤ 3*n → (∀ x, x ∈ diffSet U T) →
    (∀ i ∈ D, R i ⊆ U) → Set.PairwiseDisjoint (↑(D) : Set (Fin n)) R →
    (∀ i ∈ D, tight (R i) (U \ R i) T) →
    (∀ i ∈ D, exception1027 (R i) U T 3 ∧ (rigid975 (R i) 6 ∨ ¬ap1056 (R i))) →
    (∑ i ∈ D, fee1069 (R i) T) ≤ 21

theorem reduce1070 (bound : bound1070 n) : middle1057 n := by
  classical
  intro V budget L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro good
    by_cases h : ∃ t ∈ L, hard1058 (V t)
    swap
    · refine prefix1046 V budget L fun i mi => ⟨(good i mi).1,fun e => ?_⟩
      by_cases f : rigid975 (V i) 6
      · exact .inl f
      right
      by_contra no
      exact h ⟨i,mi,e,f,no,((good i mi).2 e).resolve_left f⟩
    obtain ⟨t,mt,hard⟩ := h
    have ht := hard.1
    let A := L.erase t
    obtain ⟨w,ok⟩ := ih A (erase_ssubset mt) (fun _ q => good _ (mem_of_mem_erase q))
    by_contra no
    have z : ¬∃ g, placed V (insert t A) g := by rwa [show A=L.erase t from rfl,insert_erase mt]
    obtain ⟨fail,locked⟩ := stuck981 V A w ok t z
    let R := fun i => shift (V i) (w i)
    let U := used981 V A w
    have eq (i) : (R i).card = (V i).card := shift_size _ _
    have size (i) (m : i ∈ A) : 3 ≤ (R i).card := by
      rw [eq]; exact (good i (mem_of_mem_erase m)).1
    have sub (i) (m : i ∈ A) : R i ⊆ U := fun _ p => mem_biUnion.mpr ⟨i,m,p⟩
    have room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n := by
      have l := (sum_le_sum_of_subset (subset_univ (insert t A)) :
        ∑ i ∈ insert t A, tri944 (V i).card ≤ ∑ i, tri944 (V i).card)
      rw [sum_insert (show t ∉ A from notMem_erase _ _),ht,show tri944 3=42 by rfl,add_comm] at l
      simp only [eq]
      exact l.trans_lt budget.2.2.2.2.2.2.1
    have cap : 7*U.card+21 ≤ 3*n := by
      have le : U.card ≤ ∑ i ∈ A, (R i).card := card_biUnion_le
      have c := sum_le_sum (s:=A) (f:=fun i => 14*(R i).card) (g:=fun i => tri944 (R i).card)
        (by intro i m;have := size i m;unfold tri944;split_ifs <;> omega)
      rw [← mul_sum] at c
      omega
    have ord (i) (m : i ∈ A) (c : (R i).card=3) : rigid975 (R i) 6 ∨ ¬ap1056 (R i) :=
      ((good i (mem_of_mem_erase m)).2 ((eq i).symm.trans c)).imp
        (shiftRigid1041 _ _ _) (keep1058 _ _)
    let C := A.filter fun i => high1026 (R i) U (V t)
    let D := A.filter fun i => exception1027 (R i) U (V t) 3
    let E := A.filter fun i => exception1027 (R i) U (V t) 4
    have one : C.card ≤ 1 := by
      refine card_le_one.mpr fun i m j p => ?_
      obtain ⟨a,u⟩ := mem_filter.mp m
      obtain ⟨b,v⟩ := mem_filter.mp p
      by_contra ne
      exact single1026 (R i) (R j) (V t) U ht (.inl hard.2.1) u v (sub _ b) (ok _ a _ b ne)
    have point (i) (hi : i ∈ A) :
        charge991 (R i) (U \ R i) (V t) ≤ tri944 (R i).card + 12*(if i ∈ C then 1 else 0)
        + (if i ∈ D then fee1069 (R i) (V t) else 0) + 3*(if i ∈ E then 1 else 0) := by
      simpa only [C,D,E,mem_filter,hi,true_and] using cost1069 (R i) U (V t) hard (size i hi) (locked i hi) (ord i hi)
    have count (V : Finset (Fin n)) (p : V ⊆ A) :
        (∑ i ∈ A, if i ∈ V then 1 else 0 : ℕ) = V.card := by
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr p]
    have sum := (covered991 A R U ∅ (V t) sub (by simp [U,used981,R]) fail).trans
      (Nat.add_le_add_left (sum_le_sum point) _)
    have ca : C ⊆ A := filter_subset _ _
    have da : D ⊆ A := filter_subset _ _
    have ea : E ⊆ A := filter_subset _ _
    rw [Fintype.card_fin,card_empty,zero_mul,mul_zero,zero_add,sum_add_distrib,
      sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,count C ca,count E ea,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr da] at sum
    have e := three1066 (V t) U R E hard (fun i m => sub i (ea m))
      (fun i m j p => ok i (ea m) j (ea p)) (fun i m => locked i (ea m)) (fun _ m => (mem_filter.mp m).2)
    have d := bound (V t) U R D hard cap fail (fun i m => sub i (da m))
      (fun i m j p => ok i (da m) j (da p)) (fun i m => locked i (da m))
      (fun i m => ⟨(mem_filter.mp m).2,ord i (da m) (mem_filter.mp m).2.1⟩)
    omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def clash1075 (S U T : Finset (Fin n)) (x y a b : Fin n) :=
  y ≠ x ∧ a ∈ hit T S y ∧ b ∈ hit T U y ∧ a ≠ b

lemma low1075 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x y : Fin n) (big : 4 ≤ load1048 S U T x) (ne : y ≠ x) :
    load1048 S U T y ≤ 1 := by
  have b := (sum_le_sum_of_subset (f:=load1048 S U T)
    (subset_univ ({y,x} : Finset (Fin n)))).trans (slack1048 S U T ht sub cost)
  rw [sum_insert (by simp [ne]),sum_singleton] at b
  omega

lemma slim1075 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x y : Fin n) (big : 4 ≤ load1048 S U T x) (ne : y ≠ x) :
    (hit T S y).card ≤ 1 := by
  have b := low1075 S U T ht sub cost x y big ne
  have e : hit T S y ⊆ hit T U y :=
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,sub (mem_filter.mp m).2⟩
  have := card_le_card e
  by_contra! h
  have z := Nat.mul_le_mul (show 2 ≤ (hit T S y).card by omega)
    (show 1 ≤ (hit T U y).card-1 by omega)
  unfold load1048 at b
  omega

lemma single1075 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x : Fin n) (big : 4 ≤ load1048 S U T x)
    {y a b z c d} (l : clash1075 S U T x y a b) (r : clash1075 S U T x z c d) :
    a=c ∧ b=d := by
  have pos {y a b} (h : clash1075 S U T x y a b) :
      0 < (hit T S y).card ∧ 1 < (hit T U y).card := by
    obtain ⟨_,m,w,e⟩ := h
    exact ⟨card_pos.mpr ⟨a,m⟩,one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨(mem_filter.mp m).1,sub (mem_filter.mp m).2⟩,b,w,e⟩⟩
  have k {y a b} (h : clash1075 S U T x y a b) : 0 < load1048 S U T y :=
    Nat.mul_pos (pos h).1 (Nat.sub_pos_of_lt (pos h).2)
  have same : z=y := by
    by_contra ne
    have := three1049 S U T ht sub cost x y z l.1 r.1 ne
    have := k l
    have := k r
    omega
  subst z
  have ac := card_le_one.mp (slim1075 S U T ht sub cost x y big l.1) a l.2.1 c r.2.1
  subst c
  refine ⟨rfl,?_⟩
  by_contra ne
  have m := l.2.1
  have inc : ({a,b,d} : Finset (Fin n)) ⊆ hit T U y :=
    insert_subset (mem_filter.mpr ⟨(mem_filter.mp m).1,sub (mem_filter.mp m).2⟩)
      (insert_subset l.2.2.1 (singleton_subset_iff.mpr r.2.2.1))
  have bnd := card_le_card inc
  simp [l.2.2.2,r.2.2.2,ne] at bnd
  have b := low1075 S U T ht sub cost x y big l.1
  have z := Nat.mul_le_mul (pos l).1 (show 2 ≤ (hit T U y).card-1 by omega)
  unfold load1048 at b
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def move1076 (S U T : Finset (Fin n)) (x t u v : Fin n) :=
  x+u-v ∈ privateShifts S (U \ S) T ∧ u-t ∈ shifts S (U \ S) T

lemma broken1076 (S U T : Finset (Fin n))
    (x t u v : Fin n) (mt : t ∈ T) (mu : u ∈ T) (mv : v ∈ T)
    (a : u ≠ t) (c : v ≠ u) (miss : x+t ∉ S) (m : x+u ∈ S)
    (no : ¬move1076 S U T x t u v) :
    ∃ y p q, clash1075 S U T x y p q ∧ (p=v ∨ (p=t ∧ q=u)) := by
  by_cases f : u-t ∈ shifts S (U \ S) T
  · have d : x+u-v ∈ diffSet S T := in_diff.mpr ⟨v,mv,by simpa using m⟩
    have e : x+u-v ∈ diffSet (U \ S) T := by
      by_contra h
      exact no ⟨mem_sdiff.mpr ⟨d,h⟩,f⟩
    obtain ⟨b,mb,w⟩ := in_diff.mp e
    refine ⟨x+u-v,v,b,⟨?_,mem_filter.mpr ⟨mv,?_⟩,mem_filter.mpr ⟨mb,?_⟩,?_⟩,.inl rfl⟩
    · intro h
      exact c (add_left_cancel (sub_eq_iff_eq_add.mp h)).symm
    · rwa [add_comm,sub_add_cancel]
    · rw [add_comm]; exact (mem_sdiff.mp w).1
    intro h
    exact (mem_sdiff.mp w).2 (by rwa [← h,sub_add_cancel])
  have d : u-t ∈ diffSet T T := in_diff.mpr ⟨t,mt,by simpa using mu⟩
  have g : ¬∀ s ∈ S, s+(u-t) ∉ U \ S := fun h => f (allow1032 d h)
  push Not at g
  obtain ⟨s,ms,h⟩ := g
  refine ⟨s-t,t,u,⟨?_,mem_filter.mpr ⟨mt,by simpa using ms⟩,
    mem_filter.mpr ⟨mu,?_⟩,a.symm⟩,.inr ⟨rfl,rfl⟩⟩
  · intro l
    exact miss (by rwa [← sub_eq_iff_eq_add.mp l])
  rw [show u+(s-t)=s+(u-t) by abel]
  exact (mem_sdiff.mp h).1

lemma moveEither1076 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x t u v : Fin n) (mt : t ∈ T) (mu : u ∈ T) (mv : v ∈ T)
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) (miss : x+t ∉ S) (m : x+u ∈ S) (p : x+v ∈ S)
    (big : 4 ≤ load1048 S U T x) :
    move1076 S U T x t u v ∨ move1076 S U T x t v u := by
  by_contra! h
  obtain ⟨y,i,j,l,e⟩ := broken1076 S U T x t u v mt mu mv a c miss m h.1
  obtain ⟨z,k,w,r,g⟩ := broken1076 S U T x t v u mt mv mu b c.symm miss p h.2
  obtain ⟨d,f⟩ := single1075 S U T ht sub cost x big l r
  grind
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma eight1077 (S U T : Finset (Fin n)) (hard : hard1058 T) (sub : S ⊆ U)
    (lock : tight S (U \ S) T) (exc : exception1027 S U T 3)
    (x t u v : Fin n) (line : T={t,u,v}) (b : v ≠ t) (c : v ≠ u)
    (miss : x+t ∉ S) (m : x+u ∈ S) (p : x+v ∈ S)
    (big : 4 ≤ load1048 S U T x) (can : move1076 S U T x t u v) :
    shift S x = {u,v,t-v+t} := by
  have mt : t ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have q : x+t-v ∈ diffSet S T := private_minus_shifts lock
    (in_diff.mpr ⟨_,can.2,by rw [show x+t-v+(u-t)=x+u-v by abel]; exact can.1⟩)
  have third : x+(t-v+t) ∈ S := by
    obtain ⟨w,mw,h⟩ := in_diff.mp q
    simp only [line,mem_insert,mem_singleton] at mw
    rcases mw with e|e|e
    · rwa [e,show x+t-v+t=x+(t-v+t) by abel] at h
    · have low := slim1075 S U T hard.1 sub ⟨lock,.inl exc⟩ x (x+u-v) big
        (fun h => c (add_left_cancel (sub_eq_iff_eq_add.mp h)).symm)
      exact (b (card_le_one.mp low v (mem_filter.mpr ⟨mv,by rwa [add_comm,sub_add_cancel]⟩)
        t (mem_filter.mpr ⟨mt,by rwa [e,show x+t-v+u=t+(x+u-v) by abel] at h⟩))).elim
    exact (miss (by rwa [e,sub_add_cancel] at h)).elim
  have i : u ≠ t-v+t := by
    intro e
    apply nonzero1065 T hard v t u (by rw [line,insert_comm v t,pair_comm v u])
    unfold ray1065
    rw [e];abel
  have j : v ≠ t-v+t := by
    intro e
    apply hard.2.2.1
    exact ⟨v,mv,t,mt,b,by rw [show 2 • (v-t)=v-(t-v+t) by abel,sub_eq_zero]; exact e⟩
  symm
  refine eq_of_subset_of_card_le (insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))) ?_
  · rwa [shift_mem,add_comm]
  · rwa [shift_mem,add_comm]
  · rwa [shift_mem,add_comm]
  simp [shift_size,exc.1,i,j,c.symm]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

def list1078 (T : Finset (Fin n)) :=
  T.offDiag.image fun p => insert (p.1-p.2+p.1) (T.erase p.1)

theorem code1078 (S U T : Finset (Fin n)) (hard : hard1058 T) (sub : S ⊆ U)
    (lock : tight S (U \ S) T) (exc : exception1027 S U T 3)
    (size : (diffSet S T).card=8) : ∃ x, shift S x ∈ list1078 T := by
  obtain ⟨x,mx,h⟩ := overlap1048 S U T hard.1 lock exc size
  have big := (crowd1048 S U T hard.1 sub x mx h).2
  obtain ⟨u,mu,v,mv,c⟩ := one_lt_card.mp h
  obtain ⟨hu,p⟩ := mem_filter.mp mu
  obtain ⟨hv,q⟩ := mem_filter.mp mv
  rw [add_comm] at p q
  obtain ⟨t,l,a,b⟩ := third1022 T hard.1 u v hu hv c.symm
  have line : T={t,u,v} := by rw [l,insert_comm t u,pair_comm t v]
  have mt : t ∈ T := by simp [line]
  have miss : x+t ∉ S := by
    obtain ⟨_,w,mw,e⟩ := cross1003.mp mx
    have r := (mem_sdiff.mp e).2
    simp only [line,mem_insert,mem_singleton] at mw
    rcases mw with g|g|g
    · rwa [g] at r
    · exact (r (by rwa [g])).elim
    exact (r (by rwa [g])).elim
  have er : T.erase t={u,v} := by rw [line,erase_insert (by simp [a,b])]
  refine ⟨x,?_⟩
  rcases moveEither1076 S U T hard.1 sub ⟨lock,.inl exc⟩ x t u v mt hu hv a.symm b.symm c.symm
    miss p q big with can|can
  · have eq := eight1077 S U T hard sub lock exc x t u v line b.symm c.symm miss p q big can
    refine mem_image.mpr ⟨(t,v),mem_offDiag.mpr ⟨mt,hv,b⟩,?_⟩
    change insert (t-v+t) (T.erase t) = _
    rw [eq,er,insert_comm (t-v+t) u,pair_comm (t-v+t) v]
  have eq := eight1077 S U T hard sub lock exc x t v u (by rw [line,pair_comm u v])
    a.symm c miss q p big can
  refine mem_image.mpr ⟨(t,u),mem_offDiag.mpr ⟨mt,hu,a⟩,?_⟩
  change insert (t-u+t) (T.erase t) = _
  rw [eq,er,pair_comm u v,insert_comm (t-u+t) v,pair_comm (t-u+t) u]

theorem cap1078 (D : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (sub : ∀ i ∈ D, R i ⊆ U) (dis : Set.PairwiseDisjoint (D : Set I) R)
    (cost : ∀ i ∈ D, over1032 (R i) U T) (V : Finset (Finset (Fin n)))
    (codes : ∀ i ∈ D, ∃ x, shift (R i) x ∈ V) : D.card ≤ V.card := by
  have pick (i : I) : ∃ x, i ∈ D → shift (R i) x ∈ V := by
    by_cases h : i ∈ D
    · obtain ⟨x,m⟩ := codes i h
      exact ⟨x,fun _ => m⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose x hit using pick
  refine card_le_card_of_injOn (fun i => shift (R i) (x i)) hit ?_
  intro i m j p e
  by_contra diff
  apply avoid1032 _ _ _ _ ht (cost _ m) (cost _ p) (sub _ p) (dis m p diff) (x j-x i)
  intro z mz
  have w : z-x i ∈ shift (R i) (x i) := mem_image_of_mem _ mz
  change shift (R i) (x i) = shift (R j) (x j) at e
  rw [e,shift_mem,show z-x i+x j=z+(x j-x i) by abel] at w
  exact w
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma faces1079 (S O T : Finset (Fin n)) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (y u v : Fin n) (line : T={y,u,v}) :
    face1050 S O T y + face1050 S O T (u) + face1050 S O T (v) ≤
      (cross S O T).card := by
  let V := fun t => (S.filter fun s => s-t ∈ cross S O T).image (fun s => s-t)
  have size (t) : (V t).card = face1050 S O T t :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have sep : Set.PairwiseDisjoint (T : Set (Fin n)) V := by
    intro u mu v mv ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨s,m,rfl⟩ := mem_image.mp h
    obtain ⟨r,p,e⟩ := mem_image.mp g
    exact ne (separate1022 S T full (s-u) u mu v mv
      (by rw [sub_add_cancel]; exact (mem_filter.mp m).1)
      (by rw [← e,sub_add_cancel];exact (mem_filter.mp p).1))
  have sub : T.biUnion V ⊆ cross S O T := by
    intro x h
    obtain ⟨t,_,p⟩ := mem_biUnion.mp h
    obtain ⟨s,m,rfl⟩ := mem_image.mp p
    exact (mem_filter.mp m).2
  have b := card_le_card sub
  have ne : y ∉ ({u,v} : Finset (Fin n)) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le (u) ({v} : Finset (Fin n))
    rw [card_singleton] at this
    omega
  have q : u ∉ ({v} : Finset (Fin n)) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le y ({v} : Finset (Fin n))
    rw [card_singleton] at this
    omega
  rw [card_biUnion sep,line,sum_insert ne,sum_insert q,sum_singleton,← add_assoc] at b
  simpa only [size,line] using b

lemma select1079 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U)
    (cost : over1032 S U T) (full : (diffSet S T).card=S.card*T.card)
    (few : (cross S (U \ S) T).card ≤ 3) :
    ∃ t u v, T={t,u,v} ∧ u ≠ t ∧ v ≠ t ∧ v ≠ u ∧
      u-t ∈ shifts S (U \ S) T ∧ face1050 S (U \ S) T v ≤ 1 ∧
      (face1050 S (U \ S) T u ≤ 1 ∨ v-t ∈ shifts S (U \ S) T) := by
  let O := U \ S
  by_cases h : ∃ t ∈ T, face1050 S O T t=0
  · obtain ⟨t,mt,zero⟩ := h
    obtain ⟨u,mu,a⟩ := exists_mem_notMem_of_card_lt_card
      (show ({t} : Finset (Fin n)).card < T.card by rw [card_singleton,ht];decide)
    rw [mem_singleton] at a
    obtain ⟨v,line,b,c⟩ := third1022 T ht t u mt mu a
    have mv : v ∈ T := by simp [line]
    have p := clean1050 S O T t mt zero u mu
    have q := clean1050 S O T t mt zero v mv
    have w := (faces1079 S O T full ht t u v line).trans few
    by_cases small : face1050 S O T v ≤ 1
    · exact ⟨t,u,v,line,a,b,c,p,small,.inr q⟩
    exact ⟨t,v,u,by rw [line,pair_comm u v],b,a,c.symm,q,
      (show face1050 S O T u ≤ 1 by omega),.inr p⟩
  push Not at h
  obtain ⟨t,mt,u,mu,a,f⟩ := free1031 T U S ht sub (info1032 S U T ht cost).2.2.1
  obtain ⟨v,line,b,c⟩ := third1022 T ht t u mt mu a
  have mv : v ∈ T := by simp [line]
  have w := (faces1079 S O T full ht t u v line).trans few
  have := h t mt
  have := h u mu
  have := h v mv
  refine ⟨t,u,v,line,a,b,c,?_,(show face1050 S O T v ≤ 1 by omega),
    .inl (show face1050 S O T u ≤ 1 by omega)⟩
  exact allow1032 (in_diff.mpr ⟨t,mt,by simpa using mu⟩) (fun s m p => f s m (mem_sdiff.mp p).1)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def step1080 (T : Finset (Fin n)) (t : Fin n) := 3 • t - ∑ w ∈ T, w

lemma stepEq1080 (T : Finset (Fin n)) (t u v : Fin n) (line : T={t,u,v})
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) :
    step1080 T t = -((u-t)+(v-t)) := by
  unfold step1080
  rw [line,sum_insert (by simp [a.symm,b.symm]),sum_insert (by simp [c.symm]),sum_singleton]
  abel

lemma force1080 (S O T : Finset (Fin n)) (lock : tight S O T)
    (w s d : Fin n) (mw : w ∈ T) (ms : s ∈ S) (f : d ∈ shifts S O T)
    (no : s-w ∉ cross S O T) : s-w-d ∈ diffSet S T := by
  have x : s-w ∈ diffSet S T := in_diff.mpr ⟨w,mw,by simpa using ms⟩
  have p : s-w ∈ privateShifts S O T :=
    mem_sdiff.mpr ⟨x,fun h => no (cross1003.mpr ⟨x,in_diff.mp h⟩)⟩
  exact private_minus_shifts lock (in_diff.mpr ⟨_,f,by simpa using p⟩)

lemma edges1080 (S O T : Finset (Fin n)) (lock : tight S O T)
    (full : (diffSet S T).card=S.card*T.card)
    (t u v : Fin n) (line : T={t,u,v}) (a : u ≠ t) (b : v ≠ t) (c : v ≠ u)
    (f : u-t ∈ shifts S O T) (small : face1050 S O T v ≤ 1) :
    (ends998 S (step1080 T t) 0).card ≤ 1 := by
  refine le_trans (card_le_card ?_) small
  intro s m
  obtain ⟨ms,miss,_⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨ms,?_⟩
  by_contra no
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have h : t ∈ T := by simp [line]
  have skip (w) (mw : w ∈ T) (ne : w ≠ t) : s-w+t ∉ S :=
    fun p => ne (separate1022 S T full (s-w) w mw t h (by simpa using ms) p)
  obtain ⟨w,mw,p⟩ := in_diff.mp (force1080 S O T lock v s _ mv ms f no)
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with e|e|e
  · apply miss
    rw [e] at p
    rwa [stepEq1080 T t u v line a b c,← sub_eq_add_neg,← show s-v-(u-t)+t=s-((u-t)+(v-t)) by abel]
  · exact skip v mv b (by rwa [e,show s-v-(u-t)+u=s-v+t by abel] at p)
  exact skip u mu a (by rwa [e,show s-v-(u-t)+v=s-u+t by abel] at p)

lemma ray1080 (S O T : Finset (Fin n)) (lock : tight S O T)
    (full : (diffSet S T).card=S.card*T.card)
    (t u v : Fin n) (line : T={t,u,v}) (a : u ≠ t) (b : v ≠ t) (c : v ≠ u)
    (f : u-t ∈ shifts S O T) (s : Fin n) (ms : s ∈ S) (first : s+step1080 T t ∈ S)
    (no : s-u ∉ cross S O T) :
    s+ray1065 t u v ∈ S := by
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have h : t ∈ T := by simp [line]
  have skip (w) (mw : w ∈ T) (ne : w ≠ t) : s-w+t ∉ S :=
    fun p => ne (separate1022 S T full (s-w) w mw t h (by simpa using ms) p)
  rw [stepEq1080 T t u v line a b c,← sub_eq_add_neg] at first
  rw [ray1065,← sub_eq_add_neg]
  obtain ⟨w,mw,p⟩ := in_diff.mp (force1080 S O T lock u s _ mu ms f no)
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with e|e|e
  · apply False.elim
    apply c
    apply separate1022 S T full (s-((u-t)+(v-t))-u) v mv u mu
    · rwa [e,show s-u-(u-t)+t=s-((u-t)+(v-t))-u+v by abel] at p
    · rwa [sub_add_cancel]
  · exact (skip u mu a (by rwa [e,show s-u-(u-t)+u=s-u+t by abel] at p)).elim
  rwa [e,show s-u-(u-t)+v=s-((u-v)+(u-t)) by abel] at p
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def paths1081 (T : Finset (Fin n)) (t : Fin n) : Finset (Finset (Fin n)) :=
  let d := step1080 T t
  if 2 • d=0 then (T.erase t).image fun u => ({0,d,-d-3 • (u-t)} : Finset (Fin n))
  else {{0,d,d+d}}

lemma card1081 (T : Finset (Fin n)) (hard : hard1058 T) :
    (T.biUnion (paths1081 T)).card ≤ 5 := by
  have some : ∃ t ∈ T, 2 • step1080 T t ≠ 0 := by
    by_contra! h
    apply hard.2.1
    intro x mx y my
    rw [show 6 • (x-y)=2 • step1080 T x-2 • step1080 T y by unfold step1080;abel,
      h x mx,h y my,sub_self]
  obtain ⟨t,mt,ne⟩ := some
  have one : (paths1081 T t).card=1 := by simp [paths1081,ne]
  have two (x) (m : x ∈ T.erase t) : (paths1081 T x).card ≤ 2 := by
    simp only [paths1081]
    split
    · exact card_image_le.trans (by rw [card_erase_of_mem (mem_of_mem_erase m),hard.1])
    simp
  have b := sum_le_sum two
  rw [sum_const,card_erase_of_mem mt,hard.1,smul_eq_mul] at b
  apply card_biUnion_le.trans
  rw [← add_sum_erase T (fun x => (paths1081 T x).card) mt,one]
  omega

lemma normalize1081 (S : Finset (Fin n)) (size : S.card=3) (x d e : Fin n)
    (m : x ∈ S) (p : x+d ∈ S) (q : x+e ∈ S) (a : d ≠ 0) (b : e ≠ 0) (c : e ≠ d) :
    shift S x={0,d,e} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))) ?_
  · simpa using m
  · rwa [shift_mem,add_comm]
  · rwa [shift_mem,add_comm]
  simp [shift_size,size,a.symm,b.symm,c.symm]

lemma flip1081 (S O T : Finset (Fin n)) (hard : hard1058 T) (size : S.card=3)
    (lock : tight S O T) (full : (diffSet S T).card=S.card*T.card)
    (t u v : Fin n) (line : T={t,u,v}) (a : u ≠ t) (b : v ≠ t) (c : v ≠ u)
    (f : u-t ∈ shifts S O T) (small : face1050 S O T u ≤ 1)
    (d : Fin n) (eq : d=step1080 T t) (nz : d ≠ 0) (two : 2 • d=0)
    (le : (ends998 S d 0).card ≤ 1) :
    ∃ x, shift S x ∈ paths1081 T t := by
  let L := S.filter fun s => s-u ∈ cross S O T
  have l : L.card ≤ 1 := small
  obtain ⟨x,m,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (L ∪ ends998 S d 0).card < S.card from (card_union_le _ _).trans_lt (by omega))
  simp only [mem_union,not_or] at h
  have p : x+d ∈ S := by
    by_contra z
    exact h.2 (mem_filter.mpr ⟨m,z,by simpa using z⟩)
  have w := ray1080 S O T lock full t u v line a b c f x m (by rwa [← eq])
    (fun z => h.1 (mem_filter.mpr ⟨m,z⟩))
  have g : ray1065 t u v ≠ d := by
    rw [eq,stepEq1080 T t u v line a b c,← sum1065]
    exact fun e => nonzero1065 T hard t v u (by rw [line,pair_comm u v]) (by simpa using e.symm)
  have z := normalize1081 S size x d _ m p w nz (nonzero1065 T hard t u v line) g
  refine ⟨x,?_⟩
  simp only [paths1081,← eq,if_pos two]
  refine mem_image.mpr ⟨u,mem_erase.mpr ⟨a,by simp [line]⟩,?_⟩
  rw [z,show -d-3 • (u-t)=ray1065 t u v by
    rw [eq,stepEq1080 T t u v line a b c,ray1065];abel]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem nine1082 (S U T : Finset (Fin n)) (hard : hard1058 T) (sub : S ⊆ U)
    (lock : tight S (U \ S) T) (exc : exception1027 S U T 3)
    (size : (diffSet S T).card=9) : ∃ x, shift S x ∈ T.biUnion (paths1081 T) := by
  have full : (diffSet S T).card=S.card*T.card := by rw [size,exc.1,hard.1]
  have z := (shared1027 S U T hard.1 lock exc.2.1).2.2 exc
  obtain ⟨t,u,v,line,a,b,c,f,small,other⟩ := select1079 S U T hard.1 sub
    ⟨lock,.inl exc⟩ full (by omega)
  have mt : t ∈ T := by simp [line]
  let d := step1080 T t
  have nz : d ≠ 0 := by
    intro w
    have q := neg_eq_zero.mp ((stepEq1080 T t u v line a b c).symm.trans w)
    apply hard.2.2.2
    refine ⟨u,t-u,?_⟩
    rw [show u+(t-u)+(t-u)=v by rw [show u+(t-u)+(t-u)=v-((u-t)+(v-t)) by abel,q,sub_zero],
      add_sub_cancel,line,insert_comm u t]
  have le := edges1080 S _ T lock full t u v line a b c f small
  suffices ∃ x, shift S x ∈ paths1081 T t by
    obtain ⟨x,m⟩ := this
    exact ⟨x,mem_biUnion.mpr ⟨t,mt,m⟩⟩
  by_cases two : 2 • d=0
  · rcases other with other|other
    · exact flip1081 S _ T hard exc.1 lock full t u v line a b c f other d rfl nz two le
    exact flip1081 S _ T hard exc.1 lock full t v u (by rw [line,pair_comm u v])
      b a c.symm other small d rfl nz two le
  have hs := exc.1
  rcases shape1055 S d nz two le hs.ge (by omega) with ⟨x,m⟩|⟨bad,_⟩
  · rw [if_pos hs] at m
    have h := normalize1081 S hs x d (d+d) (by simp [m]) (by simp [m])
      (by rw [← add_assoc];simp [m]) nz (by simpa only [two_smul] using two) (by simpa using nz)
    refine ⟨x,?_⟩
    simp only [paths1081,if_neg (show 2 • step1080 T t ≠ 0 from two),mem_singleton]
    exact h
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem bound1083 : bound1070 n := by
  intro T U R D hard _ _ sub dis lock bad
  let p := fun i => (diffSet (R i) T).card=8
  let A := D.filter p
  let B := D.filter fun i => ¬p i
  have a : A ⊆ D := filter_subset _ _
  have b : B ⊆ D := filter_subset _ _
  have cost (i) (m : i ∈ D) : over1032 (R i) U T := ⟨lock i m,.inl (bad i m).1⟩
  have eight : A.card ≤ 6 := by
    refine le_trans (cap1078 A R U T hard.1 (fun _ m => sub _ (a m))
      (fun _ m _ h => dis (a m) (a h)) (fun _ m => cost _ (a m)) (list1078 T) ?_) ?_
    · intro i m
      exact code1078 (R i) U T hard (sub _ (a m)) (lock _ (a m)) (bad _ (a m)).1 (mem_filter.mp m).2
    exact card_image_le.trans (by rw [offDiag_card,hard.1])
  have nine : B.card ≤ 5 := by
    refine le_trans (cap1078 B R U T hard.1 (fun _ m => sub _ (b m))
      (fun _ m _ h => dis (b m) (b h)) (fun _ m => cost _ (b m)) _ ?_) (card1081 T hard)
    intro i m
    have exc := (bad i (b m)).1
    have z := (shared1027 (R i) U T hard.1 (lock i (b m)) exc.2.1).2.2 exc
    have no : (diffSet (R i) T).card ≠ 8 := (mem_filter.mp m).2
    exact nine1082 (R i) U T hard (sub _ (b m)) (lock _ (b m)) exc (by omega)
  have f : (∑ i ∈ A, fee1069 (R i) T)=A.card := by
    rw [sum_congr (show A=A from rfl) (f:=fun i => fee1069 (R i) T) (g:=fun _ => (1 : ℕ)) (fun i m =>
      if_pos (show (diffSet (R i) T).card=8 from (mem_filter.mp m).2))]
    simp
  have g : (∑ i ∈ B, fee1069 (R i) T)=B.card*3 := by
    rw [sum_congr (show B=B from rfl) (f:=fun i => fee1069 (R i) T) (g:=fun _ => (3 : ℕ)) (fun i m =>
      if_neg (show (diffSet (R i) T).card≠8 from (mem_filter.mp m).2)),sum_const,smul_eq_mul]
  rw [← sum_filter_add_sum_filter_not D p,f,g]
  omega

theorem triples1083 : layer983 n 3 := by
  intro V size budget
  exact layer1057 (reduce1070 bound1083) V size budget
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def starts (H : Finset G) (d : G) := H.filter fun x => x+d ∈ H

lemma relocate {H : Finset G} {f : G} (h : 2 < (starts H f).card) (x : G) :
    ∃ z ∈ H, z+f ∈ H ∧ z ≠ x ∧ z+f ≠ x := by
  by_contra! e
  have hs : starts H f ⊆ ({x, x-f} : Finset G) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    by_cases he : z = x
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr ((eq_sub_iff_add_eq).mpr (e z ha hb he))))
  have hl := (card_le_card hs).trans (card_insert_le x {x-f})
  simp only [card_singleton] at hl
  omega

lemma overlap (H : Finset G) (a b : G) :
    (shift H a ∩ shift H b).card = (starts H (b-a)).card := by
  have eq : shift H a ∩ shift H b = shift (starts H (b-a)) a := by
    ext x
    simp [starts, add_assoc, add_sub_cancel]
  rw [eq,shift_size]

variable [Fintype G]

theorem triangle (H : Finset G) (a b : G) :
    3*H.card ≤ Fintype.card G + (starts H a).card + (starts H b).card +
      (starts H (b-a)).card := by
  have u := card_union_add_card_inter (shift H a) (shift H b)
  rw [overlap, shift_size, shift_size] at u
  have v := card_union_add_card_inter H (shift H a ∪ shift H b)
  have w := card_le_univ (H ∪ (shift H a ∪ shift H b))
  rw [inter_union_distrib_left] at v
  have z := card_union_le (H ∩ shift H a) (H ∩ shift H b)
  have eq (d : G) : H ∩ shift H d = starts H d := by ext; simp [starts]
  rw [eq,eq] at z v
  omega

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def loose (S : Finset G) (t : G) : Prop :=
  ∀ U ⊆ S, U.Nonempty → ∃ x ∈ U, x-t ∉ U

def chain (S : Finset G) (t : G) : Prop :=
  ∃ x ∈ S, (∀ y ∈ S, y ≠ x → y-t ∈ S)

lemma run {S : Finset G} {t : G} (hl : loose S t) (c : chain S t) :
    ∃ x, ∀ y, y ∈ S ↔ ∃ i : ℕ, i < S.card ∧ x+i•t = y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,ch⟩ := c
    have hc := card_erase_add_one hx
    refine ⟨x, ?_⟩
    by_cases hn : (S.erase x).Nonempty
    · obtain ⟨a,ha,hna⟩ := hl _ (erase_subset x S) hn
      have first (b : G) (hb : b ∈ S.erase x) (hnb : b-t ∉ S.erase x) : b=x+t := by
        obtain ⟨hne,hm⟩ := mem_erase.mp hb
        apply sub_eq_iff_eq_add.mp
        by_contra he
        exact hnb (mem_erase.mpr ⟨he,ch b hm hne⟩)
      have fa := first a ha hna
      have ch' : chain (S.erase x) t := by
        refine ⟨a,ha,fun b hb hne => ?_⟩
        by_contra hh
        exact hne ((first b hb hh).trans fa.symm)
      obtain ⟨u,hu⟩ := ih _ (erase_ssubset hx)
        (fun U h => hl U (h.trans (erase_subset x S))) ch'
      have ue : u = a := by
        obtain ⟨i,hi,hei⟩ := (hu a).mp ha
        cases i with
        | zero => simpa using hei
        | succ i =>
          exfalso
          apply hna
          apply (hu _).mpr
          refine ⟨i,by omega,?_⟩
          rw [← hei,add_nsmul]
          simp [← add_assoc]
      subst u
      subst a
      intro y
      constructor
      · intro hy
        by_cases h : y=x
        · exact ⟨0,by omega,by simp [h]⟩
        obtain ⟨i,hi,e⟩ := (hu y).mp (mem_erase.mpr ⟨h,hy⟩)
        exact ⟨i+1,by omega, by rw [add_nsmul,one_nsmul,←e]; abel⟩
      · rintro ⟨i,hi,rfl⟩
        cases i with
        | zero => simpa using hx
        | succ i =>
          apply erase_subset x S
          apply (hu _).mpr
          exact ⟨i,by omega,by rw [add_nsmul,one_nsmul]; abel⟩
    · have hzero := not_nonempty_iff_eq_empty.mp hn
      rw [hzero,card_empty] at hc
      intro y
      constructor
      · intro hy
        have h : y=x := by
          by_contra he
          exact hn ⟨y,mem_erase.mpr ⟨he,hy⟩⟩
        exact ⟨0,by omega,by simp [h]⟩
      · rintro ⟨i,hi,rfl⟩
        have : i=0 := by omega
        simpa [this] using hx
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def cost (S H : Finset G) (d : G) := (hit S H d).card + (hit S H (-d)).card
def blocked (S H : Finset G) (d : G) : Prop :=
  ∀ u, (∀ x ∈ S, x+u ∈ H) → ∀ e, e=d ∨ e= -d →
    ∀ x ∈ S, x-e ∈ H → ∃ y ∈ S, y+u = x-e

lemma starts_neg (S : Finset G) (t : G) :
    (starts S (-t)).card = (starts S t).card := by
  have e := overlap S t 0
  have f := overlap S 0 t
  rw [inter_comm, zero_sub] at e
  rw [sub_zero] at f
  exact e.symm.trans f

lemma rich {S H : Finset G} {d : G} (h : S.card*2 ≤ cost S H d + 1)
    (hb : blocked S H d) :
    (∃ e, (e=d ∨ e= -d) ∧ ∀ x ∈ S, x+e ∈ H) ∧
    cost S H d ≤ S.card + (starts S (-(d+d))).card := by
  have l := hit_le S H d
  have r := hit_le S H (-d)
  unfold cost at *
  have aux (e : G) (he : e=d ∨ e= -d) (eq : (hit S H e).card = S.card) :
      (∀ x ∈ S, x+e ∈ H) ∧ (hit S H (-e)).card ≤ (starts S (-(d+d))).card := by
    have hh : hit S H e = S := eq_of_subset_of_card_le (filter_subset _ _) eq.ge
    have all (x) (hx : x ∈ S) := (mem_filter.mp (show x ∈ hit S H e from hh.symm ▸ hx)).2
    refine ⟨all, ?_⟩
    have hl : hit S H (-e) ⊆ starts S (-(e+e)) := by
      intro x hx
      obtain ⟨hs,hf⟩ := mem_filter.mp hx
      obtain ⟨y,hy,ey⟩ := hb e all e he x hs (by simpa [sub_eq_add_neg] using hf)
      exact mem_filter.mpr ⟨hs, (show x + -(e+e) = y by rw [←add_left_inj e, ey]; abel) ▸ hy⟩
    have hm := card_le_card hl
    rcases he with rfl|rfl
    · exact hm
    · rw [starts_neg]
      rw [show -(-d + -d) = d+d by abel] at hm; exact hm
  by_cases u : (hit S H d).card = S.card
  · obtain ⟨p,q⟩ := aux d (.inl rfl) u
    exact ⟨⟨d,.inl rfl,p⟩, by omega⟩
  · obtain ⟨p,q⟩ := aux (-d) (.inr rfl) (by omega)
    rw [neg_neg] at q
    exact ⟨⟨-d,.inr rfl,p⟩, by omega⟩

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
lemma segment_of_rich {S H : Finset G} {d : G}
    (hn : 2 ≤ S.card) (hl : loose S (d+d))
    (hb : blocked S H d) (hc : S.card*2 ≤ cost S H d + 1) :
    cost S H d + 1 = 2*S.card ∧
    ∃ x, ∀ y, y ∈ S ↔ ∃ i : ℕ, i < S.card ∧ x+i•(d+d) = y := by
  have hr := (rich hc hb).2
  obtain ⟨x,hx,hxx⟩ := hl S (fun _ h => h) (card_pos.mp (by omega))
  have hs : starts S (-(d+d)) ⊆ S.erase x := by
    intro y hy
    obtain ⟨hm,ht⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨?_,hm⟩
    rintro rfl
    exact hxx (by simpa [sub_eq_add_neg] using ht)
  have hh := card_le_card hs
  have he := card_erase_add_one hx
  have eq := eq_of_subset_of_card_le hs (by omega)
  refine ⟨by omega,run hl ⟨x,hx,?_⟩⟩
  intro y hy hne
  have hz := mem_erase.mpr ⟨hne,hy⟩
  rw [←eq] at hz
  simpa [sub_eq_add_neg] using (mem_filter.mp hz).2

theorem unique_rich {S T H : Finset G} {d : G} (dis : Disjoint S T)
    (hs : 2 ≤ S.card) (hst : S.card ≤ T.card)
    (ls : loose S (d+d)) (lt : loose T (d+d))
    (bs : blocked S H d) (bt : blocked T H d)
    (cs : S.card*2 ≤ cost S H d + 1) (ct : T.card*2 ≤ cost T H d + 1) :
    False := by
  obtain ⟨_,x,xs⟩ := segment_of_rich hs ls bs cs
  obtain ⟨_,y,yt⟩ := segment_of_rich (hs.trans hst) lt bt ct
  obtain ⟨a,ha,sa⟩ := (rich cs bs).1
  obtain ⟨b,hb,tb⟩ := (rich ct bt).1
  have hx : x ∈ S := (xs _).mpr ⟨0,by omega,by simp⟩
  have hx' : x+(d+d) ∈ S := (xs _).mpr ⟨1,by omega,by simp⟩
  have hole : x+(d+d)-d ∈ H := by
    rcases ha with rfl|rfl
    · simpa [add_sub_assoc] using sa x hx
    · simpa [sub_eq_add_neg] using sa _ hx'
  have room (z) (hz : z ∈ S) : z+(y-x+b) ∈ H := by
    obtain ⟨i,hi,rfl⟩ := (xs z).mp hz
    rw [show x+i•(d+d)+(y-x+b) = y+i•(d+d)+b by abel]
    exact tb _ ((yt _).mpr ⟨i,by omega,rfl⟩)
  obtain ⟨z,hz,eq⟩ := bs _ room d (.inl rfl) _ hx' hole
  obtain ⟨i,hi,rfl⟩ := (xs z).mp hz
  have hy := (yt _).mpr ⟨i,hi.trans_le hst,rfl⟩
  apply disjoint_left.mp dis _ hy
  rcases hb with h|h <;> subst b
  · rw [show y+i•(d+d) = x by rw [←add_left_inj d]; convert eq using 1 <;> abel]
    exact hx
  · rw [show y+i•(d+d) = x+(d+d) by rw [←add_left_inj (-d)]; convert eq using 1 <;> abel]
    exact hx'
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
lemma hits (R : Finset (Finset G)) (H : Finset G) (e : G)
    (cover : ∀ x, x ∉ H → ∃ S ∈ R, x ∈ S)
    (fail : ∀ x ∈ H, x+e ∉ H) :
    H.card ≤ ∑ S ∈ R, (hit S H e).card := by
  have sub : shift H e ⊆ R.biUnion (fun S => hit S H e) := by
    intro x hx
    have h := (shift_mem _ _ _).mp hx
    obtain ⟨T,ht,xt⟩ := cover x (fun y => fail x y h)
    exact mem_biUnion.mpr ⟨T,ht,mem_filter.mpr ⟨xt,h⟩⟩
  rw [←shift_size H e]
  exact (card_le_card sub).trans card_biUnion_le

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def coversOrbit (S : Finset G) (t : G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ i : ℕ, x + i • t = y

lemma full {S H : Finset G} {d : G} (hb : blocked S H d)
    (eq : 2*S.card ≤ cost S H d) :
    (∀ x ∈ S, x+d ∈ H) ∧ (∀ x ∈ S, x+(d+d) ∈ S) := by
  have h := (rich (by omega) hb).2
  rw [starts_neg] at h
  have r := hit_le S H (-d)
  unfold cost at *
  have a : hit S H d = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have b : starts S (d+d) = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact ⟨fun x hx => (mem_filter.mp (show x ∈ hit S H d by rwa [a])).2,
    fun x hx => (mem_filter.mp (show x ∈ starts S (d+d) by rwa [b])).2⟩

lemma unique_full {S T H : Finset G} {d : G} (dis : Disjoint S T)
    (hs : S.Nonempty) (ht : T.Nonempty)
    (runS : coversOrbit S (d+d))
    (bs : blocked S H d) (bt : blocked T H d)
    (cs : 2*S.card ≤ cost S H d) (ct : 2*T.card ≤ cost T H d) : False := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨st,cl⟩ := full bt ct
  have shiftST (z : G) (hz : z ∈ S) : z+(y-x) ∈ T := by
    obtain ⟨i,rfl⟩ := runS x hx z hz
    rw [show x+i•(d+d)+(y-x) = y+i•(d+d) by abel]
    clear hz
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      rw [add_nsmul,one_nsmul,←add_assoc]
      exact cl _ ih
  have place (z : G) (hz : z ∈ S) : z+(y-x+d) ∈ H := by
    rw [←add_assoc]
    exact st _ (shiftST z hz)
  obtain ⟨z,hz,he⟩ := bs _ place (-d) (.inr rfl) x hx
    (by simpa using (full bs cs).1 x hx)
  rw [sub_neg_eq_add,←add_assoc] at he
  exact disjoint_left.mp dis hx (add_right_cancel he ▸ shiftST z hz)
end Gap

namespace Gap
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def line36 (d : G) (S : Finset G) := ∃ x, S = {x,x+d}

lemma slide36 {S H : Finset G} {d : G} (gap : line36 d S)
    (third : d+d+d ≠ 0) (dis : Disjoint S H)
    (lock : ∀ t : G, (∀ x ∈ S, x+t ∈ H ∪ S) → ∀ y : G,
      y ∈ H ∪ S → y+d ∈ H ∪ S → y ∈ shift S (-t) ∨ y+d ∈ shift S (-t)) :
    cost S H d ≤ 1 := by
  obtain ⟨x,rfl⟩ := gap
  have dn : d ≠ 0 := by intro h; simp [h] at third
  have xn : x ∉ H := disjoint_left.mp dis (by simp)
  have yn : x+d ∉ H := disjoint_left.mp dis (by simp)
  have lo : hit {x,x+d} H (-d) ⊆ {x} := by
    intro w hw
    obtain ⟨e,h⟩ := mem_filter.mp hw
    rcases mem_insert.mp e with rfl|e
    · simp
    rw [mem_singleton.mp e] at h
    simp [xn] at h
  have up : hit {x,x+d} H d ⊆ {x+d} := by
    intro w hw
    obtain ⟨e,h⟩ := mem_filter.mp hw
    rcases mem_insert.mp e with rfl|e
    · contradiction
    exact e
  have bot := card_le_card lo
  have top := card_le_card up
  rw [card_singleton] at bot top
  by_contra! h
  unfold cost at h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (hit {x,x+d} H d).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (hit {x,x+d} H (-d)).card by omega)
  have right := (mem_filter.mp ha).2
  have left := (mem_filter.mp hb).2
  rw [mem_singleton.mp (up ha)] at right
  rw [mem_singleton.mp (lo hb)] at left
  have fits (w : G) (hw : w ∈ ({x,x+d} : Finset G)) :
      w + -d ∈ H ∪ ({x,x+d} : Finset G) := by
    rcases mem_insert.mp hw with rfl|e
    · exact mem_union_left _ left
    rw [mem_singleton.mp e]
    simp
  have bad := lock (-d) fits (x+d) (by simp) (mem_union_left _ right)
  simp only [neg_neg,shift_mem,mem_insert,mem_singleton] at bad
  rcases bad with (h|h)|(h|h)
  · exact xn (h ▸ right)
  · exact yn (h ▸ right)
  · apply third
    apply add_left_cancel (a:=x)
    simpa only [add_assoc,add_zero] using h
  · have eq := add_right_cancel h
    exact xn (eq ▸ right)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma slide_even36 {S H : Finset G} {d : G} (loop : ∀ x ∈ S, x+(d+d) ∈ S) :
    ∃ t, cost S H d = 2*t := by
  let f (x : G) := x+(d+d)
  have ss : S.image f = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr loop) (card_image_of_injective S
      (show Function.Injective f from fun _ _ h => add_right_cancel h)).ge
  have eq : (hit S H d).image f = hit S H (-d) := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨hs,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨loop z hs,by simpa [f,add_assoc] using he⟩
    · intro h
      obtain ⟨hs,he⟩ := mem_filter.mp h
      rw [← ss] at hs
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by simpa [f,add_assoc] using he⟩,rfl⟩
  refine ⟨(hit S H d).card,?_⟩
  rw [cost,←eq,card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => add_right_cancel h),two_mul]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def wide216 (t : G) (k : ℕ) : Prop :=
  ∀ U : Finset G, U.Nonempty → (∀ x ∈ U, x+t ∈ U) → k ≤ U.card

theorem wide_of_inj216 {t : G} {k : ℕ}
    (inj : Function.Injective (fun i : Fin k => i.val • t)) : wide216 t k := by
  rintro U ⟨x,hx⟩ step
  have inside (i : ℕ) : x+i•t ∈ U := by
    induction i with
    | zero => simpa
    | succ i ih => simpa only [succ_nsmul, ← add_assoc] using step _ ih
  have sub : (univ.image fun i : Fin k => x+i.val•t) ⊆ U := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact inside _
  have bound := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ h => inj (add_left_cancel h)),
      card_univ,Fintype.card_fin] at bound
  exact bound

theorem backwards216 {t : G} {U : Finset G} (step : ∀ x ∈ U, x+t ∈ U) :
    ∀ x ∈ U, x-t ∈ U := by
  have eq : U.image (fun x => x+t) = U := eq_of_subset_of_card_le
    (image_subset_iff.mpr step) (card_image_of_injective U
      (show Function.Injective (fun x => x+t) from fun _ _ h => add_right_cancel h)).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (eq.symm ▸ hx : x ∈ U.image (fun x => x+t))
  simpa

theorem small216 {k : ℕ} {S H : Finset G} {d : G} (wide : wide216 (d+d) k)
    (bound : S.card ≤ k) :
    loose S (d+d) ∨ ∃ t, cost S H d = 2*t := by
  by_cases h : loose S (d+d)
  · exact Or.inl h
  unfold loose at h
  push Not at h
  obtain ⟨U,sub,ne,cl⟩ := h
  have back := backwards216 (t := -(d+d)) (U := U)
    (fun x hx => by simpa [sub_eq_add_neg] using cl x hx)
  simp only [sub_neg_eq_add] at back
  have eq := eq_of_subset_of_card_le sub (bound.trans (wide U ne back))
  subst U
  exact Or.inr (slide_even36 back)

theorem medium216 {k : ℕ} {t : G} {S : Finset G} (wide : wide216 t k)
    (bound : S.card < 2*k) (step : ∀ x ∈ S, x+t ∈ S) : coversOrbit S t := by
  classical
  intro x hx y hy
  let A := S.filter fun z => ∃ j : ℕ, x+j•t = z
  have sub : A ⊆ S := filter_subset _ _
  have ne : A.Nonempty := ⟨x,mem_filter.mpr ⟨hx,0,by simp⟩⟩
  have next : ∀ z ∈ A, z+t ∈ A := by
    intro z hz
    obtain ⟨hs,j,hj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨step z hs,j+1,by rw [succ_nsmul,← add_assoc,hj]⟩
  by_contra fail
  have other : (S \ A).Nonempty :=
    ⟨y,mem_sdiff.mpr ⟨hy,fun h => fail (mem_filter.mp h).2⟩⟩
  have rest : ∀ z ∈ S \ A, z+t ∈ S \ A := by
    intro z hz
    obtain ⟨hz,no⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨step z hz,fun h => no (by simpa using backwards216 next _ h)⟩
  have ha := wide A ne next
  have hb := wide _ other rest
  rw [card_sdiff_of_subset sub] at hb
  omega

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
lemma separate931 {S T H : Finset G} {d : G} (dis : Disjoint S T)
    (hs : 2 ≤ S.card) (ht : T.Nonempty)
    (ls : loose S (d+d)) (bs : blocked S H d) (bt : blocked T H d)
    (cs : S.card*2 ≤ cost S H d + 1) (ct : 2*T.card ≤ cost T H d) : False := by
  obtain ⟨_,x,xs⟩ := segment_of_rich hs ls bs cs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨st,cl⟩ := full bt ct
  have shiftST (z : G) (hz : z ∈ S) : z+(y-x) ∈ T := by
    obtain ⟨i,hi,rfl⟩ := (xs z).mp hz
    rw [show x+i•(d+d)+(y-x) = y+i•(d+d) by abel]
    clear hz xs hi
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      rw [add_nsmul,one_nsmul,←add_assoc]
      exact cl _ ih
  have room (z : G) (hz : z ∈ S) : z+(y-x+d) ∈ H := by
    rw [←add_assoc]
    exact st _ (shiftST z hz)
  have hx : x ∈ S := (xs _).mpr ⟨0,by omega,by simp⟩
  have hx' : x+(d+d) ∈ S := (xs _).mpr ⟨1,by omega,by simp⟩
  have hole : x+d ∈ H := by
    obtain ⟨a,ha,sa⟩ := (rich cs bs).1
    rcases ha with rfl|rfl
    · exact sa x hx
    · simpa [add_assoc] using sa _ hx'
  obtain ⟨z,hz,he⟩ := bs _ room (-d) (.inr rfl) x hx (by simpa using hole)
  rw [sub_neg_eq_add,←add_assoc] at he
  exact disjoint_left.mp dis hx (add_right_cancel he ▸ shiftST z hz)

theorem loss931 (R : Finset (Finset G)) (H : Finset G) (d : G)
    (c : Finset G → ℕ)
    (zero : ∀ S ∈ R, c S = 0 → loose S (d+d) ∨ ∃ t, cost S H d = 2*t)
    (one : ∀ S ∈ R, c S ≤ 1 → (∀ x ∈ S, x+(d+d) ∈ S) → coversOrbit S (d+d))
    (cover : ∀ x, x ∉ H → ∃ S ∈ R, x ∈ S)
    (dis : ∀ S ∈ R, ∀ T ∈ R, S ≠ T → Disjoint S T)
    (sz : ∀ S ∈ R, 2 ≤ S.card)
    (fail : ∀ x ∈ H, x+d ∉ H)
    (locked : ∀ S ∈ R, blocked S H d)
    (loss : Finset G → ℕ) (boundLoss : ∀ S ∈ R, 0 < loss S → cost S H d + loss S ≤ 2) :
    2*H.card + (∑ S ∈ R, loss S) ≤ 2*(∑ S ∈ R, (S.card-1)) + (∑ S ∈ R, c S) + 2 := by
  classical
  let E := R.filter (fun S => loose S (d+d) ∧ S.card*2 ≤ cost S H d + 1)
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,ls,cs⟩ := mem_filter.mp hs
    obtain ⟨t,lt,ct⟩ := mem_filter.mp ht
    by_contra h
    rcases le_total S.card T.card with p|p
    · exact unique_rich (dis S s T t h) (sz S s) p ls lt (locked S s) (locked T t) cs ct
    · exact unique_rich (dis T t S s (Ne.symm h)) (sz T t) p lt ls (locked T t) (locked S s) ct cs

  let F := R.filter (fun S => c S ≤ 1 ∧ 2*S.card ≤ cost S H d)
  have hf : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,ls,cs⟩ := mem_filter.mp hs
    obtain ⟨t,_,ct⟩ := mem_filter.mp ht
    by_contra h
    apply unique_full (dis S s T t h) _ _ (one S s ls (full (locked S s) cs).2)
      (locked S s) (locked T t) cs ct
    · exact card_pos.mp (lt_of_lt_of_le (by decide) (sz S s))
    · exact card_pos.mp (lt_of_lt_of_le (by decide) (sz T t))
  have lo : H.card+H.card ≤ ∑ S ∈ R, cost S H d := by
    unfold cost
    rw [sum_add_distrib]
    refine Nat.add_le_add (hits R H d cover fail) (hits R H (-d) cover ?_)
    intro x hx h
    exact fail _ h (by simpa)

  have up : ∑ S ∈ R, (cost S H d + loss S) ≤ ∑ S ∈ R,
      (2*(S.card-1) + c S +
      (if loose S (d+d) ∧ S.card*2 ≤ cost S H d + 1 then 1 else 0) +
      (if c S ≤ 1 ∧ 2*S.card ≤ cost S H d then 2 else 0)) := by
    refine sum_le_sum fun S h => ?_
    have sn := sz S h
    by_cases paid : 0 < loss S
    · have hsmall := boundLoss S h paid
      omega
    rw [Nat.eq_zero_of_not_pos paid,add_zero]
    have bound : cost S H d ≤ 2*S.card := by
      unfold cost
      have := hit_le S H d
      have := hit_le S H (-d)
      omega
    by_cases z : c S = 0
    · rcases zero S h z with l|⟨t,even⟩
      swap
      · split <;> split <;> omega
      have a : cost S H d < 2*S.card := by
        by_contra! q
        have := (segment_of_rich sn l (locked S h) (by omega)).1
        omega
      split <;> split <;> simp_all only [true_and] <;> omega
    · split <;> split <;> omega
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, Nat.cast_id] at up
  have pair : E.card=0 ∨ F.card=0 := by
    by_contra! h
    obtain ⟨S,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
    obtain ⟨T,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
    obtain ⟨s,ls,cs⟩ := mem_filter.mp hs
    obtain ⟨t,_,ct⟩ := mem_filter.mp ht
    by_cases e : S=T
    · subst T
      have := (segment_of_rich (sz S s) ls (locked S s) cs).1
      omega
    exact separate931 (dis S s T t e) (sz S s) (card_pos.mp (by have := sz T t; omega))
      ls (locked S s) (locked T t) cs ct
  unfold E F at pair
  unfold E at he
  unfold F at hf
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma edge1086 (T U : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (fail : ∀ a, a ∈ diffSet U T) : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ := by
  intro y m q
  obtain ⟨z,w,p⟩ := in_diff.mp (fail (y-x))
  simp only [line,mem_insert,mem_singleton] at w
  rcases w with rfl|rfl
  · exact (mem_compl.mp m) (by rwa [sub_add_cancel] at p)
  exact (mem_compl.mp q) (by rwa [show y-x+(x+d)=y+d by abel] at p)

lemma block1086 (S U T : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (lock : tight S (U \ S) T) (sub : S ⊆ U) : blocked S Uᶜ d := by
  intro u room e he z mz h
  have cap (y) (m : y ∈ S) : y+u ∉ U \ S :=
    fun p => mem_compl.mp (room y m) (mem_sdiff.mp p).1
  have use (a : Fin n) (eq : ∀ v ∈ T, a+v=z ∨ a+v=z-e) : ∃ y ∈ S, y+u=z-e := by
    have away (v) (mv : v ∈ T) : a+v ∉ U \ S := by
      intro p
      obtain ⟨m,q⟩ := mem_sdiff.mp p
      rcases eq v mv with r|r
      · exact q (by rwa [r])
      exact mem_compl.mp h (by rwa [r] at m)
    obtain ⟨v,mv,y,my,r⟩ := lock u cap a away
    refine ⟨y,my,?_⟩
    rw [← r]
    exact (eq v mv).resolve_left (fun g => mem_compl.mp (room y my) (by rw [← r,g];exact sub mz))
  rcases he with rfl|rfl
  · apply use (z-e-x)
    intro v mv
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with rfl|rfl
    · right;abel
    left;abel
  apply use (z-x)
  intro v mv
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with rfl|rfl
  · left;abel
  right;abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def toll1087 (k j : ℕ) := if j ≤ k then 0 else if j < 2*k then 1 else 2
def wt1087 (k j : ℕ) := if j ≤ 1 then 0 else 4*j-2+toll1087 k j
def deficit1087 (H : Finset (Fin n)) (d : Fin n) (S : Finset (Fin n)) :=
  if S.card=2 then 2-cost S H d else 0

lemma loss1087 (R : Finset (Finset (Fin n))) (U T : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (fail : ∀ a, a ∈ diffSet U T) (lock : ∀ S ∈ R, tight S (U \ S) T)
    (size : ∀ S ∈ R, 2 ≤ S.card) (sub : ∀ S ∈ R, S ⊆ U)
    (cover : ∀ z ∈ U, ∃ S ∈ R, z ∈ S)
    (dis : ∀ S ∈ R, ∀ P ∈ R, S ≠ P → Disjoint S P)
    (k : ℕ) (wide : wide216 (d+d) k) :
    2*n + (∑ S ∈ R, deficit1087 Uᶜ d S) ≤ (∑ S ∈ R, wt1087 k S.card) + 2 := by
  let c := fun S : Finset (Fin n) => toll1087 k S.card
  have zero : ∀ S ∈ R, c S = 0 → loose S (d+d) ∨ ∃ t, cost S Uᶜ d = 2*t := by
    intro S _ h
    apply small216 wide
    unfold c toll1087 at h
    split_ifs at h; omega
  have one : ∀ S ∈ R, c S ≤ 1 → (∀ z ∈ S, z+(d+d) ∈ S) → coversOrbit S (d+d) := by
    intro S m h
    apply medium216 wide
    have := size S m
    unfold c toll1087 at h
    split_ifs at h <;> omega
  have l := loss931 R Uᶜ d c zero one (fun z m => cover z (by simpa using m))
    dis size (edge1086 T U x d line fail)
    (fun S m => block1086 S U T x d line (lock S m) (sub S m))
    (deficit1087 Uᶜ d) (by intro S _ h;unfold deficit1087 at *;split_ifs at * <;> omega)
  have pay : (∑ S ∈ R, wt1087 k S.card) =
      2*(∑ S ∈ R, S.card) + 2*(∑ S ∈ R, (S.card-1)) + ∑ S ∈ R, c S := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun S m => ?_
    have := size S m
    unfold wt1087 c
    split <;> omega
  have cap : U.card ≤ ∑ S ∈ R, S.card :=
    (card_le_card (show U ⊆ R.biUnion id from fun z m => mem_biUnion.mpr (cover z m))).trans
      card_biUnion_le
  have eq := card_add_card_compl U
  rw [Fintype.card_fin] at eq
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*} [DecidableEq I]

theorem obstruction1088 (V : I → Finset (Fin n)) (A : Finset I) (w : I → Fin n)
    (ok : placed V A w) (large : ∀ i ∈ A, 2 ≤ (V i).card) (t : I)
    (no : ¬∃ g, placed V (insert t A) g)
    (x d : Fin n) (line : V t={x,x+d}) (k : ℕ) (wide : wide216 (d+d) k) :
    2*n + (∑ i ∈ A, deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))) ≤
      (∑ i ∈ A, wt1087 k (V i).card) + 2 := by
  let R := fun i => shift (V i) (w i)
  let U := used981 V A w
  have eq (i) : (R i).card=(V i).card := shift_size _ _
  have sub (i) (m : i ∈ A) : R i ⊆ U := fun _ p => mem_biUnion.mpr ⟨i,m,p⟩
  have inj : Set.InjOn R A := by
    intro i m j p e
    by_contra ne
    obtain ⟨y,h⟩ := card_pos.mp (show 0 < (R i).card by rw [eq];have := large i m;omega)
    exact disjoint_left.mp (ok i m j p ne) h (show y ∈ R j by rwa [← e])
  obtain ⟨fail,lock⟩ := stuck981 V A w ok t no
  have z := loss1087 (A.image R) U (V t) x d line fail
    (by rintro S h;obtain ⟨i,m,rfl⟩ := mem_image.mp h;exact lock i m)
    (by rintro S h;obtain ⟨i,m,rfl⟩ := mem_image.mp h;rw [eq];exact large i m)
    (by rintro S h;obtain ⟨i,m,rfl⟩ := mem_image.mp h;exact sub i m)
    (by intro y h;obtain ⟨i,m,p⟩ := mem_biUnion.mp h;exact ⟨R i,mem_image_of_mem _ m,p⟩)
    (by
      intro S h P g ne
      obtain ⟨i,m,rfl⟩ := mem_image.mp h
      obtain ⟨j,p,rfl⟩ := mem_image.mp g
      exact ok i m j p (fun e => ne (congrArg R e))) k wide
  rw [sum_image inj,sum_image inj] at z
  simp only [eq] at z
  exact z

lemma ordinary1088 (j : ℕ) : wt1087 5 j = wt944 j := by
  unfold wt1087 toll1087 wt944
  split_ifs <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def cell1089 (k : ℕ) (z : Fin n) (S : Finset (Fin n)) := S.filter fun y => k • y=z

lemma sum1089 (S : Finset (Fin n)) (k : ℕ) : ∑ z, (cell1089 k z S).card=S.card := by
  simp only [cell1089,card_filter]
  rw [sum_comm]
  simp

lemma cellCap1089 (k : ℕ) (pos : 0 < k) (z : Fin n) :
    (cell1089 k z univ).card ≤ k := by
  let C := cell1089 k z univ
  rcases C.eq_empty_or_nonempty with h|⟨x,m⟩
  · change C.card ≤ k
    simp [h]
  have sub : shift C x ⊆ kernel974 n k := by
    intro w mw
    obtain ⟨y,p,rfl⟩ := mem_image.mp mw
    exact mem_filter.mpr ⟨mem_univ _,by rw [smul_sub,(mem_filter.mp p).2,(mem_filter.mp m).2,sub_self]⟩
  simpa using (card_le_card sub).trans (small974 _ pos)

lemma tile1089 (k : ℕ) (z : Fin n) (S : Finset (Fin n)) (h : rigid975 S k)
    (m : (cell1089 k z S).Nonempty) : cell1089 k z S=S := by
  obtain ⟨x,mx⟩ := m
  obtain ⟨a,b⟩ := mem_filter.mp mx
  refine filter_true_of_mem fun y my => ?_
  have e := h y my x a
  rwa [smul_sub,b,sub_eq_zero] at e

lemma local1089 (U : Finset (Fin n)) (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ)
    (k : ℕ) (kd : k • d=0) (z : Fin n) :
    cell1089 k z univ ⊆ cell1089 k z U ∪ shift (cell1089 k z U) d := by
  intro y m
  have h := (mem_filter.mp m).2
  by_cases p : y ∈ U
  · exact mem_union_left _ (mem_filter.mpr ⟨p,h⟩)
  exact mem_union_right _ ((shift_mem _ _ _).mpr (mem_filter.mpr
    ⟨by simpa using fail y (mem_compl.mpr p),by rw [smul_add,h,kd,add_zero]⟩))

lemma full1089 (U : Finset (Fin n)) (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ)
    (k : ℕ) (kd : k • d=0) (z : Fin n)
    (S : Finset (Fin n)) (size : S.card=2) (eq : cell1089 k z U=S)
    (four : (cell1089 k z univ).card=4) : 2*S.card ≤ cost S Uᶜ d := by
  have l := local1089 U d fail k kd z
  rw [eq] at l
  have le := card_le_card l
  have h := card_union_add_card_inter S (shift S d)
  rw [shift_size] at h
  have e : Disjoint S (shift S d) := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  have a : hit S Uᶜ d=S := by
    apply filter_true_of_mem
    intro x m
    apply mem_compl.mpr
    intro p
    have w := (mem_filter.mp (show x ∈ cell1089 k z U by rwa [eq])).2
    apply disjoint_left.mp e m
    rw [shift_mem,← eq]
    exact mem_filter.mpr ⟨p,by rw [smul_add,w,kd,add_zero]⟩
  have b : hit S Uᶜ (-d)=S := by
    apply filter_true_of_mem
    intro x m
    apply mem_compl.mpr
    intro p
    have w := (mem_filter.mp (show x ∈ cell1089 k z U by rwa [eq])).2
    apply disjoint_left.mp e (show x+ -d ∈ S by
      rw [← eq];exact mem_filter.mpr ⟨p,by rw [smul_add,w,smul_neg,kd,neg_zero,add_zero]⟩)
    simpa using m
  rw [cost,a,b,two_mul]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

def cheap1090 (d : Fin n) (U S : Finset (Fin n)) :=
  S.card=2 ∧ ¬(d+d ≠ 0 ∧ 2*S.card ≤ cost S Uᶜ d)

def multiplier1090 (d : Fin n) (U S : Finset (Fin n)) :=
  if S.card=2 ∧ ¬(d+d ≠ 0 ∧ 2*S.card ≤ cost S Uᶜ d) then 1 else 2

lemma price1090 (A : Finset I) (R : I → Finset (Fin n)) (U : Finset (Fin n))
    (cover : ∀ y ∈ U, ∃ i ∈ A, y ∈ R i) (sub : ∀ i ∈ A, R i ⊆ U)
    (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ) (k : ℕ) (kd : k • d=0)
    (shape : k=2 ∨ (k=4 ∧ d+d ≠ 0))
    (same : ∀ i ∈ A, (R i).card=2 → rigid975 (R i) k) (z : Fin n) :
    (cell1089 k z univ).card ≤ ∑ i ∈ A, multiplier1090 d U (R i)*(cell1089 k z (R i)).card := by
  classical
  let C := cell1089 k z univ
  let P := fun i => cell1089 k z (R i)
  let f := fun i => multiplier1090 d U (R i)*(P i).card
  have cap : C.card ≤ k := cellCap1089 _ (by omega) z
  have localCover (y) (m : y ∈ cell1089 k z U) : ∃ i ∈ A, y ∈ P i := by
    obtain ⟨p,h⟩ := mem_filter.mp m
    obtain ⟨i,u,v⟩ := cover y p
    exact ⟨i,u,mem_filter.mpr ⟨v,h⟩⟩
  have lower (i) (m : i ∈ A) (p : (P i).Nonempty) : 2 ≤ f i := by
    unfold f multiplier1090
    split
    next h =>
      have e : P i=R i := tile1089 _ _ _ (same i m h.1) p
      rw [e,h.1]
    have := card_pos.mpr p
    omega
  by_cases h : ∃ i ∈ A, (P i).Nonempty ∧ cheap1090 d U (R i)
  swap
  · have l := (card_le_card (local1089 U d fail k kd z)).trans (card_union_le _ _)
    rw [shift_size,← two_mul] at l
    have w : (cell1089 k z U).card ≤ ∑ i ∈ A, (P i).card :=
      (card_le_card (show cell1089 k z U ⊆ A.biUnion P from fun y m =>
        mem_biUnion.mpr (localCover y m))).trans card_biUnion_le
    refine l.trans ((Nat.mul_le_mul_left 2 w).trans ?_)
    rw [mul_sum]
    refine sum_le_sum fun i m => ?_
    change 2*(P i).card ≤ multiplier1090 d U (R i)*(P i).card
    unfold multiplier1090
    rcases (P i).eq_empty_or_nonempty with e|p
    · simp [e]
    unfold cheap1090 at h
    rw [if_neg (fun g => h ⟨i,m,p,g⟩)]
  obtain ⟨i,m,p,bad⟩ := h
  have eq : P i=R i := tile1089 _ _ _ (same i m bad.1) p
  have a := lower i m p
  change C.card ≤ ∑ j ∈ A, f j
  by_contra! no
  have l := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) m
  have q : k=4 ∧ d+d ≠ 0 := shape.resolve_left (by omega)
  have four : C.card=4 := by
    have r := torsion974 C d (by
      intro y my
      exact mem_filter.mpr ⟨mem_univ _,by rw [smul_add,(mem_filter.mp my).2,kd,add_zero]⟩)
    by_contra e
    rw [show C.card=3 by omega] at r
    rw [q.1,show (4:ℕ)=3+1 by decide,succ_nsmul,r,zero_add] at kd
    exact q.2 (by rw [kd,zero_add])
  have only : cell1089 k z U=R i := by
    refine Subset.antisymm ?_ ?_
    · intro y my
      obtain ⟨j,mj,b⟩ := localCover y my
      by_cases e : j=i
      · rwa [e,eq] at b
      have g := lower j mj ⟨y,b⟩
      have u := sum_le_sum_of_subset (f:=f) (insert_subset mj (singleton_subset_iff.mpr m))
      rw [sum_insert (by simp [e]),sum_singleton] at u
      omega
    intro y my
    exact mem_filter.mpr ⟨sub i m my,(mem_filter.mp (show y ∈ P i by rwa [eq])).2⟩
  exact bad.2 ⟨q.2,full1089 U d fail k kd z _ bad.1 only four⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma orbit1091 (S H : Finset (Fin n)) (d : Fin n) (size : S.card=2)
    (ne : d+d ≠ 0) (lock : blocked S H d) (high : 2*S.card ≤ cost S H d) :
    coversOrbit S (d+d) := by
  intro x m y p
  have a : x+(d+d) ≠ x := by simpa using ne
  have eq : S={x,x+(d+d)} := (eq_of_subset_of_card_le
    (insert_subset m (singleton_subset_iff.mpr ((full lock high).2 x m)))
    (by simp [size,a.symm])).symm
  rw [eq,mem_insert,mem_singleton] at p
  rcases p with e|e
  · exact ⟨0,by simp [e]⟩
  exact ⟨1,by simpa using e.symm⟩

theorem short1091 (A : Finset I) (R : I → Finset (Fin n)) (U : Finset (Fin n))
    (cover : ∀ y ∈ U, ∃ i ∈ A, y ∈ R i) (sub : ∀ i ∈ A, R i ⊆ U)
    (dis : Set.PairwiseDisjoint (A : Set I) R) (size : ∀ i ∈ A, 2 ≤ (R i).card)
    (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ) (k : ℕ) (kd : k • d=0)
    (shape : k=2 ∨ (k=4 ∧ d+d ≠ 0)) (lock : ∀ i ∈ A, blocked (R i) Uᶜ d)
    (same : ∀ i ∈ A, (R i).card=2 → rigid975 (R i) k) :
    n ≤ (∑ i ∈ A, 2*(big953 (R i).card+pair953 (R i).card))+2 := by
  classical
  let F := A.filter fun i => (R i).card=2 ∧ d+d ≠ 0 ∧ 2*(R i).card ≤ cost (R i) Uᶜ d
  have single : F.card ≤ 1 := by
    refine card_le_one.mpr fun i m j p => ?_
    obtain ⟨a,x,ne,u⟩ := mem_filter.mp m
    obtain ⟨b,y,_,v⟩ := mem_filter.mp p
    by_contra e
    exact unique_full (dis a b e) (card_pos.mp (by omega)) (card_pos.mp (by omega))
      (orbit1091 _ _ _ x ne (lock i a) u) (lock i a) (lock j b) u v
  have sum := sum_le_sum (s:=univ) (fun z _ => price1090 A R U cover sub d fail k kd shape same z)
  rw [sum1089,card_univ,Fintype.card_fin,sum_comm] at sum
  simp only [← mul_sum,sum1089] at sum
  have point (i) (m : i ∈ A) :
      multiplier1090 d U (R i)*(R i).card ≤ 2*(big953 (R i).card+pair953 (R i).card) +
        (if i ∈ F then 2 else 0) := by
    have := size i m
    simp only [multiplier1090,big953,pair953,F,mem_filter,m,true_and]
    split_ifs <;> omega
  have q := sum.trans (sum_le_sum point)
  have ss : F ⊆ A := filter_subset _ _
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ss,sum_const,smul_eq_mul] at q
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma pair1092 (S : Finset (Fin n)) (size : S.card=2) : ∃ x d, S={x,x+d} ∧ d ≠ 0 := by
  obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp size
  exact ⟨x,y-x,by rw [add_sub_cancel],sub_ne_zero.mpr h.symm⟩

lemma last1092 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (some : ∃ t ∈ A, (V t).card=2) (same : ∀ i ∈ A, (V i).card=2 → rigid975 (V i) 4) :
    ∃ t ∈ A, (V t).card=2 ∧ ∃ x d k, V t={x,x+d} ∧ k • d=0 ∧
      (k=2 ∨ (k=4 ∧ d+d ≠ 0)) ∧ ∀ i ∈ A, (V i).card=2 → rigid975 (V i) k := by
  by_cases all : ∀ i ∈ A, (V i).card=2 → rigid975 (V i) 2
  · obtain ⟨t,m,size⟩ := some
    obtain ⟨x,d,line,_⟩ := pair1092 _ size
    have e := all t m size (x+d) (by simp [line]) x (by simp [line])
    rw [add_sub_cancel_left] at e
    exact ⟨t,m,size,x,d,2,line,e,.inl rfl,all⟩
  push Not at all
  obtain ⟨t,m,size,no⟩ := all
  obtain ⟨x,d,line,_⟩ := pair1092 _ size
  have e := same t m size (x+d) (by simp [line]) x (by simp [line])
  rw [add_sub_cancel_left] at e
  refine ⟨t,m,size,x,d,4,line,e,.inr ⟨rfl,?_⟩,same⟩
  intro z
  apply no
  intro u mu v mv
  simp only [line,mem_insert,mem_singleton] at mu mv
  rw [smul_sub]
  rcases mu with rfl|rfl <;> rcases mv with rfl|rfl <;> simp [smul_add,two_smul,z]

theorem first1092 (V : Fin n → Finset (Fin n))
    (budget : budget953 (fun x => (V x).card))
    (base : ∃ w, placed V (univ.filter fun i => 3 ≤ (V i).card) w)
    (L : Finset (Fin n)) (large : ∀ i ∈ L, 2 ≤ (V i).card)
    (same : ∀ i ∈ L, (V i).card=2 → rigid975 (V i) 4) : ∃ g, placed V L g := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases h : ∃ t ∈ L, (V t).card=2
    swap
    · obtain ⟨w,ok⟩ := base
      have sub (i) (m : i ∈ L) : i ∈ univ.filter fun x => 3 ≤ (V x).card :=
        mem_filter.mpr ⟨mem_univ _,by have := large i m;have : (V i).card ≠ 2 := fun e => h ⟨i,m,e⟩;omega⟩
      exact ⟨w,fun i m j p => ok i (sub i m) j (sub j p)⟩
    obtain ⟨t,m,size,x,d,k,line,kd,shape,prev⟩ := last1092 V L h same
    let A := L.erase t
    obtain ⟨w,ok⟩ := ih A (erase_ssubset m) (fun i a => large i (mem_of_mem_erase a))
      (fun i a => same i (mem_of_mem_erase a))
    by_contra no
    have z : ¬∃ g, placed V (insert t A) g := by rwa [show A=L.erase t from rfl,insert_erase m]
    obtain ⟨fail,lock⟩ := stuck981 V A w ok t z
    let R := fun i => shift (V i) (w i)
    let U := used981 V A w
    have eq (i) : (R i).card=(V i).card := shift_size _ _
    have sub (i) (a : i ∈ A) : R i ⊆ U := fun _ p => mem_biUnion.mpr ⟨i,a,p⟩
    have l := short1091 A R U (fun _ p => mem_biUnion.mp p) sub (fun _ p _ q => ok _ p _ q)
      (fun i a => by rw [eq];exact large i (mem_of_mem_erase a)) d (edge1086 _ _ _ _ line fail) k kd shape
      (fun i a => block1086 _ _ _ _ _ line (lock i a) (sub i a))
      (fun i a e => shiftRigid1041 _ _ _ (prev i (mem_of_mem_erase a) ((eq i).symm.trans e)))
    simp only [eq] at l
    have top := sum_le_sum_of_subset (f:=fun i => 2*(big953 (V i).card+pair953 (V i).card))
      (subset_univ (insert t A))
    rw [sum_insert (show t ∉ A from notMem_erase _ _),size,show big953 2=0 by rfl,
      show pair953 2=1 by rfl,← mul_sum (s:=univ),sum_add_distrib] at top
    have room : 2*((∑ i, big953 (V i).card) + ∑ i, pair953 (V i).card) < n := budget.2.1
    omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

open scoped Classical in
noncomputable def rank1093 (S : Finset (Fin n)) : ℕ :=
  if rigid975 S 4 then 0 else if rigid975 S 8 then 1 else if rigid975 S 6 then 2 else 3

def orbitWidth1093 (j : ℕ) := if j=1 then 4 else if j=2 then 3 else 5

lemma stride1093 (S : Finset (Fin n)) (x d : Fin n) (line : S={x,x+d})
    (k : ℕ) : rigid975 S k ↔ k • d=0 := by
  constructor
  · intro h
    simpa using h (x+d) (by simp [line]) x (by simp [line])
  intro h u mu v mv
  simp only [line,mem_insert,mem_singleton] at mu mv
  rw [smul_sub]
  rcases mu with rfl|rfl <;> rcases mv with rfl|rfl <;> simp [smul_add,h]

lemma wide1093 (S : Finset (Fin n)) (x d : Fin n) (line : S={x,x+d})
    (high : 0 < rank1093 S) : wide216 (d+d) (orbitWidth1093 (rank1093 S)) := by
  intro U ne cl
  have b := torsion974 U (d+d) cl
  have l := card_pos.mpr ne
  have no : 4 • d ≠ 0 := by
    intro e
    rw [rank1093,if_pos ((stride1093 S x d line 4).mpr e)] at high
    omega
  have two : 3 ≤ U.card := by
    by_contra! h
    rcases (by omega : U.card=1 ∨ U.card=2) with e|e
    · rw [e,one_smul] at b
      exact no (by rw [show 4 • d=(d+d)+(d+d) by abel,b,add_zero])
    rw [e,two_smul] at b
    exact no (by rwa [show 4 • d=(d+d)+(d+d) by abel])
  by_cases h : U.card=3
  · have nz : 6 • d=0 := by rw [show 6 • d=3 • (d+d) by abel,← h,b]
    have w : 8 • d ≠ 0 := by
      intro q
      exact no (by rw [show 4 • d=2 • (8 • d-6 • d) by abel,q,nz,sub_self,smul_zero])
    rw [rank1093,if_neg (mt (stride1093 S x d line 4).mp no),
      if_neg (mt (stride1093 S x d line 8).mp w),if_pos ((stride1093 S x d line 6).mpr nz),h]
    decide
  by_cases p : U.card=4
  · have nz : 8 • d=0 := by rw [show 8 • d=4 • (d+d) by abel,← p,b]
    rw [rank1093,if_neg (mt (stride1093 S x d line 4).mp no),
      if_pos ((stride1093 S x d line 8).mpr nz),p]
    decide
  unfold orbitWidth1093
  split_ifs <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def waiting1094 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :=
  univ.filter fun i => (V i).card=2 ∧ i ∉ A

def shortfall1094 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (d : Fin n) :=
  ∑ i ∈ A, deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))

lemma loss1094 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (large : ∀ i ∈ A, 2 ≤ (V i).card) (t : Fin n)
    (no : ¬∃ g, placed V (insert t A) g)
    (x d : Fin n) (line : V t={x,x+d}) (high : 0 < rank1093 (V t)) :
    let k := orbitWidth1093 (rank1093 (V t))
    2*n + 6*(waiting1094 V A).card + shortfall1094 V A w d ≤
      (∑ i, wt1087 k (V i).card)+2 := by
  let k := orbitWidth1093 (rank1093 (V t))
  let D := waiting1094 V A
  have two : wt1087 k 2=6 := by unfold k orbitWidth1093;split_ifs <;> rfl
  have dis : Disjoint A D := disjoint_left.mpr fun _ m p => (mem_filter.mp p).2.2 m
  have q := sum_le_sum_of_subset (f:=fun i => wt1087 k (V i).card) (subset_univ (A ∪ D))
  have p : (∑ i ∈ D, wt1087 k (V i).card)=6*D.card := by
    rw [sum_congr (show D=D from rfl) (f:=fun i => wt1087 k (V i).card) (g:=fun _ => 6)
      (by intro i m;rw [(mem_filter.mp m).2.1,two]),sum_const,smul_eq_mul,mul_comm]
  rw [sum_union dis,p] at q
  have l := obstruction1088 V A w ok large t no x d line k (wide1093 _ _ _ line high)
  change 2*n + 6*D.card + (∑ i ∈ A, deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))) ≤
    (∑ i, wt1087 k (V i).card)+2
  omega

lemma scale1094 (j : ℕ) :
    wt1087 3 j=wt944 j+middle953 j ∧ wt1087 4 j=wt944 j+extra953 j := by
  unfold wt1087 toll1087 wt944 middle953 extra953
  constructor <;> split_ifs <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def stage1095 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n) :=
  (∀ i ∈ A, 2 ≤ (V i).card) ∧ (∀ i, 3 ≤ (V i).card → i ∈ A) ∧
  t ∉ A ∧ (V t).card=2 ∧ 0 < rank1093 (V t) ∧
  (∀ i ∈ A, (V i).card=2 → rank1093 (V i) ≤ rank1093 (V t))

def excess1095 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (d : Fin n) :=
  let k := orbitWidth1093 (rank1093 (V t))
  2*n + 6*(waiting1094 V A).card + shortfall1094 V A w d ≤ (∑ i, wt1087 k (V i).card)+2

def repair1095 (V : Fin n → Finset (Fin n)) :=
  ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (x d : Fin n),
    stage1095 V A t → placed V A w → V t={x,x+d} → d ≠ 0 →
    excess1095 V A t w d → ∃ g, placed V (insert t A) g

theorem layers1095 (V : Fin n → Finset (Fin n))
    (budget : budget953 (fun x => (V x).card))
    (base : ∃ w, placed V (univ.filter fun i => 3 ≤ (V i).card) w)
    (repair : repair1095 V) :
    ∃ g, placed V (univ.filter fun i => 2 ≤ (V i).card) g := by
  classical
  suffices ∀ L : Finset (Fin n), (∀ i ∈ L, 2 ≤ (V i).card) →
      (∀ i, 3 ≤ (V i).card → i ∈ L) → ∃ g, placed V L g from
    this _ (fun _ m => (mem_filter.mp m).2) (fun _ h => mem_filter.mpr ⟨mem_univ _,by omega⟩)
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro large all
    let P := L.filter fun i => (V i).card=2 ∧ 0 < rank1093 (V i)
    by_cases h : P.Nonempty
    swap
    · refine first1092 V budget base L large ?_
      intro i m size
      by_contra no
      have pos : 0 < rank1093 (V i) := by
        unfold rank1093
        rw [if_neg no]
        split_ifs <;> decide
      exact h ⟨i,mem_filter.mpr ⟨m,size,pos⟩⟩
    obtain ⟨t,m,maximal⟩ := exists_max_image P (fun i => rank1093 (V i)) h
    obtain ⟨mt,size,pos⟩ := mem_filter.mp m
    let A := L.erase t
    have low (i) (p : i ∈ A) := large i (mem_of_mem_erase p)
    have keep (i) (g : 3 ≤ (V i).card) : i ∈ A :=
      mem_erase.mpr ⟨fun e => by rw [e,size] at g;omega,all i g⟩
    obtain ⟨w,ok⟩ := ih A (erase_ssubset mt) low keep
    have stage : stage1095 V A t := by
      refine ⟨low,keep,notMem_erase _ _,size,pos,?_⟩
      intro i p s
      by_cases r : 0 < rank1093 (V i)
      · exact maximal i (mem_filter.mpr ⟨mem_of_mem_erase p,s,r⟩)
      omega
    obtain ⟨x,d,line,nz⟩ := pair1092 _ size
    rw [← insert_erase mt]
    change ∃ g, placed V (insert t A) g
    by_contra no
    exact no (repair A t w x d stage ok line nz (loss1094 V A w ok low t no x d line pos))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem third1096 (H : Finset (Fin n)) (d : Fin n) (size : Fintype.card (Fin n) < 3*H.card)
    (fail : ∀ x ∈ H, x+d ∉ H) : d+d+d ≠ 0 := by
  intro eq
  have t := triangle H d (-d)
  have f : (starts H d).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x hx
    exact fail x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have ed : -d-d=d := by
    rw [sub_eq_iff_eq_add,eq_comm]
    exact eq_neg_of_add_eq_zero_left eq
  rw [ed,starts_neg,f] at t
  omega

lemma holes1096 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) :
    n + 6*(waiting1094 V A).card < 3*(used981 V A w)ᶜ.card := by
  let D := waiting1094 V A
  let f := fun i => big953 (V i).card + 2*pair953 (V i).card
  have a : ∑ i ∈ A, f i = (used981 V A w).card := by
    unfold used981
    rw [used_size V A w ok]
    refine sum_congr rfl fun i m => ?_
    have := stage.1 i m
    unfold f big953 pair953
    split_ifs <;> omega
  have b : ∑ i ∈ D, f i = D.card*2 := by
    rw [sum_congr (show D=D from rfl) (f:=f) (g:=fun _ => 2)
      (by intro i m;unfold f;rw [(mem_filter.mp m).2.1];rfl),sum_const,smul_eq_mul]
  have dis : Disjoint A D := disjoint_left.mpr fun _ m p => (mem_filter.mp p).2.2 m
  have l := sum_le_sum_of_subset (f:=f) (subset_univ (A ∪ D))
  rw [sum_union dis,a,b] at l
  have h : 3*(∑ i, f i) < 2*n := by
    unfold f
    rw [sum_add_distrib,← mul_sum]
    exact budget.1
  have r := card_add_card_compl (used981 V A w)
  rw [Fintype.card_fin] at r
  change n+6*D.card < _
  omega

lemma many1096 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n)
    (d : Fin n) (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3) :
    250*(6*(waiting1094 V A).card+shortfall1094 V A w d) <
      17*(∑ i, pair953 (V i).card)+500 := by
  have h : 250*(∑ i, wt944 (V i).card) < 500*n+17*(∑ i, pair953 (V i).card) := budget.2.2.1
  simp only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] at ex
  omega

theorem light1096 (V : Fin n → Finset (Fin n))
    (cheap : (∑ i, wt1087 3 (V i).card) ≤ 2*n+3) : repair1095 V := by
  intro A t w x d stage _ _ _ ex
  have pos : 0 < (waiting1094 V A).card :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  let k := orbitWidth1093 (rank1093 (V t))
  have hk : 3 ≤ k := by unfold k orbitWidth1093;split_ifs <;> decide
  have top : (∑ i, wt1087 k (V i).card) ≤ 2*n+3 := by
    refine le_trans (sum_le_sum ?_) cheap
    intro i _
    unfold wt1087 toll1087
    split_ifs <;> omega
  change 2*n + 6*(waiting1094 V A).card + shortfall1094 V A w d ≤ (∑ i, wt1087 k (V i).card)+2 at ex
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def late1097 (n : ℕ) [NeZero n] :=
  ∀ (V : Fin n → Finset (Fin n)), (∑ i, (V i).card)=n →
    budget953 (fun i => (V i).card) → 2*n+3 < (∑ i, wt1087 3 (V i).card) →
    ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (x d : Fin n),
    stage1095 V A t → placed V A w → V t={x,x+d} → d ≠ 0 →
    d+d+d ≠ 0 → excess1095 V A t w d → ∃ g, placed V (insert t A) g

theorem pack1097 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun i => (V i).card))
    (repair : repair1095 V) (size : (∑ i, (V i).card)=n) :
    ∃ w, placed V (univ.filter fun i => 2 ≤ (V i).card) w := by
  refine layers1095 V budget ?_ repair
  apply triples1083 V size budget
  exact all1014 V budget _ fun _ m => (mem_filter.mp m).2

theorem horiz1097 (late : late1097 n) : horizontal955 n := by
  intro V size budget
  refine pack1097 V budget ?_ size
  by_cases cheap : (∑ i, wt1087 3 (V i).card) ≤ 2*n+3
  · exact light1096 V cheap
  intro A t w x d stage ok line nz ex
  by_contra no
  have l := holes1096 V budget A t stage w ok
  have q := (stuck981 V A w ok t no).1
  have third := third1096 _ _ (by rw [Fintype.card_fin];exact lt_of_le_of_lt (Nat.le_add_right _ _) l)
    (edge1086 _ _ _ _ line q)
  exact no (late V size budget (by omega) A t w x d stage ok line nz third ex)

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def idle1101 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n) (d : Fin n) :=
  A.filter fun i => (V i).card=2 ∧ cost (shift (V i) (w i)) (used981 V A w)ᶜ d=0

lemma idleBound1101 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (d : Fin n) : 2*(idle1101 V A w d).card ≤ shortfall1094 V A w d := by
  let f := fun i => deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))
  refine le_trans ?_ (sum_le_sum_of_subset (f:=f) (show idle1101 V A w d ⊆ A from filter_subset _ _))
  have g (i) (m : i ∈ idle1101 V A w d) : f i=2 := by
    obtain ⟨_,s,c⟩ := mem_filter.mp m
    simp [f,deficit1087,shift_size,s,c]
  rw [sum_congr rfl g,sum_const,smul_eq_mul,mul_comm]

lemma size1101 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (d : Fin n) (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3) :
    59 ≤ (∑ i, pair953 (V i).card) ∧ 184 ≤ n := by
  have pos : 0 < (waiting1094 V A).card :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have big := many1096 V budget A t w d ex ordinary
  simp only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] at ex
  have cap (j : ℕ) : wt944 j ≤ 4*big953 j + 6*pair953 j := by
    unfold wt944 big953 pair953
    split_ifs <;> omega
  have hi := sum_le_sum (s:=univ) (fun i _ => cap (V i).card)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hi
  have top : 3*((∑ i, big953 (V i).card)+2*(∑ i, pair953 (V i).card)) < 2*n := budget.1
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma touch1102 (S U : Finset (Fin n)) (x d : Fin n) (pos : 0 < cost S Uᶜ d) :
    ∃ y ∈ S, ∃ h ∉ U, ∃ a, shift {x,x+d} (-a) = {y,h} := by
  unfold cost at pos
  rcases (show (hit S Uᶜ d).card ≠ 0 ∨ (hit S Uᶜ (-d)).card ≠ 0 by omega) with f|f
  · obtain ⟨y,m⟩ := card_pos.mp (Nat.pos_of_ne_zero f)
    obtain ⟨p,h⟩ := mem_filter.mp m
    refine ⟨y,p,y+d,mem_compl.mp h,y-x,?_⟩
    ext z
    rw [shift_mem,mem_insert,mem_singleton,mem_insert,mem_singleton,← sub_eq_add_neg,
      sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_sub_cancel,show x+d+(y-x)=y+d by abel]
  obtain ⟨y,m⟩ := card_pos.mp (Nat.pos_of_ne_zero f)
  obtain ⟨p,h⟩ := mem_filter.mp m
  refine ⟨y,p,y+ -d,mem_compl.mp h,y-d-x,?_⟩
  ext z
  rw [shift_mem,mem_insert,mem_singleton,mem_insert,mem_singleton,← sub_eq_add_neg,
    sub_eq_iff_eq_add,sub_eq_iff_eq_add,show x+(y-d-x)=y+ -d by abel,show x+d+(y-d-x)=y by abel,or_comm]

def replace1102 (A : Finset (Fin n)) (t i : Fin n) := insert t (A.erase i)

lemma exchange1102 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A)
    (x d : Fin n) (line : V t={x,x+d}) (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d) :
    ∃ v, placed V (replace1102 A t i) v ∧ (∀ j ∈ A, v j=w j) ∧
      ∃ z, (used981 V (replace1102 A t i) v)ᶜ ⊆ insert z (used981 V A w)ᶜ := by
  obtain ⟨y,my,h,mh,a,e⟩ := touch1102 _ _ x d touch
  rw [← line] at e
  have old : placed V (A.erase i) w := fun _ p _ q => ok _ (mem_of_mem_erase p) _ (mem_of_mem_erase q)
  have free : ∀ s ∈ V t, s+a ∉ used981 V (A.erase i) w := by
    intro s ms p
    have r : s+a ∈ shift (V t) (-a) := (shift_mem _ _ _).mpr (by simpa using ms)
    obtain ⟨j,l,b⟩ := mem_biUnion.mp p
    rw [e,mem_insert,mem_singleton] at r
    obtain ⟨ne,g⟩ := mem_erase.mp l
    rcases r with r|r
    · exact disjoint_left.mp (ok j g i m ne) b (by rwa [r])
    exact mh (mem_biUnion.mpr ⟨j,g,by rwa [← r]⟩)
  let v := Function.update w t (-a)
  have same (j) (l : j ∈ A) : v j=w j := Function.update_of_ne (by rintro rfl;contradiction) _ _
  refine ⟨v,add981 V _ w old t a free,same,?_⟩
  have sz : ((shift (V i) (w i)).erase y).card=1 := by rw [card_erase_of_mem my,shift_size,two]
  obtain ⟨z,eq⟩ := card_eq_one.mp sz
  refine ⟨z,?_⟩
  intro u mu
  apply mem_insert.mpr
  by_cases out : u ∈ used981 V A w
  swap
  · exact .inr (mem_compl.mpr out)
  left
  obtain ⟨j,l,b⟩ := mem_biUnion.mp out
  by_cases ne : j=i
  swap
  · exact (mem_compl.mp mu (mem_biUnion.mpr ⟨j,mem_insert_of_mem
      (mem_erase.mpr ⟨ne,l⟩),by rwa [same j l]⟩)).elim
  subst j
  have uy : u ≠ y := by
    intro r
    apply mem_compl.mp mu
    have vt : v t= -a := Function.update_self _ _ _
    exact mem_biUnion.mpr ⟨t,mem_insert_self _ _,by rw [vt,e,r];simp⟩
  exact mem_singleton.mp (show u ∈ ({z} : Finset (Fin n)) by rw [← eq];exact mem_erase.mpr ⟨uy,b⟩)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma newHit1103 (H K S : Finset (Fin n)) (z d : Fin n) (sub : K ⊆ insert z H) :
    (hit S K d).card ≤ (hit S H d).card + (if z-d ∈ S then 1 else 0) := by
  by_cases e : z-d ∈ S
  · rw [if_pos e]
    apply le_trans _ (card_insert_le (z-d) (hit S H d))
    apply card_le_card
    intro x m
    obtain ⟨a,p⟩ := mem_filter.mp m
    rcases mem_insert.mp (sub p) with f|f
    · exact mem_insert.mpr (.inl (eq_sub_iff_add_eq.mpr f))
    exact mem_insert_of_mem (mem_filter.mpr ⟨a,f⟩)
  rw [if_neg e,add_zero]
  apply card_le_card
  intro x m
  obtain ⟨a,p⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,(mem_insert.mp (sub p)).resolve_left
    (fun f => e (by rwa [← eq_sub_iff_add_eq.mpr f]))⟩

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma replace1104 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t i : Fin n)
    (miss : t ∉ A) (two : (V t).card=2) (m : i ∈ A) (size : (V i).card=2) :
    insert i (replace1102 A t i)=insert t A ∧
    (waiting1094 V (replace1102 A t i)).card=(waiting1094 V A).card := by
  have ne : i ≠ t := fun e => miss (by rwa [← e])
  have p : t ∈ waiting1094 V A := mem_filter.mpr ⟨mem_univ _,two,miss⟩
  have r : i ∉ (waiting1094 V A).erase t := fun e => (mem_filter.mp (mem_of_mem_erase e)).2.2 m
  have eq : waiting1094 V (replace1102 A t i)=insert i ((waiting1094 V A).erase t) := by
    ext x
    simp only [waiting1094,replace1102,mem_filter,mem_univ,mem_erase,mem_insert]
    grind
  rw [eq,card_insert_of_notMem r,card_erase_add_one p]
  unfold replace1102
  rw [insert_comm,insert_erase m]
  exact ⟨rfl,rfl⟩

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma slide1105 (S U T : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (sub : S ⊆ U) (lock : tight S (U \ S) T) (gap : line36 d S)
    (third : d+d+d ≠ 0) : cost S Uᶜ d ≤ 1 := by
  refine slide36 gap third (disjoint_left.mpr fun _ m p => mem_compl.mp p (sub m)) ?_
  intro t free y m h
  have clear (z) (l : z ∈ Uᶜ ∪ S) : z ∉ U \ S := by
    intro w
    exact (mem_union.mp l).elim (fun p => mem_compl.mp p (mem_sdiff.mp w).1) (mem_sdiff.mp w).2
  have away (v) (mv : v ∈ T) : y-x+v ∉ U \ S := by
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with e|e
    · rw [e,sub_add_cancel]; exact clear _ m
    rw [e,show y-x+(x+d)=y+d by abel]; exact clear _ h
  obtain ⟨v,mv,z,mz,e⟩ := lock t (fun _ q => clear _ (free _ q)) (y-x) away
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with r|r
  · left
    rw [r,sub_add_cancel] at e
    simpa [e] using mz
  rw [r,show y-x+(x+d)=y+d by abel] at e
  right
  rwa [shift_mem,e,add_neg_cancel_right]

lemma copy1105 (S : Finset (Fin n)) (d : Fin n) (gap : line36 d S)
    (z : Fin n) : line36 d (shift S z) := by
  obtain ⟨x,eq⟩ := gap
  refine ⟨x-z,?_⟩
  ext u
  rw [shift_mem,eq,mem_insert,mem_singleton,mem_insert,mem_singleton,← eq_sub_iff_add_eq,
      ← eq_sub_iff_add_eq,show x+d-z=x-z+d by abel]

open scoped Classical in
noncomputable def copies1105 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (d : Fin n) :=
  A.filter fun j => line36 d (V j)

theorem bound1105 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (large : ∀ i ∈ A, 2 ≤ (V i).card)
    (x d : Fin n) (line : V t={x,x+d}) (third : d+d+d ≠ 0)
    (no : ¬∃ g, placed V (insert t A) g) :
    (copies1105 V A d).card ≤ shortfall1094 V A w d := by
  classical
  let D := copies1105 V A d
  let U := used981 V A w
  have lock := (stuck981 V A w ok t no).2
  have point (j) (m : j ∈ D) :
      1 ≤ deficit1087 Uᶜ d (shift (V j) (w j)) := by
    obtain ⟨a,b⟩ := mem_filter.mp m
    have sub : shift (V j) (w j) ⊆ U := fun _ p => mem_biUnion.mpr ⟨j,a,p⟩
    have z := slide1105 _ U _ x d line sub (lock j a) (copy1105 _ d b (w j)) third
    obtain ⟨u,eq⟩ := b
    have s := card_insert_le u ({u+d} : Finset (Fin n))
    rw [card_singleton,← eq] at s
    have := large j a
    unfold deficit1087
    rw [if_pos (show (shift (V j) (w j)).card=2 by rw [shift_size];omega)]
    omega
  have h := sum_le_sum point
  rw [sum_const,smul_eq_mul,mul_one] at h
  exact h.trans (sum_le_sum_of_subset (show D ⊆ A from filter_subset _ _))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def rest1113 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (i : Fin n) (w : Fin n → Fin n) (e : Fin n) :=
  ∑ j ∈ A.erase i, deficit1087 (used981 V A w)ᶜ e (shift (V j) (w j))

lemma transfer1113 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t i : Fin n)
    (w v : Fin n → Fin n) (ok : placed V A w) (same : ∀ j ∈ A, v j=w j)
    (z d : Fin n) (sub : (used981 V (replace1102 A t i) v)ᶜ ⊆ insert z (used981 V A w)ᶜ) :
    rest1113 V A i w d ≤ shortfall1094 V (replace1102 A t i) v d + 2 := by
  let R := fun j => shift (V j) (w j)
  let H := (used981 V A w)ᶜ
  let K := (used981 V (replace1102 A t i) v)ᶜ
  let E := A.erase i
  have total (y : Fin n) : (∑ j ∈ E, if y ∈ R j then 1 else 0 : ℕ) ≤ 1 := by
    rw [← card_filter]
    refine card_le_one.mpr fun j p k q => ?_
    obtain ⟨a,b⟩ := mem_filter.mp p
    obtain ⟨e,f⟩ := mem_filter.mp q
    by_contra ne
    exact disjoint_left.mp (ok j (mem_of_mem_erase a) k (mem_of_mem_erase e) ne) b f
  have point (j) (p : j ∈ E) : deficit1087 H d (R j) ≤ deficit1087 K d (shift (V j) (v j))
      + (if z-d ∈ R j then 1 else 0) + (if z- -d ∈ R j then 1 else 0) := by
    have a := newHit1103 H K (R j) z d sub
    have b := newHit1103 H K (R j) z (-d) sub
    rw [same j (mem_of_mem_erase p)]
    change deficit1087 H d (R j) ≤ deficit1087 K d (R j) + _ + _
    unfold deficit1087 cost
    split <;> omega
  have c := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib] at c
  have l := sum_le_sum_of_subset (f:=fun j => deficit1087 K d (shift (V j) (v j)))
    (show E ⊆ replace1102 A t i from subset_insert _ _)
  have h₁ := total (z-d)
  have h₂ := total (z- -d)
  change (∑ j ∈ A.erase i, deficit1087 H d (R j)) ≤ (∑ j ∈ replace1102 A t i, deficit1087 K d (shift (V j) (v j))) + 2
  unfold E at c l h₁ h₂
  omega

theorem active1113 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) :
    e+e+e ≠ 0 ∧ (0 < rank1093 (V i) →
      2*n+6*(waiting1094 V A).card + rest1113 V A i w e ≤
        (∑ j, wt1087 (orbitWidth1093 (rank1093 (V i))) (V j).card)+4) := by
  let B := replace1102 A t i
  have miss := stage.2.2.1
  have sz := stage.2.2.2.1
  obtain ⟨v,p,same,z,sub⟩ := exchange1102 V A t w ok miss x d line i m two touch
  obtain ⟨eq,r⟩ := replace1104 V A t i miss sz m two
  have fail : ¬∃ g, placed V (insert i B) g := by unfold B;rwa [eq]
  have low (j) (h : j ∈ B) : 2 ≤ (V j).card := by
    rcases mem_insert.mp h with l|l
    · rw [l,sz]
    exact stage.1 j (mem_of_mem_erase l)
  constructor
  · have l := holes1096 V budget A t stage w ok
    have b : (used981 V A w).card = (used981 V B v).card := by
      unfold used981
      rw [used_size V A w ok,used_size V B v p]
      unfold B replace1102
      rw [sum_insert (fun h => miss (mem_of_mem_erase h)),← add_sum_erase A _ m,sz,two]
    rw [card_compl,b,← card_compl] at l
    exact third1096 _ _ (by rw [Fintype.card_fin];exact lt_of_le_of_lt (Nat.le_add_right _ _) l)
      (edge1086 _ _ _ _ gap (stuck981 V B v p i fail).1)
  intro high
  have l := loss1094 V B v p low i fail y e gap high
  unfold B at l
  rw [r] at l
  have h := transfer1113 V A t i w v ok same z e sub
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem frequency1106 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) :
    (0 < rank1093 (V i) →
      2*n+6*(waiting1094 V A).card + (copies1105 V A e).card ≤
        (∑ j, wt1087 (orbitWidth1093 (rank1093 (V i))) (V j).card)+3) := by
  classical
  let B := replace1102 A t i
  have miss := stage.2.2.1
  have sz := stage.2.2.2.1
  obtain ⟨v,p,_⟩ := exchange1102 V A t w ok miss x d line i m two touch
  obtain ⟨eq,r⟩ := replace1104 V A t i miss sz m two
  have fail : ¬∃ g, placed V (insert i B) g := by unfold B;rwa [eq]
  have low (j) (h : j ∈ B) : 2 ≤ (V j).card := by
    rcases mem_insert.mp h with l|l
    · rw [l,sz]
    exact stage.1 j (mem_of_mem_erase l)
  intro high
  have third := (active1113 V budget A t stage w ok x d line no i m two touch y e gap).1
  have l := loss1094 V B v p low i fail y e gap high
  have f := bound1105 V B i v p low y e gap third fail
  have le : copies1105 V A e ⊆ insert i (copies1105 V B e) := by
    intro j h
    obtain ⟨a,b⟩ := mem_filter.mp h
    by_cases q : j=i
    · exact mem_insert.mpr (.inl q)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨q,a⟩),b⟩)
  have := (card_le_card le).trans (card_insert_le _ _)
  change (waiting1094 V B).card=(waiting1094 V A).card at r
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def scarce1108 (H : Finset (Fin n)) (e : Fin n) := (starts H e).card ≤ 2

lemma rare1108 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (st : (V t).card=2)
    (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) : scarce1108 (used981 V A w)ᶜ e := by
  let U := used981 V A w
  let B := replace1102 A t i
  obtain ⟨v,p,_,z,sub⟩ := exchange1102 V A t w ok miss x d line i m two touch
  let W := used981 V B v
  have fail : ¬∃ g, placed V (insert i B) g := by
    unfold B replace1102
    rwa [insert_comm,insert_erase m]
  have eq : U.card=W.card := by
    unfold U W used981
    rw [used_size V A w ok,used_size V B v p]
    unfold B replace1102
    rw [sum_insert (fun h => miss (mem_of_mem_erase h)),← add_sum_erase A _ m,st,two]
  have low : (Wᶜ \ Uᶜ).card ≤ 1 := by
    apply le_trans (card_le_card (show Wᶜ \ Uᶜ ⊆ {z} from fun _ a =>
      mem_singleton.mpr ((mem_insert.mp (sub (mem_sdiff.mp a).1)).resolve_right (mem_sdiff.mp a).2))) (card_singleton _).le
  have l : (Uᶜ \ Wᶜ).card ≤ 1 := by
    rw [card_sdiff_comm (show Uᶜ.card=Wᶜ.card by rw [card_compl,card_compl,eq])]
    exact low
  obtain ⟨h,bound⟩ := card_le_one_iff_subset_singleton.mp l
  have keep (u) (m' : u ∈ Uᶜ) (ne : u ≠ h) : u ∈ Wᶜ := by
    by_contra g
    exact ne (mem_singleton.mp (bound (mem_sdiff.mpr ⟨m',g⟩)))
  by_contra q
  obtain ⟨u,b,c,f,g⟩ := relocate (lt_of_not_ge q) h
  exact edge1086 _ _ _ _ gap (stuck981 V B v p i fail).1 u (keep u b f) (keep _ c g)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma neg1109 {H : Finset (Fin n)} {a : Fin n} (m : scarce1108 H a) :
    scarce1108 H (-a) := by
  unfold scarce1108
  rwa [starts_neg]

theorem sumfree1109 {H : Finset (Fin n)} (many : n+6 < 3*H.card)
    {a b : Fin n} (m : scarce1108 H a) (l : scarce1108 H b) :
    ¬scarce1108 H (a+b) := by
  intro p
  have q := triangle H (-a) b
  rw [Fintype.card_fin,starts_neg,sub_neg_eq_add,add_comm b a] at q
  unfold scarce1108 at *
  omega

lemma spread1109 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g) :
    let H := (used981 V A w)ᶜ
    n+6 < 3*H.card ∧ scarce1108 H d ∧ ∀ i ∈ A, (V i).card=2 →
      0 < cost (shift (V i) (w i)) H d → ∀ e, line36 e (V i) → scarce1108 H e := by
  have pos : 0 < (waiting1094 V A).card :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have h := holes1096 V budget A t stage w ok
  have f := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  refine ⟨(lt_of_le_of_lt (by omega) h),?_,?_⟩
  · have eq : starts (used981 V A w)ᶜ d=∅ := eq_empty_iff_forall_notMem.mpr
      fun _ p => f _ (mem_filter.mp p).1 (mem_filter.mp p).2
    unfold scarce1108
    rw [eq,card_empty]
    decide
  rintro i m two touch e ⟨y,gap⟩
  exact rare1108 V A t w ok stage.2.2.1 stage.2.2.2.1 x d line no i m two touch y e gap
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

def edgeAt (d x : G) : Finset G := {x,x+d}

lemma edge_sz {d : G} (ne : d ≠ 0) (x : G) : (edgeAt d x).card = 2 := by
  simp [edgeAt, ne]

def MatchingOn (A : Finset I) (d : I → G) (X : Finset G) (P : I → Finset G) : Prop :=
  (∀ i ∈ A, (∃ x, P i = edgeAt (d i) x) ∧ P i ⊆ X) ∧
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (P i) (P j)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def exits838 (S H : Finset G) (d : G) : Finset G :=
  H.filter fun z => z-d ∈ S ∨ z+d ∈ S

theorem single838 {S H : Finset G} {d z : G} (full : 2 ≤ cost S H d)
    (only : exits838 S H d ⊆ {z}) : z-d ∈ S ∧ z+d ∈ S := by
  have aux (e : G) (he : e=d ∨ e= -d) : hit S H e ⊆ {z-e} := by
    intro w hw
    obtain ⟨hs,hh⟩ := mem_filter.mp hw
    have mem : w+e ∈ exits838 S H d := by
      refine mem_filter.mpr ⟨hh,?_⟩
      rcases he with rfl|rfl
      · exact Or.inl (by simpa)
      · exact Or.inr (by simpa)
    rw [←mem_singleton.mp (only mem)]
    simp
  have a := aux d (.inl rfl)
  have b := aux (-d) (.inr rfl)
  have ha := card_le_card a
  have hb := card_le_card b
  rw [card_singleton] at ha hb
  unfold cost at full
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hit S H d).card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (hit S H (-d)).card by omega)
  have au := mem_singleton.mp (a hu)
  have bv := mem_singleton.mp (b hv)
  rw [sub_neg_eq_add] at bv
  exact ⟨au ▸ (mem_filter.mp hu).1,bv ▸ (mem_filter.mp hv).1⟩

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem collide881 {S H : Finset G} {d e : G}
    (line : ∃ y, S = edgeAt e y) (nonzero : d+d ≠ 0)
    (full : 2 ≤ cost S H d)
    (outside : ¬ (e=d+d ∨ e= -(d+d))) :
    2 ≤ (exits838 S H d).card := by
  by_contra h
  obtain ⟨z,hs⟩ : (exits838 S H d).Nonempty := by
    by_contra hn
    unfold cost at full
    have clear (u : G) (hu : u=d ∨ u= -d) : hit S H u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      apply hn
      refine ⟨y+u, mem_filter.mpr ⟨q,?_⟩⟩
      rcases hu with rfl|rfl
      · exact Or.inl (by simpa)
      · exact Or.inr (by simpa)
    rw [clear d (.inl rfl),clear _ (.inr rfl)] at full
    simp at full
  have only : exits838 S H d ⊆ {z} := by
    intro w hw
    exact mem_singleton.mpr (card_le_one.mp (show (exits838 S H d).card ≤ 1 by omega) w hw z hs)
  obtain ⟨a,b⟩ := single838 full only
  obtain ⟨y,rfl⟩ := line
  simp only [edgeAt,mem_insert,mem_singleton] at a b
  have ne : z-d ≠ z+d := by
    intro eq
    rw [sub_eq_add_neg] at eq
    exact nonzero (neg_eq_iff_add_eq_zero.mp (add_left_cancel eq))
  have gap : e=d+d ∨ e= -(d+d) := by
    rcases a with a|a <;> rcases b with b|b
    · exact (ne (a.trans b.symm)).elim
    · left
      rw [←a] at b
      exact add_left_cancel (a:=z-d) (by rw [← b]; abel)
    · right
      rw [←b] at a
      exact add_left_cancel (a:=z+d) (by rw [← a]; abel)
    · exact (ne (a.trans b.symm)).elim
  exact outside gap
end Gap

open Finset
namespace Gap
variable {I : Type*} [DecidableEq I]

theorem popular874 (A : Finset I) (left right : I → Finset I) (t L : ℕ)
    (few : ∀ i ∈ A, 2 * (A.filter fun j => i ∉ left j ∧ i ∉ right j).card ≤ L+4) :
    2*((A.filter fun j => (left j).card ≤ t ∧ (right j).card ≤ t).card * (A.card - 2*t)) ≤ A.card*(L+4) := by
  let B := A.filter fun j => (left j).card ≤ t ∧ (right j).card ≤ t
  let f (i j : I) := if i ∉ left j ∧ i ∉ right j then (1:ℕ) else 0
  have row (i : I) (hi : i ∈ A) : 2*(∑ j ∈ B, f i j) ≤ L+4 := by
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    exact le_trans (Nat.mul_le_mul_left 2 (card_le_card
      (filter_subset_filter _ (filter_subset _ _)))) (few i hi)
  have col (j : I) (hj : j ∈ B) : A.card - 2*t ≤ ∑ i ∈ A,f i j := by
    obtain ⟨_,x,y⟩ := mem_filter.mp hj
    have sub : A ⊆ (A.filter fun i => i ∉ left j ∧ i ∉ right j) ∪ (left j ∪ right j) := by
      intro i hi
      by_cases h : i ∈ left j ∪ right j
      · exact mem_union_right _ h
      · simp only [mem_union,not_or] at h
        exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    have h' := card_union_le (left j) (right j)
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    omega
  have x := sum_le_sum col
  have y := sum_le_sum row
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at x y
  rw [sum_comm] at x
  exact (Nat.mul_le_mul_left 2 x).trans y
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def reaches1114 (D : Finset (Fin n)) (H : Finset (Fin n)) (e : Fin n → Fin n) (x : Fin n) :=
  D.filter fun i => x+e i ∈ H ∨ x-e i ∈ H

structure network1114 (D : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (H : Finset (Fin n))
    (e : Fin n → Fin n) (L : ℕ) : Prop where
  dis : Set.PairwiseDisjoint (D : Set (Fin n)) R
  clear : ∀ i ∈ D, Disjoint (R i) H
  line : ∀ i ∈ D, line36 (e i) (R i)
  size : ∀ i ∈ D, (R i).card=2
  nz : ∀ i ∈ D, e i+e i ≠ 0
  many : n+6 < 3*H.card
  scarce : ∀ i ∈ D, scarce1108 H (e i)
  copies : ∀ a, (D.filter fun i => e i=a ∨ e i= -a).card ≤ L+1
  loss : ∀ i ∈ D, (∑ j ∈ D.erase i, deficit1087 H (e i) (R j)) ≤ L+2

lemma reverse1114 (S : Finset (Fin n)) (a : Fin n) (h : line36 (-a) S) : line36 a S := by
  obtain ⟨x,g⟩ := h
  exact ⟨x+ -a,by rw [g,neg_add_cancel_right,pair_comm]⟩

theorem networkOf1114 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (D : Finset (Fin n)) (sub : D ⊆ A)
    (two : ∀ i ∈ D, (V i).card=2) (ord : ∀ i ∈ D, rank1093 (V i)=3)
    (touch : ∀ i ∈ D, 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (e : Fin n → Fin n) (gaps : ∀ i ∈ D, line36 (e i) (V i))
    (L : ℕ) (price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2) :
    network1114 D (fun i => shift (V i) (w i)) (used981 V A w)ᶜ e L := by
  classical
  obtain ⟨many,_,rare⟩ := spread1109 V budget A t stage w ok x d line no
  refine ⟨fun _ a _ b => ok _ (sub a) _ (sub b),?_,fun i m => copy1105 _ _ (gaps i m) _,
    fun i m => (shift_size _ _).trans (two i m),?_,many,
    fun i m => rare i (sub m) (two i m) (touch i m) _ (gaps i m),?_,?_⟩
  · intro i m
    exact disjoint_left.mpr fun _ p q => mem_compl.mp q (mem_biUnion.mpr ⟨i,sub m,p⟩)
  · intro i m h
    obtain ⟨y,g⟩ := gaps i m
    have r := (stride1093 _ _ _ g 4).mpr (by rw [show 4 • e i=(e i+e i)+(e i+e i) by abel,h,zero_add])
    have l := ord i m
    rw [rank1093,if_pos r] at l
    omega
  · intro a
    let B := D.filter fun i => e i=a ∨ e i= -a
    have c : B ⊆ copies1105 V A a := by
      intro i m
      obtain ⟨p,h⟩ := mem_filter.mp m
      have g := gaps i p
      refine mem_filter.mpr ⟨sub p,?_⟩
      rcases h with l|l
      · rwa [l] at g
      apply reverse1114
      rwa [l] at g
    rcases B.eq_empty_or_nonempty with h|⟨i,m⟩
    · change B.card ≤ _
      simp [h]
    have p := (mem_filter.mp m).1
    obtain ⟨y,g⟩ := (mem_filter.mp (c m)).2
    have l := frequency1106 V budget A t stage w ok x d line no i (sub p) (two i p) (touch i p) y a g
      (by rw [ord i p];decide)
    simp only [ord i p,show orbitWidth1093 3=5 from rfl,ordinary1088] at l
    exact (card_le_card c).trans (by omega)
  intro i m
  obtain ⟨y,g⟩ := gaps i m
  have l := (active1113 V budget A t stage w ok x d line no i (sub m) (two i m) (touch i m)
    y _ g).2 (by rw [ord i m];decide)
  simp only [ord i m,show orbitWidth1093 3=5 from rfl,ordinary1088] at l
  exact le_trans (sum_le_sum_of_subset (erase_subset_erase i sub))
    (show rest1113 V A i w (e i) ≤ L+2 by omega)
end Gap

open Finset
namespace Gap
variable {I G : Type*} [DecidableEq I] [DecidableEq G]

theorem helper1115 (K bad used : Finset I) (F : Finset G)
    (toHub fromHub : I → Finset G) (L : ℕ)
    (rich : L+5+F.card*(L+3) < K.card) (busy : used.card ≤ 3)
    (bound : bad.card ≤ L+2)
    (incoming : ∀ i ∈ K, (toHub i).Nonempty)
    (outgoing : ∀ i ∈ K, i ∉ bad → i ∉ used → 2 ≤ (fromHub i).card)
    (few : ∀ z ∈ F, (K.filter fun i => z ∈ toHub i).card ≤ L+1)
    (distinct : ∀ z ∈ F, (K.filter fun i => z ∈ fromHub i).card ≤ 2) :
    ∃ i ∈ K, i ∉ used ∧ ∃ x ∈ toHub i, x ∉ F ∧ ∃ y ∈ fromHub i, y ∉ F ∧ x ≠ y := by
  let U := F.biUnion fun z => K.filter fun i => z ∈ toHub i
  let V := F.biUnion fun z => K.filter fun i => z ∈ fromHub i
  have u : U.card ≤ F.card*(L+1) := by
    refine card_biUnion_le.trans ((sum_le_sum few).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact le_rfl
  have v : V.card ≤ F.card*2 := by
    refine card_biUnion_le.trans ((sum_le_sum distinct).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact le_rfl
  have notsub : ¬ K ⊆ used ∪ bad ∪ U ∪ V := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    have h1 := card_union_le (used ∪ bad) U
    have h2 := card_union_le used bad
    rw [Nat.mul_add] at rich
    rw [Nat.mul_add] at u
    omega
  obtain ⟨i,hi,ho⟩ := not_subset.mp notsub
  simp only [mem_union,not_or] at ho
  obtain ⟨⟨⟨nu,nb⟩,hu⟩,hv⟩ := ho
  obtain ⟨x,hx⟩ := incoming i hi
  refine ⟨i,hi,nu,x,hx,fun h => hu (mem_biUnion.mpr ⟨x,h,mem_filter.mpr ⟨hi,hx⟩⟩),?_⟩
  have free (y : G) (hy : y ∈ fromHub i) : y ∉ F := fun h =>
    hv (mem_biUnion.mpr ⟨y,h,mem_filter.mpr ⟨hi,hy⟩⟩)
  have h := outgoing i hi nb nu
  · have hh : ¬ fromHub i ⊆ {x} := by
      intro he
      have := card_le_card he
      rw [card_singleton] at this
      omega
    obtain ⟨y,hy,ne⟩ := not_subset.mp hh
    exact ⟨y,hy,free y hy,Ne.symm (by simpa using ne)⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {D : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
  {H : Finset (Fin n)} {e : Fin n → Fin n} {L : ℕ}

lemma exit1116 {S : Finset (Fin n)} {d z : Fin n} (m : z ∈ exits838 S H d) :
    ∃ y ∈ S, line36 d {y,z} := by
  rcases (mem_filter.mp m).2 with h|h
  · exact ⟨_,h,z-d,by rw [sub_add_cancel]⟩
  exact ⟨_,h,z,pair_comm _ _⟩

theorem pick1116 (net : network1114 D R H e L) (i : Fin n) (m : i ∈ D) (x : Fin n)
    (used F : Finset (Fin n)) (busy : used.card ≤ 3) (mi : i ∈ used)
    (pop : L+5+F.card*(L+3) < (reaches1114 D H e x).card) :
    ∃ j ∈ D, j ∉ used ∧ ∃ a ∈ R j, ∃ u ∈ H \ F, ∃ v ∈ H \ F,
      u ≠ v ∧ line36 (e j) {x,u} ∧ line36 (e i) {a,v} := by
  let K := reaches1114 D H e x
  let B := (D.erase i).filter fun j => cost (R j) H (e i) < 2
  have kd : K ⊆ D := filter_subset _ _
  have bad : B.card ≤ L+2 := by
    have low (j) (h : j ∈ B) : 1 ≤ deficit1087 H (e i) (R j) := by
      obtain ⟨a,b⟩ := mem_filter.mp h
      rw [deficit1087,if_pos (net.size j (mem_of_mem_erase a))]
      omega
    have g := sum_le_sum low
    rw [sum_const,smul_eq_mul,mul_one] at g
    exact g.trans ((sum_le_sum_of_subset (show B ⊆ D.erase i from filter_subset _ _)).trans (net.loss i m))
  let T := fun j => exits838 {x} H (e j)
  let W := fun j => exits838 (R j) H (e i)
  have incoming (j) (h : j ∈ K) : (T j).Nonempty := by
    rcases (mem_filter.mp h).2 with a|a
    · exact ⟨_,mem_filter.mpr ⟨a,.inl (by simp)⟩⟩
    exact ⟨_,mem_filter.mpr ⟨a,.inr (by simp)⟩⟩
  have out (j) (h : j ∈ K) (q : j ∉ insert i B) : 2 ≤ (W j).card := by
    have l := kd h
    apply collide881 (e:=e j) (net.line j l) (net.nz i m)
    · by_contra! p
      simp only [mem_insert,not_or] at q
      exact q.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨q.1,l⟩,p⟩)
    have z := sumfree1109 net.many (net.scarce i m) (net.scarce i m)
    have f := net.scarce j l
    rintro (a|a)
    · exact z (by rwa [a] at f)
    apply z
    rw [a] at f
    simpa using neg1109 f
  have few (z) (_ : z ∈ F) : (K.filter fun j => z ∈ T j).card ≤ L+1 := by
    refine le_trans (card_le_card ?_) (net.copies (z-x))
    intro j h
    obtain ⟨a,b⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨kd a,?_⟩
    rcases (mem_filter.mp b).2 with p|p <;> rw [mem_singleton] at p
    · left;rw [← p];abel
    right;rw [← p];abel
  have distinct (z) (_ : z ∈ F) : (K.filter fun j => z ∈ W j).card ≤ 2 := by
    let C := fun y => K.filter fun j => y ∈ R j
    have one (y) : (C y).card ≤ 1 := by
      refine card_le_one.mpr fun j h k g => ?_
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨p,q⟩ := mem_filter.mp g
      by_contra ne
      exact disjoint_left.mp (net.dis (kd a) (kd p) ne) b q
    refine le_trans (card_le_card ?_) ((card_union_le (C (z-e i)) (C (z+e i))).trans
      (Nat.add_le_add (one _) (one _)))
    intro j h
    obtain ⟨a,b⟩ := mem_filter.mp h
    rcases (mem_filter.mp b).2 with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨a,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,p⟩)
  have out' (j) (h : j ∈ K) (q : j ∉ B) (neq : j ≠ i) : 2 ≤ (W j).card :=
    out j h (by simp [q,neq])
  obtain ⟨j,h,g,u,a,b,v,c,l,ne⟩ := helper1115 K B used F T W L pop busy bad incoming
    (fun j h q neq => out' j h q (fun r => neq (r ▸ mi))) few distinct
  obtain ⟨y,p,hj⟩ := exit1116 a
  obtain ⟨r,w,hi⟩ := exit1116 c
  rw [mem_singleton] at p
  subst y
  exact ⟨j,kd h,g,r,w,u,mem_sdiff.mpr ⟨(mem_filter.mp a).1,b⟩,v,
    mem_sdiff.mpr ⟨(mem_filter.mp c).1,l⟩,ne,hj,hi⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma translate1117 (V S : Finset (Fin n)) (d : Fin n) (l : line36 d V) (r : line36 d S) :
    ∃ a, shift V a = S := by
  obtain ⟨x,h⟩ := l
  obtain ⟨y,g⟩ := r
  refine ⟨x-y,?_⟩
  ext u
  rw [shift_mem,h,g,mem_insert,mem_singleton,mem_insert,mem_singleton,
    ← eq_sub_iff_add_eq,← eq_sub_iff_add_eq,show x-(x-y)=y by abel,
    show x+d-(x-y)=y+d by abel]

lemma place1117 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (i : Fin n) (S : Finset (Fin n))
    (fit : ∃ a, shift (V i) a = S) (clear : ∀ z ∈ S, z ∉ used981 V A w) :
    ∃ g, placed V (insert i A) g ∧ (∀ j, j ≠ i → g j=w j) ∧
      used981 V (insert i A) g ⊆ S ∪ used981 V A w := by
  obtain ⟨a,h⟩ := fit
  let g := Function.update w i (-(-a))
  have same (j) (ne : j ≠ i) : g j=w j := Function.update_of_ne ne _ _
  refine ⟨g,add981 V A w ok i (-a) ?_,same,?_⟩
  · intro y m
    apply clear
    rw [← h,shift_mem,neg_add_cancel_right]
    exact m
  intro z mz
  obtain ⟨j,m,p⟩ := mem_biUnion.mp mz
  by_cases ne : j=i
  · subst j
    exact mem_union_left _ (by simpa [g,h] using p)
  rw [same j ne] at p
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,(mem_insert.mp m).resolve_left ne,p⟩)

lemma drop1117 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (j : Fin n) (m : j ∈ A) :
    placed V (A.erase j) w ∧ used981 V (A.erase j) w ⊆ used981 V A w \ shift (V j) (w j) := by
  refine ⟨fun _ p _ q => ok _ (mem_of_mem_erase p) _ (mem_of_mem_erase q),?_⟩
  intro x h
  obtain ⟨i,p,b⟩ := mem_biUnion.mp h
  obtain ⟨ne,g⟩ := mem_erase.mp p
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,g,b⟩,disjoint_left.mp (ok i g j m ne) b⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {D : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
  {H : Finset (Fin n)} {e : Fin n → Fin n} {L : ℕ}

theorem restore1118 (net : network1114 D R H e L) (V : Fin n → Finset (Fin n))
    (gaps : ∀ i ∈ D, line36 (e i) (V i)) (hub : Fin n → Fin n) (q : ℕ) (C : Finset (Fin n))
    (sub : C ⊆ D) (loc : ∀ i ∈ C, hub i ∈ R i)
    (pop : ∀ i ∈ C, L+5+q*(L+3) < (reaches1114 D H e (hub i)).card)
    (A : Finset (Fin n)) (w : Fin n → Fin n) (ok : placed V A w)
    (free : ∀ i ∈ C, hub i ∉ used981 V A w)
    (J F : Finset (Fin n)) (blocked : C ⊆ J)
    (busy : J.card+C.card ≤ 4) (spent : F.card+2*C.card ≤ q+2)
    (same : ∀ i ∈ D, i ∉ J → i ∈ A ∧ shift (V i) (w i)=R i)
    (holes : ∀ z ∈ H \ F, z ∉ used981 V A w) :
    ∃ g, placed V (C ∪ A) g := by
  induction C using Finset.strongInductionOn generalizing A w J F with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with h|⟨i,m⟩
    · rw [h,empty_union]; exact ⟨w,ok⟩
    have pos := card_pos.mpr (show C.Nonempty from ⟨i,m⟩)
    have count : F.card ≤ q := by omega
    obtain ⟨j,mj,nj,a,ma,u,mu,v,mv,ne,gj,gi⟩ :=
      pick1116 net i (sub m) (hub i) J F (by omega) (blocked m)
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _).trans_lt (pop i m))
    have ji : j ≠ i := fun l => nj (l.symm ▸ blocked m)
    have hi := loc i m
    have hu := (mem_sdiff.mp mu).1
    have hv := (mem_sdiff.mp mv).1
    obtain ⟨p,eq⟩ := same j mj nj
    obtain ⟨old,cut⟩ := drop1117 V A w ok j p
    rw [eq] at cut
    have away (x) (l : x ∉ used981 V A w) : x ∉ used981 V (A.erase j) w :=
      fun h => l (mem_sdiff.mp (cut h)).1
    have an : a ∉ used981 V (A.erase j) w := fun h => (mem_sdiff.mp (cut h)).2 ma
    obtain ⟨f,of',ef,sf⟩ := place1117 V _ w old i {a,v}
      (translate1117 _ _ _ (gaps i (sub m)) gi) (by
        intro z h;rw [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact an
        exact away _ (holes _ mv))
    have dis1 : hub i ≠ a := fun l => disjoint_left.mp (net.dis mj (sub m) ji) ma (l ▸ hi)
    have dis2 : hub i ≠ v := fun l => disjoint_left.mp (net.clear i (sub m)) hi (l.symm ▸ hv)
    have dis3 : u ≠ a := fun l => disjoint_left.mp (net.clear j mj) ma (l ▸ hu)
    obtain ⟨g,og,eg,sg⟩ := place1117 V _ f of' j {hub i,u}
      (translate1117 _ _ _ (gaps j mj) gj) (by
        intro z h hz
        have l := sf hz
        simp only [mem_insert,mem_singleton] at h
        simp only [mem_union,mem_insert,mem_singleton] at l
        have h1 := away _ (free i m)
        have h2 := away _ (holes u mu)
        grind)
    have ee : insert j (insert i (A.erase j))=insert i A := by rw [insert_comm,insert_erase p]
    rw [ee] at og sg
    have cap (z) (l : z ∉ used981 V A w) (a1 : z ≠ hub i) (a2 : z ≠ u) (a3 : z ≠ a)
        (a4 : z ≠ v) : z ∉ used981 V (insert i A) g := by
      intro r
      have l' : z ∈ used981 V (insert i (A.erase j)) f :=
        (mem_union.mp (sg r)).resolve_left (by simp [a1,a2])
      exact away z l ((mem_union.mp (sf l')).resolve_left (by simp [a3,a4]))
    have next (k) (r : k ∈ C.erase i) : hub k ∉ used981 V (insert i A) g := by
      obtain ⟨ki,mk⟩ := mem_erase.mp r
      have kj : k ≠ j := fun l => nj (l ▸ blocked mk)
      have out := disjoint_left.mp (net.clear k (sub mk)) (loc _ mk)
      exact cap _ (free k mk)
        (fun l => disjoint_left.mp (net.dis (sub mk) (sub m) ki) (loc _ mk) (l.symm ▸ hi))
        (fun l => out (l.symm ▸ hu))
        (fun l => disjoint_left.mp (net.dis (sub mk) mj kj) (loc _ mk) (l.symm ▸ ma))
        (fun l => out (l.symm ▸ hv))
    have rem := card_erase_add_one m
    have jc := card_insert_le j J
    have fc := (card_insert_le u (insert v F)).trans (Nat.add_le_add_right (card_insert_le v F) _)
    have ret := ih (C.erase i) (erase_ssubset m) (fun _ l => sub (mem_of_mem_erase l))
      (fun _ l => loc _ (mem_of_mem_erase l)) (fun _ l => pop _ (mem_of_mem_erase l))
      (insert i A) g og next (insert j J) (insert u (insert v F))
      (fun _ l => mem_insert_of_mem (blocked (mem_of_mem_erase l))) (by omega) (by omega)
      (by
        intro k mk h
        simp only [mem_insert,not_or] at h
        obtain ⟨pk,rk⟩ := same k mk h.2
        have ki : k ≠ i := fun l => h.2 (l.symm ▸ blocked m)
        exact ⟨mem_insert_of_mem pk,by rw [eg k h.1,ef k ki,rk]⟩)
      (by
        intro z h
        simp only [mem_sdiff,mem_insert,not_or] at h
        exact cap _ (holes _ (mem_sdiff.mpr ⟨h.1,h.2.2.2⟩))
          (fun l => disjoint_left.mp (net.clear i (sub m)) hi (l ▸ h.1))
          h.2.1 (fun l => disjoint_left.mp (net.clear j mj) ma (l ▸ h.1)) h.2.2.1)
    rwa [union_insert,← insert_union,insert_erase m] at ret
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def reserve1119 (A : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (Z : Finset (Fin n))
    (h : Fin n → Fin n) := A.biUnion fun i => if i ∈ Z then {h i} else R i

open scoped Classical in
theorem unseat1119 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (Z : Finset (Fin n)) (h : Fin n → Fin n) (S : Finset (Fin n))
    (size : S.card ≤ 2) (clear : Disjoint S (reserve1119 A (fun i => shift (V i) (w i)) Z h)) :
    ∃ C ⊆ Z, C ⊆ A ∧ C.card + (S ∩ (used981 V A w)ᶜ).card ≤ 2 ∧
      (∀ i ∈ C, h i ∉ S) ∧ (∀ z ∈ S, z ∉ used981 V (A \ C) w) := by
  let R := fun i => shift (V i) (w i)
  let C := A.filter fun i => (S ∩ R i).Nonempty
  have sub : C ⊆ A := filter_subset _ _
  have zc : C ⊆ Z := by
    intro i m
    obtain ⟨p,y,r⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_inter.mp r
    by_contra q
    exact disjoint_left.mp clear a (mem_biUnion.mpr ⟨i,p,by rw [if_neg q];exact b⟩)
  refine ⟨C,zc,sub,?_,?_,?_⟩
  · let Q := fun i => S ∩ R i
    have sep : Set.PairwiseDisjoint (C : Set (Fin n)) Q :=
      fun _ p _ q e => (ok _ (sub p) _ (sub q) e).mono inter_subset_right inter_subset_right
    have u : C.biUnion Q ⊆ S ∩ used981 V A w := by
      intro y m
      obtain ⟨i,p,r⟩ := mem_biUnion.mp m
      obtain ⟨a,b⟩ := mem_inter.mp r
      exact mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨i,sub p,b⟩⟩
    have c := card_le_card u
    rw [card_biUnion sep] at c
    have l := sum_le_sum (s:=C) (f:=fun _ => 1) (g:=fun i => (Q i).card)
      (fun i m => card_pos.mpr (mem_filter.mp m).2)
    rw [sum_const,smul_eq_mul,mul_one] at l
    have f : S ∩ (used981 V A w)ᶜ=S \ used981 V A w := by ext;simp
    rw [f]
    have := card_sdiff_add_card_inter S (used981 V A w)
    omega
  · intro i m a
    exact disjoint_left.mp clear a (mem_biUnion.mpr ⟨i,sub m,by rw [if_pos (zc m)];simp⟩)
  intro z m p
  obtain ⟨i,l,b⟩ := mem_biUnion.mp p
  obtain ⟨a,q⟩ := mem_sdiff.mp l
  exact q (mem_filter.mpr ⟨a,z,mem_inter.mpr ⟨m,b⟩⟩)

lemma free1119 (W : Finset (Fin n)) (d : Fin n) (cap : 2*W.card<n) :
    ∃ x, Disjoint ({x,x+d} : Finset (Fin n)) W := by
  have l := card_union_le W (shift W d)
  rw [shift_size] at l
  obtain ⟨x,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show (W ∪ shift W d).card < (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin];omega)
  simp only [mem_union,shift_mem,not_or] at m
  refine ⟨x,disjoint_left.mpr ?_⟩
  · intro y h g
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact m.1 g
    exact m.2 g
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem direct1120 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (d : Fin n) (line : line36 d (V t))
    (D : Finset (Fin n)) (sub : D ⊆ A) (e : Fin n → Fin n) (gaps : ∀ i ∈ D, line36 (e i) (V i))
    (L : ℕ) (net : network1114 D (fun i => shift (V i) (w i)) (used981 V A w)ᶜ e L)
    (Z : Finset (Fin n)) (zd : Z ⊆ D) (hub : Fin n → Fin n)
    (loc : ∀ i ∈ Z, hub i ∈ shift (V i) (w i))
    (pop : ∀ i ∈ Z, 3*L+13 < (reaches1114 D (used981 V A w)ᶜ e (hub i)).card)
    (cap : 2*(reserve1119 A (fun i => shift (V i) (w i)) Z hub).card < n) :
    ∃ g, placed V (insert t A) g := by
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  obtain ⟨x,h⟩ := free1119 _ d cap
  let S : Finset (Fin n) := {x,x+d}
  obtain ⟨C,c,ca,b,protect,clear⟩ := unseat1119 V A w ok Z hub S
    (by simpa using card_insert_le x ({x+d} : Finset (Fin n))) h
  have old : placed V (A \ C) w := fun _ p _ q => ok _ (mem_sdiff.mp p).1 _ (mem_sdiff.mp q).1
  obtain ⟨f,p,same,cut⟩ := place1117 V _ w old t S (translate1117 _ _ _ line ⟨x,rfl⟩) clear
  have u : used981 V (A \ C) w ⊆ used981 V A w := by
    intro z m
    obtain ⟨j,l,g⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨j,(mem_sdiff.mp l).1,g⟩
  have away (i) (m : i ∈ C) : hub i ∉ used981 V (insert t (A \ C)) f := by
    intro g
    obtain ⟨j,l,r⟩ := mem_biUnion.mp ((mem_union.mp (cut g)).resolve_left (protect i m))
    obtain ⟨a,q⟩ := mem_sdiff.mp l
    exact disjoint_left.mp (ok j a i (ca m) (fun l => q (l.symm ▸ m))) r (loc i (c m))
  have pack := restore1118 net V gaps hub 2 C (fun _ m => zd (c m)) (fun _ m => loc _ (c m))
    (fun i m => by have := pop i (c m);omega) _ f p away C (S ∩ H) (Finset.Subset.refl _)
    (by omega) (by unfold H;omega)
    (by
      intro i m q
      have ne : i ≠ t := fun k => miss (k ▸ sub m)
      exact ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨sub m,q⟩),by rw [same i ne]⟩)
    (by
      intro z m g
      obtain ⟨a,q⟩ := mem_sdiff.mp m
      rcases mem_union.mp (cut g) with r|r
      · exact q (mem_inter.mpr ⟨r,a⟩)
      exact mem_compl.mp a (u r))
  rwa [union_insert,union_sdiff_of_subset ca] at pack
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {D : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
  {H : Finset (Fin n)} {e : Fin n → Fin n} {L : ℕ}

lemma reach1121 (net : network1114 D R H e L) (a b : Fin n → Fin n)
    (line : ∀ i ∈ D, R i={a i,b i}) (i : Fin n) (m : i ∈ D) :
    2*(D.filter fun j => i ∉ reaches1114 D H e (a j) ∧ i ∉ reaches1114 D H e (b j)).card ≤ L+4 := by
  let f := fun j => deficit1087 H (e i) (R j)
  let B := D.filter fun j => i ∉ reaches1114 D H e (a j) ∧ i ∉ reaches1114 D H e (b j)
  have pay (j) (mj : j ∈ B) : 2 ≤ f j := by
    obtain ⟨p,q,r⟩ := mem_filter.mp mj
    have out (z) (l : z ∈ R j) : z+e i ∉ H ∧ z+ -e i ∉ H := by
      rw [line j p,mem_insert,mem_singleton] at l
      simp only [reaches1114,mem_filter,m,true_and,not_or] at q r
      rcases l with h|h
      · rw [h,← sub_eq_add_neg]; exact q
      rw [h,← sub_eq_add_neg]; exact r
    have u : hit (R j) H (e i)=∅ := eq_empty_iff_forall_notMem.mpr
      fun _ h => (out _ (mem_filter.mp h).1).1 (mem_filter.mp h).2
    have v : hit (R j) H (-e i)=∅ := eq_empty_iff_forall_notMem.mpr
      fun _ h => (out _ (mem_filter.mp h).1).2 (mem_filter.mp h).2
    simp [f,deficit1087,net.size j p,cost,u,v]
  have z := (sum_le_sum pay).trans (sum_le_sum_of_subset (show B ⊆ D from filter_subset _ _))
  rw [sum_const,smul_eq_mul,mul_comm,← add_sum_erase _ _ m] at z
  have g : f i ≤ 2 := by unfold f deficit1087;split <;> omega
  have l : ∑ j ∈ D.erase i, f j ≤ L+2 := net.loss i m
  exact z.trans (by omega)

theorem popular1121 (net : network1114 D R H e L) (t : ℕ) :
    ∃ Z ⊆ D, ∃ h : Fin n → Fin n, (∀ i ∈ Z, h i ∈ R i) ∧
      (∀ i ∈ Z, t < (reaches1114 D H e (h i)).card) ∧
      2*((D.card-Z.card)*(D.card-2*t)) ≤ D.card*(L+4) := by
  have pick (i : Fin n) : ∃ a, i ∈ D → R i={a,a+e i} := by
    by_cases m : i ∈ D
    · obtain ⟨a,p⟩ := net.line i m
      exact ⟨a,fun _ => p⟩
    exact ⟨0,fun c => (m c).elim⟩
  choose a ha using pick
  let b := fun i => a i+e i
  let left := fun i => reaches1114 D H e (a i)
  let right := fun i => reaches1114 D H e (b i)
  let B := D.filter fun j => (left j).card ≤ t ∧ (right j).card ≤ t
  let h := fun i => if (left i).card ≤ t then b i else a i
  have q := popular874 D left right t L (reach1121 net a b ha)
  have l : B ⊆ D := filter_subset _ _
  refine ⟨D \ B,sdiff_subset,h,?_,?_,?_⟩
  · intro i m
    rw [ha i (mem_sdiff.mp m).1]
    unfold h b
    split <;> simp
  · intro i m
    obtain ⟨p,r⟩ := mem_sdiff.mp m
    unfold h
    split
    next c =>
      exact lt_of_not_ge (fun g => r (mem_filter.mpr ⟨p,c,g⟩))
    next c => exact lt_of_not_ge c
  rw [show D.card-(D \ B).card=B.card by have := card_sdiff_add_card_eq_card l;omega]
  exact q
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def rows1122 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :=
  A.filter fun i => (V i).card=2

omit [NeZero n] in
lemma count1122 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :
    (rows1122 V A).card + (waiting1094 V A).card = ∑ i, pair953 (V i).card := by
  have c : (rows1122 V A).card = ∑ i ∈ A, pair953 (V i).card := by rw [rows1122,card_filter];rfl
  have f : waiting1094 V A = Aᶜ.filter fun i => (V i).card=2 := by ext;simp [waiting1094,and_comm]
  rw [c,f,card_filter]
  exact sum_add_sum_compl A (fun i => pair953 (V i).card)

lemma room1122 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (large : ∀ i ∈ A, 2 ≤ (V i).card) (w : Fin n → Fin n) (Z : Finset (Fin n))
    (sub : Z ⊆ rows1122 V A) (hub : Fin n → Fin n) :
    (reserve1119 A (fun i => shift (V i) (w i)) Z hub).card + Z.card ≤
      (∑ i, big953 (V i).card)+2*(rows1122 V A).card := by
  let R := fun i => if i ∈ Z then ({hub i} : Finset (Fin n)) else shift (V i) (w i)
  have pay (i) (m : i ∈ A) :
      (R i).card + (if i ∈ Z then 1 else 0) = big953 (V i).card + 2*pair953 (V i).card := by
    have := large i m
    by_cases h : i ∈ Z
    · simp [R,h,(mem_filter.mp (sub h)).2,big953,pair953]
    rw [show R i=shift (V i) (w i) from if_neg h,shift_size,if_neg h]
    unfold big953 pair953
    split_ifs <;> omega
  have a : Z ⊆ A := sub.trans (filter_subset _ _)
  have b := sum_congr rfl pay
  rw [sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr a,← mul_sum] at b
  have le := sum_le_sum_of_subset (f:=fun i => big953 (V i).card) (subset_univ A)
  have c : (rows1122 V A).card = ∑ i ∈ A, pair953 (V i).card := by rw [rows1122,card_filter];rfl
  rw [c]
  exact (Nat.add_le_add_right (card_biUnion_le (s:=A) (t:=R)) _).trans (by omega)

lemma few1122 (a u t L : ℕ) (pos : 0 < a) (cap : 3*t ≤ a)
    (bound : 2*(u*(a-2*t)) ≤ a*(L+4)) : 2*u ≤ 3*(L+4) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    a*(2*u) ≤ (3*(a-2*t))*(2*u) := Nat.mul_le_mul_right _ (by omega)
    _ = 3*(2*(u*(a-2*t))) := by ring
    _ ≤ 3*(a*(L+4)) := Nat.mul_le_mul_left 3 bound
    _ = a*(3*(L+4)) := by ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

noncomputable def exceptional1123 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (w : Fin n → Fin n) (d : Fin n) :=
  (rows1122 V A \ idle1101 V A w d).filter fun i => rank1093 (V i) ≠ 3

theorem solve1123 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3)
    (small : 25*(exceptional1123 V A w d).card ≤ 3*(∑ i, pair953 (V i).card)) :
    ∃ g, placed V (insert t A) g := by
  classical
  by_contra no
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let W := ∑ i, wt944 (V i).card
  let r := (waiting1094 V A).card
  let L := W+2-(2*n+6*r)
  have short : 2*n+6*r+shortfall1094 V A w d ≤ W+2 := by
    simpa only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] using ex
  have eq : L+6*r+2*n=W+2 := by unfold L;omega
  have price : 250*W ≤ 500*n+17*p := budget.2.2.1.le
  have room : 50*B+56*p+100*W+50*(∑ i, extra953 (V i).card)<225*n := budget.2.2.2.1
  have pos : 0 < r := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  let Q := rows1122 V A
  let I := idle1101 V A w d
  let E := exceptional1123 V A w d
  let D := (Q \ I) \ E
  have iq : I ⊆ Q := by
    intro i m
    obtain ⟨p,h,_⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,h⟩
  have part : D.card+E.card+I.card+r=p := by
    have e : E ⊆ Q \ I := filter_subset _ _
    unfold D
    rw [card_sdiff_add_card_eq_card e,card_sdiff_add_card_eq_card iq]
    exact count1122 V A
  have idle : 2*I.card ≤ L := (idleBound1101 V A w d).trans (by omega)
  change 25*E.card ≤ 3*p at small
  have enough : 3*(3*L+13) ≤ D.card := by omega
  have dq : D ⊆ Q := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have sub : D ⊆ A := dq.trans (filter_subset _ _)
  have two (i) (m : i ∈ D) := (mem_filter.mp (dq m)).2
  have ord (i) (m : i ∈ D) : rank1093 (V i)=3 := by
    by_contra h
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have touch (i) (m : i ∈ D) : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d :=
    Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_filter.mpr ⟨sub m,two i m,g⟩)
  have pick (i : Fin n) : ∃ e, i ∈ D → line36 e (V i) := by
    by_cases h : i ∈ D
    · obtain ⟨y,e,g,_⟩ := pair1092 _ (two i h)
      exact ⟨e,fun _ => ⟨y,g⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e gaps using pick
  have net := networkOf1114 V budget A t stage w ok x d line no D sub two ord touch e gaps L eq
  obtain ⟨Z,zd,h,loc,pop,b⟩ := popular1121 net (3*L+13)
  have poor := few1122 _ _ _ _ (by omega : 0 < D.card) enough b
  apply no
  refine direct1120 V A t w ok stage.2.2.1 d ⟨x,line⟩ D sub e gaps L net Z zd h loc pop ?_
  have cap := room1122 V A stage.1 w Z (zd.trans dq) h
  have total : Q.card+r=p := count1122 V A
  change _ + Z.card ≤ B+2*Q.card at cap
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma odd1124 (odd : n%2 ≠ 0) (S : Finset (Fin n)) (x d : Fin n) (line : S={x,x+d})
    (third : d+d+d ≠ 0) : rank1093 S=3 := by
  have div (y : Fin n) (h : 2 • y = 0) : y=0 := by
    have z : n • y = 0 := by
      apply Fin.ext
      rw [val974,Nat.mul_mod_right,Fin.val_zero]
    conv_lhs at z =>
      arg 1
      rw [show n=n/2*2+1 by omega]
    rwa [add_smul,mul_smul,h,smul_zero,zero_add,one_smul] at z
  have a : 4 • d ≠ 0 := by
    intro h
    have q := div d (div (2 • d) (by rw [← mul_smul];exact h))
    exact third (by simp [q])
  have b : 8 • d ≠ 0 := fun h => a (div (4 • d) (by rw [← mul_smul];exact h))
  have c : 6 • d ≠ 0 := fun h => third (div (d+d+d) (by rw [show 2 • (d+d+d)=6 • d by abel,h]))
  rw [rank1093,if_neg (mt (stride1093 _ _ _ line 4).mp a),
    if_neg (mt (stride1093 _ _ _ line 8).mp b),if_neg (mt (stride1093 _ _ _ line 6).mp c)]

theorem oddLate1124 (odd : n%2 ≠ 0) : late1097 n := by
  intro V _ budget _ A t w x d stage ok line _ third ex
  by_contra no
  have ord := odd1124 odd _ _ _ line third
  refine no (solve1123 V budget A t stage w ok x d line ex ord ?_)
  have eq : exceptional1123 V A w d=∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i m => ?_
    obtain ⟨p,h⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    obtain ⟨l,size⟩ := mem_filter.mp a
    obtain ⟨y,e,g,_⟩ := pair1092 _ size
    have touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d :=
      Nat.pos_of_ne_zero fun u => b (mem_filter.mpr ⟨l,size,u⟩)
    exact h (odd1124 odd _ _ _ g (active1113 V budget A t stage w ok x d line no i l size touch y e g).1)
  simp [eq]

theorem oddHorizontal1124 (odd : n%2 ≠ 0) : horizontal955 n := horiz1097 (oddLate1124 odd)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def balance903 (D : Finset G) (t : G) (U : Finset G) : Prop :=
  ∀ a : G, (∑ x ∈ U, if x-a ∈ D then 1 else 0 : ℕ) =
    ∑ x ∈ U, if x-a+t ∈ D then 1 else 0

theorem whole903 [Fintype G] (D : Finset G) (t : G) :
    balance903 D t univ := by
  intro a
  have tr := Equiv.sum_comp (Equiv.addRight t) (fun x => if x-a ∈ D then (1:ℕ) else 0)
  rw [← tr]
  exact sum_congr rfl fun x _ => by
    change (if x+t-a ∈ D then (1:ℕ) else 0) = _
    rw [show x+t-a=x-a+t by abel]

theorem balance903.diff {D U V : Finset G} {t : G} (h : balance903 D t U)
    (k : balance903 D t V) (sub : V ⊆ U) : balance903 D t (U \ V) := by
  intro a
  have h1 := sum_sdiff sub (f := fun x => if x-a ∈ D then (1:ℕ) else 0)
  have h2 := sum_sdiff sub (f := fun x => if x-a+t ∈ D then (1:ℕ) else 0)
  exact Nat.add_right_cancel (h1.trans ((h a).trans (by rw [k a]; exact h2.symm)))

def closed903 (D : Finset G) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x-y+z ∈ D

theorem edge903 {D : Finset G} {t : G} (ht : t ∈ D) (neg : ∀ x ∈ D, -x ∈ D)
    (cl : closed903 D) (zero : 0 ∉ D) (x y : G) (gap : y-x ∈ D) :
    balance903 D t {x,y} := by
  have ne : x ≠ y := by rintro rfl; simp [zero] at gap
  intro a
  have e : y-a+t ∈ D ↔ x-a ∈ D := by
    constructor
    · intro h
      convert cl _ h _ gap _ (neg _ ht) using 1
      abel
    · intro h
      convert cl _ h _ (neg _ gap) _ ht using 1
      abel
  have f : x-a+t ∈ D ↔ y-a ∈ D := by
    constructor
    · intro h
      convert cl _ h _ ht _ gap using 1
      abel
    · intro h
      convert cl _ h _ gap _ ht using 1
      abel
  simp only [sum_insert (show x ∉ ({y} : Finset G) by simpa),sum_singleton,e,f]
  exact add_comm _ _

inductive Tiled903 (D : Finset G) : Finset G → Prop
  | empty : Tiled903 D ∅
  | more {U : Finset G} (x y : G) (gap : y-x ∈ D) (outside : Disjoint {x,y} U)
      (rest : Tiled903 D U) : Tiled903 D ({x,y} ∪ U)

theorem tile903 {D : Finset G} {t : G} (ht : t ∈ D) (neg : ∀ x ∈ D, -x ∈ D)
    (cl : closed903 D) (zero : 0 ∉ D) (U : Finset G) (bal : balance903 D t U) :
    Tiled903 D U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h]; exact .empty
    have e := bal x
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at e
    have n : (U.filter fun y => y-x ∈ D).Nonempty := by
      rw [← card_pos,e]
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using ht⟩⟩
    obtain ⟨y,hy⟩ := n
    obtain ⟨hy,g⟩ := mem_filter.mp hy
    have sub : ({x,y} : Finset G) ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
    have lt : U \ {x,y} ⊂ U :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 (by simp)⟩
    have rest := ih _ lt (bal.diff (edge903 ht neg cl zero x y g) sub)
    have h := Tiled903.more x y g (disjoint_left.mpr fun _ h h1 => (mem_sdiff.mp h1).2 h) rest
    rwa [union_sdiff_of_subset sub] at h
theorem complete903 [Fintype G] {I : Type*} [DecidableEq I] {D : Finset G} {t : G}
    (ht : t ∈ D) (neg : ∀ x ∈ D, -x ∈ D) (cl : closed903 D) (zero : 0 ∉ D)
    {A : Finset I} {d : I → G} {P : I → Finset G}
    (installed : MatchingOn A d univ P) (good : ∀ i ∈ A, d i ∈ D) :
    Tiled903 D (univ \ A.biUnion P) := by
  apply tile903 ht neg cl zero
  refine (whole903 D t).diff ?_ (subset_univ _)
  intro z
  have dis : Set.PairwiseDisjoint (A : Set I) P :=
    fun i hi j hj h => installed.2 i hi j hj h
  rw [sum_biUnion dis, sum_biUnion dis]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨x,hx⟩ := (installed.1 i hi).1
  rw [hx]
  exact edge903 ht neg cl zero x (x+d i) (by simpa using good i hi) z
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def colors910 (g : G) : Finset G := {g,-g,g+g+g,-(g+g+g)}

theorem neg910 (g : G) : ∀ x ∈ colors910 g, -x ∈ colors910 g := by
  intro x hx
  simp only [colors910,mem_insert,mem_singleton] at *
  rcases hx with rfl|rfl|rfl|rfl <;> simp

theorem closed910 {g : G} (period : (g+g+g)+(g+g+g)=0 ∨
    (g+g+g+g)+(g+g+g+g)=0) : closed903 (colors910 g) := by
  have up (x : G) (hx : x ∈ colors910 g) : x+(g+g) ∈ colors910 g := by
    simp only [colors910,mem_insert,mem_singleton] at *
    rcases hx with rfl|rfl|rfl|rfl
    · right; right; left; abel
    · left; abel
    · rcases period with h|h
      · right; left
        calc
          _ = (g+g+g)+(g+g+g)-g := by abel
          _ = -g := by rw [h,zero_sub]
      · right; right; right
        calc
          _ = (g+g+g+g)+(g+g+g+g)-(g+g+g) := by abel
          _ = -(g+g+g) := by rw [h,zero_sub]
    · right; left; abel
  have down (x : G) (hx : x ∈ colors910 g) : x-(g+g) ∈ colors910 g := by
    convert neg910 g _ (up _ (neg910 g x hx)) using 1
    abel
  have jump (x y : G) (hx : x ∈ colors910 g) (hy : y ∈ colors910 g) :
      x-g+y ∈ colors910 g := by
    simp only [colors910,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · simpa using hx
    · convert down x hx using 1; abel
    · convert up x hx using 1; abel
    · convert down _ (down x hx) using 1; abel
  intro x hx y hy z hz
  convert jump _ z (up _ (jump x _ hx (neg910 g _ hy))) hz using 1
  abel
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem third900 (H : Finset G) (s t q : G)
    (half : q+q=0) (three : s+s+s=q)
    (hs : ∀ x ∈ H, x+s ∉ H) (ht : ∀ x ∈ H, x+t ∉ H)
    (hqt : ∀ x ∈ H, x+(t+q) ∉ H) : 3*H.card ≤ Fintype.card G := by
  let h (x : G) : ℕ := if x ∈ H then 1 else 0
  let f (x : G) := h x + h (x+q)
  let g (x : G) := f x + f (x+t)
  have per (x : G) : f (x+q) = f x := by
    unfold f
    rw [add_assoc x q q,half,add_zero,add_comm]
  have zero (x : G) : f x = 0 ∨ f (x+t) = 0 := by
    by_cases hx : x ∈ H
    · right
      simp only [f,h,if_neg (ht x hx), add_assoc, if_neg (hqt x hx),add_zero]
    by_cases hx' : x+q ∈ H
    · right
      have a : x+t ∉ H := by
        have u := hqt _ hx'
        rwa [show x+q+(t+q)=x+t by rw [add_add_add_comm,half,add_zero]] at u
      have b : x+t+q ∉ H := by rw [add_right_comm]; exact ht _ hx'
      simp only [f,h,if_neg a,if_neg b,add_zero]
    · left; simp [f,h,hx,hx']
  have step (x : G) : f x + f (x+s) ≤ 2 := by
    have one (y : G) : h y + h (y+s) ≤ 1 := by
      by_cases hy : y ∈ H
      · simp [h,hy,hs y hy]
      · simp only [h,if_neg hy,zero_add]; split <;> omega
    have a := one x
    have b := one (x+q)
    rw [add_right_comm x q s] at b
    unfold f
    omega
  have tri (x : G) : f x + f (x+s+s) ≤ 2 := by
    have a := step (x+s+s)
    rw [show x+s+s+s=x+q by rw [← three]; abel, per] at a
    omega
  have bound (x : G) : g x + g (x+s) + g (x+s+s) ≤ 4 := by
    have a := step x
    have b := step (x+s)
    have c := tri x
    have d := step (x+t)
    have e := step (x+t+s)
    have k := tri (x+t)
    rw [add_right_comm x t s] at d e k
    rw [add_right_comm (x+s) t s] at e k
    unfold g
    rcases zero x with u|u <;> rcases zero (x+s) with v|v <;>
      rcases zero (x+s+s) with w|w <;> omega
  have tr (v : G → ℕ) (u : G) : ∑ x, v (x+u) = ∑ x, v x :=
    Equiv.sum_comp (Equiv.addRight u) v
  have hh : ∑ x, h x = H.card := by
    simp [h]
  have hf : ∑ x, f x = 2*H.card := by
    simp only [f,sum_add_distrib,tr h q,hh,two_mul]
  have hg : ∑ x, g x = 4*H.card := by
    simp only [g,sum_add_distrib,tr f t,hf]
    omega
  have z := sum_le_sum (s := (univ : Finset G)) (fun x _ => bound x)
  simp only [sum_add_distrib,add_assoc,tr g s,tr g (s+s),hg,sum_const,
    card_univ,smul_eq_mul] at z
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma count1126 (D W Y : Finset (Fin n)) (zero : 0 ∉ D)
    (quiet : ∀ x ∈ Y, ∀ e ∈ D, x+e ∉ Y) (tiles : Tiled903 D W) :
    2*(Y ∩ W).card ≤ W.card := by
  induction tiles with
  | empty => simp
  | @more U x y gap sep rest ih =>
    have ne : x ≠ y := by rintro rfl;exact zero (by simpa using gap)
    have l : (Y ∩ {x,y}).card ≤ 1 := by
      by_cases m : x ∈ Y
      · have q : y ∉ Y := by simpa using quiet x m (y-x) gap
        have h : Y ∩ {x,y} ⊆ {x} := by intro z p; simp only [mem_inter,mem_insert,mem_singleton] at p ⊢; grind
        simpa using card_le_card h
      have h : Y ∩ {x,y} ⊆ {y} := by intro z p; simp only [mem_inter,mem_insert,mem_singleton] at p ⊢; grind
      simpa using card_le_card h
    rw [inter_union_distrib_left,card_union_of_disjoint sep,card_pair ne]
    have := card_union_le (Y ∩ {x,y}) (Y ∩ U)
    omega

lemma allowed1126 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (D : Finset (Fin n)) (t : Fin n) (mt : t ∈ D)
    (neg : ∀ x ∈ D, -x ∈ D) (cl : closed903 D) (zero : 0 ∉ D)
    (good : ∀ i ∈ K, ∃ d ∈ D, line36 d (V i))
    (Y : Finset (Fin n)) (vac : Y ⊆ (used981 V A w)ᶜ)
    (quiet : ∀ x ∈ Y, ∀ e ∈ D, x+e ∉ Y) :
    2*(Y.card+K.card) ≤ n := by
  let R := fun i => shift (V i) (w i)
  have pick (i : Fin n) : ∃ d, i ∈ K → d ∈ D ∧ line36 d (R i) := by
    by_cases h : i ∈ K
    · obtain ⟨d,a,p⟩ := good i h
      exact ⟨d,fun _ => ⟨a,copy1105 _ _ p _⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e he using pick
  have ka : K ⊆ A := sub.trans (filter_subset _ _)
  have placed' : MatchingOn K e univ R :=
    ⟨fun i m => ⟨(he i m).2,subset_univ _⟩,fun i m j p => ok i (ka m) j (ka p)⟩
  have tiles := complete903 mt neg cl zero placed' (fun i m => (he i m).1)
  have bound := count1126 D _ Y zero quiet tiles
  have cut : Y ⊆ univ \ K.biUnion R := by
    intro x h
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro l
    obtain ⟨i,m,p⟩ := mem_biUnion.mp l
    exact mem_compl.mp (vac h) (mem_biUnion.mpr ⟨i,ka m,p⟩)
  rw [inter_eq_left.mpr cut] at bound
  have sz := card_sdiff_add_card_eq_card (subset_univ (K.biUnion R))
  have s : (K.biUnion R).card=K.card*2 := by
    rw [card_biUnion (show Set.PairwiseDisjoint (K : Set (Fin n)) R from
      fun _ p _ q => ok _ (ka p) _ (ka q))]
    rw [sum_congr rfl (g:=fun _ => 2) (fun i m => (shift_size (V i) (w i)).trans
      (mem_filter.mp (sub m)).2),sum_const,smul_eq_mul]
  rw [s,card_univ,Fintype.card_fin] at sz
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def rich1127 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n) (d : Fin n) :=
  (rows1122 V A).filter fun i => 2 ≤ cost (shift (V i) (w i)) (used981 V A w)ᶜ d

lemma poor1127 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n) (d : Fin n) :
    (rows1122 V A).card ≤ (rich1127 V A w d).card + shortfall1094 V A w d := by
  let Q := rows1122 V A
  let K := rich1127 V A w d
  let B := Q \ K
  have sub : B ⊆ A := sdiff_subset.trans (filter_subset _ _)
  have pay (i) (m : i ∈ B) :
      1 ≤ deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i)) := by
    obtain ⟨p,h⟩ := mem_sdiff.mp m
    have low : ¬2 ≤ cost (shift (V i) (w i)) (used981 V A w)ᶜ d := fun a => h (mem_filter.mpr ⟨p,a⟩)
    rw [deficit1087,if_pos ((shift_size _ _).trans (mem_filter.mp p).2)]
    omega
  have b := (sum_le_sum pay).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,mul_one] at b
  rw [← card_sdiff_add_card_eq_card (show rich1127 V A w d ⊆ rows1122 V A from filter_subset _ _),add_comm]
  exact Nat.add_le_add_left b _

lemma high1127 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (third : d+d+d ≠ 0) (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ rich1127 V A w d) : ¬line36 d (V i) := by
  obtain ⟨p,h⟩ := mem_filter.mp m
  have a := (mem_filter.mp p).1
  intro l
  have z := slide1105 _ (used981 V A w) _ x d line
    (fun _ q => mem_biUnion.mpr ⟨i,a,q⟩) ((stuck981 V A w ok t no).2 i a)
    (copy1105 _ d l (w i)) third
  omega

lemma slack1127 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (d : Fin n) (ex : excess1095 V A t w d)
    (rk : rank1093 (V t)=1 ∨ rank1093 (V t)=2) :
    n+4 < 2*((used981 V A w)ᶜ.card + (rich1127 V A w d).card) := by
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let Q := rows1122 V A
  have mass : (used981 V A w).card ≤ B+2*Q.card := by
    unfold used981
    rw [used_size V A w ok]
    have eq (i) (m : i ∈ A) : (V i).card=big953 (V i).card + 2*pair953 (V i).card := by
      have := stage.1 i m
      unfold big953 pair953
      split_ifs <;> omega
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum]
    have c : Q.card=∑ i ∈ A, pair953 (V i).card := by rw [show Q=rows1122 V A from rfl,rows1122,card_filter];rfl
    rw [c]
    exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ A)) _
  have top : 10*B + 11*p + 10*(∑ i, wt944 (V i).card) + 10*(∑ i, middle953 (V i).card) < 25*n :=
    budget.2.2.2.2.1
  have low : 0 < (waiting1094 V A).card := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have pay (j) : wt1087 (orbitWidth1093 (rank1093 (V t))) j ≤ wt944 j + middle953 j := by
    rcases rk with a|a
    · rw [a,show orbitWidth1093 1=4 by rfl,(scale1094 j).2]
      unfold extra953 middle953
      split_ifs <;> omega
    rw [a,show orbitWidth1093 2=3 by rfl,(scale1094 j).1]
  have z := sum_le_sum (s:=univ) (fun i _ => pay (V i).card)
  rw [sum_add_distrib] at z
  have b := poor1127 V A w d
  have eq : Q.card+(waiting1094 V A).card=p := count1122 V A
  unfold Q at mass eq
  unfold excess1095 at ex
  rw [card_compl, Fintype.card_fin]
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma either1128 (x y : Fin n) (hy : y ≠ 0) (a : 2 • x=0) (b : 2 • y=0) :
    x=0 ∨ x=y := by
  by_cases h : x=0
  · exact .inl h
  exact .inr (unique1040 _ _ h hy a b)

lemma four1128 (x y : Fin n) (hy : y+y ≠ 0) (a : 4 • x=0) (b : 4 • y=0) :
    x=0 ∨ x=y+y ∨ x=y ∨ x= -y := by
  have two : 2 • (y+y)=0 := by rwa [show 2 • (y+y)=4 • y by abel]
  rcases either1128 (x+x) (y+y) hy (by rwa [show 2 • (x+x)=4 • x by abel]) two with l|l
  · exact (either1128 x (y+y) hy (by rwa [two_smul]) two).imp_right .inl
  have p : 2 • (x-y)=0 := by rw [two_smul,show x-y+(x-y)=x+x-(y+y) by abel,l,sub_self]
  rcases either1128 (x-y) (y+y) hy p two with e|e
  · exact .inr (.inr (.inl (sub_eq_zero.mp e)))
  right;right;right
  rw [sub_eq_iff_eq_add.mp e,← add_eq_zero_iff_eq_neg,show y+y+y+y=4 • y by abel,b]

lemma options1128 (d e : Fin n) (nz : 4 • d ≠ 0) (k : 8 • d=0) (ne : e ≠ 0) (h : 8 • e=0) :
    e=d ∨ e= -d ∨ e=d+d ∨ e= -(d+d) ∨ e=d+d+d ∨ e= -(d+d+d) ∨ e=4 • d := by
  have q : 2 • (4 • d)=0 := by rw [← mul_smul];exact k
  have a : d+d+(d+d) ≠ 0 := by rwa [show d+d+(d+d)=4 • d by abel]
  have b : 4 • (d+d)=0 := by rwa [show 4 • (d+d)=8 • d by abel]
  rcases either1128 (4 • e) (4 • d) nz (by rw [← mul_smul];exact h) q with z|z
  · have l := four1128 e (d+d) a z b
    rw [show d+d+(d+d)=4 • d by abel] at l
    tauto
  have f : 4 • (e-d)=0 := by rw [smul_sub,z,sub_self]
  rcases four1128 (e-d) (d+d) a f b with r|r|r|r
  · exact .inl (sub_eq_zero.mp r)
  · right;right;right;right;right;left
    rw [sub_eq_iff_eq_add.mp r,← add_eq_zero_iff_eq_neg,
      show d+d+(d+d)+d+(d+d+d)=8 • d by abel,k]
  · right;right;right;right;left
    exact sub_eq_iff_eq_add.mp r
  right;left;rw [sub_eq_iff_eq_add.mp r];abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma bad1129 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (D : Finset (Fin n)) (t : Fin n) (mt : t ∈ D)
    (neg : ∀ x ∈ D, -x ∈ D) (cl : closed903 D) (zero : 0 ∉ D)
    (good : ∀ i ∈ K, ∃ d ∈ D, line36 d (V i))
    (d e : Fin n) (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ e)
    (rangeD : ∀ u ∈ D, u=d ∨ u= -d ∨ u=e ∨ u= -e) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  let H := (used981 V A w)ᶜ
  let Y := H \ starts H e
  have quiet (x) (m : x ∈ Y) (u) (p : u ∈ D) : x+u ∉ Y := by
    intro g
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨l,r⟩ := mem_sdiff.mp g
    rcases rangeD u p with y|y|y|y
    · exact fail x a (by rwa [y] at l)
    · exact fail _ l (by rw [y,neg_add_cancel_right];exact a)
    · exact b (mem_filter.mpr ⟨a,by rwa [y] at l⟩)
    exact r (mem_filter.mpr ⟨l,by rw [y,neg_add_cancel_right];exact a⟩)
  have z := allowed1126 V A w ok K sub D t mt neg cl zero good Y sdiff_subset quiet
  have l : Y.card+(starts H e).card=H.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change (starts H e).card ≤ 2 at rare
  change 2*(H.card+K.card) ≤ _
  omega

lemma one1129 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (d q : Fin n) (nz : q ≠ 0) (half : 2 • q=0)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ q)
    (only : ∀ i ∈ K, line36 q (V i)) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  apply bad1129 V A w ok K sub {q} q (mem_singleton_self _) _ _ _ _ d q fail rare
  · intro u m;exact .inr (.inr (.inl (mem_singleton.mp m)))
  · intro u m
    rw [mem_singleton.mp m,mem_singleton,neg_eq_iff_add_eq_zero]
    rwa [two_smul] at half
  · intro a h b g c f
    rw [mem_singleton.mp h,mem_singleton.mp g,mem_singleton.mp f,sub_self,zero_add]
    simp
  · simp [nz.symm]
  exact fun i m => ⟨q,mem_singleton_self _,only i m⟩

lemma both1129 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (d : Fin n) (nz : d ≠ 0) (third : d+d+d ≠ 0) (per : 6 • d=0 ∨ 8 • d=0)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ (d+d+d))
    (only : ∀ i ∈ K, line36 (d+d+d) (V i)) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  have cl : closed903 (colors910 d) := closed910 (by
    rw [show d+d+d+(d+d+d)=6 • d by abel,show d+d+d+d+(d+d+d+d)=8 • d by abel]; exact per)
  have zero : 0 ∉ colors910 d := by simp only [colors910,mem_insert,mem_singleton,eq_neg_iff_add_eq_zero,zero_add];tauto
  exact bad1129 V A w ok K sub _ d (by simp [colors910]) (neg910 d) cl zero
    (fun i m => ⟨d+d+d,by simp [colors910],only i m⟩) d _ fail rare
    (by intro u m;simpa [colors910] using m)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma half1130 (H : Finset (Fin n)) (d : Fin n) (fail : ∀ x ∈ H, x+d ∉ H) : 2*H.card ≤ n := by
  have sep : Disjoint H (shift H d) := disjoint_left.mpr fun _ m p => fail _ m ((shift_mem _ _ _).mp p)
  have l := card_le_univ (H ∪ shift H d)
  rwa [card_union_of_disjoint sep,shift_size,← two_mul,Fintype.card_fin] at l

lemma period1130 (S : Finset (Fin n)) (k : rank1093 S ≤ 1) : rigid975 S 8 := by
  by_cases a : rigid975 S 4
  · intro x m y p
    rw [show (8:ℕ)=2*4 from rfl,mul_smul,a x m y p,smul_zero]
  by_contra b
  rw [rank1093,if_neg a,if_neg b] at k
  split at k <;> omega

theorem eight1130 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (nz : d ≠ 0) (third : d+d+d ≠ 0)
    (ex : excess1095 V A t w d) (rk : rank1093 (V t)=1) :
    ∃ g, placed V (insert t A) g := by
  by_contra no
  let K := rich1127 V A w d
  let H := (used981 V A w)ᶜ
  have sub : K ⊆ rows1122 V A := filter_subset _ _
  have bound : n+4 < 2*(H.card+K.card) := slack1127 V budget A t stage w ok d ex (.inl rk)
  have nz4 : 4 • d ≠ 0 := by
    intro g
    rw [rank1093,if_pos ((stride1093 _ _ _ line 4).mpr g)] at rk
    omega
  have kd := (stride1093 _ _ _ line 8).mp (period1130 _ rk.le)
  have fail := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  obtain ⟨many,rare,spread⟩ := spread1109 V budget A t stage w ok x d line no
  have options (i) (m : i ∈ K) :
      (line36 (4 • d) (V i) ∧ scarce1108 H (4 • d)) ∨
      (line36 (d+d+d) (V i) ∧ scarce1108 H (d+d+d)) := by
    obtain ⟨p,h⟩ := mem_filter.mp m
    obtain ⟨l,size⟩ := mem_filter.mp p
    obtain ⟨y,e,g,ne⟩ := pair1092 _ size
    have old := (stage.2.2.2.2.2 i l size).trans rk.le
    have b := (stride1093 _ _ _ g 8).mp (period1130 _ old)
    have f (u) (r : line36 u (V i)) := spread i l size (by omega) u r
    have skip := high1127 V A t w ok x d line third no i m
    have skip2 := sumfree1109 many rare rare
    rcases options1128 d e nz4 kd ne b with r|r|r|r|r|r|r <;> rw [r] at g
    · exact (skip ⟨y,g⟩).elim
    · exact (skip (reverse1114 _ _ ⟨y,g⟩)).elim
    · exact (skip2 (f _ ⟨y,g⟩)).elim
    · exact (skip2 (f _ (reverse1114 _ _ ⟨y,g⟩))).elim
    · exact .inr ⟨⟨y,g⟩,f _ ⟨y,g⟩⟩
    · have h := reverse1114 (V i) (d+d+d) ⟨y,g⟩
      exact .inr ⟨h,f _ h⟩
    exact .inl ⟨⟨y,g⟩,f _ ⟨y,g⟩⟩
  apply (not_le_of_gt bound)
  rcases K.eq_empty_or_nonempty with emp|⟨i,m⟩
  · have l : 2*H.card ≤ n := half1130 H d fail
    rw [emp,card_empty];omega
  rcases options i m with ⟨_,q⟩|⟨_,q⟩
  · refine one1129 V A w ok K sub d _ nz4 (by rw [← mul_smul];exact kd) fail q ?_
    intro j p
    refine ((options j p).resolve_right (fun g => ?_)).1
    apply sumfree1109 many g.2 rare
    rwa [show d+d+d+d=4 • d by abel]
  refine both1129 V A w ok K sub d nz third (.inr kd) fail q ?_
  intro j p
  refine ((options j p).resolve_left (fun g => ?_)).1
  apply sumfree1109 many q rare
  rw [show d+d+d+d=4 • d by abel]; exact g.2
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma charge1131 (S H : Finset (Fin n)) (d e y : Fin n) (gap : line36 e S)
    (room : y ∈ H) (both : y+e ∈ H) (b : blocked S H d) :
    cost S H d ≤ cost S {y,y+e} d := by
  obtain ⟨u,h⟩ := translate1117 S {y,y+e} e gap ⟨y,rfl⟩
  have move (x) (m : x ∈ S) : x+ -u ∈ ({y,y+e} : Finset (Fin n)) := by
    rwa [← h,shift_mem,neg_add_cancel_right]
  have free (x) (m : x ∈ S) : x+ -u ∈ H := by
    rcases mem_insert.mp (move x m) with l|l
    · rwa [l]
    rwa [mem_singleton.mp l]
  have sub (a) (ha : -a=d ∨ -a= -d) : hit S H a ⊆ hit S {y,y+e} a := by
    intro x m
    obtain ⟨p,r⟩ := mem_filter.mp m
    obtain ⟨z,l,q⟩ := b _ free _ ha x p (by rwa [sub_neg_eq_add])
    rw [sub_neg_eq_add] at q
    exact mem_filter.mpr ⟨p,q ▸ move z l⟩
  exact Nat.add_le_add (card_le_card (sub _ (.inr rfl))) (card_le_card (sub _ (.inl (neg_neg d))))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma sixGap1132 (d e : Fin n) (third : d+d+d ≠ 0) (nz : 4 • d ≠ 0)
    (kd : 6 • d=0) (ke : 6 • e=0) (act : e+e+e ≠ 0) :
    e=d ∨ e= -d ∨ e=d+d+d := by
  have c := unique1040 _ _ act third (by rwa [show 2 • (e+e+e)=6 • e by abel])
    (by rwa [show 2 • (d+d+d)=6 • d by abel])
  let a := d+d
  have h : 3 • a=0 := by rwa [show 3 • a=6 • d by unfold a;abel]
  have k : a+a ≠ 0 := by rwa [show a+a=4 • d by unfold a;abel]
  have l : a ≠ 0 := fun p => k (by simp [p])
  have r : a ≠ -a := fun p => k (add_eq_zero_iff_eq_neg.mpr p)
  have eq : ({0,a,-a} : Finset (Fin n))=kernel974 n 3 := by
    refine eq_of_subset_of_card_le ?_ ((small974 3 (by decide)).trans ?_)
    · simp [kernel974,insert_subset_iff,h]
    simp [l,l.symm,r]
  have p : e-d ∈ kernel974 n 3 := by
    simp [kernel974,show 3 • (e-d)=(e+e+e)-(d+d+d) by abel,c]
  rw [← eq,mem_insert,mem_insert,mem_singleton] at p
  rcases p with z|z|z
  · exact .inl (sub_eq_zero.mp z)
  · right;right;rw [sub_eq_iff_eq_add.mp z]
  right;left;rw [sub_eq_iff_eq_add.mp z];unfold a;abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma fourGap1133 (H : Finset (Fin n)) (d e : Fin n)
    (third : d+d+d ≠ 0) (kd : 6 • d=0) (ke : 4 • e=0) (ne : e ≠ 0)
    (many : n+6 < 3*H.card) (fail : ∀ x ∈ H, x+d ∉ H) (rare : scarce1108 H e) :
    e=d+d+d := by
  have h : 2 • (d+d+d)=0 := by rwa [show 2 • (d+d+d)=6 • d by abel]
  by_cases z : e+e=0
  · exact unique1040 _ _ ne third (by rwa [two_smul]) h
  have eq := unique1040 _ _ z third (by rwa [show 2 • (e+e)=4 • e by abel]) h
  have l : e+(d+d+d)= -e := by rw [← eq,← add_eq_zero_iff_eq_neg,show e+(e+e)+e=4 • e by abel,ke]
  let Y := H \ starts H e
  have no (x) (m : x ∈ Y) : x+e ∉ Y := fun p => (mem_sdiff.mp m).2
    (mem_filter.mpr ⟨(mem_sdiff.mp m).1,(mem_sdiff.mp p).1⟩)
  have b := third900 Y d e (d+d+d) (by rwa [two_smul] at h) rfl
    (fun x m p => fail x (mem_sdiff.mp m).1 (mem_sdiff.mp p).1) no
    (by intro x m p;apply no _ p; rwa [l,neg_add_cancel_right])
  rw [Fintype.card_fin] at b
  have c : Y.card+(starts H e).card=H.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  unfold scarce1108 at rare
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma eightGap1134 (a : Fin n) (nz : 4 • a ≠ 0) (k : 8 • a=0)
    (S : Finset (Fin n)) (size : S.card=2) (rk : rank1093 S=1) :
    line36 a S ∨ line36 (a+a+a) S := by
  obtain ⟨y,e,h,ne⟩ := pair1092 S size
  have b := (stride1093 _ _ _ h 8).mp (period1130 _ rk.le)
  have no : 4 • e ≠ 0 := by
    intro g
    rw [rank1093,if_pos ((stride1093 _ _ _ h 4).mpr g)] at rk
    omega
  rcases options1128 a e nz k ne b with r|r|r|r|r|r|r
  · exact .inl ⟨y,by rwa [r] at h⟩
  · exact .inl (reverse1114 _ _ ⟨y,by rwa [r] at h⟩)
  · exact (no (by rwa [r,show 4 • (a+a)=8 • a by abel])).elim
  · exact (no (by rw [r,smul_neg,show 4 • (a+a)=8 • a by abel,k,neg_zero])).elim
  · exact .inr ⟨y,by rwa [r] at h⟩
  · exact .inr (reverse1114 _ _ ⟨y,by rwa [r] at h⟩)
  exact (no (by rw [r,show 4 • (4 • a)=2 • (8 • a) by abel,k,smul_zero])).elim

lemma split1134 (H : Finset (Fin n)) (d a : Fin n) (nz : 4 • a ≠ 0) (k : 8 • a=0)
    (third : d+d+d ≠ 0) (kd : 6 • d=0) (many : n+6 < 3*H.card) (fail : ∀ x ∈ H, x+d ∉ H) :
    ∃ e f y, y ∈ H ∧ y+e ∈ H ∧ ∀ S : Finset (Fin n), S.card=2 → rank1093 S=1 →
      line36 e S ∨ line36 f S := by
  have h : 2 • (d+d+d)=0 := by rwa [show 2 • (d+d+d)=6 • d by abel]
  have p := unique1040 _ _ nz third (by rw [← mul_smul];exact k) h
  by_cases z : ∃ y ∈ H, y+a ∈ H
  · obtain ⟨y,m,r⟩ := z
    exact ⟨a,_,y,m,r,eightGap1134 a nz k⟩
  push Not at z
  by_cases t : ∃ y ∈ H, y+(a+a+a) ∈ H
  · obtain ⟨y,m,r⟩ := t
    exact ⟨_,a,y,m,r,fun S u v => (eightGap1134 a nz k S u v).symm⟩
  push Not at t
  have b := third900 H d a (d+d+d) (by rwa [two_smul] at h) rfl fail z
    (by intro x m g;apply t _ g;rw [← p,show x+(a+4 • a)+(a+a+a)=x+8 • a by abel,k,add_zero];exact m)
  rw [Fintype.card_fin] at b
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma groups1135 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (third : d+d+d ≠ 0) (kd : 6 • d=0) (no : ¬∃ g, placed V (insert t A) g) :
    let H := (used981 V A w)ᶜ
    let R := fun i => shift (V i) (w i)
    ∃ G F : Finset (Fin n), F.card ≤ 2 ∧ ((G.card=0 ∧ F.card=0) ∨ 2*n+6*(waiting1094 V A).card+G.card ≤
      (∑ j, wt944 (V j).card)+(∑ j, extra953 (V j).card)+3) ∧
      ∀ i ∈ A, (V i).card=2 → rank1093 (V i)=1 → 0 < cost (R i) H d →
      i ∈ G ∨ cost (R i) H d ≤ cost (R i) F d := by
  classical
  intro H R
  by_cases some : ∃ i ∈ A, (V i).card=2 ∧ rank1093 (V i)=1 ∧ 0 < cost (R i) H d
  case neg =>
    exact ⟨∅,∅,by simp,.inl ⟨rfl,rfl⟩,fun i m s k h => (some ⟨i,m,s,k,h⟩).elim⟩
  obtain ⟨j,jm,size,rk,jt⟩ := some
  obtain ⟨u,a,g,_⟩ := pair1092 _ size
  have nz : 4 • a ≠ 0 := by
    intro b
    rw [rank1093,if_pos ((stride1093 _ _ _ g 4).mpr b)] at rk
    omega
  have k := (stride1093 _ _ _ g 8).mp (period1130 _ rk.le)
  have stuck := stuck981 V A w ok t no
  have fail := edge1086 _ _ _ _ line stuck.1
  obtain ⟨e,f,y,m,r,split8⟩ := split1134 H d a nz k third kd
    (spread1109 V budget A t stage w ok x d line no).1 fail
  let F : Finset (Fin n) := {y,y+e}
  have small : F.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have pay (i) (p : i ∈ A) (l : line36 e (V i)) : cost (R i) H d ≤ cost (R i) F d :=
    charge1131 (R i) H d e y (copy1105 _ e l (w i)) m r
      (block1086 _ _ _ x d line (stuck.2 i p) (fun _ z => mem_biUnion.mpr ⟨i,p,z⟩))
  by_cases active : ∃ i ∈ A, (V i).card=2 ∧ rank1093 (V i)=1 ∧ 0 < cost (R i) H d ∧ line36 f (V i)
  · obtain ⟨i,p,s,h,touch,v,b⟩ := active
    have z := frequency1106 V budget A t stage w ok x d line no i p s touch v f b (by omega)
    simp only [h,show orbitWidth1093 1=4 by rfl,fun j => (scale1094 j).2,sum_add_distrib] at z
    refine ⟨copies1105 V A f,F,small,.inr z,?_⟩
    intro l ml sl hl _
    exact (split8 _ sl hl).symm.imp (fun g => mem_filter.mpr ⟨ml,g⟩) (pay l ml)
  have z := frequency1106 V budget A t stage w ok x d line no j jm size jt u a g (by omega)
  simp only [rk,show orbitWidth1093 1=4 by rfl,fun j => (scale1094 j).2,sum_add_distrib] at z
  refine ⟨copies1105 V A a,F,small,.inr z,?_⟩
  intro i p s h touch
  exact .inr (pay i p ((split8 _ s h).resolve_right (fun g => active ⟨i,p,s,h,touch,g⟩)))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma hitTotal1136 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (F : Finset (Fin n)) (d : Fin n) :
    (∑ i ∈ A, (hit (shift (V i) (w i)) F d).card) =
      (used981 V A w ∩ shift F d).card := by
  let f := fun i => hit (shift (V i) (w i)) F d
  have dis : Set.PairwiseDisjoint (A : Set (Fin n)) f :=
    fun i m j p e => (ok i m j p e).mono (filter_subset _ _) (filter_subset _ _)
  have eq : A.biUnion f=used981 V A w ∩ shift F d := by
    ext x
    simp only [f,hit,used981,mem_biUnion,mem_filter,mem_inter,shift_mem]
    grind
  rw [← eq,card_biUnion dis]

lemma total1136 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (F : Finset (Fin n)) (d : Fin n)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ) :
    (∑ i ∈ A, cost (shift (V i) (w i)) F d) ≤ 2*F.card ∧
    (∑ i ∈ A, cost (shift (V i) (w i)) (used981 V A w)ᶜ d) = 2*(used981 V A w)ᶜ.card := by
  let U := used981 V A w
  have sub (e) (g : e=d ∨ e= -d) : shift Uᶜ e ⊆ U := by
    intro x m
    by_contra l
    have s := (shift_mem _ _ _).mp m
    rcases g with rfl|rfl
    · exact fail x (mem_compl.mpr l) s
    exact fail _ s (by rw [neg_add_cancel_right];exact mem_compl.mpr l)
  simp only [cost,sum_add_distrib,hitTotal1136 V A w ok,two_mul]
  constructor
  · exact Nat.add_le_add ((card_le_card inter_subset_right).trans (shift_size F d).le)
      ((card_le_card inter_subset_right).trans (shift_size F (-d)).le)
  rw [inter_eq_right.mpr (sub d (.inl rfl)),inter_eq_right.mpr (sub (-d) (.inr rfl)),shift_size,shift_size]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma pay1137 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (d : Fin n)
    (ex : excess1095 V A t w d) (rk : rank1093 (V t)=2)
    (G F : Finset (Fin n)) (small : F.card ≤ 2) (freq : ((G.card=0 ∧ F.card=0) ∨ 2*n+6*(waiting1094 V A).card+G.card ≤
      (∑ j, wt944 (V j).card)+(∑ j, extra953 (V j).card)+3)) :
    let B := ∑ i, big953 (V i).card
    let H := (used981 V A w)ᶜ
    let s := shortfall1094 V A w d
    n+s+2*G.card+2*F.card+4 < 2*(H.card+(rows1122 V A).card) ∧
    2*B+s+4*G.card+2*F.card < 2*H.card := by
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let Q := rows1122 V A
  have mass : (used981 V A w).card ≤ B+2*Q.card := by
    unfold used981
    rw [used_size V A w ok]
    have eq (i) (m : i ∈ A) : (V i).card=big953 (V i).card + 2*pair953 (V i).card := by
      have := stage.1 i m
      unfold big953 pair953
      split_ifs <;> omega
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum]
    have c : Q.card=∑ i ∈ A, pair953 (V i).card := by rw [show Q=rows1122 V A from rfl,rows1122,card_filter];rfl
    rw [c]
    exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ A)) _
  have top : 10*B + 11*p + 10*(∑ i, wt944 (V i).card) + 10*(∑ i, middle953 (V i).card) < 25*n :=
    budget.2.2.2.2.1
  have low : 0 < (waiting1094 V A).card := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have eq : Q.card+(waiting1094 V A).card=p := count1122 V A
  have lim : 2*B+2*p+3*(∑ i, wt944 (V i).card)+(∑ i, middle953 (V i).card)+2*(∑ i, extra953 (V i).card)<7*n :=
    budget.2.2.2.2.2.1
  have low2 : 2*(B+p)<n := budget.2.1
  simp only [excess1095,rk,show orbitWidth1093 2=3 by rfl,fun j => (scale1094 j).1,sum_add_distrib] at ex
  have z : 2*B+2*Q.card+shortfall1094 V A w d+2*G.card+2*F.card+4 < n := by
    rcases freq with l|l <;> omega
  unfold Q at z mass
  simp only [card_compl,Fintype.card_fin]
  unfold B at *
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma both1138 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (d : Fin n) (nz : d ≠ 0) (third : d+d+d ≠ 0) (per : 6 • d=0 ∨ 8 • d=0)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ (d+d+d))
    (only : ∀ i ∈ K, line36 d (V i) ∨ line36 (d+d+d) (V i)) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  have cl : closed903 (colors910 d) := closed910 (by
    rw [show d+d+d+(d+d+d)=6 • d by abel,show d+d+d+d+(d+d+d+d)=8 • d by abel]; exact per)
  have zero : 0 ∉ colors910 d := by simp only [colors910,mem_insert,mem_singleton,eq_neg_iff_add_eq_zero,zero_add];tauto
  exact bad1129 V A w ok K sub _ d (by simp [colors910]) (neg910 d) cl zero
    (by
      intro i m
      rcases only i m with a|a
      · exact ⟨d,by simp [colors910],a⟩
      exact ⟨d+d+d,by simp [colors910],a⟩) d _ fail rare
    (by intro u m;simpa [colors910] using m)

theorem types1138 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (third : d+d+d ≠ 0) (rk : rank1093 (V t)=2)
    (no : ¬∃ g, placed V (insert t A) g) :
    let H := (used981 V A w)ᶜ
    let R := fun i => shift (V i) (w i)
    6 • d=0 ∧ ∃ G F : Finset (Fin n), F.card ≤ 2 ∧ ((G.card=0 ∧ F.card=0) ∨ 2*n+6*(waiting1094 V A).card+G.card ≤
      (∑ j, wt944 (V j).card)+(∑ j, extra953 (V j).card)+3) ∧
      ∀ i ∈ rows1122 V A, 0 < cost (R i) H d →
      line36 d (V i) ∨ (line36 (d+d+d) (V i) ∧ scarce1108 H (d+d+d)) ∨
      i ∈ G ∨ cost (R i) H d ≤ cost (R i) F d := by
  intro H R
  have kd : 6 • d=0 := by
    apply (stride1093 _ _ _ line 6).mp
    unfold rank1093 at rk
    split_ifs at rk <;> first | assumption | omega
  have nz : 4 • d ≠ 0 := by
    intro g
    rw [rank1093,if_pos ((stride1093 _ _ _ line 4).mpr g)] at rk
    omega
  obtain ⟨G,F,small,freq,group⟩ := groups1135 V budget A t stage w ok x d line third kd no
  refine ⟨kd,G,F,small,freq,?_⟩
  intro i p touch
  obtain ⟨m,size⟩ := mem_filter.mp p
  have key := (stage.2.2.2.2.2 i m size).trans rk.le
  by_cases k : rank1093 (V i)=1
  · exact .inr (.inr (group i m size k touch))
  obtain ⟨y,e,g,ne⟩ := pair1092 _ size
  have fail := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  obtain ⟨many,_,spread⟩ := spread1109 V budget A t stage w ok x d line no
  have pick (l : e=d+d+d) : line36 (d+d+d) (V i) ∧ scarce1108 H (d+d+d) := by
    rw [← l];exact ⟨⟨y,g⟩,spread i m size touch _ ⟨y,g⟩⟩
  by_cases u : rigid975 (V i) 4
  · exact .inr (.inl (pick (fourGap1133 H d e third kd ((stride1093 _ _ _ g 4).mp u) ne
      many fail (spread i m size touch _ ⟨y,g⟩))))
  have v : rigid975 (V i) 6 := by
    rw [rank1093,if_neg u] at k key
    by_cases b : rigid975 (V i) 8
    · exact (k (if_pos b)).elim
    by_contra c
    rw [if_neg b,if_neg c] at key
    omega
  have a := (active1113 V budget A t stage w ok x d line no i m size touch y e g).1
  rcases sixGap1132 d e third nz kd ((stride1093 _ _ _ g 6).mp v) a with l|l|l
  · exact .inl ⟨y,by rwa [l] at g⟩
  · exact .inl (reverse1114 _ _ ⟨y,by rwa [l] at g⟩)
  exact .inr (.inl (pick l))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem six1139 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (nz : d ≠ 0) (third : d+d+d ≠ 0)
    (ex : excess1095 V A t w d) (rk : rank1093 (V t)=2) :
    ∃ g, placed V (insert t A) g := by
  classical
  by_contra no
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  let Q := rows1122 V A
  obtain ⟨kd,G,F,small,freq,types⟩ := types1138 V budget A t stage w ok x d line third rk no
  obtain ⟨low,high⟩ := pay1137 V budget A t stage w ok d ex rk G F small freq
  have fail := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  obtain ⟨limit,total⟩ := total1136 V A w ok F d fail
  have bound (J : Finset (Fin n)) (sub : J ⊆ A) (k : ℕ) :
      (∑ i ∈ J, (deficit1087 H d (R i)+(if i ∈ G then k else 0)+cost (R i) F d)) ≤
      shortfall1094 V A w d+k*G.card+2*F.card := by
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ k]
    exact Nat.add_le_add (Nat.add_le_add (sum_le_sum_of_subset sub)
      (Nat.mul_le_mul_left _ (card_le_card (show J.filter (· ∈ G) ⊆ G from fun i m => (mem_filter.mp m).2))))
      ((sum_le_sum_of_subset sub).trans limit)
  by_cases rare : scarce1108 H (d+d+d)
  · let K := Q.filter fun i => line36 d (V i) ∨ line36 (d+d+d) (V i)
    have sub : K ⊆ Q := filter_subset _ _
    have cap := both1138 V A w ok K sub d nz third (.inl kd) fail rare (fun _ m => (mem_filter.mp m).2)
    have point (i) (p : i ∈ Q \ K) :
        2 ≤ deficit1087 H d (R i)+(if i ∈ G then 2 else 0)+cost (R i) F d := by
      obtain ⟨m,l⟩ := mem_sdiff.mp p
      have size : (R i).card=2 := (shift_size _ _).trans (mem_filter.mp m).2
      rw [deficit1087,if_pos size]
      by_cases g : i ∈ G
      · rw [if_pos g];omega
      rw [if_neg g]
      by_cases z : 0 < cost (R i) H d
      · rcases types i m z with h|h|h|h
        · exact (l (mem_filter.mpr ⟨m,.inl h⟩)).elim
        · exact (l (mem_filter.mpr ⟨m,.inr h.1⟩)).elim
        · contradiction
        change cost (R i) H d ≤ cost (R i) F d at h
        omega
      omega
    have pay := (sum_le_sum point).trans (bound _ (sdiff_subset.trans (filter_subset _ _)) 2)
    rw [sum_const,smul_eq_mul] at pay
    have eq := card_sdiff_add_card_eq_card sub
    unfold Q at pay eq
    omega
  have point (i) (p : i ∈ A) :
      cost (R i) H d ≤ 2*big953 (V i).card+
        (deficit1087 H d (R i)+(if i ∈ G then 4 else 0)+cost (R i) F d) := by
    have upper : cost (R i) H d ≤ (V i).card+(V i).card := by
      unfold cost R
      exact Nat.add_le_add ((hit_le _ _ _).trans (shift_size _ _).le) ((hit_le _ _ _).trans (shift_size _ _).le)
    by_cases b : 3 ≤ (V i).card
    · rw [big953,if_pos b];omega
    have size : (V i).card=2 := by have := stage.1 i p;omega
    have m : i ∈ Q := mem_filter.mpr ⟨p,size⟩
    by_cases z : 0 < cost (R i) H d
    · rcases types i m z with h|h|h|h
      · have a : ¬2 ≤ cost (R i) H d := fun u =>
          high1127 V A t w ok x d line third no i (mem_filter.mpr ⟨m,u⟩) h
        rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans size)]
        omega
      · exact (rare h.2).elim
      · rw [if_pos h];omega
      change cost (R i) H d ≤ cost (R i) F d at h
      omega
    omega
  have pay := sum_le_sum point
  rw [sum_add_distrib,← mul_sum] at pay
  have b : (∑ i ∈ A, big953 (V i).card) ≤ ∑ i, big953 (V i).card := sum_le_sum_of_subset (subset_univ A)
  have c := bound A (Subset.refl _) 4
  change (∑ i ∈ A, cost (R i) H d) = 2*(used981 V A w)ᶜ.card at total
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def mixed1140 (n : ℕ) [NeZero n] :=
  ∀ (V : Fin n → Finset (Fin n)), (∑ i, (V i).card)=n →
    budget953 (fun i => (V i).card) → 2*n+3 < (∑ i, wt1087 3 (V i).card) →
    ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (x d : Fin n),
    stage1095 V A t → placed V A w → V t={x,x+d} → d ≠ 0 →
    d+d+d ≠ 0 → excess1095 V A t w d →
    rank1093 (V t)=3 → 3*(∑ i, pair953 (V i).card) < 25*(exceptional1123 V A w d).card →
    ∃ g, placed V (insert t A) g

lemma finish1140 (even : n%2=0 → mixed1140 n) : horizontal955 n := by
  by_cases h : n%2=0
  swap
  · exact oddHorizontal1124 h
  apply horiz1097
  intro V size budget high A t w x d stage ok line nz third ex
  by_contra no
  have ord : rank1093 (V t)=3 := by
    have pos := stage.2.2.2.2.1
    have one : rank1093 (V t) ≠ 1 := fun k => no (eight1130 V budget A t stage w ok x d line nz third ex k)
    have two : rank1093 (V t) ≠ 2 := fun k => no (six1139 V budget A t stage w ok x d line nz third ex k)
    unfold rank1093 at *
    split_ifs at * <;> omega
  refine no (even h V size budget high A t w x d stage ok line nz third ex ord ?_)
  exact lt_of_not_ge (fun l => no (solve1123 V budget A t stage w ok x d line ex ord l))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem must911 (H : Finset G) (s t q a b : G)
    (half : q+q=0) (three : s+s+s = q)
    (hs : ∀ x ∈ H, x+s ∈ H → x=a ∨ x+s=a)
    (ht : ∀ x ∈ H, x+t ∈ H → x=b ∨ x+t=b)
    (large : Fintype.card G+6 < 3*H.card) :
    ∃ x ∈ H, x+(t+q) ∈ H ∧ x ≠ a ∧ x ≠ b ∧ x+(t+q) ≠ a ∧ x+(t+q) ≠ b := by
  let V := H \ {a,b}
  have drop : H.card ≤ V.card+2 := by
    have h := card_le_card (show H ⊆ V ∪ {a,b} from by
      intro x hx
      by_cases h : x ∈ ({a,b} : Finset G)
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    have u := card_union_le V {a,b}
    have v := card_insert_le a ({b} : Finset G)
    rw [card_singleton] at v
    omega
  have sm (x : G) : x ∈ V ↔ x ∈ H ∧ x ≠ a ∧ x ≠ b := by simp [V]
  have e : ∃ x ∈ V, x+(t+q) ∈ V := by
    by_contra! h
    have l := third900 V s t q half three (by
      intro x hx hy
      rw [sm] at hx hy
      exact (hs x hx.1 hy.1).elim hx.2.1 hy.2.1) (by
      intro x hx hy
      rw [sm] at hx hy
      exact (ht x hx.1 hy.1).elim hx.2.2 hy.2.2) h
    omega
  obtain ⟨x,hx,hy⟩ := e
  rw [sm] at hx hy
  exact ⟨x,hx.1,hy.1,hx.2.1,hx.2.2,hy.2⟩

theorem clash911 (H : Finset G) (s t q a b : G)
    (half : q+q=0) (three : s+s+s = q) (two : t+t=q)
    (hs : ∀ x ∈ H, x+s ∈ H → x=a ∨ x+s=a)
    (ht : ∀ x ∈ H, x+t ∈ H → x=b ∨ x+t=b)
    (large : Fintype.card G+6 < 3*H.card) : False := by
  obtain ⟨x,hx,hy,_,xb,_,yb⟩ := must911 H s t q a b half three hs ht large
  have h : x+(t+q)+t=x := by
    rw [add_assoc x,add_right_comm t q t,two,half,add_zero]
  have k := ht _ hy (by rwa [h])
  rw [h] at k
  exact k.elim yb xb
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma center1146 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (st : (V t).card=2)
    (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) : ∃ a, ∀ b ∈ (used981 V A w)ᶜ, b+e ∈ (used981 V A w)ᶜ → b=a ∨ b+e=a := by
  let U := used981 V A w
  let B := replace1102 A t i
  obtain ⟨v,p,_,z,sub⟩ := exchange1102 V A t w ok miss x d line i m two touch
  let W := used981 V B v
  have fail : ¬∃ g, placed V (insert i B) g := by
    unfold B replace1102
    rwa [insert_comm,insert_erase m]
  have eq : U.card=W.card := by
    unfold U W used981
    rw [used_size V A w ok,used_size V B v p]
    unfold B replace1102
    rw [sum_insert (fun h => miss (mem_of_mem_erase h)),← add_sum_erase A _ m,st,two]
  have low : (Wᶜ \ Uᶜ).card ≤ 1 := by
    apply le_trans (card_le_card (show Wᶜ \ Uᶜ ⊆ {z} from fun _ a =>
      mem_singleton.mpr ((mem_insert.mp (sub (mem_sdiff.mp a).1)).resolve_right (mem_sdiff.mp a).2))) (card_singleton _).le
  have l : (Uᶜ \ Wᶜ).card ≤ 1 := by
    rw [card_sdiff_comm (show Uᶜ.card=Wᶜ.card by rw [card_compl,card_compl,eq])]
    exact low
  obtain ⟨h,bound⟩ := card_le_one_iff_subset_singleton.mp l
  have keep (u) (m' : u ∈ Uᶜ) (ne : u ≠ h) : u ∈ Wᶜ := by
    by_contra g
    exact ne (mem_singleton.mp (bound (mem_sdiff.mpr ⟨m',g⟩)))
  refine ⟨h,?_⟩
  intro u b c
  by_contra! h
  exact edge1086 _ _ _ _ gap (stuck981 V B v p i fail).1 u (keep u b h.1) (keep _ c h.2)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

structure data1147 (V : Fin n → Finset (Fin n)) (E H : Finset (Fin n)) (L U I : ℕ) : Prop where
  many : n+6 < 3*H.card
  idle : 2*I ≤ L
  size : ∀ i ∈ E, (V i).card=2
  rank : ∀ i ∈ E, rank1093 (V i) ≠ 3
  third : ∀ i ∈ E, ∀ e, line36 e (V i) → e+e+e ≠ 0
  rare : ∀ i ∈ E, ∀ e, line36 e (V i) → scarce1108 H e
  center : ∀ i ∈ E, ∀ e, line36 e (V i) → ∃ a, ∀ b ∈ H, b+e ∈ H → b=a ∨ b+e=a
  eight : ∀ J ⊆ E, ∀ e, (∀ i ∈ J, rank1093 (V i)=1 ∧ line36 e (V i)) → J.card ≤ L+U+1
  edge : ∀ J ⊆ E, ∀ e, (∀ i ∈ J, line36 e (V i)) → ∀ y ∈ H, y+e ∈ H → 2*(J.card+I) ≤ L+4

theorem dataOf1147 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3)
    (no : ¬∃ g, placed V (insert t A) g) (L U : ℕ)
    (price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2)
    (extra : U=∑ j, extra953 (V j).card) :
    data1147 V (exceptional1123 V A w d) (used981 V A w)ᶜ L U (idle1101 V A w d).card := by
  classical
  let E := exceptional1123 V A w d
  let I := idle1101 V A w d
  let H := (used981 V A w)ᶜ
  let R := fun i => shift (V i) (w i)
  have short : shortfall1094 V A w d ≤ L := by
    simp only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] at ex
    omega
  have info (i) (m : i ∈ E) := mem_filter.mp (mem_sdiff.mp (mem_filter.mp m).1).1
  have touch (i) (m : i ∈ E) : 0 < cost (R i) H d :=
    Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_filter.mp m).1).2
      (mem_filter.mpr ⟨(info i m).1,(info i m).2,g⟩)
  obtain ⟨many,_,rare⟩ := spread1109 V budget A t stage w ok x d line no
  refine ⟨many,(idleBound1101 V A w d).trans short,fun i m => (info i m).2,
    fun _ m => (mem_filter.mp m).2,?_,fun i m => rare i (info i m).1 (info i m).2 (touch i m),?_,?_,?_⟩
  · rintro i m e ⟨y,g⟩
    exact (active1113 V budget A t stage w ok x d line no i (info i m).1 (info i m).2 (touch i m) y e g).1
  · rintro i m e ⟨y,g⟩
    exact center1146 V A t w ok stage.2.2.1 stage.2.2.2.1 x d line no i (info i m).1 (info i m).2 (touch i m) y e g
  · intro J sub e h
    rcases J.eq_empty_or_nonempty with z|⟨i,m⟩
    · simp [z]
    obtain ⟨rk,y,g⟩ := h i m
    have l := frequency1106 V budget A t stage w ok x d line no i (info i (sub m)).1 (info i (sub m)).2
      (touch i (sub m)) y e g (by omega)
    simp only [rk,show orbitWidth1093 1=4 by rfl,fun j => (scale1094 j).2,sum_add_distrib] at l
    exact (card_le_card (show J ⊆ copies1105 V A e from fun j p =>
      mem_filter.mpr ⟨(info j (sub p)).1,(h j p).2⟩)).trans (by omega)
  intro J sub e g y m r
  let F : Finset (Fin n) := {y,y+e}
  have small : F.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have stuck := stuck981 V A w ok t no
  have limit := (total1136 V A w ok F d (edge1086 _ _ _ _ line stuck.1)).1
  have cap : J ∪ I ⊆ A := union_subset (fun j p => (info j (sub p)).1) (filter_subset _ _)
  have dis : Disjoint J I := disjoint_left.mpr fun _ p => (mem_sdiff.mp (mem_filter.mp (sub p)).1).2
  have b (i) (l : i ∈ J ∪ I) : 2 ≤ deficit1087 H d (R i)+cost (R i) F d := by
    rcases mem_union.mp l with p|p
    · obtain ⟨a,two⟩ := info i (sub p)
      have c : cost (R i) H d ≤ cost (R i) F d :=
        charge1131 (R i) H d e y (copy1105 _ e (g i p) (w i)) m r
          (block1086 _ _ _ x d line (stuck.2 i a) (fun _ z => mem_biUnion.mpr ⟨i,a,z⟩))
      rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans two)]
      omega
    obtain ⟨_,two,h⟩ := mem_filter.mp p
    change cost (R i) H d=0 at h
    rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans two),h]
    omega
  have l := (sum_le_sum b).trans (sum_le_sum_of_subset cap)
  rw [sum_const,smul_eq_mul,card_union_of_disjoint dis,sum_add_distrib] at l
  have z := l.trans (Nat.add_le_add short limit)
  change 2*(J.card+I.card) ≤ _
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def uniform1148 (V : Fin n → Finset (Fin n)) (X : Finset (Fin n)) :=
  ∃ e, ∀ i ∈ X, line36 e (V i)

def picks1148 (V : Fin n → Finset (Fin n)) (E : Finset (Fin n)) (L U I : ℕ) :=
  (∃ X ⊆ E, X.Nonempty ∧ uniform1148 V X ∧ ∃ f : ℕ, X.card+f=E.card+I ∧
    2*f ≤ 2*X.card+L+4 ∧ 2*f ≤ 2*U+3*L+6) ∨
  (∃ X Y : Finset (Fin n), X ∪ Y ⊆ E ∧ Disjoint X Y ∧ Y.Nonempty ∧ Y.card ≤ X.card ∧
    (∃ g, 4 • g ≠ 0 ∧ 6 • g=0 ∧
      (((∀ i ∈ X, line36 g (V i)) ∧ ∀ i ∈ Y, line36 (g+g+g) (V i)) ∨
       ((∀ i ∈ Y, line36 g (V i)) ∧ ∀ i ∈ X, line36 (g+g+g) (V i)))) ∧
    ∃ f : ℕ, X.card+Y.card+f=E.card+I ∧ 2*f ≤ 2*(X.card+Y.card)+L ∧ 2*f ≤ 2*U+3*L+2)

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}

lemma select1148 (X Y : Finset (Fin n)) (a : X ⊆ E) (b : Y ⊆ E)
    (u : uniform1148 V X) (v : uniform1148 V Y) (pos : 0 < X.card+Y.card)
    (lim : Y.card ≤ L+U+1) (c : ℕ) (size : X.card+Y.card+c=E.card+I) (cheap : 2*c ≤ L+4) :
    picks1148 V E L U I := by
  left
  rcases le_total Y.card X.card with h|h
  · exact ⟨X,a,card_pos.mp (by omega),u,Y.card+c,by omega,by omega,by omega⟩
  exact ⟨Y,b,card_pos.mp (by omega),v,X.card+c,by omega,by omega,by omega⟩

lemma all1148 (data : data1147 V E H L U I) (pos : E.Nonempty) (u : uniform1148 V E) :
    picks1148 V E L U I := by
  have := data.idle
  exact .inl ⟨E,Subset.refl _,pos,u,I,rfl,by omega,by omega⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma split1149 (data : data1147 V E H L U I) (sub : K ⊆ E)
    (rk : ∀ i ∈ K, rank1093 (V i)=1) (diff : ¬uniform1148 V K) :
    ∃ a : Fin n, 4 • a ≠ 0 ∧ 8 • a=0 ∧
      ∃ X Y : Finset (Fin n), X ⊆ K ∧ Y ⊆ K ∧ X.card+Y.card=K.card ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ i ∈ X, line36 a (V i)) ∧ ∀ i ∈ Y, line36 (a+a+a) (V i) := by
  classical
  rcases K.eq_empty_or_nonempty with l|⟨j,m⟩
  · exact (diff ⟨0,by simp [l]⟩).elim
  obtain ⟨y,a,g,_⟩ := pair1092 _ (data.size j (sub m))
  have r := rk j m
  have nz : 4 • a ≠ 0 := by
    intro z
    rw [rank1093,if_pos ((stride1093 _ _ _ g 4).mpr z)] at r
    omega
  have k := (stride1093 _ _ _ g 8).mp (period1130 _ r.le)
  let X := K.filter fun i => line36 a (V i)
  have sx : X ⊆ K := filter_subset _ _
  have ny : (K \ X).Nonempty := by
    by_contra l
    exact diff ⟨a,fun i p => by
      by_contra h
      exact l ⟨i,mem_sdiff.mpr ⟨p,fun b => h (mem_filter.mp b).2⟩⟩⟩
  refine ⟨a,nz,k,X,K \ X,sx,sdiff_subset,by rw [add_comm,card_sdiff_add_card_eq_card sx],
    ⟨j,mem_filter.mpr ⟨m,y,g⟩⟩,ny,fun _ p => (mem_filter.mp p).2,?_⟩
  intro i p
  obtain ⟨l,h⟩ := mem_sdiff.mp p
  exact (eightGap1134 a nz k _ (data.size i (sub l)) (rk i l)).resolve_left
    (fun z => h (mem_filter.mpr ⟨l,z⟩))

lemma noHalf1149 (data : data1147 V E H L U I) (sub : K ⊆ E)
    (rk : ∀ i ∈ K, rank1093 (V i)=1) (diff : ¬uniform1148 V K)
    (q : Fin n) (nz : q ≠ 0) (half : 2 • q=0) : ¬scarce1108 H q := by
  obtain ⟨a,b,c,_,_,sx,sy,_,⟨i,m⟩,⟨j,p⟩,u,v⟩ := split1149 data sub rk diff
  have l := data.rare i (sub (sx m)) _ (u i m)
  have r := data.rare j (sub (sy p)) _ (v j p)
  rw [← unique1040 _ _ b nz (by rw [← mul_smul];exact c) half,show 4 • a=a+(a+a+a) by abel]
  exact sumfree1109 data.many l r
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma gen1150 (S : Finset (Fin n)) (a : Fin n) (gap : line36 a S) (rk : rank1093 S=2) :
    4 • a ≠ 0 ∧ 6 • a=0 := by
  obtain ⟨y,g⟩ := gap
  constructor
  · intro l
    rw [rank1093,if_pos ((stride1093 _ _ _ g 4).mpr l)] at rk
    omega
  apply (stride1093 _ _ _ g 6).mp
  unfold rank1093 at rk
  split_ifs at rk <;> first | assumption | omega

lemma zero1150 (S : Finset (Fin n)) (a : Fin n) (gap : line36 a S) (rk : rank1093 S=0) :
    4 • a=0 := by
  obtain ⟨y,g⟩ := gap
  apply (stride1093 _ _ _ g 4).mp
  by_contra u
  rw [rank1093,if_neg u] at rk
  split_ifs at rk

lemma lone1150 (data : data1147 V E H L U I)
    (j : Fin n) (m : j ∈ E) (a : Fin n) (gap : line36 a (V j)) (ne : a+a ≠ 0) (k : 4 • a=0) :
    uniform1148 V E := by
  have rare := data.rare j m a gap
  have half : 2 • (a+a)=0 := by rwa [show 2 • (a+a)=4 • a by abel]
  have no := sumfree1109 data.many rare rare
  refine ⟨a,?_⟩
  intro i p
  obtain ⟨y,e,g,nz⟩ := pair1092 _ (data.size i p)
  have f := data.rare i p e ⟨y,g⟩
  have r := data.rank i p
  by_cases t : rank1093 (V i)=2
  · have c := (gen1150 _ _ ⟨y,g⟩ t).2
    have q := unique1040 _ _ (data.third i p e ⟨y,g⟩) ne
      (by rwa [show 2 • (e+e+e)=6 • e by abel]) half
    obtain ⟨u,b⟩ := data.center i p e ⟨y,g⟩
    obtain ⟨v,h⟩ := data.center j m a gap
    exact (clash911 H e a _ u v (by rwa [two_smul] at half) q rfl b h (by rw [Fintype.card_fin];exact data.many)).elim
  have small : rank1093 (V i) ≤ 1 := by unfold rank1093 at *;split_ifs at * <;> omega
  have c := (stride1093 _ _ _ g 8).mp (period1130 _ small)
  by_cases b : 4 • e=0
  · rcases four1128 e a ne b k with h|h|h|h
    · contradiction
    · exact (no (h ▸ f)).elim
    · exact ⟨y,by rwa [h] at g⟩
    exact reverse1114 _ _ ⟨y,by rwa [h] at g⟩
  exfalso
  have z := sumfree1109 data.many f f
  rcases four1128 (e+e) a ne (by rwa [show 4 • (e+e)=8 • e by abel]) k with h|h|h|h
  · exact b (by rw [show 4 • e=(e+e)+(e+e) by abel,h,zero_add])
  · exact b (by rw [show 4 • e=(e+e)+(e+e) by abel,h,show a+a+(a+a)=4 • a by abel,k])
  · exact z (by rwa [h])
  exact z (by rw [h];exact neg1109 rare)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma choose1151 (data : data1147 V E H L U I)
    (sp : P ⊆ E) (sk : K ⊆ E) (count : P.card+K.card=E.card)
    (rk : ∀ i ∈ K, rank1093 (V i)=1)
    (pos : E.Nonempty) (up : uniform1148 V P) (uk : uniform1148 V K) :
    picks1148 V E L U I := by
  obtain ⟨e,g⟩ := uk
  exact select1148 P K sp sk up ⟨e,g⟩ (by rw [count];exact card_pos.mpr pos)
    (data.eight K sk e (fun i m => ⟨rk i m,g i m⟩)) I (by rw [count]) (by have := data.idle;omega)

lemma pure1151 (data : data1147 V E H L U I) (pos : E.Nonempty)
    (rk : ∀ i ∈ E, rank1093 (V i)=1) : picks1148 V E L U I := by
  by_cases u : uniform1148 V E
  · exact all1148 data pos u
  obtain ⟨a,_,_,X,Y,sx,sy,c,h,_,l,r⟩ := split1149 data (Subset.refl _) rk u
  exact select1148 X Y sx sy ⟨a,l⟩ ⟨_,r⟩ (by rw [c];exact card_pos.mpr pos)
    (data.eight Y sy _ (fun i m => ⟨rk i (sy m),r i m⟩)) I (by rw [c]) (by have := data.idle;omega)

lemma triple1151 (data : data1147 V E H L U I)
    (sp : P ⊆ E) (sk : K ⊆ E) (count : P.card+K.card=E.card)
    (rk : ∀ i ∈ K, rank1093 (V i)=1)
    (diff : ¬uniform1148 V K) (j : Fin n) (m : j ∈ P) (s : Fin n)
    (period : 6 • s=0) (same : ∀ i ∈ P, line36 s (V i)) :
    picks1148 V E L U I := by
  obtain ⟨a,nz,eight,X,Y,sx,sy,c,⟨i,p⟩,_,l,r⟩ := split1149 data sk rk diff
  have third := data.third j (sp m) _ (same j m)
  have half : 2 • (s+s+s)=0 := by rwa [show 2 • (s+s+s)=6 • s by abel]
  have eq := unique1040 _ _ nz third (by rw [← mul_smul];exact eight) half
  obtain ⟨u,h⟩ := data.center j (sp m) _ (same j m)
  obtain ⟨v,g⟩ := data.center i (sk (sx p)) _ (l i p)
  obtain ⟨y,b,q,_⟩ := must911 H s a _ u v (by rwa [two_smul] at half) rfl h g
    (by rw [Fintype.card_fin];exact data.many)
  have cost := data.edge Y (sy.trans sk) _ r _ q (by
    rw [← eq,show y+(a+4 • a)+(a+a+a)=y+8 • a by abel,eight,add_zero]
    exact b)
  exact select1148 P X sp (sx.trans sk) ⟨s,same⟩ ⟨a,l⟩
    (by have := card_pos.mpr (show X.Nonempty from ⟨i,p⟩);omega)
    (data.eight X (sx.trans sk) a (fun i t => ⟨rk i (sx t),l i t⟩)) (Y.card+I) (by omega) cost
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma pair1152 (data : data1147 V E H L U I)
    (sp : P ⊆ E) (sk : K ⊆ E) (count : P.card+K.card=E.card)
    (rk : ∀ i ∈ K, rank1093 (V i)=1)
    (pos : E.Nonempty) (uk : uniform1148 V K) (s : Fin n)
    (nz : 4 • s ≠ 0) (period : 6 • s=0)
    (both : ∀ i ∈ P, line36 s (V i) ∨ line36 (s+s+s) (V i)) :
    picks1148 V E L U I := by
  classical
  by_cases up : uniform1148 V P
  · exact choose1151 data sp sk count rk pos up uk
  obtain ⟨e,g⟩ := uk
  have limit := data.eight K sk e (fun i m => ⟨rk i m,g i m⟩)
  have idle := data.idle
  by_cases h : P.card ≤ K.card
  · have l := card_pos.mpr pos
    exact .inl ⟨K,sk,card_pos.mp (by omega),⟨e,g⟩,P.card+I,by omega,by omega,by omega⟩
  let X := P.filter fun i => line36 s (V i)
  let Y := P \ X
  have sx : X ⊆ P := filter_subset _ _
  have sy : Y ⊆ P := sdiff_subset
  have x : ∀ i ∈ X, line36 s (V i) := fun _ p => (mem_filter.mp p).2
  have y : ∀ i ∈ Y, line36 (s+s+s) (V i) := by
    intro i p
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    exact (both i a).resolve_left (fun l => b (mem_filter.mpr ⟨a,l⟩))
  have px : X.Nonempty := by
    by_contra l
    exact up ⟨_,fun i p => y i (mem_sdiff.mpr ⟨p,fun b => l ⟨i,b⟩⟩)⟩
  have py : Y.Nonempty := by
    by_contra l
    exact up ⟨s,fun i p => by
      by_contra b
      exact l ⟨i,mem_sdiff.mpr ⟨p,fun a => b (x i a)⟩⟩⟩
  have eq : Y.card+X.card=P.card := card_sdiff_add_card_eq_card sx
  have dis : Disjoint X Y := disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m
  right
  rcases le_total Y.card X.card with r|r
  · exact ⟨X,Y,(union_subset sx sy).trans sp,dis,py,r,⟨s,nz,period,.inl ⟨x,y⟩⟩,K.card+I,by omega,by omega,by omega⟩
  exact ⟨Y,X,(union_subset sy sx).trans sp,dis.symm,px,r,⟨s,nz,period,.inr ⟨x,y⟩⟩,K.card+I,by omega,by omega,by omega⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

theorem select1153 (data : data1147 V E H L U I) (pos : E.Nonempty) :
    picks1148 V E L U I := by
  classical
  by_cases u : uniform1148 V E
  · exact all1148 data pos u
  let K := E.filter fun i => rank1093 (V i)=1
  let P := E \ K
  have sk : K ⊆ E := filter_subset _ _
  have sp : P ⊆ E := sdiff_subset
  have count : P.card+K.card=E.card := card_sdiff_add_card_eq_card sk
  have rk : ∀ i ∈ K, rank1093 (V i)=1 := fun _ p => (mem_filter.mp p).2
  have cat (i) (p : i ∈ P) : rank1093 (V i)=0 ∨ rank1093 (V i)=2 := by
    have a := data.rank i (sp p)
    have b : rank1093 (V i) ≠ 1 := fun l => (mem_sdiff.mp p).2 (mem_filter.mpr ⟨sp p,l⟩)
    unfold rank1093 at *
    split_ifs at * <;> omega
  have half (i) (p : i ∈ P) (r : rank1093 (V i)=0) (e) (g : line36 e (V i)) : 2 • e=0 := by
    rw [two_smul]
    by_contra ne
    exact u (lone1150 data i (sp p) e g ne (zero1150 _ _ g r))
  rcases P.eq_empty_or_nonempty with emp|⟨j,m⟩
  · apply pure1151 data pos
    intro i p
    by_contra h
    have z : i ∈ P := mem_sdiff.mpr ⟨p,fun b => h (rk i b)⟩
    simp [emp] at z
  by_cases gen : ∃ i ∈ P, rank1093 (V i)=2
  · obtain ⟨l,p,r⟩ := gen
    obtain ⟨x,s,g,_⟩ := pair1092 _ (data.size l (sp p))
    obtain ⟨nz,k⟩ := gen1150 _ s ⟨x,g⟩ r
    have third := data.third l (sp p) s ⟨x,g⟩
    have h : 2 • (s+s+s)=0 := by rwa [show 2 • (s+s+s)=6 • s by abel]
    have both (i) (b : i ∈ P) : line36 s (V i) ∨ line36 (s+s+s) (V i) := by
      obtain ⟨y,e,f,ne⟩ := pair1092 _ (data.size i (sp b))
      rcases cat i b with t|t
      · have z := unique1040 _ _ ne third (half i b t e ⟨y,f⟩) h
        exact .inr ⟨y,by rwa [z] at f⟩
      rcases sixGap1132 s e third nz k (gen1150 _ e ⟨y,f⟩ t).2
        (data.third i (sp b) e ⟨y,f⟩) with z|z|z
      · exact .inl ⟨y,by rwa [z] at f⟩
      · exact .inl (reverse1114 _ _ ⟨y,by rwa [z] at f⟩)
      exact .inr ⟨y,by rwa [z] at f⟩
    by_cases uk : uniform1148 V K
    · exact pair1152 data sp sk count rk pos uk s nz k both
    exact triple1151 data sp sk count rk uk l p s k (fun i b => (both i b).resolve_right
      (fun z => noHalf1149 data sk rk uk _ third h (data.rare i (sp b) _ z)))
  have zero (i) (p : i ∈ P) := (cat i p).resolve_right (fun r => gen ⟨i,p,r⟩)
  obtain ⟨y,e,f,ne⟩ := pair1092 _ (data.size j (sp m))
  have h := half j m (zero j m) e ⟨y,f⟩
  have uk : uniform1148 V K := by
    by_contra b
    exact noHalf1149 data sk rk b _ ne h (data.rare j (sp m) e ⟨y,f⟩)
  refine choose1151 data sp sk count rk pos ⟨e,?_⟩ uk
  intro i p
  obtain ⟨z,a,b,t⟩ := pair1092 _ (data.size i (sp p))
  have eq := unique1040 _ _ t ne (half i p (zero i p) a ⟨z,b⟩) h
  exact ⟨z,by rwa [eq] at b⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ}

structure links1154 (T : Finset (Fin n)) (p : Fin n → Fin n) : Prop where
  mem : ∀ x ∈ T, p x ∈ T
  inv : ∀ x ∈ T, p (p x)=x
  ne : ∀ x ∈ T, p x ≠ x

inductive trail1154 (T : Finset (Fin n)) (p : Fin n → Fin n) (R : Fin n → Finset (Fin n)) :
    Fin n → Fin n → Finset (Fin n) → Prop
  | last (x y) (m : x ∈ T) (link : p x=y) : trail1154 T p R x y ∅
  | more {w y C} (x z i) (m : x ∈ T) (link : p x=z)
      (row : R i={z,w}) (apart : z ≠ w) (fresh : i ∉ C)
      (rest : trail1154 T p R w y C) : trail1154 T p R x y (insert i C)

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma links1154.inj (h : links1154 T p) : Set.InjOn p (T : Set (Fin n)) :=
  fun x m y l g => by rw [← h.inv _ m,← h.inv _ l,g]

lemma cover1154 (h : links1154 T p) (tr : trail1154 T p R x y C)
    (u : Fin n) (m : u ∈ insert x (insert y (C.biUnion R))) :
    p u ∈ insert x (insert y (C.biUnion R)) := by
  induction tr generalizing u with
  | last x y a b =>
    subst y
    simp only [biUnion_empty,mem_insert,notMem_empty,or_false] at *
    rcases m with rfl|rfl <;> simp [h.inv _ a]
  | @more w y C x z i a b row _ _ _ ih =>
    subst z
    rw [biUnion_insert,row] at m ⊢
    have sub : insert w (insert y (C.biUnion R)) ⊆ insert x (insert y ({p x,w} ∪ C.biUnion R)) := by
      intro v g; simp only [mem_insert,mem_union,mem_singleton] at *;tauto
    by_cases q : u=x
    · simp [q]
    by_cases r : u=p x
    · simp [r,h.inv _ a]
    apply sub
    apply ih
    simp only [mem_insert,mem_union,mem_singleton] at m ⊢
    tauto
end Gap

open Finset
namespace Gap
variable {n : ℕ}

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma notin1155 (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R)
    (sub : C ⊆ S) (i : Fin n) (m : i ∈ S) (ne : i ∉ C)
    (z : Fin n) (p : z ∈ R i) : z ∉ C.biUnion R := by
  intro b
  obtain ⟨j,l,g⟩ := mem_biUnion.mp b
  exact disjoint_left.mp (dis m (sub l) (by rintro rfl;contradiction)) p g

lemma safe1155 (h : links1154 T p) (tr : trail1154 T p R x y C)
    (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R) (sub : C ⊆ S) (free : y ∉ S.biUnion R) :
    x ≠ y ∧ x ∉ C.biUnion R := by
  cases tr with
  | last x y m g =>
    subst y
    exact ⟨(h.ne _ m).symm,by simp⟩
  | @more w y C x z i m g row diff fresh rest =>
    obtain ⟨a,b⟩ := insert_subset_iff.mp sub
    have l : z ∈ R i := by simp [row]
    have r : z ≠ y := fun e => free (mem_biUnion.mpr ⟨i,a,e ▸ l⟩)
    have away : x ∉ insert w (insert y (C.biUnion R)) := by
      intro q
      have f := cover1154 h rest _ q
      rw [g,mem_insert,mem_insert] at f
      exact notin1155 dis b i a fresh _ l ((f.resolve_left diff).resolve_left r)
    rw [biUnion_insert,row]
    have ne : x ≠ z := fun e => h.ne _ m (g.trans e.symm)
    simp only [mem_insert,mem_union,mem_singleton] at away ⊢
    tauto

lemma other1155 (R : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (size : ∀ i ∈ S, (R i).card=2) (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R) :
    ∃ g : Fin n → Fin n, Set.InjOn g (S.biUnion R : Set (Fin n)) ∧
      ∀ x ∈ S.biUnion R, g x ≠ x ∧ ∃ i ∈ S, R i={g x,x} := by
  have pick (x) : ∃ z, x ∈ S.biUnion R → z ≠ x ∧ ∃ i ∈ S, R i={z,x} := by
    by_cases h : x ∈ S.biUnion R
    · obtain ⟨i,p,b⟩ := mem_biUnion.mp h
      obtain ⟨u,v,ne,e⟩ := card_eq_two.mp (size i p)
      rw [e,mem_insert,mem_singleton] at b
      rcases b with rfl|rfl
      · exact ⟨v,fun _ => ⟨ne.symm,i,p,by rw [e,pair_comm]⟩⟩
      exact ⟨u,fun _ => ⟨ne,i,p,e⟩⟩
    exact ⟨x,fun l => (h l).elim⟩
  choose g good using pick
  refine ⟨g,?_,good⟩
  intro x m y l b
  obtain ⟨_,i,a,u⟩ := good x m
  obtain ⟨ne,j,c,v⟩ := good y l
  have ij : i=j := by
    by_contra q
    exact disjoint_left.mp (dis a c q) (show g x ∈ R i by simp [u]) (by simp [v,b])
  subst j
  have s : y ∈ R i := by simp [v]
  rw [u,b,mem_insert,mem_singleton] at s
  exact (s.resolve_left ne.symm).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ}

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

theorem route1156 (h : links1154 T p)
    (size : ∀ i ∈ S, (R i).card=2) (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R)
    (hs : H ⊆ T) (clear : Disjoint H (S.biUnion R)) (inside : S.biUnion R ⊆ T)
    (k z : ℕ) (room : T.card+2*z ≤ 2*H.card+2*S.card) (short : S.card < (k+1)*z) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ C ⊆ S, C.card ≤ k ∧ trail1154 T p R x y C := by
  classical
  by_contra no
  let P := S.biUnion R
  let F (j : ℕ) := T.filter fun u => ∃ y ∈ H, ∃ C ⊆ S, C.card ≤ j ∧ trail1154 T p R u y C
  have count : P.card=S.card*2 := by
    unfold P
    rw [card_biUnion dis,sum_congr rfl (g:=fun _ => 2) size,sum_const,smul_eq_mul]
  have low (j) (l : j ≤ k) : (F j).card+H.card+P.card ≤ T.card+(P ∩ F j).card := by
    have d : Disjoint (F j) H := by
      refine disjoint_left.mpr fun x m p => ?_
      obtain ⟨_,y,q,C,a,b,g⟩ := mem_filter.mp m
      exact no ⟨x,p,y,q,C,a,b.trans l,g⟩
    have r := card_union_add_card_inter P (F j)
    have c := card_le_card (union_subset (union_subset inside (show F j ⊆ T from filter_subset _ _)) hs)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨clear.symm,d⟩)] at c
    change (P ∪ F j).card+H.card ≤ _ at c
    omega
  have last (j) (y) (m : y ∈ H) : p y ∈ F j :=
    mem_filter.mpr ⟨h.mem _ (hs m),y,m,∅,empty_subset _,by simp,.last _ _ (h.mem _ (hs m)) (h.inv _ (hs m))⟩
  obtain ⟨g,inj,other⟩ := other1155 R S size dis
  have step (j : ℕ) : H.card+(P ∩ F j).card ≤ (F (j+1)).card := by
    let B := P ∩ F j
    have pair (x) (m : x ∈ B) : g x ∈ P ∧ p (g x) ∈ F (j+1) := by
      obtain ⟨a,b⟩ := mem_inter.mp m
      obtain ⟨neq,i,l,e⟩ := other x a
      obtain ⟨_,y,q,C,u,r,tr⟩ := mem_filter.mp b
      have gx : g x ∈ P := mem_biUnion.mpr ⟨i,l,by simp [e]⟩
      have t := inside gx
      have ne : i ∉ C := fun z => (safe1155 h tr dis u (disjoint_left.mp clear q)).2
        (mem_biUnion.mpr ⟨i,z,by simp [e]⟩)
      exact ⟨gx,mem_filter.mpr ⟨h.mem _ t,y,q,insert i C,insert_subset l u,
        by rw [card_insert_of_notMem ne];omega,
        .more _ _ i (h.mem _ t) (h.inv _ t) e neq ne tr⟩⟩
    have sub : B.image g ⊆ P := image_subset_iff.mpr fun _ m => (pair _ m).1
    have inT := union_subset hs (sub.trans inside)
    have q : (H ∪ B.image g).image p ⊆ F (j+1) := by
      apply image_subset_iff.mpr
      intro x m
      rcases mem_union.mp m with a|a
      · exact last _ _ a
      obtain ⟨u,b,rfl⟩ := mem_image.mp a
      exact (pair u b).2
    have b := card_le_card q
    rw [card_image_of_injOn (h.inj.mono inT),card_union_of_disjoint (clear.mono_right sub),
      card_image_of_injOn (inj.mono (show B ⊆ P from inter_subset_left))] at b
    exact b
  have grow (j : ℕ) (l : j ≤ k) : 2*((j+1)*z) ≤ (P ∩ F j).card := by
    induction j with
    | zero =>
      have q := card_le_card (show H.image p ⊆ F 0 from image_subset_iff.mpr (last 0))
      rw [card_image_of_injOn (h.inj.mono hs)] at q
      have := low 0 l
      rw [zero_add,one_mul]
      omega
    | succ j ih =>
      have a := low (j+1) l
      have b := step j
      specialize ih (by omega)
      rw [Nat.add_mul (j+1) 1 z,one_mul z]
      omega
  have u := (grow k (le_refl _)).trans (card_le_card inter_subset_left)
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma alternate1157 (e : Fin n) (k : ℕ) (nz : k • e ≠ 0) (half : 2 • (k • e)=0) :
    ∃ p, links1154 univ p ∧ ∀ x : Fin n, line36 e {x,p x} := by
  classical
  let Y := fun x => univ.filter (fun y : Fin n => ∃ j : ℤ, y=x+j • (e+e))
  have mem (x) : (Y x).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,0,by simp⟩⟩
  let r := fun x => (Y x).min' (mem x)
  have twice (x) : r (x+e+e)=r x := by
    have eq : Y (x+e+e)=Y x := by
      ext y
      simp only [Y,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j+1,by rw [add_smul,one_smul];abel⟩
      rintro ⟨j,rfl⟩
      exact ⟨j-1,by rw [sub_smul,one_smul];abel⟩
    unfold r
    simp [eq]
  have diff (x) : r x ≠ r (x+e) := by
    intro eq
    have m (x) : r x ∈ Y x := min'_mem _ _
    obtain ⟨u,l⟩ := (mem_filter.mp (m x)).2
    obtain ⟨v,h⟩ := (mem_filter.mp (m (x+e))).2
    have z (j : ℤ) : k • (j • (e+e))=0 := by
      rw [smul_comm,smul_add,← two_nsmul,half,smul_zero]
    rw [l,h] at eq
    have a := congrArg (fun y : Fin n => k • y) eq
    rw [smul_add,smul_add k (x+e),z,z,add_zero,add_zero,smul_add] at a
    exact nz (add_left_cancel (a.symm.trans (add_zero _).symm))
  let p := fun x => if r x < r (x+e) then x+e else x-e
  have ne : e ≠ 0 := by rintro rfl;exact nz (smul_zero k)
  refine ⟨p,⟨fun _ _ => mem_univ _,?_,?_⟩,?_⟩
  · intro x _
    by_cases h : r x < r (x+e)
    · simp [p,h,twice,not_lt_of_ge h.le]
    have eq : r (x-e)=r (x+e) := by simpa using (twice (x-e)).symm
    have lt := lt_of_le_of_ne (le_of_not_gt h) (diff x).symm
    simp [p,h,eq,lt]
  · intro x _
    unfold p
    split <;> simp [ne]
  intro x
  unfold p
  split
  · exact ⟨x,rfl⟩
  exact ⟨x-e,by rw [sub_add_cancel,pair_comm]⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

theorem uniform1158 (data : data1147 V E H L U I) (sub : K ⊆ E) (pos : K.Nonempty)
    (u : uniform1148 V K) :
    ∃ e p, (∀ i ∈ K, line36 e (V i)) ∧ links1154 univ p ∧ ∀ x : Fin n, line36 e {x,p x} := by
  obtain ⟨e,g⟩ := u
  obtain ⟨i,m⟩ := pos
  obtain ⟨y,l⟩ := g i m
  have third := data.third i (sub m) _ (g i m)
  have ex : ∃ k : ℕ, k • e ≠ 0 ∧ 2 • (k • e)=0 := by
    have r := data.rank i (sub m)
    by_cases b : rank1093 (V i)=2
    · exact ⟨3,by rwa [show 3 • e=e+e+e by abel],by rw [← mul_smul];exact (gen1150 _ _ (g i m) b).2⟩
    have h := (stride1093 _ _ _ l 8).mp (period1130 _ (by unfold rank1093 at *;split_ifs at * <;> omega))
    by_cases a : 4 • e=0
    · by_cases c : 2 • e=0
      · exact ⟨1,by rw [one_smul];intro z;exact third (by simp [z]),by rwa [one_smul]⟩
      exact ⟨2,c,by rw [← mul_smul];exact a⟩
    exact ⟨4,a,by rw [← mul_smul];exact h⟩
  obtain ⟨k,b,c⟩ := ex
  obtain ⟨p,h,f⟩ := alternate1157 e k b c
  exact ⟨e,p,g,h,f⟩

lemma tiles1158 (D T : Finset (Fin n)) (zero : 0 ∉ D) (neg : ∀ a ∈ D, -a ∈ D)
    (tiles : Tiled903 D T) :
    ∃ p, links1154 T p ∧ ∀ x ∈ T, p x-x ∈ D := by
  induction tiles with
  | empty => exact ⟨id,⟨by simp,by simp,by simp⟩,by simp⟩
  | @more A x y d sep _ ih =>
    obtain ⟨p,h,b⟩ := ih
    have ne : x ≠ y := by rintro rfl;exact zero (by simpa using d)
    let f := fun z => if z=x then y else if z=y then x else p z
    have l : f x=y := if_pos rfl
    have r : f y=x := by simp [f,ne.symm]
    have eq (z) (m : z ∈ A) : f z=p z := by
      have g := disjoint_right.mp sep m
      simp only [mem_insert,mem_singleton,not_or] at g
      simp [f,g]
    have good (z) (m : z ∈ {x,y} ∪ A) : f z ∈ {x,y} ∪ A ∧ f (f z)=z ∧ f z ≠ z ∧ f z-z ∈ D := by
      simp only [mem_union,mem_insert,mem_singleton] at m
      rcases m with (rfl|rfl)|a
      · simp [l,r,ne.symm,d]
      · have u : x-z ∈ D := by simpa using neg _ d
        simp [l,r,ne,u]
      rw [eq _ a,eq _ (h.mem _ a)]
      exact ⟨mem_union_right _ (h.mem _ a),h.inv _ a,h.ne _ a,b _ a⟩
    exact ⟨f,⟨fun z m => (good z m).1,fun z m => (good z m).2.1,fun z m => (good z m).2.2.1⟩,
      fun z m => (good z m).2.2.2⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

theorem dual1159 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ A)
    (g : Fin n) (nz : 4 • g ≠ 0) (third : g+g+g ≠ 0) (period : 6 • g=0)
    (all : ∀ i ∈ K, line36 g (V i) ∨ line36 (g+g+g) (V i)) :
    let T := (used981 V K w)ᶜ
    ∃ p, links1154 T p ∧ ∀ x ∈ T, line36 g {x,p x} ∨ line36 (g+g+g) {x,p x} := by
  classical
  intro T
  have ne : g ≠ 0 := by rintro rfl;exact nz (smul_zero _)
  have cl : closed903 (colors910 g) := closed910 (.inl (by rwa [show g+g+g+(g+g+g)=6 • g by abel]))
  have zero : 0 ∉ colors910 g := by simp only [colors910,mem_insert,mem_singleton,eq_neg_iff_add_eq_zero,zero_add];tauto
  let R := fun i => shift (V i) (w i)
  have pick (i : Fin n) : ∃ d, i ∈ K → d ∈ colors910 g ∧ line36 d (R i) := by
    by_cases h : i ∈ K
    · rcases all i h with a|a
      · exact ⟨g,fun _ => ⟨by simp [colors910],copy1105 _ g a (w i)⟩⟩
      exact ⟨g+g+g,fun _ => ⟨by simp [colors910],copy1105 _ _ a (w i)⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e he using pick
  have placed' : MatchingOn K e univ R :=
    ⟨fun i m => ⟨(he i m).2,subset_univ _⟩,fun i m j p => ok i (sub m) j (sub p)⟩
  have tiles : Tiled903 (colors910 g) T := by
    have l := complete903 (show g ∈ colors910 g by simp [colors910]) (neg910 g) cl zero placed'
      (fun i m => (he i m).1)
    rwa [show T=univ \ K.biUnion R by ext;simp [T,used981,R]]
  obtain ⟨p,h,f⟩ := tiles1158 _ _ zero (neg910 g) tiles
  refine ⟨p,h,?_⟩
  intro x m
  have b := f x m
  have line (d : Fin n) (z : p x-x=d) : line36 d {x,p x} :=
    ⟨x,by rw [← z,add_sub_cancel]⟩
  simp only [colors910,mem_insert,mem_singleton] at b
  rcases b with r|r|r|r
  · exact .inl (line _ r)
  · exact .inl (reverse1114 _ _ (line _ r))
  · exact .inr (line _ r)
  exact .inr (reverse1114 _ _ (line _ r))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma move1160 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (t i : Fin n) (miss : t ∉ A) (m : i ∈ A)
    (x z h : Fin n) (old : shift (V i) (w i)={z,h}) (ne : z ≠ h)
    (fit : ∃ a, shift (V t) a={x,z}) (free : x ∉ used981 V A w) :
    ∃ f, placed V (replace1102 A t i) f ∧ (∀ j ∈ A, f j=w j) ∧
      used981 V (replace1102 A t i) f ⊆ insert x (used981 V A w) ∧ h ∉ used981 V (replace1102 A t i) f := by
  let B := A.erase i
  have sub : used981 V B w ⊆ used981 V A w := biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have old' : placed V B w := fun _ p _ q => ok _ (mem_of_mem_erase p) _ (mem_of_mem_erase q)
  have absent (u) (l : u ∈ shift (V i) (w i)) : u ∉ used981 V B w :=
    notin1155 (R:=fun j => shift (V j) (w j)) (S:=A) (fun _ a _ b => ok _ a _ b)
      (erase_subset i A) i m (notMem_erase _ _) u l
  have a : z ∈ shift (V i) (w i) := by simp [old]
  have b : h ∈ shift (V i) (w i) := by simp [old]
  have zmem : z ∈ used981 V A w := mem_biUnion.mpr ⟨i,m,a⟩
  have hmem : h ∈ used981 V A w := mem_biUnion.mpr ⟨i,m,b⟩
  obtain ⟨f,p,r,c⟩ := place1117 V B w old' t {x,z} fit (by
    intro u l
    rcases mem_insert.mp l with e|e
    · rw [e];exact fun g => free (sub g)
    rw [mem_singleton.mp e];exact absent _ a)
  refine ⟨f,p,fun j l => r j (fun e => miss (e ▸ l)),c.trans ?_,?_⟩
  · exact union_subset (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem zmem)))
      (sub.trans (subset_insert _ _))
  intro l
  have q := (mem_union.mp (c l)).resolve_right (absent _ b)
  rcases mem_insert.mp q with u|u
  · exact free (u ▸ hmem)
  exact ne (mem_singleton.mp u).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

def supply1161 (V : Fin n → Finset (Fin n)) (Z T : Finset (Fin n)) (p : Fin n → Fin n)
    (eligible : Fin n → Prop) (k : ℕ) (stable : Prop) :=
  ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n), insert t A=Z → t ∉ A →
    placed V A w → eligible t → ∀ C ⊆ A, C.card ≤ k →
    ∀ x ∈ T, ∀ y, x ∉ used981 V A w → y ∉ used981 V A w →
    ∃ B j v, insert j B=Z ∧ j ∉ B ∧ placed V B v ∧ C ⊆ B ∧ (∀ i ∈ C, v i=w i) ∧
      x ∉ used981 V B v ∧ y ∉ used981 V B v ∧ (∃ a, shift (V j) a={x,p x}) ∧
      (stable → B=A ∧ j=t ∧ v=w)

theorem walk1161 (V : Fin n → Finset (Fin n)) (Z : Finset (Fin n)) (eligible : Fin n → Prop)
    (k : ℕ) (stable : Prop) (give : supply1161 V Z T p eligible k stable)
    (neq : x ≠ y) (tr : trail1154 T p R x y C)
    (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (full : insert t A=Z) (miss : t ∉ A)
    (ok : placed V A w) (can : eligible t) (sub : C ⊆ A) (small : C.card ≤ k)
    (rows : ∀ i ∈ C, eligible i ∧ shift (V i) (w i)=R i)
    (a : x ∉ used981 V A w) (b : y ∉ used981 V A w) :
    ∃ f, placed V Z f ∧ (stable → (∀ i ∈ A, i ∉ C → f i=w i) ∧
      used981 V Z f ⊆ {x,y} ∪ used981 V A w) := by
  induction tr generalizing A t w with
  | last x y m link =>
    obtain ⟨B,j,v,u,d,l,_,_,fx,fy,fit,s⟩ := give A t w full miss ok can _ sub small x m y a b
    rw [link] at fit
    obtain ⟨f,g,r,h⟩ := place1117 V B v l j {x,y} fit (by
      intro z p
      rcases mem_insert.mp p with q|q
      · rwa [q]
      rwa [mem_singleton.mp q])
    rw [← u]
    refine ⟨f,g,fun st => ?_⟩
    obtain ⟨rfl,rfl,rfl⟩ := s st
    exact ⟨fun i p _ => r i (by rintro rfl;contradiction),h⟩
  | @more h y C x z i m link row diff fresh _ ih =>
    obtain ⟨B,j,v,u,d,l,c,e,fx,fy,fit,s⟩ := give A t w full miss ok can _ sub small x m y a b
    rw [link] at fit
    have mi := mem_insert_self i C
    have q := (rows i mi).2
    rw [row,← e i mi] at q
    obtain ⟨f,pf,same,cut,fh⟩ := move1160 V B v l j i d (c mi) x z h q diff fit fx
    let D := replace1102 B j i
    have all : insert i D=Z := by unfold D replace1102;rw [insert_comm,insert_erase (c mi),u]
    have ni : i ∉ D := by
      have ne : i ≠ j := fun r => d (r ▸ c mi)
      simp [D,replace1102,ne]
    have cd : C ⊆ D := fun j g => mem_insert_of_mem (mem_erase.mpr
      ⟨fun r => fresh (r ▸ g),c (mem_insert_of_mem g)⟩)
    have fy' : y ∉ used981 V D f := by
      intro g
      have yx := (mem_insert.mp (cut g)).resolve_right fy
      exact neq yx.symm
    obtain ⟨g,pg,out⟩ := ih (by intro eq;exact fy (mem_biUnion.mpr ⟨i,c mi,by rw [q,← eq];simp⟩)) D i f all ni pf (rows i mi).1 cd
      ((card_le_card (subset_insert _ _)).trans small) (by
        intro j r
        have l : j ∈ insert i C := mem_insert_of_mem r
        rw [same _ (c l),e _ l];exact rows j l) fh fy'
    refine ⟨g,pg,fun st => ?_⟩
    obtain ⟨rfl,rfl,rfl⟩ := s st
    obtain ⟨eg,ug⟩ := out st
    constructor
    · intro a ma na
      have ne : a ≠ i := fun b => na (mem_insert.mpr (.inl b))
      rw [eg _ (mem_insert_of_mem (mem_erase.mpr ⟨ne,ma⟩)) (fun b => na (mem_insert_of_mem b)),same _ ma]
    apply ug.trans
    have mem : h ∈ used981 V B v := mem_biUnion.mpr ⟨i,c mi,by simp [q]⟩
    intro z mz
    rcases mem_union.mp mz with a|a
    · simp only [mem_insert,mem_singleton] at a
      rcases a with rfl|rfl <;> simp [mem]
    rcases mem_insert.mp (cut a) with e|e
    · simp [e]
    exact mem_union_right _ e
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma contact1162 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (t : Fin n) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g) (L : ℕ) (pay : shortfall1094 V A w d ≤ L)
    (J : Finset (Fin n)) (sub : J ⊆ A) (two : ∀ i ∈ J, (V i).card=2)
    (many : L+4 < 2*J.card) (a b : Fin n) :
    ∃ i ∈ J, ∃ z ∈ shift (V i) (w i), ∃ h ∉ used981 V A w, h ≠ a ∧ h ≠ b ∧ line36 d {z,h} := by
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  let F : Finset (Fin n) := {a,b}
  have small : F.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have f := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  have limit := (total1136 V A w ok F d f).1
  by_contra nohit
  have point (i) (m : i ∈ J) : 2 ≤ deficit1087 H d (R i)+cost (R i) F d := by
    have cap (u) (l : u=d ∨ u= -d) : hit (R i) H u ⊆ hit (R i) F u := by
      intro z p
      obtain ⟨s,r⟩ := mem_filter.mp p
      refine mem_filter.mpr ⟨s,?_⟩
      by_contra h
      simp only [F,mem_insert,mem_singleton,not_or] at h
      apply nohit
      refine ⟨i,m,z,s,_,mem_compl.mp r,h.1,h.2,?_⟩
      rcases l with rfl|rfl
      · exact ⟨z,rfl⟩
      exact reverse1114 _ _ ⟨z,rfl⟩
    have u : cost (R i) H d ≤ cost (R i) F d :=
      Nat.add_le_add (card_le_card (cap _ (.inl rfl))) (card_le_card (cap _ (.inr rfl)))
    rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans (two i m))]
    omega
  have l := (sum_le_sum point).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at l
  have z := l.trans (Nat.add_le_add pay limit)
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

omit [NeZero n] in
lemma waiting1163 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (miss : t ∉ A) (two : (V t).card=2) :
    (waiting1094 V (insert t A)).card+1=(waiting1094 V A).card := by
  have eq : waiting1094 V (insert t A)=(waiting1094 V A).erase t := by
    ext x; simp [waiting1094];tauto
  rw [eq,card_erase_add_one (show t ∈ waiting1094 V A from mem_filter.mpr ⟨mem_univ _,two,miss⟩)]

def can1163 (V : Fin n → Finset (Fin n)) (T : Finset (Fin n)) (p : Fin n → Fin n) (i : Fin n) :=
  ((V i).card=2 ∧ rank1093 (V i)=3) ∨ ∀ x ∈ T, ∃ a, shift (V i) a={x,p x}

def stock1163 (V : Fin n → Finset (Fin n)) (Z T : Finset (Fin n)) (p : Fin n → Fin n) (L k : ℕ) :=
  ∀ x ∈ T, ∃ J ⊆ Z, L+4+2*k < 2*J.card ∧
    ∀ i ∈ J, (V i).card=2 ∧ rank1093 (V i) ≠ 3 ∧ ∃ a, shift (V i) a={x,p x}

theorem supply1163 (V : Fin n → Finset (Fin n)) (Z T : Finset (Fin n)) (p : Fin n → Fin n)
    (L k : ℕ) (large : ∀ i ∈ Z, 2 ≤ (V i).card)
    (price : L+6*((waiting1094 V Z).card+1)+2*n=(∑ j, wt944 (V j).card)+2)
    (no : ¬∃ g, placed V Z g) (stock : stock1163 V Z T p L k) :
    supply1161 V Z T p (can1163 V T p) k False := by
  intro A t w eq miss ok can C sub small x m y hx hy
  rcases can with ⟨two,rk⟩|fit
  swap
  · exact ⟨A,t,w,eq,miss,ok,sub,fun _ _ => rfl,hx,hy,fit x m,False.elim⟩
  subst Z
  obtain ⟨u,d,line,_⟩ := pair1092 _ two
  obtain ⟨J,c,many,b⟩ := stock x m
  have ja : J ⊆ A := fun i l => (mem_insert.mp (c l)).resolve_left
    (fun z => (b i l).2.1 (by rwa [z]))
  have pay := loss1094 V A w ok (fun i l => large i (mem_insert_of_mem l)) t no u d line (by omega)
  simp only [rk,show orbitWidth1093 3=5 from rfl,ordinary1088] at pay
  rw [waiting1163 V A t miss two] at price
  have enough : L+4 < 2*(J \ C).card := by have := le_card_sdiff C J;omega
  obtain ⟨i,l,z,a,h,f,hx',hy',g⟩ :=
    contact1162 V A w ok t u d line no L (by omega) _ (sdiff_subset.trans ja)
      (fun i r => (b i (mem_sdiff.mp r).1).1) enough x y
  obtain ⟨mi,ni⟩ := mem_sdiff.mp l
  obtain ⟨q,r⟩ := card_eq_one.mp (show ((shift (V i) (w i)).erase z).card=1 by
    rw [card_erase_of_mem a,shift_size,(b i mi).1])
  have row : shift (V i) (w i)={z,q} := by rw [← r,insert_erase a]
  have ne : z ≠ q := by
    intro e
    have sz := (shift_size (V i) (w i)).trans (b i mi).1
    simp [row,e] at sz
  obtain ⟨v,pv,same,cut,_⟩ := move1160 V A w ok t i miss (ja mi) h z q row ne
    (translate1117 _ _ d ⟨u,line⟩ (by rw [pair_comm];exact g)) f
  refine ⟨replace1102 A t i,i,v,(replace1104 V A t i miss two (ja mi) (b i mi).1).1,?_,pv,
    fun j p => mem_insert_of_mem (mem_erase.mpr ⟨fun e => ni (e ▸ p),sub p⟩),fun j p => same j (sub p),
    fun l => hx' ((mem_insert.mp (cut l)).resolve_right hx).symm,
    fun l => hy' ((mem_insert.mp (cut l)).resolve_right hy).symm,(b i mi).2.2,False.elim⟩
  have it : i ≠ t := fun e => miss (e ▸ ja mi)
  simp [replace1102,it]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

theorem path1164 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (stage : stage1095 V A t) (ok : placed V A w)
    (ord : rank1093 (V t)=3) (L k z : ℕ)
    (price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2)
    (links : links1154 T p) (stock : stock1163 V (insert t A) T p L k)
    (sub : S ⊆ rows1122 V A) (allowed : ∀ i ∈ S, can1163 V T p i)
    (hs : (used981 V A w)ᶜ ⊆ T) (inside : used981 V S w ⊆ T)
    (room : T.card+2*z ≤ 2*(used981 V A w)ᶜ.card+2*S.card) (short : S.card < (k+1)*z) :
    ∃ g, placed V (insert t A) g := by
  by_contra no
  let R := fun i => shift (V i) (w i)
  have sa : S ⊆ A := sub.trans (filter_subset _ _)
  have size (i) (m : i ∈ S) : (R i).card=2 := (shift_size _ _).trans (mem_filter.mp (sub m)).2
  have dis : Set.PairwiseDisjoint (S : Set (Fin n)) R := fun _ a _ b => ok _ (sa a) _ (sa b)
  have clear : Disjoint (used981 V A w)ᶜ (S.biUnion R) := disjoint_left.mpr fun _ l q =>
    mem_compl.mp l (biUnion_subset_biUnion_of_subset_left R sa q)
  obtain ⟨x,a,y,b,C,c,m,tr⟩ := route1156 links size dis hs clear inside k z room short
  have miss := stage.2.2.1
  have two := stage.2.2.2.1
  have large (i) (q : i ∈ insert t A) : 2 ≤ (V i).card := by
    rcases mem_insert.mp q with rfl|r
    · exact two.ge
    exact stage.1 _ r
  have give := supply1163 V (insert t A) T p L k large (by rwa [waiting1163 V A t miss two]) no stock
  obtain ⟨g,l,_⟩ := walk1161 V (insert t A) _ k False give
    (safe1155 links tr dis c (disjoint_left.mp clear b)).1 tr A t w rfl miss ok (.inl ⟨two,ord⟩)
    (c.trans sa) m (fun i l => ⟨allowed i (c l),rfl⟩) (mem_compl.mp a) (mem_compl.mp b)
  exact no ⟨g,l⟩
end Gap

namespace Gap

theorem single1165 (p r L m f T x z q u : ℕ)
    (wait : 0 < r) (price : 250*(L+6*r) ≤ 17*p+500)
    (sum : m+r+f+x=p) (big : f+f ≤ 2*x+L+4)
    (paid : 2*f ≤ 2*T+3*L+6)
    (paths : 3*p+50*L+325*r+25*T ≤ 25*(z+4+f))
    (endpoints : 3*p+50*L+325*r+25*T ≤ 25*(q+4+f+u))
    (poor : 8*(4*L+14) ≤ 3*m → u ≤ 2*(L+4)) :
    (8*(4*L+14) ≤ 3*m ∧ 3 ≤ q) ∨
    (p < 5*z ∧ L+12 < 2*x) ∨ (p < 6*z ∧ L+14 < 2*x) ∨ (p < 7*z ∧ L+16 < 2*x) ∨
    (p < 9*z ∧ L+20 < 2*x) := by
  by_cases h : 8*(4*L+14) ≤ 3*m
  · left
    specialize poor h
    by_cases hz : L=0 <;> omega
  · right
    by_cases h1 : L+20 < 2*x
    · right; right; right; omega
    by_cases h2 : L+16 < 2*x
    · right; right; left; omega
    by_cases h3 : L+14 < 2*x
    · right; left; omega
    left;omega

theorem two1165 (p r L m f T x y z v q u : ℕ)
    (wait : 0 < r) (price : 250*(L+6*r) ≤ 17*p+500)
    (sum : m+r+f+x+y=p) (big : y ≤ x) (major : 2*f ≤ 2*(x+y)+L)
    (paid : 2*f ≤ 2*T+3*L+2)
    (paths : 3*p+50*L+325*r+25*T ≤ 25*(z+4+f))
    (alone : 3*p+50*L+325*r+25*T ≤ 25*(v+4+f+y))
    (endpoints : 3*p+50*L+325*r+25*T ≤ 25*(q+4+f+u))
    (poor : 8*(4*L+14) ≤ 3*m → u ≤ 2*(L+4)) :
    (8*(4*L+14) ≤ 3*m ∧ 3 ≤ q) ∨
    (m < 4*z ∧ L+10 < 2*y) ∨ (m < 5*z ∧ L+12 < 2*y) ∨
    (m+x < 7*v ∧ L+16 < 2*x) ∨ (p < 9*v ∧ L+20 < 2*x) ∨
    (m < 3*z ∧ L+8 < 2*y) ∨ (m+x < 4*v ∧ L+10 < 2*x) := by
  by_cases h : 8*(4*L+14) ≤ 3*m
  · left; specialize poor h; omega
  · right
    by_cases h1 : L+12 < 2*y
    · right; left; omega
    by_cases h2 : L+10 < 2*y
    · by_cases hm : m < 4*z
      · left; omega
      · right; right; right; omega
    right; right
    by_cases h3 : L+20 < 2*x
    · right; left; omega
    by_cases h4 : L+16 < 2*x
    · left; omega
    right;right
    by_cases h5 : L+8 < 2*y
    · left;omega
    have mx : 3*m ≤ 32*L+111 := by omega
    have ub : 6*p ≤ 79*L+366+6*r := by omega
    have g : L=0 := by
      by_contra ag
      have l : 1 ≤ L := by omega
      have b : L ≤ 2 := by omega
      by_cases bz : L=2
      · have : m ≤ 58 := by omega
        omega
      have u : x+y ≤ 12 := by omega
      omega
    have l : 12 ≤ v := by omega
    right; omega

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

def socket1166 (V : Fin n → Finset (Fin n)) (T : Finset (Fin n)) (p : Fin n → Fin n) (i : Fin n) :=
  ∀ x ∈ T, ∃ a, shift (V i) a={x,p x}

def source1166 (V : Fin n → Finset (Fin n)) (w : Fin n → Fin n) (t i h : Fin n) :=
  ∃ z ∈ shift (V i) (w i), ∃ a, shift (V t) a={h,z}

lemma sourceOf1166 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (t i d : Fin n) (line : line36 d (V t))
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d) :
    ∃ h ∉ used981 V A w, source1166 V w t i h := by
  obtain ⟨x,l⟩ := line
  obtain ⟨z,m,h,b,a,g⟩ := touch1102 _ _ x d touch
  exact ⟨h,b,z,m,-a,by rw [l,g,pair_comm]⟩

lemma plug1166 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A)
    (i h : Fin n) (m : i ∈ A) (two : (V i).card=2) (src : source1166 V w t i h)
    (free : h ∉ used981 V A w)
    (tr : trail1154 T p (fun j => shift (V j) (w j)) x y C)
    (sub : C ⊆ A) (ne : i ∉ C)
    (fit : ∀ j ∈ insert i C, socket1166 V T p j)
    (xy : x ≠ y) (a : x ∉ used981 V A w) (b : y ∉ used981 V A w) (xh : x ≠ h) (yh : y ≠ h) :
    ∃ f, placed V (insert t A) f ∧ (∀ j ∈ A, j ∉ insert i C → f j=w j) ∧
      used981 V (insert t A) f ⊆ {x,y} ∪ insert h (used981 V A w) := by
  obtain ⟨z,u,l⟩ := src
  obtain ⟨q,r⟩ := card_eq_one.mp (show ((shift (V i) (w i)).erase z).card=1 by
    rw [card_erase_of_mem u,shift_size,two])
  have row : shift (V i) (w i)={z,q} := by rw [← r,insert_erase u]
  have nz : z ≠ q := by
    intro e
    have sz := (shift_size (V i) (w i)).trans two
    simp [row,e] at sz
  obtain ⟨v,pv,same,cut,_⟩ := move1160 V A w ok t i miss m h z q row nz l free
  let B := replace1102 A t i
  have full : insert i B=insert t A := by unfold B replace1102;rw [insert_comm,insert_erase m]
  have ni : i ∉ B := by
    have it : i ≠ t := fun e => miss (e ▸ m)
    simp [B,replace1102,it]
  have cb : C ⊆ B := fun j g => mem_insert_of_mem (mem_erase.mpr ⟨fun e => ne (e ▸ g),sub g⟩)
  have give : supply1161 V (insert t A) T p (socket1166 V T p) C.card True := by
    intro J s f eq out ok fill D sd _ u mu _ g h
    exact ⟨J,s,f,eq,out,ok,sd,fun _ _ => rfl,g,h,fill u mu,fun _ => ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨f,g,st⟩ := walk1161 V _ _ _ _ give xy tr B i v full ni pv (fit _ (mem_insert_self _ _))
    cb le_rfl (fun j l => ⟨fit j (mem_insert_of_mem l),by rw [same _ (sub l)]⟩)
    (fun g => xh ((mem_insert.mp (cut g)).resolve_right a))
    (fun g => yh ((mem_insert.mp (cut g)).resolve_right b))
  obtain ⟨eq,bound⟩ := st trivial
  refine ⟨f,g,?_,bound.trans (union_subset_union (Subset.refl _) cut)⟩
  intro j l r
  simp only [mem_insert,not_or] at r
  rw [eq j (mem_insert_of_mem (mem_erase.mpr ⟨r.1,l⟩)) r.2,same _ l]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

structure repair1167 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (D E W : Finset (Fin n)) : Prop where
  ok : placed V A w
  miss : t ∉ A
  info : ∀ i ∈ E, i ∈ A ∧ (V i).card=2 ∧ i ∉ D ∧ ∃ h ∉ used981 V A w, source1166 V w t i h
  free : Disjoint W (used981 V E w)
  solve : ∀ (T : Finset (Fin n)) (p : Fin n → Fin n) (i h : Fin n), i ∈ E →
    h ∉ used981 V A w → source1166 V w t i h →
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → x ≠ h → y ≠ h →
    ∀ C ⊆ E, i ∉ C → (∀ j ∈ insert i C, socket1166 V T p j) →
    trail1154 T p (fun j => shift (V j) (w j)) x y C → ∃ g, placed V (insert t A) g

lemma prepare1167 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (d : Fin n) (line : line36 d (V t))
    (D : Finset (Fin n)) (sub : D ⊆ A) (e : Fin n → Fin n) (gaps : ∀ i ∈ D, line36 (e i) (V i))
    (L : ℕ) (net : network1114 D (fun i => shift (V i) (w i)) (used981 V A w)ᶜ e L)
    (Z : Finset (Fin n)) (zd : Z ⊆ D) (hub : Fin n → Fin n)
    (loc : ∀ i ∈ Z, hub i ∈ shift (V i) (w i))
    (pop : ∀ i ∈ Z, 4*L+14 < (reaches1114 D (used981 V A w)ᶜ e (hub i)).card)
    (E : Finset (Fin n)) (sq : E ⊆ rows1122 V A) (dis : Disjoint E D)
    (touch : ∀ i ∈ E, 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d) :
    repair1167 V A t w D E (reserve1119 A (fun i => shift (V i) (w i)) Z hub)ᶜ := by
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  let W := (reserve1119 A R Z hub)ᶜ
  have ea : E ⊆ A := sq.trans (filter_subset _ _)
  refine ⟨ok,miss,fun i m => ⟨ea m,(mem_filter.mp (sq m)).2,disjoint_left.mp dis m,
    sourceOf1166 V A w t i d line (touch i m)⟩,?_,?_⟩
  · apply disjoint_left.mpr
    intro x m g
    obtain ⟨j,l,b⟩ := mem_biUnion.mp g
    exact mem_compl.mp m (mem_biUnion.mpr ⟨j,ea l,by rw [if_neg (fun p => disjoint_left.mp dis l (zd p))];exact b⟩)
  intro T p i h mi fh src x a y b xy xh yh J sj ni fit tr
  let S : Finset (Fin n) := {x,y}
  have clear : Disjoint S (reserve1119 A R Z hub) := disjoint_left.mpr (by
    intro u l
    rcases mem_insert.mp l with e|e
    · rw [e];exact mem_compl.mp a
    rw [mem_singleton.mp e];exact mem_compl.mp b)
  obtain ⟨C,c,ca,bound,protect,vac⟩ := unseat1119 V A w ok Z hub S (card_pair xy).le clear
  have ec : E ⊆ A \ C := fun _ m => mem_sdiff.mpr ⟨ea m,fun l => disjoint_left.mp dis m (zd (c l))⟩
  have old : placed V (A \ C) w := fun _ p _ q => ok _ (mem_sdiff.mp p).1 _ (mem_sdiff.mp q).1
  have u : used981 V (A \ C) w ⊆ used981 V A w := biUnion_subset_biUnion_of_subset_left _ sdiff_subset
  obtain ⟨f,g,same,cut⟩ := plug1166 V _ t w old (fun l => miss (mem_sdiff.mp l).1)
    i h (ec mi) (mem_filter.mp (sq mi)).2 src (fun l => fh (u l)) tr (sj.trans ec) ni fit xy
    (vac x (by simp [S])) (vac y (by simp [S])) xh yh
  have away (j) (m : j ∈ C) : hub j ∉ used981 V (insert t (A \ C)) f := by
    intro l
    have r := (mem_union.mp (cut l)).resolve_left (protect j m)
    have ne : hub j ≠ h := fun q => fh (mem_biUnion.mpr ⟨j,ca m,by rw [← q];exact loc j (c m)⟩)
    obtain ⟨k,p,b⟩ := mem_biUnion.mp ((mem_insert.mp r).resolve_left ne)
    obtain ⟨a,q⟩ := mem_sdiff.mp p
    exact disjoint_left.mp (ok k a j (ca m) (fun l => q (l.symm ▸ m))) b (loc j (c m))
  have pack := restore1118 net V gaps hub 3 C (fun _ m => zd (c m)) (fun _ m => loc _ (c m))
    (fun j m => by have := pop j (c m);omega) _ f g away C (insert h (S ∩ H)) (Subset.refl _)
    (by omega) (by have := card_insert_le h (S ∩ H);unfold H at *;omega)
    (by
      intro j m q
      have l := mem_sdiff.mpr ⟨sub m,q⟩
      have z : j ∉ insert i J := fun r => disjoint_left.mp dis ((insert_subset mi sj) r) m
      exact ⟨mem_insert_of_mem l,by rw [same j l z]⟩)
    (by
      intro z m g
      obtain ⟨a,q⟩ := mem_sdiff.mp m
      rcases mem_union.mp (cut g) with r|r
      · exact q (mem_insert_of_mem (mem_inter.mpr ⟨r,a⟩))
      rcases mem_insert.mp r with l|l
      · exact q (mem_insert.mpr (.inl l))
      exact mem_compl.mp a (u l))
  rwa [union_insert,union_sdiff_of_subset ca] at pack
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

lemma one1168 (rep : repair1167 V A t w D E W)
    (sub : X ⊆ E) (pos : X.Nonempty) (links : links1154 univ p)
    (fit : ∀ i ∈ X, socket1166 V univ p i) (room : n+6 ≤ 2*W.card+2*X.card) :
    ∃ g, placed V (insert t A) g := by
  obtain ⟨i,m⟩ := pos
  obtain ⟨_,_,_,h,fh,src⟩ := rep.info i (sub m)
  let R := fun i => shift (V i) (w i)
  let J := X.erase i
  have sj : J ⊆ E := (erase_subset _ _).trans sub
  have size (j) (l : j ∈ J) : (R j).card=2 := (shift_size _ _).trans (rep.info j (sj l)).2.1
  have dis : Set.PairwiseDisjoint (J : Set (Fin n)) R :=
    fun a b c d => rep.ok a (rep.info a (sj b)).1 c (rep.info c (sj d)).1
  have clear : Disjoint (W.erase h) (J.biUnion R) :=
    rep.free.mono (erase_subset _ _) (biUnion_subset_biUnion_of_subset_left _ sj)
  have count : (univ : Finset (Fin n)).card+2*1 ≤ 2*(W.erase h).card+2*J.card := by
    have q : J.card+1=X.card := card_erase_add_one m
    rw [card_univ,Fintype.card_fin,card_erase_eq_ite]
    split <;> omega
  obtain ⟨x,a,y,b,C,c,_,tr⟩ := route1156 links size dis (subset_univ _) clear (subset_univ _) J.card 1 count (by omega)
  obtain ⟨xh,l⟩ := mem_erase.mp a
  obtain ⟨yh,r⟩ := mem_erase.mp b
  exact rep.solve _ _ i h (sub m) fh src x l y r (safe1155 links tr dis c (disjoint_left.mp clear b)).1
    xh yh C (c.trans sj) (fun u => notMem_erase i X (c u))
    (fun j q => fit j (insert_subset m (c.trans (erase_subset _ _)) q)) tr

lemma two1168 (rep : repair1167 V A t w D E W)
    (links : links1154 T p) (inside : W ⊆ T) (room : T.card+6 ≤ 2*W.card)
    (i j : Fin n) (mi : i ∈ E) (mj : j ∈ E)
    (fit : ∀ x ∈ T, (∃ a, shift (V i) a={x,p x}) ∨ ∃ a, shift (V j) a={x,p x}) :
    ∃ g, placed V (insert t A) g := by
  obtain ⟨_,_,_,a,fa,sa⟩ := rep.info i mi
  obtain ⟨_,_,_,b,fb,sb⟩ := rep.info j mj
  let G := W \ {a,b}
  have gt : G ⊆ T := sdiff_subset.trans inside
  have l : T.card < 2*G.card := by
    have q := le_card_sdiff ({a,b} : Finset (Fin n)) W
    have r := card_insert_le a ({b} : Finset (Fin n))
    rw [card_singleton] at r
    unfold G;omega
  have found : ∃ x ∈ G, p x ∈ G := by
    by_contra! h
    have dis : Disjoint G (G.image p) := disjoint_right.mpr (by
      intro y m;obtain ⟨x,g,rfl⟩ := mem_image.mp m;exact h x g)
    have cap := card_le_card (union_subset gt (show G.image p ⊆ T from image_subset_iff.mpr
      fun x g => links.mem _ (gt g)))
    rw [card_union_of_disjoint dis,card_image_of_injOn (links.inj.mono gt)] at cap
    omega
  obtain ⟨x,g,r⟩ := found
  have m := gt g
  simp only [G,mem_sdiff,mem_insert,mem_singleton,not_or] at g r
  have pick (k h) (mk : k ∈ E) (f : h ∉ used981 V A w) (s : source1166 V w t k h)
      (u : x ≠ h) (v : p x ≠ h) (l : ∃ a, shift (V k) a={x,p x}) :
      ∃ g, placed V (insert t A) g := by
    let B : Finset (Fin n) := {x}
    exact rep.solve B p k h mk f s x g.1 _ r.1 (links.ne x m).symm u v ∅ (empty_subset _) (by simp)
      (by simp [socket1166,B,l]) (.last _ _ (by simp [B]) rfl)
  exact (fit x m).elim (pick i a mi fa sa g.2.1 r.2.1) (pick j b mj fb sb g.2.2 r.2.2)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

structure state1169 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (D E W : Finset (Fin n)) (L U I p r u : ℕ) : Prop where
  even : n%2=0
  stage : stage1095 V A t
  ok : placed V A w
  ord : rank1093 (V t)=3
  price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2
  data : data1147 V E (used981 V A w)ᶜ L U I
  ready : 8*(4*L+14) ≤ 3*D.card → repair1167 V A t w D E W
  small : D ⊆ rows1122 V A
  big : E ⊆ rows1122 V A
  regular : ∀ i ∈ D, rank1093 (V i)=3
  wait : 0 < r
  cost : 250*(L+6*r) ≤ 17*p+500
  sum : D.card+E.card+I+r=p
  room : 3*p+50*L+325*r+25*U+25*(n/2) ≤ 25*((used981 V A w)ᶜ.card+p-r+4)
  direct : 3*p+50*L+325*r+25*U+25*(n/2) ≤ 25*(W.card+E.card+I+4+u)
  poor : 8*(4*L+14) ≤ 3*D.card → u ≤ 2*(L+4)

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma state1169.sep (s : state1169 V A t w D E W L U I N r u) : Disjoint D E :=
  disjoint_left.mpr fun i m l => s.data.rank i l (s.regular i m)

lemma mono1169 (s : state1169 V A t w D E W L U I N r u) (sub : X ⊆ E) (pos : X.Nonempty)
    (uni : uniform1148 V X) (k z : ℕ)
    (count : n+2*z ≤ 2*(used981 V A w)ᶜ.card+2*(D.card+X.card))
    (short : D.card+X.card < (k+1)*z) (many : L+4+2*k < 2*X.card) :
    ∃ g, placed V (insert t A) g := by
  obtain ⟨e,f,g,h,b⟩ := uniform1158 s.data sub pos uni
  have fit (i) (m : i ∈ X) := fun x => translate1117 _ _ _ (g i m) (b x)
  have both : D ∪ X ⊆ rows1122 V A := union_subset s.small (sub.trans s.big)
  have all : X ⊆ insert t A := ((sub.trans s.big).trans (filter_subset _ _)).trans (subset_insert _ _)
  have stock : stock1163 V (insert t A) univ f L k := fun x _ =>
    ⟨X,all,many,fun i m => ⟨s.data.size i (sub m),s.data.rank i (sub m),fit i m x⟩⟩
  have size := card_union_of_disjoint (s.sep.mono_right sub)
  refine path1164 V A t w s.stage s.ok s.ord L k z s.price h stock both ?_ (subset_univ _)
    (subset_univ _) (by rwa [card_univ,Fintype.card_fin,size]) (by rwa [size])
  intro i m
  rcases mem_union.mp m with l|l
  · exact .inl ⟨(mem_filter.mp (s.small l)).2,s.regular i l⟩
  exact .inr (fun x _ => fit i l x)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma first1170 (s : state1169 V A t w D E W L U I N r u) (sub : X ⊆ E) (pos : X.Nonempty)
    (uni : uniform1148 V X) (f : ℕ) (size : X.card+f=E.card+I)
    (big : 2*f ≤ 2*X.card+L+4) (paid : 2*f ≤ 2*U+3*L+6) :
    ∃ g, placed V (insert t A) g := by
  let z := (used981 V A w)ᶜ.card+D.card+X.card-n/2
  let q := W.card+X.card-n/2
  have room := s.room
  have direct := s.direct
  have sum := s.sum
  have even := s.even
  have v := single1165 N r L D.card f U X.card z q u s.wait s.cost (by omega) (by omega) paid
    (by unfold z;omega) (by unfold q;omega) s.poor
  have run (k : ℕ) (l : N < (k+1)*z) (b : L+4+2*k < 2*X.card) :
      ∃ g, placed V (insert t A) g := by
    have p : 0 < z := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at l;omega)
    exact mono1169 s sub pos uni k z (by unfold z at *;omega) (by omega) b
  rcases v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · obtain ⟨e,p,g,h,r⟩ := uniform1158 s.data sub pos uni
    exact one1168 (s.ready a) sub pos h (fun i m x _ => translate1117 _ _ _ (g i m) (r x))
      (by unfold q at b;omega)
  · exact run 4 a (by omega)
  · exact run 5 a (by omega)
  · exact run 6 a (by omega)
  exact run 8 a (by omega)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma basis1171 (s : state1169 V A t w D E W L U I N r u) (sub : X ∪ Y ⊆ E) (dis : Disjoint X Y)
    (yp : Y.Nonempty) (sm : Y.card ≤ X.card)
    (g : Fin n) (nz : 4 • g ≠ 0) (k : 6 • g=0)
    (part : ((∀ i ∈ X, line36 g (V i)) ∧ ∀ i ∈ Y, line36 (g+g+g) (V i)) ∨
       ((∀ i ∈ Y, line36 g (V i)) ∧ ∀ i ∈ X, line36 (g+g+g) (V i))) :
    let T := (used981 V (X ∪ Y) w)ᶜ
    T.card+2*(X.card+Y.card)=n ∧ (used981 V A w)ᶜ ⊆ T ∧ used981 V D w ⊆ T ∧
    uniform1148 V X ∧ ∃ f, links1154 T f ∧ ∀ x ∈ T,
      (∀ i ∈ X, ∃ a, shift (V i) a={x,f x}) ∨ ∀ j ∈ Y, ∃ a, shift (V j) a={x,f x} := by
  intro T
  have ka : X ∪ Y ⊆ A := (sub.trans s.big).trans (filter_subset _ _)
  have size : (used981 V (X ∪ Y) w).card=2*(X.card+Y.card) := by
    unfold used981
    rw [used_size V _ w (fun i p j q => s.ok i (ka p) j (ka q)),
      sum_congr rfl (g:=fun _ => 2) (fun i m => s.data.size i (sub m)),sum_const,
      smul_eq_mul,card_union_of_disjoint dis,mul_comm]
  have third : g+g+g ≠ 0 := by
    rcases part with ⟨a,_⟩|⟨a,_⟩
    · obtain ⟨i,m⟩ := card_pos.mp ((card_pos.mpr yp).trans_le sm)
      exact s.data.third i (sub (mem_union_left _ m)) g (a i m)
    obtain ⟨i,m⟩ := yp
    exact s.data.third i (sub (mem_union_right _ m)) g (a i m)
  have good (i) (m : i ∈ X ∪ Y) : line36 g (V i) ∨ line36 (g+g+g) (V i) := by
    rcases part with ⟨a,b⟩|⟨a,b⟩
    · exact (mem_union.mp m).imp (a i) (b i)
    exact (mem_union.mp m).symm.imp (a i) (b i)
  obtain ⟨f,h,l⟩ := dual1159 V A w s.ok _ ka g nz third k good
  refine ⟨?_,?_,?_,?_,f,h,?_⟩
  · have := card_le_univ (used981 V (X ∪ Y) w)
    unfold T
    rw [card_compl,Fintype.card_fin];rw [Fintype.card_fin] at this;omega
  · exact compl_subset_compl.mpr (biUnion_subset_biUnion_of_subset_left _ ka)
  · intro x m
    apply mem_compl.mpr
    intro q
    obtain ⟨i,a,b⟩ := mem_biUnion.mp m
    obtain ⟨j,c,d⟩ := mem_biUnion.mp q
    exact disjoint_left.mp (s.ok i (mem_filter.mp (s.small a)).1 j (ka c)
      (fun e => disjoint_left.mp s.sep a (e.symm ▸ sub c))) b d
  · rcases part with h|h
    · exact ⟨_,h.1⟩
    exact ⟨_,h.2⟩
  intro x m
  rcases part with ⟨a,b⟩|⟨a,b⟩
  · exact (l x m).imp (fun u i p => translate1117 _ _ _ (a i p) u) (fun u j p => translate1117 _ _ _ (b j p) u)
  exact (l x m).symm.imp (fun u i p => translate1117 _ _ _ (b i p) u) (fun u j p => translate1117 _ _ _ (a j p) u)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma second1172 (s : state1169 V A t w D E W L U I N r u) (sub : X ∪ Y ⊆ E) (dis : Disjoint X Y)
    (yp : Y.Nonempty) (sm : Y.card ≤ X.card)
    (g : Fin n) (nz : 4 • g ≠ 0) (k : 6 • g=0)
    (part : ((∀ i ∈ X, line36 g (V i)) ∧ ∀ i ∈ Y, line36 (g+g+g) (V i)) ∨
       ((∀ i ∈ Y, line36 g (V i)) ∧ ∀ i ∈ X, line36 (g+g+g) (V i)))
    (f : ℕ) (size : X.card+Y.card+f=E.card+I)
    (major : 2*f ≤ 2*(X.card+Y.card)+L) (paid : 2*f ≤ 2*U+3*L+2) :
    ∃ g, placed V (insert t A) g := by
  let T := (used981 V (X ∪ Y) w)ᶜ
  obtain ⟨len,hs,ins,uni,b,h,fit⟩ := basis1171 s sub dis yp sm g nz k part
  change T.card+2*(X.card+Y.card)=n at len
  let z := (used981 V A w)ᶜ.card+D.card+X.card+Y.card-n/2
  let v := (used981 V A w)ᶜ.card+D.card+X.card-n/2
  let q := W.card+X.card+Y.card-n/2
  have room := s.room
  have direct := s.direct
  have sum := s.sum
  have even := s.even
  have xp := card_pos.mp ((card_pos.mpr yp).trans_le sm)
  have sx : X ⊆ E := subset_union_left.trans sub
  have sy : Y ⊆ E := subset_union_right.trans sub
  have all : E ⊆ insert t A := (s.big.trans (filter_subset _ _)).trans (subset_insert _ _)
  have a := two1165 N r L D.card f U X.card Y.card z v q u s.wait s.cost (by omega)
    sm major paid (by unfold z;omega) (by unfold v;omega) (by unfold q;omega) s.poor
  have one (j : ℕ) (l : D.card+X.card < (j+1)*v) (c : L+4+2*j < 2*X.card) :
      ∃ g, placed V (insert t A) g := by
    have p : 0 < v := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at l;omega)
    exact mono1169 s sx xp uni j v (by unfold v at *;omega) l c
  have two (j : ℕ) (l : D.card < (j+1)*z) (c : L+4+2*j < 2*Y.card) :
      ∃ g, placed V (insert t A) g := by
    have p : 0 < z := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at l;omega)
    have stock : stock1163 V (insert t A) T b L j := by
      intro x m
      rcases fit x m with a|a
      · exact ⟨X,sx.trans all,by omega,fun i l => ⟨s.data.size i (sx l),s.data.rank i (sx l),a i l⟩⟩
      exact ⟨Y,sy.trans all,c,fun i l => ⟨s.data.size i (sy l),s.data.rank i (sy l),a i l⟩⟩
    exact path1164 V A t w s.stage s.ok s.ord L j z s.price h stock s.small
      (fun i m => .inl ⟨(mem_filter.mp (s.small m)).2,s.regular i m⟩)
      hs ins (by change T.card+2*z ≤ _; unfold z at *;omega) l
  rcases a with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
  · have rep := s.ready a
    have wsub : W ⊆ T := fun _ m => mem_compl.mpr (fun l =>
      disjoint_left.mp rep.free m (biUnion_subset_biUnion_of_subset_left _ sub l))
    obtain ⟨i,mi⟩ := xp
    obtain ⟨j,mj⟩ := yp
    exact two1168 rep h wsub (by change T.card+6 ≤ _;unfold q at c;omega) i j (sx mi) (sy mj)
      (fun x m => (fit x m).imp (fun a => a i mi) (fun a => a j mj))
  · exact two 3 a (by omega)
  · exact two 4 a (by omega)
  · exact one 6 a (by omega)
  · exact one 8 (by omega) (by omega)
  · exact two 2 a (by omega)
  exact one 3 a (by omega)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma finish1173 (s : state1169 V A t w D E W L U I N r u) (pos : E.Nonempty) :
    ∃ g, placed V (insert t A) g := by
  rcases select1153 s.data pos with ⟨X,a,b,c,f,l,q,v⟩|⟨X,Y,a,b,c,h,⟨g,nz,k,y⟩,f,l,q,v⟩
  · exact first1170 s a b c f l q v
  exact second1172 s a b c h g nz k y f l q v

lemma limit1173 (a u t L : ℕ) (pos : 0 < a) (cap : 8*t ≤ 3*a)
    (bound : 2*(u*(a-2*t)) ≤ a*(L+4)) : u ≤ 2*(L+4) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    a*u ≤ (4*(a-2*t))*u := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(2*(u*(a-2*t))) := by ring
    _ ≤ 2*(a*(L+4)) := Nat.mul_le_mul_left 2 bound
    _ = a*(2*(L+4)) := by ring

theorem mixed1173 (even : n%2=0) : mixed1140 n := by
  intro V _ budget _ A t w x d stage ok line _ _ ex ordinary high
  classical
  by_contra no
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let W := ∑ i, wt944 (V i).card
  let r := (waiting1094 V A).card
  let L := W+2-(2*n+6*r)
  have short : 2*n+6*r+shortfall1094 V A w d ≤ W+2 := by
    simpa only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] using ex
  have eq : L+6*r+2*n=W+2 := by unfold L;omega
  have price : 250*W ≤ 500*n+17*p := budget.2.2.1.le
  have room : 50*B+56*p+100*W+50*(∑ i, extra953 (V i).card)<225*n := budget.2.2.2.1
  have pos : 0 < r := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  let Q := rows1122 V A
  let I := idle1101 V A w d
  let E := exceptional1123 V A w d
  let D := (Q \ I) \ E
  have iq : I ⊆ Q := by
    intro i m
    obtain ⟨p,h,_⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,h⟩
  have part : D.card+E.card+I.card+r=p := by
    have e : E ⊆ Q \ I := filter_subset _ _
    unfold D
    rw [card_sdiff_add_card_eq_card e,card_sdiff_add_card_eq_card iq]
    exact count1122 V A
  have dq : D ⊆ Q := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have sub : D ⊆ A := dq.trans (filter_subset _ _)
  have two (i) (m : i ∈ D) := (mem_filter.mp (dq m)).2
  have ord (i) (m : i ∈ D) : rank1093 (V i)=3 := by
    by_contra h
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have touch (i) (m : i ∈ D) : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d :=
    Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_filter.mpr ⟨sub m,two i m,g⟩)
  have pick (i : Fin n) : ∃ e, i ∈ D → line36 e (V i) := by
    by_cases h : i ∈ D
    · obtain ⟨y,e,g,_⟩ := pair1092 _ (two i h)
      exact ⟨e,fun _ => ⟨y,g⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e gaps using pick
  have net := networkOf1114 V budget A t stage w ok x d line no D sub two ord touch e gaps L eq
  obtain ⟨Z,zd,h,loc,pop,b⟩ := popular1121 net (4*L+14)
  have cap := room1122 V A stage.1 w Z (zd.trans dq) h
  have total : Q.card+r=p := count1122 V A
  let U := ∑ i, extra953 (V i).card
  let F := reserve1119 A (fun i => shift (V i) (w i)) Z h
  change F.card+Z.card ≤ B+2*Q.card at cap
  have sq : E ⊆ Q := fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have dis : Disjoint E D := disjoint_right.mpr fun _ m => (mem_sdiff.mp m).2
  have mass : (used981 V A w).card ≤ B+2*Q.card := by
    have q := room1122 V A stage.1 w ∅ (empty_subset _) h
    simpa [used981,reserve1119,B,Q] using q
  have data := dataOf1147 V budget A t stage w ok x d line ex ordinary no L U eq rfl
  change 3*p < 25*E.card at high
  have ep : E.Nonempty := card_pos.mp (by omega)
  apply no
  refine finish1173 (E:=E) (D:=D) (W:=Fᶜ) (L:=L) (U:=U) (I:=I.card) (N:=p) (r:=r) (u:=D.card-Z.card)
    ⟨even,stage,ok,ordinary,eq,data,?_,dq,sq,ord,pos,by omega,part,?_,?_,?_⟩ ep
  · intro _
    refine prepare1167 V A t w ok stage.2.2.1 d ⟨x,line⟩ D sub e gaps L net Z zd h loc pop E sq dis ?_
    intro i m
    exact Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_filter.mp m).1).2
      (mem_filter.mpr ⟨(mem_filter.mp (sq m)).1,(mem_filter.mp (sq m)).2,g⟩)
  · rw [card_compl,Fintype.card_fin];unfold U;omega
  · have := card_le_card zd
    rw [card_compl,Fintype.card_fin];unfold U;omega
  intro a
  exact limit1173 _ _ _ _ (by omega : 0 < D.card) a b
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem horizontal1174 : horizontal955 n := finish1140 mixed1173
end Gap

open OMA.S_mo_271115 Gap Finset
theorem OMA.solution : OMA.R_mo_271115_R2.H2 := by
  intro n _ _ inst R _ size bounds
  let A := univ.filter fun i => 2 ≤ (R i).card
  have full : A ∪ (univ \ A) = univ := by ext; simp
  have p := extend_small R A (univ \ A) (by
    intro i hi
    have hh := (mem_sdiff.mp hi).2
    simp only [A,mem_filter,mem_univ,true_and,not_le] at hh
    exact Nat.le_of_lt_succ hh) (by rw [full,size,Fintype.card_fin])
    (horizontal1174 R size bounds)
  rw [full] at p
  exact p
