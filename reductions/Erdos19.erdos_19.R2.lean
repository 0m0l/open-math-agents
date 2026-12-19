import FormalConjectures.ErdosProblems.«19»
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Erdős 19 and the number of shared vertices

For the completed dual linear space let k count the blocks of size at least
three. The reduction uses the support and interval arguments of the accepted
Erdos19.erdos_19.R1 and the completion proof of R1.H1.R1. The small-outside
extension is reproduced from the accepted R1.H1.R1.H1.R1.H2.R1. The
matching-completion theorem is reproduced from the accepted
R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1 (OptMCVC). The new argument restricts
outside blocks to the complement and the points needed to preserve conflicts,
and applies induction on the number of points.
-/



section

open Erdos19 Finset
namespace E19Transfer

theorem support_transfer {V : Type*} {n : ℕ} (C : EFLConfig V n) (e : Fin n ≃ Fin n) :
    ∃ (S : V → Finset (Fin n)) (H : Finset (Finset (Fin n))),
      (∀ v i, e i ∈ S v ↔ v ∈ C.A i) ∧
      (∀ u v, u ≠ v → (S u ∩ S v).card ≤ 1) ∧
      (∀ A, A ∈ H ↔ ∃ v, S v = A ∧ 2 ≤ A.card) ∧
      (∀ A ∈ H, 2 ≤ A.card) ∧
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) ∧
      ((∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
        C.graph.chromaticNumber = n) := by
  classical
  let S (v : V) := ((univ : Finset (Fin n)).filter (fun i => v ∈ C.A i)).map e.toEmbedding
  let U := (univ : Finset (Fin n)).biUnion C.A
  let H := (U.image S).filter (fun A => 2 ≤ A.card)
  have mem (v : V) (i : Fin n) : e i ∈ S v ↔ v ∈ C.A i := by simp [S]
  have inv (v : V) (i : Fin n) : i ∈ S v ↔ v ∈ C.A (e.symm i) := by
    simpa only [e.apply_symm_apply] using mem v (e.symm i)
  have small (u v : V) (hne : u ≠ v) : (S u ∩ S v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    have h := C.inter_le (e.symm i) (e.symm j) (fun eq => hn (e.symm.injective eq))
    have hu : u ∈ C.A (e.symm i) ∩ C.A (e.symm j) :=
      mem_inter.mpr ⟨(inv u i).mp (mem_inter.mp hi).1,(inv u j).mp (mem_inter.mp hj).1⟩
    have hv : v ∈ C.A (e.symm i) ∩ C.A (e.symm j) :=
      mem_inter.mpr ⟨(inv v i).mp (mem_inter.mp hi).2,(inv v j).mp (mem_inter.mp hj).2⟩
    exact hne (card_le_one.mp h u hu v hv)
  have allU (v : V) : v ∈ U := by
    obtain ⟨i,hi⟩ := C.cover v
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have memH (A) : A ∈ H ↔ ∃ v, S v = A ∧ 2 ≤ A.card := by
    constructor
    · intro h
      obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp h).1
      exact ⟨v,hv,(mem_filter.mp h).2⟩
    · rintro ⟨v,rfl,hv⟩
      exact mem_filter.mpr ⟨mem_image_of_mem S (allU v),hv⟩
  have sz (A) (h : A ∈ H) : 2 ≤ A.card := (mem_filter.mp h).2
  have linear (A) (hA : A ∈ H) (B) (hB : B ∈ H) (hne : A ≠ B) : (A ∩ B).card ≤ 1 := by
    obtain ⟨u,rfl,_⟩ := (memH A).mp hA
    obtain ⟨v,rfl,_⟩ := (memH B).mp hB
    exact small u v (fun eq => hne (congrArg S eq))
  have shared (v : V) (h : C.IsShared v) : S v ∈ H := by
    obtain ⟨i,j,hn,hi,hj⟩ := h
    apply (memH _).mpr
    exact ⟨v,rfl,one_lt_card.mpr ⟨e i,(mem v i).mpr hi,e j,(mem v j).mpr hj,
      fun eq => hn (e.injective eq)⟩⟩
  refine ⟨S,H,mem,small,memH,sz,linear,?_⟩
  rintro ⟨c,hc⟩
  let col (v : V) := if h : S v ∈ H then c ⟨S v,h⟩ else e (C.cover v).choose
  refine le_antisymm (C.colorable_of_sharedColoring col ?_).chromaticNumber_le C.le_chromaticNumber
  intro i u v hu hv su sv heq
  by_contra hne
  have huH := shared u su
  have hvH := shared v sv
  have unequal : S u ≠ S v := by
    intro eq
    have bound := small u v hne
    rw [← eq,inter_self] at bound
    have := sz _ huH
    omega
  have diff := hc ⟨S u,huH⟩ ⟨S v,hvH⟩ (fun eq => unequal (congrArg Subtype.val eq))
    ⟨e i,mem_inter.mpr ⟨(mem u i).mpr hu,(mem v i).mpr hv⟩⟩
  exact diff (by simpa only [col,dif_pos huH,dif_pos hvH] using heq)

theorem pullback_support_coloring {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hc : let K := H.image (Finset.map e.toEmbedding)
      ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let K := H.image (Finset.map e.toEmbedding)
  obtain ⟨c,proper⟩ := hc
  let f (A : H) : K := ⟨A.val.map e.toEmbedding,mem_image_of_mem _ A.property⟩
  refine ⟨fun A => c (f A),?_⟩
  intro A B hne hi
  apply proper (f A) (f B)
  · intro eq
    exact hne (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val eq)))
  · obtain ⟨x,hx⟩ := hi
    exact ⟨e x,mem_inter.mpr ⟨mem_map_of_mem _ (mem_inter.mp hx).1,
      mem_map_of_mem _ (mem_inter.mp hx).2⟩⟩

theorem relabel_support_bounds {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (sz : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    let K := H.image (Finset.map e.toEmbedding)
    (∀ A ∈ K, 2 ≤ A.card) ∧ (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) := by
  constructor
  · intro A hA
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    simpa only [card_map] using sz U hu
  · intro A hA B hB hne
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hB
    rw [← Finset.map_inter,card_map]
    exact linear U hu W hw (fun eq => hne (congrArg (Finset.map e.toEmbedding) eq))

end E19Transfer

end

section

open Finset

namespace EFLInterval

private theorem reflect_support {n : ℕ} {s : Finset (Fin n)} {l r i : Fin n}
    (hlr : l < r) (shape : s = {l,r} ∨ s = Finset.Icc l r) (hi : i ∈ s) :
    ∃ j ∈ s, j+i = l+r ∧ (j=i → ∃ z ∈ s, z.val = i.val+1) := by
  rcases shape with rfl | rfl
  · rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact ⟨r, by simp, add_comm _ _, fun h => (hlr.ne' h).elim⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨l, by simp, rfl, fun h => (hlr.ne h).elim⟩
  · obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp hi
    change l.val ≤ i.val at hil
    change i.val ≤ r.val at hir
    change l.val < r.val at hlr
    have hr := r.isLt
    let j : Fin n := ⟨l.val+r.val-i.val, by omega⟩
    have hjl : l ≤ j := by change l.val ≤ l.val+r.val-i.val; omega
    have hjr : j ≤ r := by change l.val+r.val-i.val ≤ r.val; omega
    have hsum : j.val+i.val = l.val+r.val := by dsimp [j]; omega
    refine ⟨j, Finset.mem_Icc.mpr ⟨hjl,hjr⟩, Fin.ext ?_, ?_⟩
    · simp only [Fin.val_add, hsum]
    · intro h
      have hfix := congrArg Fin.val h
      have hright : i.val+1 ≤ r.val := by omega
      let z : Fin n := ⟨i.val+1, by omega⟩
      exact ⟨z, Finset.mem_Icc.mpr ⟨show l.val ≤ i.val+1 by omega, hright⟩, rfl⟩

/-- Two intersecting blocks with at least two members and at most one shared member
have distinct endpoint sums modulo n, if each block is a pair or a full interval. -/
private theorem endpoint_sums_ne {n : ℕ} (hn : 0 < n)
    {A B : Finset (Fin n)} {l r u v i : Fin n}
    (hlr : l < r) (huv : u < v)
    (hA : A = {l,r} ∨ A = Finset.Icc l r) (hB : B = {u,v} ∨ B = Finset.Icc u v)
    (hiA : i ∈ A) (hiB : i ∈ B) (hlin : (A ∩ B).card ≤ 1) :
    l+r ≠ u+v := by
  let _ : NeZero n := ⟨hn.ne'⟩
  intro hcol
  obtain ⟨a,ha,hsa,hfa⟩ := reflect_support hlr hA hiA
  obtain ⟨b,hb,hsb,hfb⟩ := reflect_support huv hB hiB
  have heq : a=b := add_right_cancel ((hsa.trans hcol).trans hsb.symm)
  subst b
  have unique (x : Fin n) (hx : x ∈ A) (hy : x ∈ B) : x=i :=
    Finset.card_le_one.mp hlin _ (Finset.mem_inter.mpr ⟨hx,hy⟩) _ (Finset.mem_inter.mpr ⟨hiA,hiB⟩)
  have he := unique a ha hb
  obtain ⟨x,hx,hx'⟩ := hfa he
  obtain ⟨y,hy,hy'⟩ := hfb he
  have he' : x=y := Fin.ext (hx'.trans hy'.symm)
  subst y
  have hxi := congrArg Fin.val (unique x hx hy)
  omega

/-- Color every shared support by the sum modulo n of its two endpoints. -/
theorem color_shared {V : Type*} {n : ℕ} (hn : 0 < n) (S : V → Finset (Fin n))
    (linear : ∀ a b : V, a ≠ b → (S a ∩ S b).card ≤ 1)
    (interval : ∀ v : V, 3 ≤ (S v).card → ∃ l r : Fin n, S v = Finset.Icc l r) :
    ∃ c : V → Fin n,
      (∀ v (h : (S v).Nonempty), c v = (S v).min' h + (S v).max' h) ∧
      ∀ a b : V, a ≠ b → 2 ≤ (S a).card → 2 ≤ (S b).card →
        (S a ∩ S b).Nonempty → c a ≠ c b := by
  classical
  let c (v : V) := if h : (S v).Nonempty then (S v).min' h + (S v).max' h else ⟨0,hn⟩
  have color (v : V) (h : (S v).Nonempty) : c v = (S v).min' h + (S v).max' h := by simp [c,h]
  refine ⟨c, color, ?_⟩
  have structure_of (v : V) (h₂ : 2 ≤ (S v).card) (hne : (S v).Nonempty) :
      let l := (S v).min' hne
      let r := (S v).max' hne
      l < r ∧ (S v = {l,r} ∨ S v = Finset.Icc l r) := by
    let l := (S v).min' hne
    let r := (S v).max' hne
    change l < r ∧ (S v = {l,r} ∨ S v = Finset.Icc l r)
    have hl : l ∈ S v := (S v).min'_mem hne
    have hr : r ∈ S v := (S v).max'_mem hne
    have range_of (x : Fin n) (hx : x ∈ S v) : l ≤ x ∧ x ≤ r :=
      ⟨(S v).min'_le x hx, (S v).le_max' x hx⟩
    have hlt : l < r := by
      by_contra! h
      have hsmall : (S v).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
        le_antisymm ((range_of x hx).2.trans (h.trans (range_of y hy).1))
          ((range_of y hy).2.trans (h.trans (range_of x hx).1))
      omega
    refine ⟨hlt, ?_⟩
    by_cases h : (S v).card = 2
    · left
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hl (Finset.singleton_subset_iff.mpr hr)
      · rw [Finset.card_pair hlt.ne, h]
    · right
      obtain ⟨a,b,hs⟩ := interval v (by omega)
      have hleft := Finset.mem_Icc.mp (hs ▸ hl)
      have hright := Finset.mem_Icc.mp (hs ▸ hr)
      ext x
      constructor
      · intro hx
        exact Finset.mem_Icc.mpr (range_of x hx)
      · intro hx
        rw [hs]
        exact Finset.mem_Icc.mpr ⟨hleft.1.trans (Finset.mem_Icc.mp hx).1,
          (Finset.mem_Icc.mp hx).2.trans hright.2⟩
  intro a b hab ha hb hi
  obtain ⟨i,hi⟩ := hi
  obtain ⟨hiA,hiB⟩ := Finset.mem_inter.mp hi
  have ha' : (S a).Nonempty := ⟨i,hiA⟩
  have hb' : (S b).Nonempty := ⟨i,hiB⟩
  obtain ⟨al,ashape⟩ := structure_of a ha ha'
  obtain ⟨bl,bshape⟩ := structure_of b hb hb'
  rw [color a ha', color b hb']
  exact endpoint_sums_ne hn al bl ashape bshape hiA hiB (linear a b hab)

/-- The finite-family form of the coloring. -/
theorem color_family {n : ℕ} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (lower : ∀ A ∈ H, 2 ≤ A.card)
    (interval : ∀ A ∈ H, 3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨c, _, hc⟩ := color_shared hn (fun A : H => A.val)
    (fun A B h => linear _ A.property _ B.property (fun he => h (Subtype.ext he)))
    (fun A => interval _ A.property)
  exact ⟨c, fun A B h => hc A B h (lower _ A.property) (lower _ B.property)⟩

end EFLInterval

end

section

open Finset

namespace EFLInterval

private theorem interval_of_convex {n : ℕ} (U : Finset (Fin n)) (hne : U.Nonempty)
    (convex : ∀ a ∈ U, ∀ b ∈ U, ∀ x, a ≤ x → x ≤ b → x ∈ U) :
    ∃ l r : Fin n, U = Finset.Icc l r := by
  refine ⟨U.min' hne, U.max' hne, ?_⟩
  ext x
  constructor
  · exact fun hx => Finset.mem_Icc.mpr ⟨U.min'_le x hx, U.le_max' x hx⟩
  · exact fun hx => convex _ (U.min'_mem hne) _ (U.max'_mem hne) x
      (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2

/-- Sort by membership class (A only, both, B only, neither), preserving index order
inside each class. Each designated nonempty set then occupies one interval. -/
theorem relabel_two_sets {n : ℕ} (A B : Finset (Fin n)) :
    ∃ e : Fin n ≃ Fin n, ∀ U : Finset (Fin n), U = A ∨ U = B → U.Nonempty →
      ∃ l r : Fin n, U.map e.toEmbedding = Finset.Icc l r := by
  classical
  let tag (x : Fin n) : ℕ := if x ∈ A then (if x ∈ B then 1 else 0) else (if x ∈ B then 2 else 3)
  let key (x : Fin n) := tag x * n + x.val
  have residue (x : Fin n) : key x % n = x.val := by
    simp [key, Nat.mod_eq_of_lt x.isLt]
  have inj : Function.Injective key := by
    intro x y h
    exact Fin.ext ((residue x).symm.trans ((congrArg (· % n) h).trans (residue y)))
  let emb : Fin n ↪ ℕ := ⟨key, inj⟩
  let T := (Finset.univ : Finset (Fin n)).map emb
  let t (x : Fin n) : T := ⟨key x, Finset.mem_map_of_mem emb (Finset.mem_univ x)⟩
  have bij : Function.Bijective t := by
    constructor
    · intro x y h
      exact inj (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp y.property
      exact ⟨x, Subtype.ext hx⟩
  have cardT : T.card = n := by simp [T]
  let iso := T.orderIsoOfFin cardT
  let e := (Equiv.ofBijective t bij).trans iso.symm.toEquiv
  have back (x : Fin n) : iso (e x) = t x := iso.apply_symm_apply _
  have ordered (x y : Fin n) (h : e x ≤ e y) : tag x ≤ tag y := by
    have hkey := iso.monotone h
    rw [back,back] at hkey
    change tag x * n + x.val ≤ tag y * n + y.val at hkey
    by_contra! hbad
    have hh := Nat.mul_le_mul_right n (show tag y+1 ≤ tag x by omega)
    rw [Nat.add_mul, one_mul] at hh
    have := y.isLt
    omega
  have memA (x : Fin n) : x ∈ A ↔ tag x ≤ 1 := by
    dsimp [tag]
    split_ifs <;> simp_all
  have memB (x : Fin n) : x ∈ B ↔ 1 ≤ tag x ∧ tag x ≤ 2 := by
    dsimp [tag]
    split_ifs <;> simp_all
  refine ⟨e, ?_⟩
  intro U hU hne
  apply interval_of_convex _ hne.map
  intro a ha b hb x hl hr
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
  have h₁ := ordered u (e.symm x) (by simpa using hl)
  have h₂ := ordered (e.symm x) v (by simpa using hr)
  refine Finset.mem_map.mpr ⟨e.symm x, ?_, by simp⟩
  rcases hU with rfl | rfl
  · exact (memA _).mpr (h₂.trans ((memA _).mp hv))
  · exact (memB _).mpr ⟨((memB _).mp hu).1.trans h₁, h₂.trans ((memB _).mp hv).2⟩

/-- At most two large supports imply that a single permutation intervalizes all large supports. -/
theorem relabel_at_most_two {n : ℕ} (H : Finset (Finset (Fin n)))
    (two : (H.filter fun A => 3 ≤ A.card).card ≤ 2) :
    ∃ e : Fin n ≃ Fin n, let K := H.image (Finset.map e.toEmbedding)
      ∀ A ∈ K, 3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have cover : ∃ A B : Finset (Fin n), ∀ U ∈ F, U = A ∨ U = B := by
    by_cases h : F.card = 2
    · obtain ⟨A,B,_,hF⟩ := Finset.card_eq_two.mp h
      exact ⟨A,B,fun U hU => by simpa [hF] using hU⟩
    · by_cases hne : F.Nonempty
      · obtain ⟨A,hA⟩ := hne
        have small : F.card ≤ 1 := by change F.card ≤ 2 at two; omega
        exact ⟨A,A,fun U hU => Or.inl (Finset.card_le_one.mp small U hU A hA)⟩
      · exact ⟨∅,∅,fun U hU => (hne ⟨U,hU⟩).elim⟩
  obtain ⟨A,B,hcov⟩ := cover
  obtain ⟨e,he⟩ := relabel_two_sets A B
  refine ⟨e, ?_⟩
  dsimp only
  intro S hS hs
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hS
  rw [Finset.card_map] at hs
  exact he U (hcov U (Finset.mem_filter.mpr ⟨hU,hs⟩))
    (Finset.card_pos.mp (by omega))

end EFLInterval

end

namespace E19Completion
open scoped Classical

private theorem intersection_le_one {n : ℕ} {a b : Finset (Fin n)}
    (ha : a.card = 2) (h : ¬ a ⊆ b) : (a ∩ b).card ≤ 1 := by
  by_contra! hv
  have hle : a.card ≤ (a ∩ b).card := by omega
  have heq : a ∩ b = a := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
  exact h (heq ▸ Finset.inter_subset_right)

/-- Preserve the original blocks and cover each unused pair with a two-point block. -/
theorem complete_family {n : ℕ} (K : Finset (Finset (Fin n)))
    (size : ∀ a ∈ K, 2 ≤ a.card)
    (linear : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ L : Finset (Finset (Fin n)), K ⊆ L ∧ (∀ a ∈ L, 2 ≤ a.card) ∧
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) ∧
      (∀ a ∈ L, 3 ≤ a.card → a ∈ K) := by
  let extra := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun p => ∀ e ∈ K, ¬ p ⊆ e)
  let L := K ∪ extra
  have classify : ∀ a ∈ L, a ∈ K ∨ (a.card = 2 ∧ ∀ e ∈ K, ¬ a ⊆ e) := by
    intro a ha
    rcases Finset.mem_union.mp ha with old | fresh
    · exact Or.inl old
    · obtain ⟨pairSize, uncovered⟩ := Finset.mem_filter.mp fresh
      exact Or.inr ⟨(Finset.mem_powersetCard.mp pairSize).2, uncovered⟩
  refine ⟨L, fun _ he => Finset.mem_union_left _ he, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases classify a ha with old | ⟨pairSize, _⟩
    · exact size a old
    · simp [pairSize]
  · intro a ha b hb hab
    rcases classify a ha with oldA | ⟨sizeA, uncoveredA⟩
    · rcases classify b hb with oldB | ⟨sizeB, uncoveredB⟩
      · exact linear a oldA b oldB hab
      · rw [Finset.inter_comm]
        exact intersection_le_one sizeB (uncoveredB a oldA)
    · rcases classify b hb with oldB | ⟨sizeB, _⟩
      · exact intersection_le_one sizeA (uncoveredA b oldB)
      · apply intersection_le_one sizeA
        intro sub
        exact hab (Finset.eq_of_subset_of_card_le sub (by rw [sizeA, sizeB]))
  · intro i j hij
    by_cases covered : ∃ e ∈ K, i ∈ e ∧ j ∈ e
    · obtain ⟨e, he, hi, hj⟩ := covered
      exact ⟨e, Finset.mem_union_left _ he, hi, hj⟩
    · refine ⟨{i, j}, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩),
        by simp, by simp⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
      · intro e he sub
        exact covered ⟨e, he, sub (by simp), sub (by simp)⟩
  · intro a ha large
    rcases classify a ha with old | ⟨pairSize, _⟩
    · exact old
    · omega


end E19Completion

section

open Finset
open scoped Classical

namespace E19NearBlock

/- ## Section 1: König's bipartite edge-coloring theorem -/

lemma exists_walk_of_reflTransGen {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

lemma swapCol_inj {D : ℕ} (γ₁ γ₂ : Fin D) :
    Function.Injective (fun γ : Fin D => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ) := by
  intro x y hxy
  by_cases hx1 : x = γ₁ <;> by_cases hx2 : x = γ₂ <;>
    by_cases hy1 : y = γ₁ <;> by_cases hy2 : y = γ₂ <;> simp_all

lemma ite_swapCol_eq {D : ℕ} (γ₁ γ₂ x : Fin D) :
    (if x = γ₁ ∨ x = γ₂ then (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) else x) =
    (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) := by
  by_cases h1 : x = γ₁ <;> by_cases h2 : x = γ₂ <;> simp [h1, h2]

/-- König's edge-coloring theorem for finite bipartite graphs: if every vertex on each side has
degree at most `D`, then the edge set `E ⊆ α × β` admits a proper `D`-edge-coloring. -/
theorem bipartite_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (E : Finset (α × β)) (D : ℕ)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D) :
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim⟩
  | @insert ab E' hab ih =>
    rcases ab with ⟨a, b⟩
    have hL' : ∀ x : α, (E'.filter (fun e => e.1 = x)).card ≤ D := fun x =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hL x)
    have hR' : ∀ y : β, (E'.filter (fun e => e.2 = y)).card ≤ D := fun y =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hR y)
    obtain ⟨c', hcL', hcR'⟩ := ih hL' hR'
    let cfn : α × β → Option (Fin D) := fun e => if h : e ∈ E' then some (c' ⟨e, h⟩) else none
    have hcfn_L : ∀ x y₁ y₂ γ, cfn (x, y₁) = some γ → cfn (x, y₂) = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x, y₁), m₁⟩ = c' ⟨(x, y₂), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcL' ⟨(x, y₁), m₁⟩ ⟨(x, y₂), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.2) h)) rfl heq
    have hcfn_R : ∀ x₁ x₂ y γ, cfn (x₁, y) = some γ → cfn (x₂, y) = some γ → x₁ = x₂ := by
      intro x₁ x₂ y γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x₁, y), m₁⟩ = c' ⟨(x₂, y), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcR' ⟨(x₁, y), m₁⟩ ⟨(x₂, y), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.1) h)) rfl heq
    have hlt_a : (E'.filter (fun e => e.1 = a)).card < D := by
      have h1 := hL a
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    have hlt_b : (E'.filter (fun e => e.2 = b)).card < D := by
      have h1 := hR b
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    -- Find a free color γ₁ at a
    have hex_γ₁ : ∃ γ₁ : Fin D, ∀ y : β, cfn (a, y) ≠ some γ₁ := by
      let usedA : Finset (Fin D) := (E'.filter (fun e => e.1 = a)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedA.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_a
      obtain ⟨γ₁, _, hγ₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₁, fun y hy => hγ₁ ?_⟩
      dsimp only [cfn] at hy
      split_ifs at hy with hm
      rw [Finset.mem_image]
      refine ⟨⟨(a, y), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hy⟩
    -- Find a free color γ₂ at b
    have hex_γ₂ : ∃ γ₂ : Fin D, ∀ x : α, cfn (x, b) ≠ some γ₂ := by
      let usedB : Finset (Fin D) := (E'.filter (fun e => e.2 = b)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedB.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_b
      obtain ⟨γ₂, _, hγ₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₂, fun x hx => hγ₂ ?_⟩
      dsimp only [cfn] at hx
      split_ifs at hx with hm
      rw [Finset.mem_image]
      refine ⟨⟨(x, b), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hx⟩
    obtain ⟨γ₁, hγ₁⟩ := hex_γ₁
    obtain ⟨γ₂, hγ₂⟩ := hex_γ₂
    -- Swap γ₁ and γ₂ on the (γ₁, γ₂)-component of Sum.inr b
    let Hstep : (α ⊕ β) → (α ⊕ β) → Prop := fun u v =>
      match u, v with
      | Sum.inl x, Sum.inr y => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | Sum.inr y, Sum.inl x => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | _, _ => False
    have hHsymm : ∀ u v, Hstep u v → Hstep v u := by
      rintro (x | y) (x' | y') h <;> exact h
    let Reach : α ⊕ β → Prop := Relation.ReflTransGen Hstep (Sum.inr b)
    have hnot_reach_a : γ₁ ≠ γ₂ → ¬ Reach (Sum.inl a) := by
      intro hne hreach
      have hex : ∃ k : ℕ, ∃ p : ℕ → α ⊕ β, p 0 = Sum.inr b ∧ p k = Sum.inl a ∧
          ∀ i < k, Hstep (p i) (p (i + 1)) := exists_walk_of_reflTransGen hreach
      let k := Nat.find hex
      obtain ⟨p, hp0, hpk, hp⟩ := Nat.find_spec hex
      have hnoback : ∀ i, i + 2 ≤ k → p (i + 2) ≠ p i := by
        intro i hi heq
        have hlt : k - 2 < k := by omega
        apply Nat.find_min hex hlt
        refine ⟨fun j => if j ≤ i then p j else p (j + 2), ?_, ?_, ?_⟩
        · simp [hp0]
        · dsimp only
          split_ifs with hji
          · have hki : k - 2 = i := by omega
            have hk2 : i + 2 = k := by omega
            rw [hki, ← heq, hk2, hpk]
          · have : k - 2 + 2 = k := by omega
            rw [this, hpk]
        · intro j hj
          by_cases h1 : j < i
          · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
          · by_cases h2 : j = i
            · subst h2
              have hle1 : ¬ j + 1 ≤ j := by omega
              simp only [le_refl, ↓reduceIte, hle1]
              rw [← heq]
              exact hp (j + 2) (by omega)
            · have hle0 : ¬ j ≤ i := by omega
              have hle1 : ¬ j + 1 ≤ i := by omega
              simp only [hle0, hle1, ↓reduceIte]
              have : j + 1 + 2 = (j + 2) + 1 := by omega
              rw [this]
              exact hp (j + 2) (by omega)
      -- Alternating parity and color invariant along the minimal walk p
      have hinv : ∀ i ≤ k,
          (i % 2 = 0 → (∃ y, p i = Sum.inr y) ∧
            ∀ (hi : 0 < i), ∃ x y, p (i - 1) = Sum.inl x ∧ p i = Sum.inr y ∧ cfn (x, y) = some γ₂) ∧
          (i % 2 = 1 → (∃ x, p i = Sum.inl x) ∧
            ∃ x y, p (i - 1) = Sum.inr y ∧ p i = Sum.inl x ∧ cfn (x, y) = some γ₁) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨fun _ => ⟨⟨b, hp0⟩, fun h0 => (Nat.lt_irrefl 0 h0).elim⟩, fun h1 => by omega⟩
        | succ i ihi =>
          intro hik
          obtain ⟨heven, hodd⟩ := ihi (by omega)
          have hstep := hp i (by omega)
          constructor
          · intro hmod
            have hodd_i : i % 2 = 1 := by omega
            obtain ⟨⟨x, hpx⟩, x₀, y₀, hpim, hpx₀, hcol_in⟩ := hodd hodd_i
            have hx_eq : x₀ = x := Sum.inl.inj (hpx₀.symm.trans hpx)
            subst x₀
            rw [hpx] at hstep
            cases hpi1 : p (i + 1) with
            | inl x' => rw [hpi1] at hstep; exact hstep.elim
            | inr y =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₂ := by
                rcases hstep with h1 | h2
                · exfalso
                  have hy_eq : y = y₀ := hcfn_L x y y₀ γ₁ h1 hcol_in
                  have hback : p (i - 1 + 2) = p (i - 1) := by
                    have : i - 1 + 2 = i + 1 := by omega
                    rw [this, hpi1, hpim, hy_eq]
                  exact hnoback (i - 1) (by omega) hback
                · exact h2
              exact ⟨⟨y, rfl⟩, fun _ => ⟨x, y, by simpa using hpx, rfl, hcol_out⟩⟩
          · intro hmod
            have heven_i : i % 2 = 0 := by omega
            obtain ⟨⟨y, hpy⟩, hprev⟩ := heven heven_i
            rw [hpy] at hstep
            cases hpi1 : p (i + 1) with
            | inr y' => rw [hpi1] at hstep; exact hstep.elim
            | inl x =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₁ := by
                rcases hstep with h1 | h2
                · exact h1
                · exfalso
                  rcases i with _ | i'
                  · have hyb : y = b := Sum.inr.inj (hpy.symm.trans hp0)
                    subst hyb
                    exact hγ₂ x h2
                  · obtain ⟨x₀, y₀, hpim, hpy₀, hcol_in⟩ := hprev (Nat.succ_pos i')
                    have hy_eq : y₀ = y := Sum.inr.inj (hpy₀.symm.trans hpy)
                    subst y₀
                    have hx_eq : x = x₀ := hcfn_R x x₀ y γ₂ h2 hcol_in
                    have hpim' : p i' = Sum.inl x₀ := by simpa using hpim
                    have hback : p (i' + 2) = p i' := by
                      have : i' + 2 = i' + 1 + 1 := by omega
                      rw [this, hpi1, hpim', hx_eq]
                    exact hnoback i' (by omega) hback
              exact ⟨⟨x, rfl⟩, x, y, by simpa using hpy, rfl, hcol_out⟩
      obtain ⟨heven_k, hodd_k⟩ := hinv k le_rfl
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · obtain ⟨⟨y, hpy⟩, _⟩ := heven_k hk0
        have := hpk.symm.trans hpy; cases this
      · obtain ⟨_, x, y, _, hpx, hcol⟩ := hodd_k hk1
        have hxa : x = a := Sum.inl.inj (hpx.symm.trans hpk)
        subst hxa
        exact hγ₁ y hcol
    -- Define the swapped coloring on E' (when γ₁ = γ₂, swap is identity!)
    let swapCol : Fin D → Fin D := fun γ => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ
    have hswap_inj : Function.Injective swapCol := swapCol_inj γ₁ γ₂
    let c'' : E' → Fin D := fun e =>
      if Reach (Sum.inl e.1.1) ∧ (c' e = γ₁ ∨ c' e = γ₂) then swapCol (c' e) else c' e
    have hreach_edge : ∀ e : E', (c' e = γ₁ ∨ c' e = γ₂) →
        (Reach (Sum.inl e.1.1) ↔ Reach (Sum.inr e.1.2)) := by
      intro e hcol
      have hcfn_e : cfn e.1 = some γ₁ ∨ cfn e.1 = some γ₂ := by
        dsimp only [cfn]; rw [dif_pos e.2]; rcases hcol with h | h <;> simp [h]
      have hst : Hstep (Sum.inl e.1.1) (Sum.inr e.1.2) := hcfn_e
      exact ⟨fun h => h.tail hst, fun h => h.tail (hHsymm (Sum.inl e.1.1) (Sum.inr e.1.2) hst)⟩
    have hc''_L : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcL' e₁ e₂ hne heq
      dsimp only [c''] at hcol
      rw [← heq] at hcol
      by_cases hr : Reach (Sum.inl e₁.1.1)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hc''_R : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcR' e₁ e₂ hne heq
      have hr1 : c'' e₁ = if Reach (Sum.inr e₁.1.2) ∧ (c' e₁ = γ₁ ∨ c' e₁ = γ₂) then swapCol (c' e₁) else c' e₁ := by
        dsimp only [c'']
        by_cases h1 : c' e₁ = γ₁ ∨ c' e₁ = γ₂
        · simp [h1, hreach_edge e₁ h1]
        · simp [h1]
      have hr2 : c'' e₂ = if Reach (Sum.inr e₂.1.2) ∧ (c' e₂ = γ₁ ∨ c' e₂ = γ₂) then swapCol (c' e₂) else c' e₂ := by
        dsimp only [c'']
        by_cases h2 : c' e₂ = γ₁ ∨ c' e₂ = γ₂
        · simp [h2, hreach_edge e₂ h2]
        · simp [h2]
      rw [hr1, hr2, ← heq] at hcol
      by_cases hr : Reach (Sum.inr e₁.1.2)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hfree_a : ∀ e : E', e.1.1 = a → c'' e ≠ γ₁ := by
      intro e hea hcol
      dsimp only [c''] at hcol
      by_cases hne : γ₁ = γ₂
      · subst hne
        have hce : c' e = γ₁ := by
          split_ifs at hcol with h
          · exact h.2.elim id id
          · exact hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hce]
        exact hγ₁ e.1.2 this
      · have hnr : ¬ Reach (Sum.inl e.1.1) := by rw [hea]; exact hnot_reach_a hne
        simp only [hnr, false_and, ↓reduceIte] at hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hcol]
        exact hγ₁ e.1.2 this
    have hfree_b : ∀ e : E', e.1.2 = b → c'' e ≠ γ₁ := by
      intro e heb hcol
      have hrb : Reach (Sum.inr e.1.2) := by rw [heb]
      have hne2 : c' e ≠ γ₂ := by
        intro h2
        have : cfn (e.1.1, b) = some γ₂ := by
          dsimp only [cfn]; rw [← heb, dif_pos e.2, h2]
        exact hγ₂ e.1.1 this
      dsimp only [c''] at hcol
      by_cases h1 : c' e = γ₁
      · have hra : Reach (Sum.inl e.1.1) := (hreach_edge e (Or.inl h1)).mpr hrb
        simp only [hra, h1, true_or, and_self, ↓reduceIte, swapCol] at hcol
        exact hne2 (h1.trans hcol.symm)
      · have hnot : ¬ (c' e = γ₁ ∨ c' e = γ₂) := by tauto
        simp only [hnot, and_false, ↓reduceIte] at hcol
        exact h1 hcol
    -- Extend c'' to insert (a, b) E' by assigning γ₁ to (a, b)
    let c : ↑(insert (a, b) E') → Fin D := fun e =>
      if h : e.1 ∈ E' then c'' ⟨e.1, h⟩ else γ₁
    refine ⟨c, ?_, ?_⟩
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_L ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_a ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_a ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_R ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_b ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_b ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))

/- ## Section 2: Greedy graph coloring -/

/- ## Section 4: General small-outside coloring theorem via matching extension + König -/

/-- General small-outside coloring theorem:
Given a complete linear space `(Fin n, L)` with a block `b ∈ L`, let `U = univ \ b` and
`L_U = {a ∈ L \ {b} : 2 ≤ |a ∩ U|}`. If `I₀ ⊆ L_U` is a pairwise-disjoint subfamily disjoint
from `b`, `L_U \ I₀` admits a proper `k`-coloring, and `k + 1 ≤ |b|`, then `L` is `n`-colorable. -/
theorem color_of_small_outside {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hcU : ∃ cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hbk : k + 1 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  obtain ⟨cU, hcU_prop⟩ := hcU
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hkn : k + 1 ≤ n := by omega
  let F : ℕ := b.card + u - 1 - k
  have huF : u ≤ F := by omega
  have h1kF : 1 + k + F = n := by omega
  -- Bipartite 2-line graph G between b and U
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  -- Classification of lines in L \ ({b} ∪ LU) as unique pairs in G
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  -- Degree of x ∈ b in G is at most u ≤ F
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (h1.trans h2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact (hG_mem p).mp (Finset.mem_filter.mp hp).1 |>.2.1)
  -- For each y ∈ U, count lines in LU' hitting y and b (T_y) and lines inside U (S_y)
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    -- Every a ∈ Ty y ∪ Sy y contains a point of U.erase y, pairwise disjointly
    have hex_pt : ∀ a ∈ Ty y ∪ Sy y, ∃ w ∈ U.erase y, w ∈ a := by
      intro a ha
      have haLU' : a ∈ LU' ∧ y ∈ a := by
        rcases Finset.mem_union.mp ha with h | h <;> exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
      have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
      have hy_in : y ∈ a ∩ U := Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩
      have hpos : 0 < ((a ∩ U).erase y).card := by rw [Finset.card_erase_of_mem hy_in]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwy, hw_in⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw_in
      exact ⟨w, Finset.mem_erase.mpr ⟨hwy, hwU⟩, hwa⟩
    let pick : Finset (Fin n) → Fin n := fun a =>
      if h : a ∈ Ty y ∪ Sy y then (hex_pt a h).choose else y
    have hinj : Set.InjOn pick ((Ty y ∪ Sy y : Finset _) : Set _) := by
      intro a₁ h₁ a₂ h₂ heq
      have h₁' : a₁ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₁
      have h₂' : a₂ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₂
      by_contra hne
      dsimp only [pick] at heq
      rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_pt a₁ h₁').choose
      have hw1 := (hex_pt a₁ h₁').choose_spec
      have hw2 := (hex_pt a₂ h₂').choose_spec
      have hwa1 : w ∈ a₁ := hw1.2
      have hwa2 : w ∈ a₂ := heq ▸ hw2.2
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1.1).1
      have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have ha1L : a₁ ∈ L := by
        rcases Finset.mem_union.mp h₁' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp h₂' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have hle1 := hlin a₁ ha1L a₂ ha2L hne
      omega
    calc (Ty y ∪ Sy y).card = ((Ty y ∪ Sy y).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (fun w hw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pick]; rw [dif_pos ha]; exact (hex_pt a ha).choose_spec.1)
      _ = u - 1 := Finset.card_erase_of_mem hyU
  -- Exact count of G-edges at y ∈ U: (G.filter (·.2 = y)).card + (Ty y).card = b.card
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card + (Ty y).card = b.card := by
    intro y hyU
    let badX := b.filter (fun x => (x, y) ∉ G)
    let goodX := b.filter (fun x => (x, y) ∈ G)
    have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
    have hgood_eq : goodX.card = (G.filter (fun p => p.2 = y)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      congr 1; ext ⟨x, y'⟩
      simp only [goodX, Finset.mem_image, Finset.mem_filter, hG_mem]
      constructor
      · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨hx', hyU, hL⟩, rfl⟩
      · rintro ⟨⟨hx', hy', hL⟩, rfl⟩
        exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
    -- Bijection between badX and Ty y
    have hbad_eq : badX.card = (Ty y).card := by
      have hex_line : ∀ x ∈ badX, ∃ a ∈ Ty y, x ∈ a := by
        intro x hx
        have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
        have hnotG : (x, y) ∉ G := (Finset.mem_filter.mp hx).2
        have hxy : x ≠ y := hne_of_bU x hxb y hyU
        obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
        have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
        have heLU : e ∈ LU := by
          by_contra hnotLU
          obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb hnotLU
          have hxx' : x = x' := by
            have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right (hne_of_bU x hxb y' hy'U)
          have hyy' : y = y' := by
            have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
          exact hnotG ((hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩)
        have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx
        dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have hx1a : x₁ ∈ a := ha1.2
        have hx2a : x₂ ∈ a := heq ▸ ha2.2
        have hx1b : x₁ ∈ b := (Finset.mem_filter.mp hx₁).1
        have hx2b : x₂ ∈ b := (Finset.mem_filter.mp hx₂).1
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin a haL b hb hab
        omega
      · intro a ha
        obtain ⟨haLU', hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL : ({x, y} : Finset (Fin n)) ∈ L := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
            have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have hsub : insert x (a ∩ U) ⊆ a := Finset.insert_subset hxa Finset.inter_subset_left
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hx_nU] at this
            omega
          have hne : a ≠ {x, y} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb y hyU)] at ha_card; omega
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ {x, y} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
          have h2le : 2 ≤ (a ∩ {x, y}).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
          have hle1 := hlin a haL {x, y} hpairL hne
          omega
        refine ⟨x, hx_bad, ?_⟩
        dsimp only [toLine]; rw [dif_pos hx_bad]
        set a' := (hex_line x hx_bad).choose
        have ha'1 := (hex_line x hx_bad).choose_spec
        have hya' : y ∈ a' := (Finset.mem_filter.mp ha'1.1).2.1
        have hxa' : x ∈ a' := ha'1.2
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha'1.1).1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
        by_contra hne
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a' ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2le : 2 ≤ (a' ∩ a).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin a' ha'L a haL hne
        omega
    change goodX.card + badX.card = b.card at hpart
    omega
  -- Color classes of cU on LU'
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  have hBcov_le : ∀ c : Fin k, (Bcov c).card ≤ (classC c).card := by
    intro c
    calc (Bcov c).card ≤ ∑ a ∈ classC c, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ classC c, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = (classC c).card := by simp
  have hUcov_ge : ∀ c : Fin k, 2 * (classC c).card ≤ (Ucov c).card := by
    intro c
    have hdisj : ((classC c) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
      intro a₁ h₁ a₂ h₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
      have hc1 : cU A₁ = c := (Finset.mem_filter.mp hA₁).2
      have hc2 : cU A₂ = c := (Finset.mem_filter.mp hA₂).2
      have hdisjA : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne_int
        have hmeet : (A₁.1 ∩ A₂.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h)) hmeet (hc1.trans hc2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisjA (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    rw [Finset.card_biUnion hdisj]
    calc 2 * (classC c).card = ∑ _a ∈ classC c, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ classC c, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  -- Needed matchings for each y ∈ U
  let need : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  -- Inductive extraction of pairwise edge-disjoint matchings M c ⊆ G for c : Fin k
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (need y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩
      intro y _; simp
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneed⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedCnt : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let Need : Finset (Fin n) := (U \ Ucov c₀).filter (fun y => matchedCnt y < need y)
      -- Greedily build a matching M₀ ⊆ G \ prevE covering every y ∈ Need
      have hex_M₀ : ∀ W ⊆ Need, ∃ M₀ : Finset (Fin n × Fin n),
          M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₀, e.1 ∉ Bcov c₀ ∧ e.2 ∈ W) ∧
          (∀ y ∈ W, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
        | @insert y W' hyW' ihW =>
          intro hWsub
          obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, hM₀card⟩ :=
            ihW ((Finset.subset_insert y W').trans hWsub)
          have hyNeed : y ∈ Need := hWsub (Finset.mem_insert_self y W')
          obtain ⟨hyDiff, hyLt⟩ := Finset.mem_filter.mp hyNeed
          obtain ⟨hyU, hy_nUcov⟩ := Finset.mem_sdiff.mp hyDiff
          let badX : Finset (Fin n) := b.filter (fun x => (x, y) ∉ G)
          let usedX : Finset (Fin n) := prevC.biUnion (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst)
          let Forb : Finset (Fin n) := badX ∪ usedX ∪ Bcov c₀ ∪ M₀.image Prod.fst
          have hbad_card : badX.card = (Ty y).card := by
            have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
            have hgood : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
              rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
              congr 1; ext ⟨x, y'⟩
              simp only [Finset.mem_image, Finset.mem_filter, hG_mem]
              constructor
              · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
              · rintro ⟨⟨hx', hy', hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
            have hdeg := hG_deg_y y hyU
            change (b.filter (fun x => (x, y) ∈ G)).card + badX.card = b.card at hpart
            omega
          have hused_card : usedX.card ≤ matchedCnt y := by
            have hsub_u : usedX ⊆ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).biUnion
                (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst) := by
              intro x hx
              obtain ⟨c, hc, hxin⟩ := Finset.mem_biUnion.mp hx
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxin
              obtain ⟨heM, hey⟩ := Finset.mem_filter.mp he
              refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2, ⟨e.1, by rwa [← hey]⟩⟩, hxin⟩
            calc usedX.card
                ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c),
                    (((M c).filter (fun e => e.2 = y)).image Prod.fst).card :=
                  (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
              _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c), 1 := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_)
                  by_contra hne
                  exact (hMmatch c e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne).2
                    ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
              _ = matchedCnt y := by simp [matchedCnt]
          have hW'_le : W'.card + 1 ≤ (U \ Ucov c₀).card := by
            have hsub : insert y W' ⊆ U \ Ucov c₀ := fun z hz => (Finset.mem_filter.mp (hWsub hz)).1
            have := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hyW'] at this
          have hUdiff : (U \ Ucov c₀).card + (Ucov c₀).card = u := by
            exact Finset.card_sdiff_add_card_eq_card (hUcov_sub c₀)
          have hForb_lt : Forb.card < b.card := by
            have h1 : Forb.card ≤ badX.card + usedX.card + (Bcov c₀).card + (M₀.image Prod.fst).card := by
              dsimp only [Forb]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have h2 : (M₀.image Prod.fst).card ≤ W'.card := Finset.card_image_le.trans (le_of_eq hM₀card)
            have h3 := hBcov_le c₀
            have h4 := hUcov_ge c₀
            have hneed_pos : 0 < need y := by omega
            have hneed_eq : need y = k - (Ty y).card - (u - 1) := by dsimp only [need, F]; omega
            omega
          obtain ⟨x, hxb, hxForb⟩ := Finset.exists_mem_notMem_of_card_lt_card hForb_lt
          have hx_not_bad : x ∉ badX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hx_not_used : x ∉ usedX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          have hx_not_Bcov : x ∉ Bcov c₀ := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hx_not_M0 : x ∉ M₀.image Prod.fst := fun h => hxForb (Finset.mem_union_right _ h)
          have hxyG : (x, y) ∈ G := by
            by_contra hnot; exact hx_not_bad (Finset.mem_filter.mpr ⟨hxb, hnot⟩)
          have hxy_nprev : (x, y) ∉ prevE := by
            intro hmem
            obtain ⟨c, hc, hxyM⟩ := Finset.mem_biUnion.mp hmem
            apply hx_not_used
            exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxyM, rfl⟩, rfl⟩⟩
          have hxy_nM0 : (x, y) ∉ M₀ := fun h => hx_not_M0 (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)
          refine ⟨insert (x, y) M₀, Finset.insert_subset hxyG hM₀G,
            Finset.disjoint_insert_left.mpr ⟨hxy_nprev, hM₀prev⟩, ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact (hne rfl).elim
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₂, h₂', h.symm⟩),
                fun h => hyW' (by dsimp only at h; rw [h]; exact (hM₀av e₂ h₂').2)⟩
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₁, h₁', h⟩),
                fun h => hyW' (by dsimp only at h; rw [← h]; exact (hM₀av e₁ h₁').2)⟩
            · exact hM₀m e₁ h₁' e₂ h₂' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_not_Bcov, Finset.mem_insert_self y W'⟩
            · exact ⟨(hM₀av e he').1, Finset.mem_insert_of_mem (hM₀av e he').2⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM₀cov z hz'
              exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW', hM₀card]
      obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, _⟩ := hex_M₀ Need (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀G; exact hMG c]
      · intro c hc; dsimp only [M']; rw [if_neg (fun h => by rw [h] at hc; dsimp only [c₀] at hc; omega)]
        exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀m; exact hMmatch c]
      · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
        · subst hc; exact ⟨(hM₀av e he).1, (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM₀av e he).2).1).2⟩
        · exact hMavoid c e he
      · intro c₁ c₂ hne
        dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2]
          by_cases hc2 : c₂.val < j
          · exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)) hM₀prev
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · rw [if_neg h1, if_pos h2]
          by_cases hc1 : c₁.val < j
          · exact (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)) hM₀prev).symm
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · rw [if_neg h1, if_neg h2]
          exact hMdisj c₁ c₂ hne
      · intro y hyU
        have hprev := hMneed y hyU
        have havail_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c)).card =
            (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card +
              (if y ∉ Ucov c₀ then 1 else 0) := by
          by_cases hy0 : y ∉ Ucov c₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hyc⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · exact Or.inr ⟨h, hyc⟩
                · exact Or.inl h
              · rintro (rfl | ⟨hlt, hyc⟩)
                · exact ⟨Nat.lt_succ_self _, hy0⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hyc⟩
              refine ⟨?_, hyc⟩
              by_contra hge
              have hceq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
              exact hy0 (hceq ▸ hyc)
            · rintro ⟨hlt, hyc⟩; exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
        have hmatch_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)).card =
            matchedCnt y + (if ∃ x, (x, y) ∈ M₀ then 1 else 0) := by
          by_cases hy0 : ∃ x, (x, y) ∈ M₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hx⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · right; refine ⟨h, ?_⟩
                  have hne : c ≠ c₀ := fun hc => by rw [hc] at h; dsimp only [c₀] at h; omega
                  simpa [M', hne] using hx
                · exact Or.inl h
              · rintro (hc_eq | ⟨hlt, hx⟩)
                · have hceq : c = c₀ := Fin.ext hc_eq
                  refine ⟨by rw [hceq]; exact Nat.lt_succ_self _, ?_⟩
                  rw [hceq]; dsimp only [M']; rw [if_pos rfl]; exact hy0
                · have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
                  exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := by
                rintro rfl; exact hy0 (by simpa [M'] using hx)
              have hlt' : c.val < j := by have : c.val ≠ j := fun h => hne (Fin.ext h); omega
              exact ⟨hlt', by simpa [M', hne] using hx⟩
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
              exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
        rw [havail_eq, hmatch_eq]
        by_cases hlt : matchedCnt y < need y
        · by_cases hy0 : y ∉ Ucov c₀
          · have hyN : y ∈ Need := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy0⟩, hlt⟩
            rw [if_pos hy0, if_pos (hM₀cov y hyN)]
            change min (need y) _ ≤ matchedCnt y at hprev
            omega
          · rw [if_neg hy0]; change min (need y) _ ≤ matchedCnt y at hprev; omega
        · omega
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneed⟩ := hex_M k le_rfl
  let allM : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ allM
  -- Bound degrees of G' by F
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ F := fun x =>
    ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hG_deg_x x)).trans huF
  have hG'_R : ∀ y : Fin n, (G'.filter (fun e => e.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · -- Count available colors for y in Fin k
      have havail_ge : k - ((Ty y).card + (Sy y).card) ≤
          (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun c => y ∈ Ucov c)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hcov_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤ (Ty y).card + (Sy y).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              ((Ty y ∪ Sy y).attach.image (fun A => cU ⟨A.1, by
                rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩)) := by
            intro c hc
            obtain ⟨a, ha, hyaU⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            have hyA : y ∈ A.1 := (Finset.mem_inter.mp hyaU).1
            have hATS : A.1 ∈ Ty y ∪ Sy y := by
              by_cases hhit : (A.1 ∩ b).Nonempty
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, hyA, hhit⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨A.2, hyA,
                  Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hhit)⟩)
            exact Finset.mem_image.mpr ⟨⟨A.1, hATS⟩, Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩
          have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          calc (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
              ≤ ((Ty y ∪ Sy y).attach.image _).card := Finset.card_le_card hsub
            _ ≤ (Ty y ∪ Sy y).card := Finset.card_image_le.trans (by rw [Finset.card_attach])
            _ = (Ty y).card + (Sy y).card := Finset.card_union_of_disjoint hdisj_TS
        have heq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c) =
            Finset.univ.filter (fun c : Fin k => ¬ y ∈ Ucov c) := by
          ext c; simp
        rw [heq]; omega
      have hTS := hTy_add_Sy y hyU
      have hdeg_y := hG_deg_y y hyU
      have hu1 : 1 ≤ u := Finset.card_pos.mpr ⟨y, hyU⟩
      have hneed_le_avail : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        dsimp only [need, F]; omega
      have hmatched_ge : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card := by
        have h := hMneed y hyU
        rw [min_eq_left hneed_le_avail] at h
        exact h
      -- Each color c with ∃ x, (x, y) ∈ M c contributes a distinct edge in allM.filter (·.2 = y) ⊆ G.filter (·.2 = y)
      have hallM_ge : need y ≤ (allM.filter (fun e => e.2 = y)).card := by
        let Cset := Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)
        let pickE : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Cset then ((Finset.mem_filter.mp h).2.2.choose, y) else (y, y)
        have hinj : Set.InjOn pickE Cset := by
          intro c₁ h₁ c₂ h₂ heq
          have h₁' : c₁ ∈ Cset := Finset.mem_coe.mp h₁
          have h₂' : c₂ ∈ Cset := Finset.mem_coe.mp h₂
          by_contra hne
          dsimp only [pickE] at heq
          rw [dif_pos h₁', dif_pos h₂'] at heq
          have hm1 : ((Finset.mem_filter.mp h₁').2.2.choose, y) ∈ M c₁ := (Finset.mem_filter.mp h₁').2.2.choose_spec
          have hm2 : ((Finset.mem_filter.mp h₂').2.2.choose, y) ∈ M c₂ := (Finset.mem_filter.mp h₂').2.2.choose_spec
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne) hm1 (heq ▸ hm2)
        have hsub : Cset.image pickE ⊆ allM.filter (fun e => e.2 = y) := by
          intro e he
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
          dsimp only [pickE]; rw [dif_pos hc]
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
            (Finset.mem_filter.mp hc).2.2.choose_spec⟩, rfl⟩
        calc need y ≤ Cset.card := hmatched_ge
          _ = (Cset.image pickE).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (allM.filter (fun e => e.2 = y)).card := Finset.card_le_card hsub
      have hsub_G : allM.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y) := by
        intro e he
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
        obtain ⟨c, _, heM⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_filter.mpr ⟨hMG c heM, h2⟩
      have hsdiff : G'.filter (fun e => e.2 = y) = G.filter (fun e => e.2 = y) \ allM.filter (fun e => e.2 = y) := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsdiff, Finset.card_sdiff_of_subset hsub_G]
      dsimp only [need] at hallM_ge
      omega
    · have hempty : G'.filter (fun e => e.2 = y) = ∅ := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heG, _⟩, rfl⟩; exact hyU ((hG_mem e).mp heG).2.1
      rw [hempty]; simp
  -- Apply König's theorem to G' with F colors
  obtain ⟨cG', hcG'L, hcG'R⟩ := bipartite_edge_coloring G' F hG'_L hG'_R
  -- Assemble the full n-coloring c : L → Fin n
  have hex_pair : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = {p.1, p.2} := by
    intro a ha hab haLU
    obtain ⟨x, hxb, y, hyU, heq⟩ := hclass a ha hab haLU
    exact ⟨(x, y), (hG_mem (x, y)).mpr ⟨hxb, hyU, heq ▸ ha⟩, heq⟩
  let c : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then ⟨0, by omega⟩
    else if h2 : A.1 ∈ LU' then ⟨1 + (cU ⟨A.1, h2⟩).val, by have := (cU ⟨A.1, h2⟩).isLt; omega⟩
    else
      have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
      have hALU : A.1 ∉ LU := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
      let p := (hex_pair A.1 A.2 hAb hALU).choose
      let hpG := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
      if h3 : ∃ c₀ : Fin k, p ∈ M c₀ then ⟨1 + h3.choose.val, by have := h3.choose.isLt; omega⟩
      else
        let hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
          obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
        ⟨1 + k + (cG' ⟨p, hpG'⟩).val, by have := (cG' ⟨p, hpG'⟩).isLt; omega⟩
  -- Clean characterization of c on each of the 4 disjoint parts of L
  have hc_case : ∀ A : L,
      ((A.1 = b ∨ A.1 ∈ I₀) ∧ (c A).val = 0) ∨
      (∃ h2 : A.1 ∈ LU', (c A).val = 1 + (cU ⟨A.1, h2⟩).val ∧ (c A).val ≤ k) ∨
      (∃ p ∈ G, A.1 = {p.1, p.2} ∧ ∃ c₀ : Fin k, p ∈ M c₀ ∧ (c A).val = 1 + c₀.val ∧ (c A).val ≤ k) ∨
      (∃ p, ∃ hpG' : p ∈ G', A.1 = {p.1, p.2} ∧ (c A).val = 1 + k + (cG' ⟨p, hpG'⟩).val) := by
    intro A
    by_cases h1 : A.1 = b ∨ A.1 ∈ I₀
    · exact Or.inl ⟨h1, by dsimp only [c]; rw [dif_pos h1]⟩
    · by_cases h2 : A.1 ∈ LU'
      · refine Or.inr (Or.inl ⟨h2, ?_, ?_⟩)
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]; dsimp only; have := (cU ⟨A.1, h2⟩).isLt; omega
      · have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
        have hALU : A.1 ∉ LU := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
        set p := (hex_pair A.1 A.2 hAb hALU).choose
        have hpG : p ∈ G := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
        have hpEq : A.1 = {p.1, p.2} := (hex_pair A.1 A.2 hAb hALU).choose_spec.2
        by_cases h3 : ∃ c₀ : Fin k, p ∈ M c₀
        · refine Or.inr (Or.inr (Or.inl ⟨p, hpG, hpEq, h3.choose, h3.choose_spec, ?_, ?_⟩))
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only; have := h3.choose.isLt; omega
        · have hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
            obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
          refine Or.inr (Or.inr (Or.inr ⟨p, hpG', hpEq, ?_⟩))
          dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
  -- Helper: LU' line and M c₀ edge cannot share both color and a point
  have hLU_M_clash : ∀ (X Y : L) (hX : X.1 ∈ LU') (p : Fin n × Fin n) (hpG : p ∈ G)
      (hYeq : Y.1 = {p.1, p.2}) (c₀ : Fin k) (hpM : p ∈ M c₀),
      cU ⟨X.1, hX⟩ = c₀ → (X.1 ∩ Y.1).Nonempty → False := by
    intro X Y hX p hpG hYeq c₀ hpM hc_eq hm
    have hpav := hMavoid c₀ p hpM
    have hXclass : X.1 ∈ classC c₀ := Finset.mem_image.mpr
      ⟨⟨X.1, hX⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨z, hz⟩ := hm
    obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hz
    rw [hYeq, Finset.mem_insert, Finset.mem_singleton] at hzY
    have hpMem := (hG_mem p).mp hpG
    rcases hzY with hz1 | hz2
    · exact hpav.1 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz1 ▸ hzX, hpMem.1⟩⟩)
    · exact hpav.2 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz2 ▸ hzX, hpMem.2.1⟩⟩)
  -- Verify properness of c
  refine ⟨c, fun A B hne hmeet hcol => ?_⟩
  have hval := congrArg Fin.val hcol
  rcases hc_case A with ⟨hA1, hAv⟩ | ⟨hA2, hAv, hAle⟩ | ⟨pA, hpAG, hAeq, cA, hpAM, hAv, hAle⟩ | ⟨pA, hpAG', hAeq, hAv⟩ <;>
    rcases hc_case B with ⟨hB1, hBv⟩ | ⟨hB2, hBv, hBle⟩ | ⟨pB, hpBG, hBeq, cB, hpBM, hBv, hBle⟩ | ⟨pB, hpBG', hBeq, hBv⟩
  · -- both in {b} ∪ I₀
    rcases hA1 with hAb | hAI <;> rcases hB1 with hBb | hBI
    · exact hne (Subtype.ext (hAb.trans hBb.symm))
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b B.1 hBI)
      rw [hAb, Finset.inter_comm, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b A.1 hAI)
      rw [hBb, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_pw A.1 hAI B.1 hBI (fun h => hne (Subtype.ext h)))
      rw [hd] at hmeet; exact Finset.not_nonempty_empty hmeet
  · omega
  · omega
  · omega
  · omega
  · exact hcU_prop ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : LU' => z.1) h))) hmeet (Fin.ext (by omega))
  · exact hLU_M_clash A B hA2 pB hpBG hBeq cB hpBM (Fin.ext (by omega)) hmeet
  · omega
  · omega
  · exact hLU_M_clash B A hB2 pA hpAG hAeq cA hpAM (Fin.ext (by omega)) (by rw [Finset.inter_comm]; exact hmeet)
  · have hc_eq : cA = cB := Fin.ext (by omega)
    have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hdisj_p := hMmatch cA pA hpAM pB (hc_eq ▸ hpBM) hpne
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp hpAG
    have hBG := (hG_mem pB).mp hpBG
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hdisj_p.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hdisj_p.2 (hzA.symm.trans hzB)
  · omega
  · omega
  · omega
  · omega
  · have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hceq : cG' ⟨pA, hpAG'⟩ = cG' ⟨pB, hpBG'⟩ := Fin.ext (by omega)
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp (Finset.mem_sdiff.mp hpAG').1
    have hBG := (hG_mem pB).mp (Finset.mem_sdiff.mp hpBG').1
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hcG'L ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hcG'R ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq

end E19NearBlock
end
namespace OptMCVC

open Finset
open scoped Classical

noncomputable section

private lemma option_toFinset_card_le_one {α : Type*} (o : Option α) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

private lemma natCard_le_of_inj {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

/- ============================================================================
   SECTION 1: MATCHING INVOLUTIONS & TUTTE `d`-DEFICIENCY `T`-COVERING
   ============================================================================ -/

/-- A matching of a simple graph `G` represented as a partial involution `f : V → Option V`. -/
private def IsMatchFn {V : Type*} (G : SimpleGraph V) (f : V → Option V) : Prop :=
  ∀ u v : V, f u = some v → G.Adj u v ∧ f v = some u

lemma isMatchFn_inj {V : Type*} {G : SimpleGraph V} {f : V → Option V}
    (hf : IsMatchFn G f) {u₁ u₂ v : V} (h₁ : f u₁ = some v) (h₂ : f u₂ = some v) :
    u₁ = u₂ := by
  have hv₁ := (hf u₁ v h₁).2
  have hv₂ := (hf u₂ v h₂).2
  exact Option.some.inj (hv₁.symm.trans hv₂)

lemma isMatchFn_ne_self {V : Type*} {G : SimpleGraph V} {f : V → Option V}
    (hf : IsMatchFn G f) {u v : V} (h : f u = some v) : u ≠ v :=
  (hf u v h).1.ne

/-- Convert a Mathlib `G.Subgraph` matching into a partial involution matching. -/
private def matchFnOfSubgraph {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) : V → Option V :=
  fun v => if h : v ∈ M.verts then some (Classical.choose (hM h)) else none

lemma isMatchFn_ofSubgraph {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) : IsMatchFn G (matchFnOfSubgraph M hM) := by
  intro u v huv
  dsimp only [matchFnOfSubgraph] at huv
  split_ifs at huv with hu
  have hv_eq : Classical.choose (hM hu) = v := Option.some.inj huv
  have hspec := Classical.choose_spec (hM hu)
  have hadjM : M.Adj u v := hv_eq ▸ hspec.1
  have hv : v ∈ M.verts := M.edge_vert hadjM.symm
  refine ⟨M.adj_sub hadjM, ?_⟩
  dsimp only [matchFnOfSubgraph]
  rw [dif_pos hv]
  congr 1
  exact ((Classical.choose_spec (hM hv)).2 u hadjM.symm).symm

private lemma card_oddComp_parity {W : Type*} [Fintype W] (G : SimpleGraph W) (U : Set W)
    (heven : Even (Fintype.card W)) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard % 2 = U.ncard % 2 := by
  have hodd := SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U).coe)
  have hcard_verts : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
    have hdisj : Disjoint (Set.univ \ U) U := disjoint_sdiff_self_left
    have hunion : (Set.univ \ U) ∪ U = (Set.univ : Set W) :=
      Set.sdiff_union_of_subset (Set.subset_univ U)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
    exact hadd.symm
  rcases heven with ⟨k, hk⟩
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  · have ho2 := hodd.mp ho
    rcases ho with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩; omega
  · have he1 : Even ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard :=
      Nat.not_odd_iff_even.mp ho
    have he2 : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) :=
      Nat.not_odd_iff_even.mp (fun h => ho (hodd.mpr h))
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; omega

/-- **Tutte's `d`-deficiency `T`-covering theorem** (in partial-involution form):
If for every `S : Finset V`, the number of odd connected components of `G - S` whose vertices
all lie in `T` is at most `S.card + d`, then `G` has a matching leaving at most `d` vertices
of `T` uncovered. -/
theorem tutte_involution_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d : ℕ)
    (htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d) :
    ∃ f : V → Option V, IsMatchFn G f ∧
      (T.filter (fun v => (f v).isNone)).card ≤ d := by
  let N := Fintype.card V
  let D := N + 2 + d % 2
  let W := V ⊕ (Fin d ⊕ Fin D)
  have hW_card : Fintype.card W = N + (d + D) := by
    simp [W, N, D, Fintype.card_sum, Fintype.card_fin]
  have hW_even : Even (Fintype.card W) := by
    rw [hW_card]
    refine ⟨N + d / 2 + d % 2 + 1, ?_⟩
    dsimp only [D]; omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => a ≠ b
      | Sum.inr (Sum.inl _), _ => True
      | _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
      | Sum.inl u, Sum.inr (Sum.inr _) => u ∉ T
      | Sum.inr (Sum.inr _), Sum.inl u => u ∉ T
    symm := ⟨by
      rintro (u | (a | a)) (v | (b | b)) h
      · exact G.adj_symm h
      · trivial
      · exact h
      · trivial
      · exact h.symm
      · trivial
      · exact h
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (u | (a | a)) h
      · exact G.loopless.irrefl u h
      · exact h rfl
      · exact h rfl⟩
  }
  have hno_viol : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set H := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hpar : H.oddComponents.ncard % 2 = U.ncard % 2 := card_oddComp_parity Gaux U hW_even
    by_cases hmiss_d : ∃ i : Fin d, Sum.inr (Sum.inl i) ∉ U
    · obtain ⟨i, hi⟩ := hmiss_d
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr (Sum.inl i), by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          H.connectedComponentMk x = H.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr (Sum.inl i))
          rcases hx : x.1 with u | (a | a)
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
          · trivial
      have hsub : H.oddComponents ⊆ {H.connectedComponentMk w0} := by
        intro c _
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = H.connectedComponentMk x :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ ({H.connectedComponentMk w0} : Set H.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      omega
    · push Not at hmiss_d
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ U)
      have hU_ge : S.card + d ≤ U.ncard := by
        let A : Set W := (Sum.inl '' (S : Set V)) ∪
          ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ)
        have hAU : A ⊆ U := by
          rintro x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
          · exact (Finset.mem_filter.mp hv).2
          · exact hmiss_d i
        have hdisj : Disjoint ((Sum.inl '' (S : Set V)) : Set W)
            (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W) := by
          rw [Set.disjoint_left]
          rintro _ ⟨v, _, rfl⟩ ⟨i, _, h⟩; cases h
        have hcardA : A.ncard = S.card + d := by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
          rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)),
            Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [← hcardA]
        exact Set.ncard_le_ncard hAU (Set.toFinite _)
      by_cases hmiss_D : ∃ j : Fin D, Sum.inr (Sum.inr j) ∉ U
      · obtain ⟨j0, hj0⟩ := hmiss_D
        let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          ⟨Sum.inr (Sum.inr j0), by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, hj0⟩⟩
        let c0 : H.ConnectedComponent := H.connectedComponentMk w0
        have hnonT_in_c0 : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
            (∃ u : V, x.1 = Sum.inl u ∧ u ∈ T) ∨ H.connectedComponentMk x = c0 := by
          intro x
          rcases hx : x.1 with u | (a | a)
          · by_cases huT : u ∈ T
            · exact Or.inl ⟨u, rfl, huT⟩
            · right
              apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact huT
          · exfalso; exact x.2.2 (hx ▸ hmiss_d a)
          · right
            by_cases hja : a = j0
            · have : x = w0 := Subtype.ext (by rw [hx, hja])
              rw [this]
            · apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact hja
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        have hc_in_T : ∀ c ∈ H.oddComponents, c ≠ c0 →
            ∀ x ∈ c.supp, ∃ u : V, x.1 = Sum.inl u ∧ u ∈ T ∧ u ∉ S := by
          intro c _ hne x hx
          have hcx : H.connectedComponentMk x = c :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
          rcases hnonT_in_c0 x with ⟨u, hxu, huT⟩ | hxc0
          · refine ⟨u, hxu, huT, ?_⟩
            intro huS
            exact x.2.2 (hxu ▸ (Finset.mem_filter.mp huS).2)
          · exact (hne (hcx.symm.trans hxc0)).elim
        let emb : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts →
            ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          fun u => ⟨Sum.inl u.1, ⟨trivial, fun hu =>
            u.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩⟩
        have hemb_inj : Function.Injective emb :=
          fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        have hlift_reach : ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
            GS.Reachable u v → H.Reachable (emb u) (emb v) := by
          intro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b _ hadj _ ih =>
            refine (SimpleGraph.Adj.reachable ?_).trans ih
            have hg : G.Adj a.1 b.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
            exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, (emb a).2.2, by simp, (emb b).2.2, hg⟩)
        have hproj_walk : ∀ (c : H.ConnectedComponent), c ∈ H.oddComponents → c ≠ c0 →
            ∀ (x y : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              H.Walk x y → x ∈ c.supp →
              ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
                x = emb u → y = emb v → GS.Reachable u v := by
          intro c hc hne x y w
          induction w with
          | nil =>
            intro _ u v hxu hyv
            have : u = v := hemb_inj (hxu.symm.trans hyv)
            subst this; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ _ hadj _ ih =>
            intro hx₁ u v hxu hyv
            have hx₂ : x₂ ∈ c.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr
                (SimpleGraph.Adj.reachable hadj).symm).trans hx₁
            obtain ⟨z, hx₂z, _, hzS⟩ := hc_in_T c hc hne x₂ hx₂
            let zv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨z, ⟨trivial, hzS⟩⟩
            have hx₂eq : x₂ = emb zv := Subtype.ext hx₂z
            have hstep : GS.Adj u zv := by
              have hgaux : Gaux.Adj x₁.1 x₂.1 :=
                (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
              rw [hxu, hx₂eq] at hgaux
              exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, u.2.2, by simp, zv.2.2, hgaux⟩)
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hx₂ zv v hx₂eq hyv)
        let goodGS : Set GS.ConnectedComponent := {c' ∈ GS.oddComponents | ∀ y ∈ c'.supp, y.1 ∈ T}
        have hmap : ∀ c ∈ H.oddComponents \ {c0}, ∃ c' ∈ goodGS,
            ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
              u ∈ c'.supp ↔ emb u ∈ c.supp := by
          intro c hc
          have hco : c ∈ H.oddComponents := hc.1
          have hne : c ≠ c0 := hc.2
          obtain ⟨x0, hx0⟩ := c.nonempty_supp
          obtain ⟨u0, hx0u, _, hu0S⟩ := hc_in_T c hco hne x0 hx0
          let u0v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u0, ⟨trivial, hu0S⟩⟩
          have hx0eq : x0 = emb u0v := Subtype.ext hx0u
          let c' : GS.ConnectedComponent := GS.connectedComponentMk u0v
          have hsupp_iff : ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
              u ∈ c'.supp ↔ emb u ∈ c.supp := by
            intro u
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hcx0 : c = H.connectedComponentMk (emb u0v) :=
              hx0eq ▸ ((SimpleGraph.ConnectedComponent.mem_supp_iff c x0).mp hx0).symm
            rw [hcx0]
            simp only [c', SimpleGraph.ConnectedComponent.eq]
            constructor
            · intro hr; exact hlift_reach u u0v hr
            · intro ⟨w⟩
              have hu_supp : emb u ∈ c.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hcx0,
                  SimpleGraph.ConnectedComponent.eq]
                exact ⟨w⟩
              exact hproj_walk c hco hne (emb u) (emb u0v) w hu_supp u u0v rfl rfl
          have himg : emb '' c'.supp = c.supp := by
            ext x; constructor
            · rintro ⟨u, hu, rfl⟩; exact (hsupp_iff u).mp hu
            · intro hx
              obtain ⟨u, hxu, _, huS⟩ := hc_in_T c hco hne x hx
              let uv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u, ⟨trivial, huS⟩⟩
              have hxeq : x = emb uv := Subtype.ext hxu
              exact ⟨uv, (hsupp_iff uv).mpr (hxeq ▸ hx), hxeq.symm⟩
          have hcard_eq : Nat.card c'.supp = Nat.card c.supp := by
            rw [← himg, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
              Set.ncard_image_of_injective _ hemb_inj]
          have hc'odd : c' ∈ GS.oddComponents := by
            show Odd (Nat.card c'.supp)
            rw [hcard_eq]
            exact hco
          have hc'T : ∀ y ∈ c'.supp, y.1 ∈ T := by
            intro y hy
            obtain ⟨u, heq, huT, _⟩ := hc_in_T c hco hne (emb y) ((hsupp_iff y).mp hy)
            have : y.1 = u := Sum.inl.inj heq
            exact this ▸ huT
          exact ⟨c', ⟨hc'odd, hc'T⟩, hsupp_iff⟩
        let DiffSet : Set H.ConnectedComponent := H.oddComponents \ {c0}
        let f : DiffSet → GS.ConnectedComponent :=
          fun c => Classical.choose (hmap c.1 c.2)
        have hf_mem : ∀ c : DiffSet, f c ∈ goodGS :=
          fun c => (Classical.choose_spec (hmap c.1 c.2)).1
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ heq
          apply Subtype.ext
          obtain ⟨x₁, hx₁⟩ := c₁.1.nonempty_supp
          obtain ⟨u₁, hx₁u, _, hu₁S⟩ := hc_in_T c₁.1 c₁.2.1 c₁.2.2 x₁ hx₁
          let u₁v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u₁, ⟨trivial, hu₁S⟩⟩
          have hx₁eq : x₁ = emb u₁v := Subtype.ext hx₁u
          have hu₁_c₁ : u₁v ∈ (f c₁).supp :=
            ((Classical.choose_spec (hmap c₁.1 c₁.2)).2 u₁v).mpr (hx₁eq ▸ hx₁)
          have hu₁_c₁' : u₁v ∈ (f c₂).supp := by rw [← heq]; exact hu₁_c₁
          have hu₁_c₂ : emb u₁v ∈ c₂.1.supp :=
            ((Classical.choose_spec (hmap c₂.1 c₂.2)).2 u₁v).mp hu₁_c₁'
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁.1 (emb u₁v)).mp (hx₁eq ▸ hx₁)
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂.1 (emb u₁v)).mp hu₁_c₂
          exact h1.symm.trans h2
        have hcard_diff : DiffSet.ncard ≤ goodGS.ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          let g : DiffSet → goodGS := fun c => ⟨f c, hf_mem c⟩
          have hg_inj : Function.Injective g := fun _ _ h => hf_inj (congrArg Subtype.val h)
          exact natCard_le_of_inj g hg_inj
        have hcard_tot : H.oddComponents.ncard ≤ goodGS.ncard + 1 := by
          have hsub : H.oddComponents ⊆ DiffSet ∪ {c0} := by
            intro c hc; by_cases h : c = c0
            · exact Or.inr h
            · exact Or.inl ⟨hc, h⟩
          calc H.oddComponents.ncard
              ≤ (DiffSet ∪ {c0}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ DiffSet.ncard + ({c0} : Set _).ncard := Set.ncard_union_le _ _
            _ = DiffSet.ncard + 1 := by rw [Set.ncard_singleton]
            _ ≤ goodGS.ncard + 1 := Nat.add_le_add_right hcard_diff 1
        have hgood_le : goodGS.ncard ≤ S.card + d := htutte S
        omega
      · push Not at hmiss_D
        have hU_big : d + D ≤ U.ncard := by
          let B : Set W := ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) ∪
            ((fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ)
          have hBU : B ⊆ U := by
            rintro x (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩)
            · exact hmiss_d i
            · exact hmiss_D j
          have hdisj : Disjoint (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W)
              (((fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ) : Set W) := by
            rw [Set.disjoint_left]
            rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩; cases h
          have hcardB : B.ncard = d + D := by
            rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
            rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)),
              Set.ncard_image_of_injective _ (fun a b h => Sum.inr.inj (Sum.inr.inj h)),
              Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              Fintype.card_fin, Fintype.card_fin]
          rw [← hcardB]
          exact Set.ncard_le_ncard hBU (Set.toFinite _)
        let OC : Set H.ConnectedComponent := H.oddComponents
        have hodd_le_verts : OC.ncard ≤ Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts := by
          rw [← Nat.card_coe_set_eq]
          let pick : OC → ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
            fun c => Classical.choose c.1.nonempty_supp
          have hpick_inj : Function.Injective pick := by
            intro c₁ c₂ heq
            apply Subtype.ext
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁.1 (pick c₁)).mp
              (Classical.choose_spec c₁.1.nonempty_supp)
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂.1 (pick c₂)).mp
              (Classical.choose_spec c₂.1.nonempty_supp)
            rw [heq] at h1
            exact h1.symm.trans h2
          exact natCard_le_of_inj pick hpick_inj
        have hverts_le_N : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts ≤ N := by
          let proj : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → V := fun x =>
            match hx : x.1 with
            | Sum.inl v => v
            | Sum.inr (Sum.inl a) => (x.2.2 (hx ▸ hmiss_d a)).elim
            | Sum.inr (Sum.inr j) => (x.2.2 (hx ▸ hmiss_D j)).elim
          have hproj_val : ∀ (x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              Sum.inl (proj x) = x.1 := by
            rintro ⟨w, hw⟩
            rcases w with u | (a | j)
            · rfl
            · exact (hw.2 (hmiss_d a)).elim
            · exact (hw.2 (hmiss_D j)).elim
          have hproj_inj : Function.Injective proj := by
            intro x y hxy
            apply Subtype.ext
            rw [← hproj_val x, ← hproj_val y, hxy]
          exact (natCard_le_of_inj proj hproj_inj).trans (by rw [Nat.card_eq_fintype_card])
        dsimp only [D, OC] at hU_big hodd_le_verts
        omega
  -- Apply Mathlib's Tutte theorem to Gaux
  obtain ⟨Maux, hMaux⟩ := SimpleGraph.tutte.mpr hno_viol
  have hMaux_match : Maux.IsMatching := hMaux.1
  have hMaux_span : Maux.IsSpanning := hMaux.2
  let partnerAux : W → W := fun u => Classical.choose (hMaux_match (hMaux_span u))
  have hpartner_adj : ∀ u : W, Maux.Adj u (partnerAux u) :=
    fun u => (Classical.choose_spec (hMaux_match (hMaux_span u))).1
  have hpartner_uniq : ∀ u v : W, Maux.Adj u v → v = partnerAux u :=
    fun u v h => (Classical.choose_spec (hMaux_match (hMaux_span u))).2 v h
  let f : V → Option V := fun u =>
    match partnerAux (Sum.inl u) with
    | Sum.inl v => some v
    | Sum.inr _ => none
  have hf_match : IsMatchFn G f := by
    intro u v huv
    dsimp only [f] at huv
    cases hw : partnerAux (Sum.inl u) with
    | inl v' =>
      rw [hw] at huv
      have hv_eq : v' = v := Option.some.inj huv
      subst hv_eq
      have hadjM : Maux.Adj (Sum.inl u) (Sum.inl v') := hw ▸ hpartner_adj (Sum.inl u)
      refine ⟨Maux.adj_sub hadjM, ?_⟩
      dsimp only [f]
      have hback : partnerAux (Sum.inl v') = Sum.inl u := (hpartner_uniq (Sum.inl v') (Sum.inl u) hadjM.symm).symm
      rw [hback]
    | inr _ => rw [hw] at huv; cases huv
  refine ⟨f, hf_match, ?_⟩
  let missT := T.filter (fun v => (f v).isNone)
  have hmap_d : ∀ v ∈ missT, ∃ i : Fin d, partnerAux (Sum.inl v) = Sum.inr (Sum.inl i) := by
    intro v hv
    obtain ⟨hvT, hvnone⟩ := Finset.mem_filter.mp hv
    cases hw : partnerAux (Sum.inl v) with
    | inl u =>
      exfalso; dsimp only [f] at hvnone; rw [hw] at hvnone; simp at hvnone
    | inr r =>
      cases r with
      | inl i => exact ⟨i, rfl⟩
      | inr j =>
        exfalso
        have hadjG : Gaux.Adj (Sum.inl v) (Sum.inr (Sum.inr j)) :=
          Maux.adj_sub (hw ▸ hpartner_adj (Sum.inl v))
        exact hadjG hvT
  let g : missT → Fin d := fun v => Classical.choose (hmap_d v.1 v.2)
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ heq
    apply Subtype.ext
    have h1 := Classical.choose_spec (hmap_d v₁.1 v₁.2)
    have h2 := Classical.choose_spec (hmap_d v₂.1 v₂.2)
    have hadj1 : Maux.Adj (Sum.inl v₁.1) (Sum.inr (Sum.inl (g v₁))) :=
      h1 ▸ hpartner_adj (Sum.inl v₁.1)
    have hadj2 : Maux.Adj (Sum.inl v₂.1) (Sum.inr (Sum.inl (g v₁))) :=
      heq ▸ (h2 ▸ hpartner_adj (Sum.inl v₂.1))
    have heq_inl : Sum.inl v₁.1 = Sum.inl v₂.1 :=
      (hMaux_match (hMaux_span (Sum.inr (Sum.inl (g v₁))))).unique hadj1.symm hadj2.symm
    exact Sum.inl.inj heq_inl
  have hcard : missT.card ≤ d := by
    have h := Fintype.card_le_of_injective g hg_inj
    simpa only [Fintype.card_coe, Fintype.card_fin] using h
  exact hcard

/- ============================================================================
   SECTION 2: SYMMETRIC-DIFFERENCE COMPONENT SWAPPING (ZERO-WALK DESIGN)
   ============================================================================ -/

/-- Symmetric-difference adjacency between two partial involution matchings `f₁` and `f₂`. -/
private def AltAdj {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  (f₁ u = some v ∧ f₂ u ≠ some v) ∨ (f₂ u = some v ∧ f₁ u ≠ some v)

/-- Connected component reachability in `f₁ △ f₂`. -/
private def AltReach {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  Relation.ReflTransGen (AltAdj f₁ f₂) u v

lemma altAdj_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltAdj f₁ f₂ u v) : AltAdj f₁ f₂ v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · left; refine ⟨(hf₁ u v h1).2, fun hvu => h2 (hf₂ v u hvu).2⟩
  · right; refine ⟨(hf₂ u v h2).2, fun hvu => h1 (hf₁ v u hvu).2⟩

lemma altReach_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltReach f₁ f₂ u v) : AltReach f₁ f₂ v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (altAdj_symm hf₁ hf₂ hstep) ih

lemma altReach_trans {V : Type*} {f₁ f₂ : V → Option V} {u v w : V}
    (h1 : AltReach f₁ f₂ u v) (h2 : AltReach f₁ f₂ v w) : AltReach f₁ f₂ u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Swap `f₁` to `f₂` on the connected component of `x` in `f₁ △ f₂`. -/
private def swapComp {V : Type*} (f₁ f₂ : V → Option V) (x : V) : V → Option V :=
  fun v => if AltReach f₁ f₂ x v then f₂ v else f₁ v

lemma isMatchFn_swapComp {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    IsMatchFn G (swapComp f₁ f₂ x) := by
  intro u v huv
  dsimp only [swapComp] at huv ⊢
  by_cases hu : AltReach f₁ f₂ x u
  · rw [if_pos hu] at huv
    refine ⟨(hf₂ u v huv).1, ?_⟩
    by_cases h1 : f₁ u = some v
    · split_ifs
      · exact (hf₂ u v huv).2
      · exact (hf₁ u v h1).2
    · have hv : AltReach f₁ f₂ x v := altReach_trans hu (Relation.ReflTransGen.single (Or.inr ⟨huv, h1⟩))
      rw [if_pos hv]
      exact (hf₂ u v huv).2
  · rw [if_neg hu] at huv
    refine ⟨(hf₁ u v huv).1, ?_⟩
    by_cases h2 : f₂ u = some v
    · split_ifs
      · exact (hf₂ u v h2).2
      · exact (hf₁ u v huv).2
    · have hv : ¬ AltReach f₁ f₂ x v := fun hv =>
        hu (altReach_trans hv (Relation.ReflTransGen.single (altAdj_symm hf₁ hf₂ (Or.inl ⟨huv, h2⟩))))
      rw [if_neg hv]
      exact (hf₁ u v huv).2

/-- The connected component of `x` in `f₁ △ f₂`. -/
private def altComp {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (x : V) : Finset V :=
  Finset.univ.filter (fun v => AltReach f₁ f₂ x v)

/-- Degree of a vertex in `AltAdj f₁ f₂`. -/
private def altDeg {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => AltAdj f₁ f₂ v w)).card

lemma altDeg_le_two {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (v : V) :
    altDeg f₁ f₂ v ≤ 2 := by
  let S := (f₁ v).toFinset ∪ (f₂ v).toFinset
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ S := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_union_left _ (by simp [h1])
    · exact Finset.mem_union_right _ (by simp [h2])
  calc altDeg f₁ f₂ v ≤ S.card := Finset.card_le_card hsub
    _ ≤ (f₁ v).toFinset.card + (f₂ v).toFinset.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (option_toFinset_card_le_one _) (option_toFinset_card_le_one _)
    _ = 2 := rfl

lemma altDeg_le_one_of_isNone_left {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) {v : V}
    (h1 : f₁ v = none) : altDeg f₁ f₂ v ≤ 1 := by
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₂ v).toFinset := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h1] at h; cases h
    · simp [h]
  exact (Finset.card_le_card hsub).trans (option_toFinset_card_le_one _)

lemma altDeg_le_one_of_isNone_right {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) {v : V}
    (h2 : f₂ v = none) : altDeg f₁ f₂ v ≤ 1 := by
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₁ v).toFinset := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
    · simp [h]
    · rw [h2] at h; cases h
  exact (Finset.card_le_card hsub).trans (option_toFinset_card_le_one _)

/-- In any finite connected symmetric irreflexive graph on `K`, `∑_{v ∈ K} deg(v) ≥ 2 * (|K| - 1)`. -/
private lemma sum_deg_ge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsymm : ∀ u v, adj u v → adj v u)
    (K : Finset V) (hKne : K.Nonempty)
    (hclosed : ∀ u ∈ K, ∀ v, adj u v → v ∈ K)
    (hconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen adj u v) :
    2 * (K.card - 1) ≤ ∑ v ∈ K, (K.filter (fun w => adj v w)).card := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ K.card →
      ∃ A : Finset V, A ⊆ K ∧ A.card = k ∧
        2 * (k - 1) ≤ ∑ v ∈ A, (A.filter (fun w => adj v w)).card by
    obtain ⟨A, hAK, hAcard, hsum⟩ := h K.card (Finset.card_pos.mpr hKne) le_rfl
    have hAeq : A = K := Finset.eq_of_subset_of_card_le hAK (le_of_eq hAcard.symm)
    rw [hAeq] at hsum
    exact hsum
  intro k hk1 hkK
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨v₀, hv₀⟩ := hKne
      exact ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀, by simp⟩
    · obtain ⟨A, hAK, hAcard, hAsum⟩ := ih (by omega) (by omega)
      have hne_diff : (K \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hKA : K ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hKA
        omega
      have hex_edge : ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨w₀, hw₀⟩ := hne_diff
        have hr : Relation.ReflTransGen adj u₀ w₀ := hconn u₀ (hAK hu₀) w₀ (Finset.mem_sdiff.mp hw₀).1
        have hstep : ∀ y, Relation.ReflTransGen adj u₀ y → y ∈ K \ A →
            ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
          intro y hry
          induction hry with
          | refl => intro h; exact ((Finset.mem_sdiff.mp h).2 hu₀).elim
          | @tail b c _ hbc ih2 =>
            intro hc
            by_cases hbA : b ∈ A
            · exact ⟨b, hbA, c, hc, hbc⟩
            · have hbK : b ∈ K := hclosed c (Finset.mem_sdiff.mp hc).1 b (hsymm b c hbc)
              exact ih2 (Finset.mem_sdiff.mpr ⟨hbK, hbA⟩)
        exact hstep w₀ hr hw₀
      obtain ⟨u, huA, w, hwKA, huw⟩ := hex_edge
      have hwK : w ∈ K := (Finset.mem_sdiff.mp hwKA).1
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hwKA).2
      refine ⟨insert w A, Finset.insert_subset_iff.mpr ⟨hwK, hAK⟩,
        by rw [Finset.card_insert_of_notMem hwA, hAcard], ?_⟩
      rw [Finset.sum_insert hwA]
      have hw_deg : 1 ≤ ((insert w A).filter (fun z => adj w z)).card := by
        apply Finset.card_pos.mpr
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huA, hsymm u w huw⟩⟩
      have hA_gain : (∑ v ∈ A, (A.filter (fun z => adj v z)).card) + 1 ≤
          ∑ v ∈ A, ((insert w A).filter (fun z => adj v z)).card := by
        have h1 : ∀ v ∈ A, (A.filter (fun z => adj v z)).card ≤
            ((insert w A).filter (fun z => adj v z)).card := fun v _ =>
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert w A))
        have hu_strict : (A.filter (fun z => adj u z)).card + 1 ≤
            ((insert w A).filter (fun z => adj u z)).card := by
          have hsub : insert w (A.filter (fun z => adj u z)) ⊆
              (insert w A).filter (fun z => adj u z) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, huw⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hz').1,
                (Finset.mem_filter.mp hz').2⟩
          have hw_not : w ∉ A.filter (fun z => adj u z) := fun h => hwA (Finset.mem_filter.mp h).1
          calc (A.filter (fun z => adj u z)).card + 1
              = (insert w (A.filter (fun z => adj u z))).card := (Finset.card_insert_of_notMem hw_not).symm
            _ ≤ ((insert w A).filter (fun z => adj u z)).card := Finset.card_le_card hsub
        rw [← Finset.add_sum_erase _ _ huA, ← Finset.add_sum_erase _ _ huA]
        have hrest : ∑ v ∈ A.erase u, (A.filter (fun z => adj v z)).card ≤
            ∑ v ∈ A.erase u, ((insert w A).filter (fun z => adj v z)).card :=
          Finset.sum_le_sum fun v hv => h1 v (Finset.mem_of_mem_erase hv)
        omega
      omega

/-- Every connected component of `f₁ △ f₂` has at most 2 endpoints (vertices where exactly one of
`f₁, f₂` is `some`). -/
lemma card_altComp_endpoints_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    ((altComp f₁ f₂ x).filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)).card +
    ((altComp f₁ f₂ x).filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)).card ≤ 2 := by
  set K := altComp f₁ f₂ x
  set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  set L := E₂ ∪ E₁
  have hdisj : Disjoint E₂ E₁ := by
    rw [Finset.disjoint_left]
    intro v h2 h1
    have a := (Finset.mem_filter.mp h2).2.1
    have b := (Finset.mem_filter.mp h1).2.1
    cases hfv : f₁ v <;> simp [hfv] at a b
  rw [← Finset.card_union_of_disjoint hdisj]
  change L.card ≤ 2
  have hLsub : L ⊆ K := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hKclosed : ∀ u ∈ K, ∀ v, AltAdj f₁ f₂ u v → v ∈ K := by
    intro u hu v huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      altReach_trans (Finset.mem_filter.mp hu).2 (Relation.ReflTransGen.single huv)⟩
  have hKconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (AltAdj f₁ f₂) u v := by
    intro u hu v hv
    exact altReach_trans (altReach_symm hf₁ hf₂ (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  have hKne : K.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  have hlow := sum_deg_ge_connected (AltAdj f₁ f₂) (fun _ _ h => altAdj_symm hf₁ hf₂ h)
    K hKne hKclosed hKconn
  have hdeg_eq : ∀ v ∈ K, (K.filter (fun w => AltAdj f₁ f₂ v w)).card = altDeg f₁ f₂ v := by
    intro v hv
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hKclosed v hv w h, h⟩⟩
  have hlow' : 2 * (K.card - 1) ≤ ∑ v ∈ K, altDeg f₁ f₂ v := by
    simpa only [Finset.sum_congr rfl hdeg_eq] using hlow
  have hLdeg : ∀ v ∈ L, altDeg f₁ f₂ v ≤ 1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h2 | h1
    · exact altDeg_le_one_of_isNone_left f₁ f₂ (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h2).2.1)
    · exact altDeg_le_one_of_isNone_right f₁ f₂ (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h1).2.2)
  have hsplit : ∑ v ∈ K, altDeg f₁ f₂ v = (∑ v ∈ L, altDeg f₁ f₂ v) + ∑ v ∈ K \ L, altDeg f₁ f₂ v :=
    (Finset.sum_sdiff hLsub).symm.trans (add_comm _ _)
  have hup1 : ∑ v ∈ L, altDeg f₁ f₂ v ≤ L.card := by
    calc ∑ v ∈ L, altDeg f₁ f₂ v ≤ ∑ _v ∈ L, 1 := Finset.sum_le_sum hLdeg
      _ = L.card := by simp
  have hup2 : ∑ v ∈ K \ L, altDeg f₁ f₂ v ≤ 2 * (K \ L).card := by
    calc ∑ v ∈ K \ L, altDeg f₁ f₂ v ≤ ∑ _v ∈ K \ L, 2 := Finset.sum_le_sum (fun v _ => altDeg_le_two f₁ f₂ v)
      _ = 2 * (K \ L).card := by simp [mul_comm]
  have hcard_sdiff : (K \ L).card + L.card = K.card := Finset.card_sdiff_add_card_eq_card hLsub
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
  omega

/-- Number of vertices covered by a matching `f`. -/
private def coveredCount {V : Type*} [Fintype V] (f : V → Option V) : ℕ :=
  (Finset.univ.filter (fun v => (f v).isSome)).card

/-- Key structural dichotomy for swapping `altComp f₁ f₂ x` when `f₁ x = none` and `(f₂ x).isSome`. -/
lemma swapComp_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂)
    {x : V} (hx1 : (f₁ x).isNone) (hx2 : (f₂ x).isSome) :
    coveredCount f₁ < coveredCount (swapComp f₁ f₂ x) ∨
      ∃ y : V, y ≠ x ∧ AltReach f₁ f₂ x y ∧ (f₁ y).isSome ∧ (f₂ y).isNone ∧
        coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
        (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
        (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
  set f' := swapComp f₁ f₂ x
  set K := altComp f₁ f₂ x
  set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  have hbound : E₂.card + E₁.card ≤ 2 := card_altComp_endpoints_le_two hf₁ hf₂ x
  have hxE₂ : x ∈ E₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, hx1, hx2⟩
  have hE₂pos : 1 ≤ E₂.card := Finset.card_pos.mpr ⟨x, hxE₂⟩
  set C₁ := Finset.univ.filter (fun v => (f₁ v).isSome)
  set C' := Finset.univ.filter (fun v => (f' v).isSome)
  have hC'_sdiff : C' \ C₁ = E₂ := by
    ext v; simp only [C', C₁, E₂, K, altComp, f', swapComp, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hr : AltReach f₁ f₂ x v
    · simp only [if_pos hr, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]; tauto
    · simp only [if_neg hr]; tauto
  have hC₁_sdiff : C₁ \ C' = E₁ := by
    ext v; simp only [C', C₁, E₁, K, altComp, f', swapComp, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hr : AltReach f₁ f₂ x v
    · simp only [if_pos hr, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]; tauto
    · simp only [if_neg hr]; tauto
  have hbal : C'.card + E₁.card = C₁.card + E₂.card := by
    have h1 := Finset.card_sdiff_add_card_inter C' C₁
    have h2 := Finset.card_sdiff_add_card_inter C₁ C'
    rw [hC'_sdiff] at h1
    rw [hC₁_sdiff, Finset.inter_comm] at h2
    omega
  by_cases hE₁0 : E₁.card = 0
  · left; show C₁.card < C'.card; omega
  · have hE₁1 : E₁.card = 1 := by omega
    have hE₂1 : E₂.card = 1 := by omega
    obtain ⟨y, hyE₁⟩ := Finset.card_eq_one.mp hE₁1
    have hy_mem : y ∈ E₁ := by rw [hyE₁]; exact Finset.mem_singleton_self y
    have hyK : AltReach f₁ f₂ x y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_mem).1).2
    have hy1 : (f₁ y).isSome := (Finset.mem_filter.mp hy_mem).2.1
    have hy2 : (f₂ y).isNone := (Finset.mem_filter.mp hy_mem).2.2
    have hyx : y ≠ x := by
      intro h; subst h; cases hfv : f₁ y <;> simp [hfv] at hx1 hy1
    have hE₂_eq : E₂ = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxE₂, fun z hz => by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hE₂1
      rw [hw] at hxE₂ hz
      rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hxE₂]⟩
    right
    refine ⟨y, hyx, hyK, hy1, hy2, by show C'.card = C₁.card; omega, ?_, ?_, ?_⟩
    · dsimp only [f', swapComp]
      have hrefl : AltReach f₁ f₂ x x := Relation.ReflTransGen.refl
      rw [if_pos hrefl]; exact hx2
    · dsimp only [f', swapComp]; rw [if_pos hyK]; exact hy2
    · intro v hvx hvy
      by_cases h1 : (f₁ v).isSome
      · by_cases h' : (f' v).isSome
        · simp [h1, h']
        · exfalso
          have hvE₁ : v ∈ E₁ := by
            rw [← hC₁_sdiff]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
              fun hm => h' (Finset.mem_filter.mp hm).2⟩
          rw [hyE₁] at hvE₁
          exact hvy (Finset.mem_singleton.mp hvE₁)
      · by_cases h' : (f' v).isSome
        · exfalso
          have hvE₂ : v ∈ E₂ := by
            rw [← hC'_sdiff]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩,
              fun hm => h1 (Finset.mem_filter.mp hm).2⟩
          rw [hE₂_eq] at hvE₂
          exact hvx (Finset.mem_singleton.mp hvE₂)
        · simp [h1, h']

/-- Pigeonhole multi-component version (Place 2). -/
lemma swapComp_pigeonhole {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂)
    (hmax : ∀ x : V, coveredCount (swapComp f₁ f₂ x) ≤ coveredCount f₁)
    (A : Finset V)
    (hmore : (A.filter (fun v => (f₂ v).isNone)).card < (A.filter (fun v => (f₁ v).isNone)).card) :
    ∃ x y : V, x ∈ A ∧ y ∉ A ∧ y ≠ x ∧
      (f₁ x).isNone ∧ (f₁ y).isSome ∧
      coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
      (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
      (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
  set X := A.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set Y := A.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  have hXY : Y.card < X.card := by
    set B₁ := A.filter (fun v => (f₁ v).isNone)
    set B₂ := A.filter (fun v => (f₂ v).isNone)
    have h1 : B₁ \ B₂ = X := by
      ext v; simp only [B₁, B₂, X, Finset.mem_sdiff, Finset.mem_filter]
      cases f₁ v <;> cases f₂ v <;> simp
    have h2 : B₂ \ B₁ = Y := by
      ext v; simp only [B₁, B₂, Y, Finset.mem_sdiff, Finset.mem_filter]
      cases f₁ v <;> cases f₂ v <;> simp
    have hs1 := Finset.card_sdiff_add_card_inter B₁ B₂
    have hs2 := Finset.card_sdiff_add_card_inter B₂ B₁
    rw [h1] at hs1; rw [h2, Finset.inter_comm] at hs2
    omega
  have hex_y : ∀ x ∈ X, ∃ y : V, y ≠ x ∧ AltReach f₁ f₂ x y ∧ (f₁ y).isSome ∧ (f₂ y).isNone ∧
      coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
      (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
      (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
    intro x hx
    have hx1 := (Finset.mem_filter.mp hx).2.1
    have hx2 := (Finset.mem_filter.mp hx).2.2
    rcases swapComp_dichotomy hf₁ hf₂ hx1 hx2 with hlt | hex
    · exfalso; exact (not_lt_of_ge (hmax x)) hlt
    · exact hex
  let partner : V → V := fun x => if hx : x ∈ X then Classical.choose (hex_y x hx) else x
  have hpartner_inj : Set.InjOn partner (X : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ X := hx₁
    have hx₂' : x₂ ∈ X := hx₂
    dsimp only [partner] at heq
    rw [dif_pos hx₁', dif_pos hx₂'] at heq
    set y₁ := Classical.choose (hex_y x₁ hx₁')
    set y₂ := Classical.choose (hex_y x₂ hx₂')
    have hs₁ := Classical.choose_spec (hex_y x₁ hx₁')
    have hs₂ := Classical.choose_spec (hex_y x₂ hx₂')
    have hreach2 : AltReach f₁ f₂ y₁ x₂ := by
      rw [heq]; exact altReach_symm hf₁ hf₂ hs₂.2.1
    have hreach : AltReach f₁ f₂ x₁ x₂ := altReach_trans hs₁.2.1 hreach2
    by_contra hne
    have hbound := card_altComp_endpoints_le_two hf₁ hf₂ x₁
    set K := altComp f₁ f₂ x₁
    set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
    set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
    have hx₁E₂ : x₁ ∈ E₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩,
       (Finset.mem_filter.mp hx₁').2⟩
    have hx₂E₂ : x₂ ∈ E₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩,
       (Finset.mem_filter.mp hx₂').2⟩
    have hy₁E₁ : y₁ ∈ E₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁.2.1⟩, hs₁.2.2.1, hs₁.2.2.2.1⟩
    have hE₂ge2 : 2 ≤ E₂.card := by
      have hsub : ({x₁, x₂} : Finset V) ⊆ E₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have hE₁ge1 : 1 ≤ E₁.card := Finset.card_pos.mpr ⟨y₁, hy₁E₁⟩
    omega
  have himg_card : (X.image partner).card = X.card := Finset.card_image_of_injOn hpartner_inj
  have hlt : Y.card < (X.image partner).card := by omega
  obtain ⟨y, hy_img, hy_notY⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hy_img
  dsimp only [partner] at hy_notY
  rw [dif_pos hxX] at hy_notY
  set y0 := Classical.choose (hex_y x hxX)
  have hs := Classical.choose_spec (hex_y x hxX)
  have hy_notA : y0 ∉ A := by
    intro hyA
    exact hy_notY (Finset.mem_filter.mpr ⟨hyA, hs.2.2.1, hs.2.2.2.1⟩)
  exact ⟨x, y0, (Finset.mem_filter.mp hxX).1, hy_notA, hs.1,
    (Finset.mem_filter.mp hxX).2.1, hs.2.2.1, hs.2.2.2.2⟩

/- ============================================================================
   SECTION 3: CONCAVE-PARABOLA TUTTE DEGREE BOUND
   ============================================================================ -/

lemma tutteset_component_size_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T S : Finset V) (D : ℕ)
    (hdeg : ∀ v ∈ T, D ≤ (Finset.univ.filter (fun w => G.Adj v w)).card) :
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let good := {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}
    good.ncard * max 1 (D + 1 - S.card) + S.card ≤ Fintype.card V := by
  intro GS good
  let goodF : Finset GS.ConnectedComponent := (Set.toFinite good).toFinset
  have hgood_card : goodF.card = good.ncard :=
    (Set.ncard_eq_toFinset_card good (Set.toFinite good)).symm
  let compV (c : GS.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
      (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp)
  have hdisj : (goodF : Set GS.ConnectedComponent).PairwiseDisjoint compV := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    obtain ⟨hv, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
    have e1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ ⟨v, hv⟩).mp h1
    have e2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ ⟨v, hv⟩).mp h2
    exact hne (e1.symm.trans e2)
  have hsub_compl : goodF.biUnion compV ⊆ Finset.univ \ S := by
    intro v hv
    obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hv_del, _⟩ := (Finset.mem_filter.mp hvc).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_del.2⟩
  have hcomp_lb : ∀ c ∈ goodF, max 1 (D + 1 - S.card) ≤ (compV c).card := by
    intro c hc
    have hcg : c ∈ good := (Set.Finite.mem_toFinset _).mp hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxT : x.1 ∈ T := hcg.2 x hx
    have h1 : 1 ≤ (compV c).card :=
      Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩⟩
    have hnbr_sub : Finset.univ.filter (fun w => G.Adj x.1 w) ⊆ compV c ∪ S := by
      intro w hw
      have hadj : G.Adj x.1 w := (Finset.mem_filter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · refine Finset.mem_union_left _ ?_
        have hw_del : w ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨trivial, hwS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_del, ?_⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        have hadj_GS : GS.Adj x ⟨w, hw_del⟩ :=
          SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, hwS, hadj⟩)
        exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj_GS).symm).trans hx
    have hx_not_nbr : x.1 ∉ Finset.univ.filter (fun w => G.Adj x.1 w) := by
      intro h; exact G.loopless.irrefl x.1 (Finset.mem_filter.mp h).2
    have hnbr_ins : insert x.1 (Finset.univ.filter (fun w => G.Adj x.1 w)) ⊆ compV c ∪ S := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩)
      · exact hnbr_sub hw'
    have hcard_ins : D + 1 ≤ (compV c).card + S.card := by
      calc D + 1 ≤ (Finset.univ.filter (fun w => G.Adj x.1 w)).card + 1 :=
            Nat.add_le_add_right (hdeg x.1 hxT) 1
        _ = (insert x.1 (Finset.univ.filter (fun w => G.Adj x.1 w))).card :=
            (Finset.card_insert_of_notMem hx_not_nbr).symm
        _ ≤ (compV c ∪ S).card := Finset.card_le_card hnbr_ins
        _ ≤ (compV c).card + S.card := Finset.card_union_le _ _
    omega
  have hsum : goodF.card * max 1 (D + 1 - S.card) ≤ (Finset.univ \ S).card := by
    calc goodF.card * max 1 (D + 1 - S.card)
        = ∑ _c ∈ goodF, max 1 (D + 1 - S.card) := by simp
      _ ≤ ∑ c ∈ goodF, (compV c).card := Finset.sum_le_sum hcomp_lb
      _ = (goodF.biUnion compV).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ \ S).card := Finset.card_le_card hsub_compl
  have hcompl_card : (Finset.univ \ S).card + S.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  rw [← hgood_card]
  omega

lemma parabola_contradiction_d0 {h m s r : ℕ} (hm : 2 * m ≤ h) (hs : 1 ≤ s) (hr : s + 1 ≤ r)
    (hpack : r * max 1 (h - m + 1 - s) + s ≤ h) : False := by
  by_cases h1 : s ≤ h - m
  · have hmax : max 1 (h - m + 1 - s) = h - m + 1 - s := by omega
    rw [hmax] at hpack
    have hmul : (s + 1) * (h - m + 1 - s) ≤ r * (h - m + 1 - s) := Nat.mul_le_mul_right _ hr
    have hle : (s + 1) * (h - m + 1 - s) + s ≤ h := by omega
    zify [show s ≤ h - m + 1 by omega, show m ≤ h by omega] at hle hm hs h1
    nlinarith
  · have hmax : max 1 (h - m + 1 - s) = 1 := by omega
    rw [hmax, mul_one] at hpack
    omega

lemma parabola_contradiction_d1 {h m s r : ℕ} (hm : 2 * m + 1 ≤ h) (hr : s + 2 ≤ r)
    (hpack : r * max 1 (h - m - s) + s ≤ h) : False := by
  by_cases h1 : s + 1 ≤ h - m
  · have hmax : max 1 (h - m - s) = h - m - s := by omega
    rw [hmax] at hpack
    have hmul : (s + 2) * (h - m - s) ≤ r * (h - m - s) := Nat.mul_le_mul_right _ hr
    have hle : (s + 2) * (h - m - s) + s ≤ h := by omega
    zify [show s ≤ h - m by omega, show m ≤ h by omega] at hle hm h1
    nlinarith
  · have hmax : max 1 (h - m - s) = 1 := by omega
    rw [hmax, mul_one] at hpack
    omega

/- ============================================================================
   SECTION 4: THE CORE OPT-MCVC THEOREM (GENERAL `m`-COLORING OF `H_{≥3}`)
   ============================================================================ -/

/-- The 2-edge complement graph `G_2 = K_n \ ⋃_{B ∈ H_large} K_B` of a linear family of large blocks. -/
private def compGraph {n : ℕ} (H_large : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∀ B ∈ H_large, ¬ (u ∈ B ∧ v ∈ B)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun B hB ⟨hv, hu⟩ => h B hB ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Vertex excess `ex(v) = ∑_{B ∈ H_large, v ∈ B} (|B| - 2)`. -/
private def largeExcess {n : ℕ} (H_large : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  ∑ B ∈ H_large.filter (fun B => v ∈ B), (B.card - 2)

lemma compGraph_deg_identity {n : ℕ} (_hn : 1 ≤ n)
    (H_large : Finset (Finset (Fin n)))
    (hsize : ∀ B ∈ H_large, 3 ≤ B.card)
    (hlin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (v : Fin n) :
    (Finset.univ.filter (fun w => (compGraph H_large).Adj v w)).card +
      (H_large.filter (fun B => v ∈ B)).card + largeExcess H_large v = n - 1 := by
  set Iv := H_large.filter (fun B => v ∈ B)
  set Nv := Finset.univ.filter (fun w => (compGraph H_large).Adj v w)
  set Bv := Iv.biUnion (fun B => B.erase v)
  have hdisj_Iv : (Iv : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
    intro B₁ h₁ B₂ h₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw₁).1
    have hsub : ({w, v} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw₁).2, (Finset.mem_erase.mp hw₂).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
    have h2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card hsub
    have h1 := hlin B₁ (Finset.mem_filter.mp h₁).1 B₂ (Finset.mem_filter.mp h₂).1 hne
    omega
  have hdisj_NB : Disjoint Nv Bv := by
    rw [Finset.disjoint_left]
    intro w hwN hwB
    obtain ⟨B, hBIv, hwBe⟩ := Finset.mem_biUnion.mp hwB
    exact (Finset.mem_filter.mp hwN).2.2 B (Finset.mem_filter.mp hBIv).1
      ⟨(Finset.mem_filter.mp hBIv).2, (Finset.mem_erase.mp hwBe).2⟩
  have hunion : Nv ∪ Bv = Finset.univ.erase v := by
    ext w
    simp only [Nv, Bv, Iv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro (hadj | ⟨B, _, hwv, _⟩)
      · exact ⟨hadj.1.symm, trivial⟩
      · exact ⟨hwv, trivial⟩
    · rintro ⟨hwv, _⟩
      by_cases hex : ∃ B ∈ H_large, v ∈ B ∧ w ∈ B
      · obtain ⟨B, hB, hvB, hwB⟩ := hex
        exact Or.inr ⟨B, ⟨hB, hvB⟩, hwv, hwB⟩
      · push Not at hex
        exact Or.inl ⟨hwv.symm, fun B hB ⟨hvB, hwB⟩ => hex B hB hvB hwB⟩
  have hBv_card : Bv.card = Iv.card + largeExcess H_large v := by
    rw [Finset.card_biUnion hdisj_Iv, largeExcess]
    have hconst : Iv.card = ∑ _B ∈ Iv, 1 := by simp
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
    have hB3 : 3 ≤ B.card := hsize B (Finset.mem_filter.mp hB).1
    rw [Finset.card_erase_of_mem hvB]
    omega
  have htot := Finset.card_union_of_disjoint hdisj_NB
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- A valid tuple of `m` edge-disjoint matchings `N_0, ..., N_{m-1}` in `compGraph H_large`
avoiding the color supports `S c`. -/
private structure ValidMatchings {n m : ℕ} (H_large : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n)) where
  N : Fin m → Fin n → Option (Fin n)
  isMatch : ∀ c : Fin m, IsMatchFn (compGraph H_large) (N c)
  avoids : ∀ (c : Fin m) (u : Fin n), u ∈ S c → N c u = none
  edgeDisj : ∀ (c₁ c₂ : Fin m) (u v : Fin n), N c₁ u = some v → N c₂ u = some v → c₁ = c₂

private def resDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => (compGraph H_large).Adj v w ∧
    ∀ c : Fin m, F.N c v ≠ some w)).card

private def totalCov {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) : ℕ :=
  ∑ c : Fin m, coveredCount (F.N c)

private def sumSqResDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) : ℕ :=
  ∑ v : Fin n, (resDeg F v) * (resDeg F v)

private def fDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun c : Fin m => (F.N c v).isSome)).card

private def missCount {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun c : Fin m => v ∉ S c ∧ (F.N c v).isNone)).card

lemma resDeg_add_fDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) :
    resDeg F v + fDeg F v = (Finset.univ.filter (fun w => (compGraph H_large).Adj v w)).card := by
  set AllW := Finset.univ.filter (fun w => (compGraph H_large).Adj v w)
  set RemW := Finset.univ.filter (fun w => (compGraph H_large).Adj v w ∧ ∀ c : Fin m, F.N c v ≠ some w)
  set UsedW := AllW.filter (fun w => ∃ c : Fin m, F.N c v = some w)
  have hpart : RemW.card + UsedW.card = AllW.card := by
    have hdisj : Disjoint RemW UsedW := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp h2).2
      exact (Finset.mem_filter.mp h1).2.2 c hc
    have hunion : RemW ∪ UsedW = AllW := by
      ext w; simp only [RemW, UsedW, AllW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : ∃ c : Fin m, F.N c v = some w
      · tauto
      · push Not at h; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  set CovC := Finset.univ.filter (fun c : Fin m => (F.N c v).isSome)
  have hbij : CovC.card = UsedW.card := by
    refine Finset.card_bij (fun c hc => (F.N c v).get (Finset.mem_filter.mp hc).2) ?_ ?_ ?_
    · intro c hc
      have hsome : F.N c v = some ((F.N c v).get (Finset.mem_filter.mp hc).2) := (Option.some_get _).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.isMatch c v _ hsome).1⟩, ⟨c, hsome⟩⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : F.N c₁ v = some ((F.N c₁ v).get (Finset.mem_filter.mp hc₁).2) := (Option.some_get _).symm
      have h2 : F.N c₂ v = some ((F.N c₁ v).get (Finset.mem_filter.mp hc₁).2) := by
        rw [heq]; exact (Option.some_get _).symm
      exact F.edgeDisj c₁ c₂ v _ h1 h2
    · intro w hw
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hw).2
      have hsc : (F.N c v).isSome := by rw [hc]; rfl
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩, ?_⟩
      exact Option.some.inj ((Option.some_get hsc).trans hc)
  change RemW.card + CovC.card = AllW.card
  omega

lemma fDeg_add_missCount {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) :
    fDeg F v + missCount F v + (Finset.univ.filter (fun c : Fin m => v ∈ S c)).card = m := by
  set A := Finset.univ.filter (fun c : Fin m => (F.N c v).isSome)
  set B := Finset.univ.filter (fun c : Fin m => v ∉ S c ∧ (F.N c v).isNone)
  set C := Finset.univ.filter (fun c : Fin m => v ∈ S c)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2.2
    cases h : F.N c v <;> simp [h] at a b
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have hvS : v ∈ S c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have ha' := (Finset.mem_filter.mp ha).2
      rw [F.avoids c v hvS] at ha'; simp at ha'
    · exact (Finset.mem_filter.mp hb).2.1 hvS
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext c; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hvS : v ∈ S c
    · exact Or.inr hvS
    · exact Or.inl (by cases h : F.N c v <;> simp [hvS])
  have hcard := Finset.card_union_of_disjoint hABC
  rw [Finset.card_union_of_disjoint hAB, hunion, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

lemma resDeg_excess_conservation {n m : ℕ} (hm_lt : m + 1 ≤ n)
    (H_large : Finset (Finset (Fin n)))
    (hsize : ∀ B ∈ H_large, 3 ≤ B.card)
    (hlin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (colL : H_large → Fin m)
    (hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ c, S c = (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1))
    (F : ValidMatchings H_large S) (v : Fin n) :
    resDeg F v + largeExcess H_large v = (n - m - 1) + missCount F v := by
  have hd3_eq : (Finset.univ.filter (fun c : Fin m => v ∈ S c)).card =
      (H_large.filter (fun B => v ∈ B)).card := by
    symm
    refine Finset.card_bij (fun B hB => colL ⟨B, (Finset.mem_filter.mp hB).1⟩) ?_ ?_ ?_
    · intro B hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hS]
      exact Finset.mem_biUnion.mpr ⟨⟨B, (Finset.mem_filter.mp hB).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp hB).2⟩
    · intro B₁ h₁ B₂ h₂ heq
      by_contra hne
      exact hcolL ⟨B₁, (Finset.mem_filter.mp h₁).1⟩ ⟨B₂, (Finset.mem_filter.mp h₂).1⟩
        (fun h => hne (congrArg Subtype.val h))
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩⟩ heq
    · intro c hc
      have hvS : v ∈ S c := (Finset.mem_filter.mp hc).2
      rw [hS] at hvS
      obtain ⟨B, hBf, hvB⟩ := Finset.mem_biUnion.mp hvS
      exact ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hvB⟩, (Finset.mem_filter.mp hBf).2⟩
  have h1 := compGraph_deg_identity (by omega) H_large hsize hlin v
  have h2 := resDeg_add_fDeg F v
  have h3 := fDeg_add_missCount F v
  omega

private def colorGraph {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (c : Fin m) : SimpleGraph {v : Fin n // v ∉ S c} where
  Adj u v := (compGraph H_large).Adj u.1 v.1 ∧ ∀ c' : Fin m, c' ≠ c → F.N c' u.1 ≠ some v.1
  symm := ⟨fun u v ⟨hadj, h⟩ => ⟨hadj.symm, fun c' hne hv => h c' hne (F.isMatch c' v.1 u.1 hv).2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def restrictMatch {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (c : Fin m) :
    {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c} :=
  fun u => match h : F.N c u.1 with
    | none => none
    | some v => some ⟨v, fun hvS => by
        have hback := (F.isMatch c u.1 v h).2
        rw [F.avoids c v hvS] at hback; cases hback⟩

lemma isMatchFn_restrictMatch {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m) :
    IsMatchFn (colorGraph F c) (restrictMatch F c) := by
  intro u v huv
  dsimp only [restrictMatch] at huv
  split at huv
  · cases huv
  · rename_i w hw
    have hvw : v.1 = w := (congrArg Subtype.val (Option.some.inj huv)).symm
    have hcw : F.N c u.1 = some v.1 := hvw ▸ hw
    refine ⟨⟨(F.isMatch c u.1 v.1 hcw).1, fun c' hne h' => hne (F.edgeDisj c' c u.1 v.1 h' hcw)⟩, ?_⟩
    have hback := (F.isMatch c u.1 v.1 hcw).2
    dsimp only [restrictMatch]
    split
    · rename_i hnone; rw [hnone] at hback; cases hback
    · rename_i w' hw'; congr 1; apply Subtype.ext
      exact Option.some.inj (hw'.symm.trans hback)

private def replaceColor {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g) : ValidMatchings H_large S where
  N c' u := if c' = c then
      if hu : u ∉ S c then (g ⟨u, hu⟩).map Subtype.val else none
    else F.N c' u
  isMatch c' := by
    intro u v huv
    by_cases hc' : c' = c
    · subst hc'
      simp only [ite_true] at huv ⊢
      split_ifs at huv with hu
      cases hgu : g ⟨u, hu⟩ with
      | none => rw [hgu] at huv; simp at huv
      | some w =>
        rw [hgu] at huv
        have hvw : w.1 = v := Option.some.inj (by simpa using huv)
        have hstep := hg ⟨u, hu⟩ w hgu
        refine ⟨hvw ▸ hstep.1.1, ?_⟩
        rw [dif_pos (hvw ▸ w.2)]
        have hweq : (⟨v, hvw ▸ w.2⟩ : {z : Fin n // z ∉ S c'}) = w := Subtype.ext hvw.symm
        rw [hweq, hstep.2]
        rfl
    · simp only [if_neg hc'] at huv ⊢
      exact F.isMatch c' u v huv
  avoids c' u huS := by
    by_cases hc' : c' = c
    · subst hc'; simp [huS]
    · simp only [if_neg hc']; exact F.avoids c' u huS
  edgeDisj c₁ c₂ u v h1 h2 := by
    by_cases hc₁ : c₁ = c <;> by_cases hc₂ : c₂ = c
    · exact hc₁.trans hc₂.symm
    · subst hc₁
      simp only [ite_true] at h1
      simp only [if_neg hc₂] at h2
      split_ifs at h1 with hu
      cases hgu : g ⟨u, hu⟩ with
      | none => rw [hgu] at h1; simp at h1
      | some w =>
        rw [hgu] at h1
        have hvw : w.1 = v := Option.some.inj (by simpa using h1)
        exact ((hg ⟨u, hu⟩ w hgu).1.2 c₂ hc₂ (hvw ▸ h2)).elim
    · subst hc₂
      simp only [if_neg hc₁] at h1
      simp only [ite_true] at h2
      split_ifs at h2 with hu
      cases hgu : g ⟨u, hu⟩ with
      | none => rw [hgu] at h2; simp at h2
      | some w =>
        rw [hgu] at h2
        have hvw : w.1 = v := Option.some.inj (by simpa using h2)
        exact ((hg ⟨u, hu⟩ w hgu).1.2 c₁ hc₁ (hvw ▸ h1)).elim
    · simp only [if_neg hc₁] at h1
      simp only [if_neg hc₂] at h2
      exact F.edgeDisj c₁ c₂ u v h1 h2

lemma coveredCount_replaceColor {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g) :
    coveredCount ((replaceColor F c g hg).N c) = coveredCount g := by
  unfold coveredCount
  symm
  refine Finset.card_bij (fun (u : {v : Fin n // v ∉ S c}) _ => u.1) ?_ ?_ ?_
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [replaceColor]
    rw [if_pos rfl, dif_pos u.2]
    have hgu := (Finset.mem_filter.mp hu).2
    cases h : g u <;> simp [h] at hgu ⊢
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    dsimp only [replaceColor] at hv'
    rw [if_pos rfl] at hv'
    by_cases hvs : v ∉ S c
    · rw [dif_pos hvs] at hv'
      refine ⟨⟨v, hvs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      cases h : g ⟨v, hvs⟩ <;> simp [h] at hv' ⊢
    · rw [dif_neg hvs] at hv'; simp at hv'

lemma coveredCount_restrictMatch {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m) :
    coveredCount (restrictMatch F c) = coveredCount (F.N c) := by
  unfold coveredCount
  refine Finset.card_bij (fun (u : {v : Fin n // v ∉ S c}) _ => u.1) ?_ ?_ ?_
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [restrictMatch] at h
    split at h <;> simp_all
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hvs : v ∉ S c := fun h => by rw [F.avoids c v h] at hv'; simp at hv'
    refine ⟨⟨v, hvs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    dsimp only [restrictMatch]
    split <;> simp_all

lemma totalCov_replaceColor_eq {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g) :
    totalCov (replaceColor F c g hg) + coveredCount (restrictMatch F c) =
      totalCov F + coveredCount g := by
  unfold totalCov
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hrest : ∑ c' ∈ Finset.univ.erase c, coveredCount ((replaceColor F c g hg).N c') =
      ∑ c' ∈ Finset.univ.erase c, coveredCount (F.N c') := by
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
    congr 1; funext v; dsimp only [replaceColor]; rw [if_neg hne]
  rw [hrest, coveredCount_replaceColor, coveredCount_restrictMatch]
  omega

lemma colorGraph_deg_ge {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (u : {v : Fin n // v ∉ S c}) :
    resDeg F u.1 + (if (restrictMatch F c u).isSome then 1 else 0) ≤
      (Finset.univ.filter (fun w => (colorGraph F c).Adj u w)).card + (S c).card := by
  set N_rem := Finset.univ.filter (fun w : Fin n => (compGraph H_large).Adj u.1 w ∧
    ∀ c' : Fin m, F.N c' u.1 ≠ some w)
  set N_all := Finset.univ.filter (fun w : Fin n => (compGraph H_large).Adj u.1 w ∧
    ∀ c' : Fin m, c' ≠ c → F.N c' u.1 ≠ some w)
  set N_Gc := Finset.univ.filter (fun w : {v : Fin n // v ∉ S c} => (colorGraph F c).Adj u w)
  have h_all_ge : resDeg F u.1 + (if (restrictMatch F c u).isSome then 1 else 0) ≤ N_all.card := by
    by_cases hcov : (restrictMatch F c u).isSome
    · rw [if_pos hcov]
      have hcovF : (F.N c u.1).isSome := by
        dsimp only [restrictMatch] at hcov; split at hcov <;> simp_all
      set w0 := (F.N c u.1).get hcovF
      have hw0 : F.N c u.1 = some w0 := (Option.some_get hcovF).symm
      have hw0_not : w0 ∉ N_rem := fun h => (Finset.mem_filter.mp h).2.2 c hw0
      have hsub : insert w0 N_rem ⊆ N_all := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.isMatch c u.1 w0 hw0).1,
            fun c' hne h' => hne (F.edgeDisj c' c u.1 w0 h' hw0)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwr).2.1,
            fun c' _ => (Finset.mem_filter.mp hwr).2.2 c'⟩
      calc resDeg F u.1 + 1 = (insert w0 N_rem).card := (Finset.card_insert_of_notMem hw0_not).symm
        _ ≤ N_all.card := Finset.card_le_card hsub
    · rw [if_neg hcov, add_zero]
      have hsub : N_rem ⊆ N_all := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1,
          fun c' _ => (Finset.mem_filter.mp hw).2.2 c'⟩
      exact Finset.card_le_card hsub
  have hsub2 : N_all ⊆ N_Gc.image Subtype.val ∪ S c := by
    intro w hw
    by_cases hwS : w ∈ S c
    · exact Finset.mem_union_right _ hwS
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
  have h2 : N_all.card ≤ N_Gc.card + (S c).card := by
    calc N_all.card ≤ (N_Gc.image Subtype.val ∪ S c).card := Finset.card_le_card hsub2
      _ ≤ (N_Gc.image Subtype.val).card + (S c).card := Finset.card_union_le _ _
      _ ≤ N_Gc.card + (S c).card := Nat.add_le_add_right Finset.card_image_le _
  omega

lemma block_pair_excess_ineq {r a b Bcard : ℕ} (hr : 1 ≤ r) (hbr : b ≤ r) (hab : a + b ≤ Bcard) :
    (r + 1) * b * (a - 1) ≤ r * a * (Bcard - 2) := by
  by_cases ha2 : a ≤ 1
  · have : a - 1 = 0 := by omega
    rw [this, mul_zero]; exact Nat.zero_le _
  by_cases hb0 : b = 0
  · subst hb0; simp
  have h1 : 2 ≤ a := by omega
  have h2 : 1 ≤ b := by omega
  have hB : a + b - 2 ≤ Bcard - 2 := by omega
  suffices h : (r + 1) * b * (a - 1) ≤ r * a * (a + b - 2) by
    exact h.trans (Nat.mul_le_mul_left (r * a) hB)
  zify [show 1 ≤ a by omega, show 2 ≤ a + b by omega] at hr hbr h1 h2 ⊢
  by_cases har : (a : ℤ) ≤ r + 1
  · have ht1 : (0 : ℤ) ≤ r * (a * (a - 2)) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have ht2 : (0 : ℤ) ≤ b * (r + 1 - a) := mul_nonneg (by omega) (by omega)
    linarith
  · have hstep : (r : ℤ) * (r + 1 - a) ≤ b * (r + 1 - a) := by nlinarith
    have hquad : (0 : ℤ) ≤ r * ((a - 1) * (a - 2) + (r - 1)) :=
      mul_nonneg (by omega) (by nlinarith)
    linarith

lemma sumSqResDeg_swap_lt {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g)
    (x y : {v : Fin n // v ∉ S c}) (hyx : y ≠ x)
    (hx_old : (restrictMatch F c x).isNone) (hy_old : (restrictMatch F c y).isSome)
    (hx_new : (g x).isSome) (hy_new : (g y).isNone)
    (hother : ∀ v : {v : Fin n // v ∉ S c}, v ≠ x → v ≠ y →
      ((g v).isSome ↔ (restrictMatch F c v).isSome))
    (hdeg_gap : resDeg F y.1 + 2 ≤ resDeg F x.1) :
    sumSqResDeg (replaceColor F c g hg) < sumSqResDeg F := by
  set F' := replaceColor F c g hg
  have hdiff_fDeg : ∀ v : Fin n,
      (v = x.1 → fDeg F' v = fDeg F v + 1) ∧
      (v = y.1 → fDeg F v = fDeg F' v + 1) ∧
      (v ≠ x.1 → v ≠ y.1 → fDeg F' v = fDeg F v) := by
    intro v
    have hother_c : ∀ c' ∈ Finset.univ.erase c,
        ((F'.N c' v).isSome ↔ (F.N c' v).isSome) := by
      intro c' hc'
      have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
      dsimp only [F', replaceColor]; rw [if_neg hne]
    have hfDeg_split : ∀ (G' : ValidMatchings H_large S),
        fDeg G' v = (if (G'.N c v).isSome then 1 else 0) +
          ((Finset.univ.erase c).filter (fun c' => (G'.N c' v).isSome)).card := by
      intro G'
      unfold fDeg
      have h1 : Finset.univ.filter (fun c' : Fin m => (G'.N c' v).isSome) =
          (if (G'.N c v).isSome then {c} else ∅) ∪
            (Finset.univ.erase c).filter (fun c' => (G'.N c' v).isSome) := by
        ext c'; by_cases hc' : c' = c
        · subst hc'; by_cases hs : (G'.N c' v).isSome <;> simp [hs]
        · by_cases hs : (G'.N c v).isSome <;> simp [hs, hc']
      rw [h1, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp [Finset.disjoint_left]
    have hrest_eq : ((Finset.univ.erase c).filter (fun c' => (F'.N c' v).isSome)).card =
        ((Finset.univ.erase c).filter (fun c' => (F.N c' v).isSome)).card := by
      congr 1; ext c'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hother_c c' h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hother_c c' h1).mpr h2⟩⟩
    have hF_c_iff : ∀ (u : {z : Fin n // z ∉ S c}), ((F.N c u.1).isSome ↔ (restrictMatch F c u).isSome) := by
      intro u; dsimp only [restrictMatch]; split <;> simp_all
    have hF'_c_iff : ∀ (u : {z : Fin n // z ∉ S c}), ((F'.N c u.1).isSome ↔ (g u).isSome) := by
      intro u; dsimp only [F', replaceColor]; rw [if_pos rfl, dif_pos u.2]
      cases g u <;> simp
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [hfDeg_split F', hfDeg_split F, hrest_eq]
      have h1 : (F'.N c x.1).isSome := (hF'_c_iff x).mpr hx_new
      have h2 : ¬ (F.N c x.1).isSome := fun h => by
        have := (hF_c_iff x).mp h; cases hr : restrictMatch F c x <;> simp [hr] at this hx_old
      rw [if_pos h1, if_neg h2]; omega
    · rintro rfl
      rw [hfDeg_split F', hfDeg_split F, hrest_eq]
      have h1 : ¬ (F'.N c y.1).isSome := fun h => by
        have := (hF'_c_iff y).mp h; cases hg' : g y <;> simp [hg'] at this hy_new
      have h2 : (F.N c y.1).isSome := (hF_c_iff y).mpr hy_old
      rw [if_neg h1, if_pos h2]; omega
    · intro hvx hvy
      rw [hfDeg_split F', hfDeg_split F, hrest_eq]
      by_cases hvS : v ∈ S c
      · have h1 : ¬ (F'.N c v).isSome := by rw [F'.avoids c v hvS]; simp
        have h2 : ¬ (F.N c v).isSome := by rw [F.avoids c v hvS]; simp
        rw [if_neg h1, if_neg h2]
      · have hiff : (F'.N c v).isSome ↔ (F.N c v).isSome :=
          (hF'_c_iff ⟨v, hvS⟩).trans ((hother ⟨v, hvS⟩ (fun h => hvx (congrArg Subtype.val h))
            (fun h => hvy (congrArg Subtype.val h))).trans (hF_c_iff ⟨v, hvS⟩).symm)
        by_cases h1 : (F.N c v).isSome
        · rw [if_pos (hiff.mpr h1), if_pos h1]
        · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]
  have hres_x : resDeg F' x.1 + 1 = resDeg F x.1 := by
    have a := resDeg_add_fDeg F' x.1; have b := resDeg_add_fDeg F x.1
    have c' := (hdiff_fDeg x.1).1 rfl; omega
  have hres_y : resDeg F' y.1 = resDeg F y.1 + 1 := by
    have a := resDeg_add_fDeg F' y.1; have b := resDeg_add_fDeg F y.1
    have c' := (hdiff_fDeg y.1).2.1 rfl; omega
  have hres_other : ∀ v : Fin n, v ≠ x.1 → v ≠ y.1 → resDeg F' v = resDeg F v := by
    intro v hvx hvy
    have a := resDeg_add_fDeg F' v; have b := resDeg_add_fDeg F v
    have c' := (hdiff_fDeg v).2.2 hvx hvy; omega
  have hne_val : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
  unfold sumSqResDeg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x.1)]
  have hy_mem : y.1 ∈ Finset.univ.erase x.1 := Finset.mem_erase.mpr ⟨hne_val, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hy_mem, ← Finset.add_sum_erase _ _ hy_mem]
  have hrest_sq : ∑ v ∈ (Finset.univ.erase x.1).erase y.1, resDeg F' v * resDeg F' v =
      ∑ v ∈ (Finset.univ.erase x.1).erase y.1, resDeg F v * resDeg F v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvy : v ≠ y.1 := (Finset.mem_erase.mp hv).1
    have hvx : v ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [hres_other v hvx hvy]
  rw [hrest_sq]
  nlinarith

/- ### Modularized Helpers for Place 1, Place 2, and Place 3 of Opt-MCVC -/

private lemma card_compl_subtype {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {v : Fin n // v ∉ S} = n - S.card := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun v : Fin n => v ∉ S) = Finset.univ \ S := by ext v; simp
  rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- **Place 1 Helper:** For an optimal `F` and an overloaded vertex `x0` with free color `c`,
there exists a connected component `Kx ⊆ univ \ S c` of `colorGraph F c` containing `x0` such that:
- `|Kx| ≥ (n - |S c|) - m + 1`,
- every `v ∈ Kx` has `resDeg F v ≥ n - m - 1`,
- `Kx` is closed under `colorGraph F c`-adjacency. -/
private lemma opt_place1_component {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S)
    (hF_max : ∀ F' : ValidMatchings H_large S, totalCov F' ≤ totalCov F)
    (hF_minSq : ∀ F' : ValidMatchings H_large S, totalCov F' = totalCov F → sumSqResDeg F ≤ sumSqResDeg F')
    (c : Fin m) (hcap_c : 2 * m + (S c).card + 1 ≤ n)
    (x0 : Fin n) (hx0_notS : x0 ∉ S c) (hx0_none : (F.N c x0).isNone)
    (hx0_deg : n - m - 1 < resDeg F x0) :
    ∃ Kx : Finset (Fin n),
      Kx ⊆ Finset.univ \ S c ∧
      x0 ∈ Kx ∧
      (n - (S c).card) - m + 1 ≤ Kx.card ∧
      (∀ v ∈ Kx, n - m - 1 ≤ resDeg F v) ∧
      (∀ u ∈ Kx, ∀ v : Fin n, v ∉ S c → (compGraph H_large).Adj u v →
        (∀ c' : Fin m, c' ≠ c → F.N c' u ≠ some v) → v ∈ Kx) := by
  let Uc := {v : Fin n // v ∉ S c}
  let Gc := colorGraph F c
  set fc := restrictMatch F c
  have hfc : IsMatchFn Gc fc := isMatchFn_restrictMatch F c
  let x : Uc := ⟨x0, hx0_notS⟩
  have hx_none : (fc x).isNone := by
    dsimp only [fc, restrictMatch]; split
    · rfl
    · rename_i w hw; rw [hw] at hx0_none; simp at hx0_none
  have hUc_card : Fintype.card Uc = n - (S c).card := card_compl_subtype (S c)
  let Tc : Finset Uc := Finset.univ.filter (fun u : Uc =>
    u = x ∨ ((fc u).isSome ∧ n - m - 1 ≤ resDeg F u.1))
  have hno_cover_Tc : ¬ ∃ g : Uc → Option Uc, IsMatchFn Gc g ∧
      (Tc.filter (fun u => (g u).isNone)).card ≤ 0 := by
    rintro ⟨g, hg, hcov0⟩
    have hgx : (g x).isSome := by
      by_contra hgn
      have hgn' : (g x).isNone := by cases h : g x <;> simp [h] at hgn ⊢
      have hxTc : x ∈ Tc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      have hpos : 1 ≤ (Tc.filter (fun u => (g u).isNone)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxTc, hgn'⟩⟩
      omega
    rcases swapComp_dichotomy hfc hg hx_none hgx with hlt | ⟨y, hyx, _, hy_old, hy_g_none, hcov_eq, hx_new, hy_new, hother⟩
    · have htot : totalCov (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) +
          coveredCount fc = totalCov F + coveredCount (swapComp fc g x) :=
        totalCov_replaceColor_eq F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)
      have hmax := hF_max (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x))
      omega
    · have hy_notTc : y ∉ Tc := by
        intro hyTc
        have hpos : 1 ≤ (Tc.filter (fun u => (g u).isNone)).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyTc, hy_g_none⟩⟩
        omega
      have hy_deg_lt : resDeg F y.1 + 2 ≤ resDeg F x.1 := by
        have hnot : ¬ (n - m - 1 ≤ resDeg F y.1) := fun h =>
          hy_notTc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hy_old, h⟩⟩)
        change resDeg F y.1 + 2 ≤ resDeg F x0
        omega
      have htot : totalCov (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) +
          coveredCount fc = totalCov F + coveredCount (swapComp fc g x) :=
        totalCov_replaceColor_eq F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)
      have htot_eq : totalCov (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) = totalCov F := by
        omega
      have hmin := hF_minSq (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) htot_eq
      have hstrict := sumSqResDeg_swap_lt F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)
        x y hyx hx_none hy_old hx_new hy_new hother hy_deg_lt
      omega
  have hex_viol : ∃ St : Finset Uc,
      let GS := ((⊤ : Gc.Subgraph).deleteVerts (St : Set Uc)).coe
      St.card < ({comp ∈ GS.oddComponents | ∀ u ∈ comp.supp, u.1 ∈ Tc}).ncard := by
    by_contra hno; push Not at hno
    exact hno_cover_Tc (tutte_involution_cover Gc Tc 0 (fun St => by simpa using hno St))
  obtain ⟨St, hSt⟩ := hex_viol
  have hTc_deg : ∀ u ∈ Tc, Fintype.card Uc - m ≤ (Finset.univ.filter (fun w => Gc.Adj u w)).card := by
    intro u hu
    have hdeg_ge : resDeg F u.1 + (if (fc u).isSome then 1 else 0) ≤
        (Finset.univ.filter (fun w => Gc.Adj u w)).card + (S c).card := colorGraph_deg_ge F c u
    rcases (Finset.mem_filter.mp hu).2 with rfl | ⟨hcov, hres⟩
    · change n - m - 1 < resDeg F x.1 at hx0_deg
      omega
    · rw [if_pos hcov] at hdeg_ge
      omega
  have hSt_empty : St = ∅ := by
    by_contra hne
    have hs1 : 1 ≤ St.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hpack := tutteset_component_size_bound Gc Tc St (Fintype.card Uc - m) hTc_deg
    exact parabola_contradiction_d0 (by omega : 2 * m ≤ Fintype.card Uc) hs1 (by omega) hpack
  subst hSt_empty
  set G0 := ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).coe
  have hgood_ne : ({comp ∈ G0.oddComponents | ∀ u ∈ comp.supp, u.1 ∈ Tc}).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have : (∅ : Finset Uc).card = 0 := Finset.card_empty
    omega
  obtain ⟨Kcomp, hKodd, hKTc⟩ := hgood_ne
  let Kx : Finset (Fin n) := Finset.univ.filter (fun v =>
    ∃ (hv : v ∉ S c) (hv0 : (⟨v, hv⟩ : Uc) ∈ ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).verts),
      (⟨⟨v, hv⟩, hv0⟩ : ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).verts) ∈ Kcomp.supp)
  have hKx_sub_Uc : Kx ⊆ Finset.univ \ S c := by
    intro v hv; obtain ⟨hvs, _, _⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvs⟩
  have hKx_in_Tc : ∀ v ∈ Kx, ∃ hv : v ∉ S c, (⟨v, hv⟩ : Uc) ∈ Tc := by
    intro v hv; obtain ⟨hvs, hv0, hmem⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨hvs, hKTc ⟨⟨v, hvs⟩, hv0⟩ hmem⟩
  have hKx_resDeg : ∀ v ∈ Kx, n - m - 1 ≤ resDeg F v := by
    intro v hv; obtain ⟨_, hvTc⟩ := hKx_in_Tc v hv
    rcases (Finset.mem_filter.mp hvTc).2 with hxeq | ⟨_, hres⟩
    · have hveq : v = x0 := congrArg Subtype.val hxeq; rw [hveq]; omega
    · exact hres
  have hKx_closed : ∀ u ∈ Kx, ∀ v : Fin n, v ∉ S c →
      (compGraph H_large).Adj u v → (∀ c' : Fin m, c' ≠ c → F.N c' u ≠ some v) → v ∈ Kx := by
    intro u hu v hvS hadj hno_other
    obtain ⟨huS, hu0, humem⟩ := (Finset.mem_filter.mp hu).2
    have hv0 : (⟨v, hvS⟩ : Uc) ∈ ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).verts :=
      ⟨trivial, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hv0, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at humem ⊢
    have hadj_Gc : Gc.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := ⟨hadj, hno_other⟩
    have hadj0 : G0.Adj ⟨⟨u, huS⟩, hu0⟩ ⟨⟨v, hvS⟩, hv0⟩ :=
      SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
        ⟨by simp, hu0.2, by simp, hv0.2, hadj_Gc⟩)
    exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj0).symm).trans humem
  have hKx_odd : Odd Kx.card := by
    have hcard_eq : Kx.card = Nat.card Kcomp.supp := by
      have h1 : Kx.card = Nat.card {v : Fin n // v ∈ Kx} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [h1]
      let lift : {v : Fin n // v ∈ Kx} → Kcomp.supp := fun v =>
        ⟨⟨⟨v.1, (Finset.mem_filter.mp v.2).2.choose⟩,
          (Finset.mem_filter.mp v.2).2.choose_spec.choose⟩,
          (Finset.mem_filter.mp v.2).2.choose_spec.choose_spec⟩
      have hbij : Function.Bijective lift := by
        constructor
        · intro a b hab; apply Subtype.ext; exact congrArg (fun z => z.1.1.1) hab
        · rintro ⟨⟨⟨v, hvS⟩, hv0⟩, hvmem⟩
          refine ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hv0, hvmem⟩⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl
      exact Nat.card_congr (Equiv.ofBijective lift hbij)
    rw [hcard_eq]; exact hKodd
  have hx0_mem_Kx : x0 ∈ Kx := by
    by_contra hx0_not
    have hpair : ∀ u ∈ Kx, ∃ v ∈ Kx, v ≠ u ∧ F.N c u = some v := by
      intro u hu
      obtain ⟨_, huTc⟩ := hKx_in_Tc u hu
      rcases (Finset.mem_filter.mp huTc).2 with hxeq | ⟨hcov, _⟩
      · have hux : u = x0 := congrArg Subtype.val hxeq
        exact (hx0_not (hux ▸ hu)).elim
      · have hcovF : (F.N c u).isSome := by
          dsimp only [fc, restrictMatch] at hcov; split at hcov <;> simp_all
        set v := (F.N c u).get hcovF
        have huv : F.N c u = some v := (Option.some_get hcovF).symm
        have hvS : v ∉ S c := fun h => by
          have hb := (F.isMatch c u v huv).2; rw [F.avoids c v h] at hb; cases hb
        have hvKx : v ∈ Kx := hKx_closed u hu v hvS (F.isMatch c u v huv).1
          (fun c' hne h' => hne (F.edgeDisj c' c u v h' huv))
        exact ⟨v, hvKx, (F.isMatch c u v huv).1.ne.symm, huv⟩
    let invol : Fin n → Fin n := fun u => if h : (F.N c u).isSome then (F.N c u).get h else u
    have hinv_mem : ∀ u ∈ Kx, invol u ∈ Kx ∧ invol u ≠ u ∧ invol (invol u) = u := by
      intro u hu
      obtain ⟨v, hvKx, hvu, huv⟩ := hpair u hu
      have hsu : (F.N c u).isSome := by rw [huv]; rfl
      have hinv_u : invol u = v := by
        dsimp only [invol]; rw [dif_pos hsu]
        exact Option.some.inj ((Option.some_get hsu).trans huv)
      have hvu_m : F.N c v = some u := (F.isMatch c u v huv).2
      have hsv : (F.N c v).isSome := by rw [hvu_m]; rfl
      have hinv_v : invol v = u := by
        dsimp only [invol]; rw [dif_pos hsv]
        exact Option.some.inj ((Option.some_get hsv).trans hvu_m)
      exact ⟨hinv_u ▸ hvKx, hinv_u ▸ hvu, by rw [hinv_u, hinv_v]⟩
    let Lo := Kx.filter (fun u => u < invol u)
    let Hi := Kx.filter (fun u => invol u < u)
    have hdisj : Disjoint Lo Hi := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : Lo ∪ Hi = Kx := by
      ext u; simp only [Lo, Hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        rcases lt_or_gt_of_ne (hinv_mem u hu).2.1.symm with hlt | hgt
        · exact Or.inl ⟨hu, hlt⟩
        · exact Or.inr ⟨hu, hgt⟩
    have hcard_eq : Lo.card = Hi.card := by
      refine Finset.card_bij (fun u _ => invol u) ?_ ?_ ?_
      · intro u hu
        have huKx := (Finset.mem_filter.mp hu).1
        refine Finset.mem_filter.mpr ⟨(hinv_mem u huKx).1, ?_⟩
        rw [(hinv_mem u huKx).2.2]; exact (Finset.mem_filter.mp hu).2
      · intro u₁ h₁ u₂ h₂ heq
        have a := (hinv_mem u₁ (Finset.mem_filter.mp h₁).1).2.2
        have b := (hinv_mem u₂ (Finset.mem_filter.mp h₂).1).2.2
        rw [← a, heq, b]
      · intro v hv
        have hvKx := (Finset.mem_filter.mp hv).1
        refine ⟨invol v, Finset.mem_filter.mpr ⟨(hinv_mem v hvKx).1, ?_⟩, (hinv_mem v hvKx).2.2⟩
        rw [(hinv_mem v hvKx).2.2]; exact (Finset.mem_filter.mp hv).2
    have heven : Kx.card = Lo.card + Lo.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    rcases hKx_odd with ⟨k, hk⟩; omega
  have hKx_size_ge : (n - (S c).card) - m + 1 ≤ Kx.card := by
    have hdeg_x := hTc_deg x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
    rw [hUc_card] at hdeg_x
    let Nbrs := Finset.univ.filter (fun w : Uc => Gc.Adj x w)
    have hsub : insert x0 (Nbrs.image Subtype.val) ⊆ Kx := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hx0_mem_Kx
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
        have hadj := (Finset.mem_filter.mp hw).2
        exact hKx_closed x0 hx0_mem_Kx w.1 w.2 hadj.1 hadj.2
    have hx0_not_img : x0 ∉ Nbrs.image Subtype.val := by
      intro h; obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
      have hwx : w = x := Subtype.ext hwv
      exact Gc.loopless.irrefl x (hwx ▸ (Finset.mem_filter.mp hw).2)
    have himg_card : (Nbrs.image Subtype.val).card = Nbrs.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    calc (n - (S c).card) - m + 1 ≤ Nbrs.card + 1 := Nat.add_le_add_right hdeg_x 1
      _ = (insert x0 (Nbrs.image Subtype.val)).card := by
          rw [Finset.card_insert_of_notMem hx0_not_img, himg_card]
      _ ≤ Kx.card := Finset.card_le_card hsub
  exact ⟨Kx, hKx_sub_Uc, hx0_mem_Kx, hKx_size_ge, hKx_resDeg, hKx_closed⟩

/-- **Place 2 Helper:** For an optimal `F`, any set `Kx` of vertices with `resDeg F v ≥ n - m - 1`,
and any color `c'` with `2*m + |S c'| + 1 ≤ n`, at most 1 vertex of `Kx` is missed by `F.N c'`. -/
private lemma opt_place2_miss_le_one {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S)
    (hF_max : ∀ F' : ValidMatchings H_large S, totalCov F' ≤ totalCov F)
    (hF_minSq : ∀ F' : ValidMatchings H_large S, totalCov F' = totalCov F → sumSqResDeg F ≤ sumSqResDeg F')
    (Kx : Finset (Fin n)) (hKx_resDeg : ∀ v ∈ Kx, n - m - 1 ≤ resDeg F v)
    (c' : Fin m) (hcap_c' : 2 * m + (S c').card + 1 ≤ n) :
    (Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)).card ≤ 1 := by
  let Uc' := {v : Fin n // v ∉ S c'}
  let Gc' := colorGraph F c'
  set fc' := restrictMatch F c'
  have hfc' : IsMatchFn Gc' fc' := isMatchFn_restrictMatch F c'
  have hUc'_card : Fintype.card Uc' = n - (S c').card := card_compl_subtype (S c')
  have hhc'_cap : 2 * m + 1 ≤ Fintype.card Uc' := by omega
  let A' : Finset Uc' := Finset.univ.filter (fun u : Uc' =>
    ((fc' u).isNone ∧ n - m - 1 ≤ resDeg F u.1) ∨
    ((fc' u).isSome ∧ n - m - 2 ≤ resDeg F u.1))
  have hA'_deg : ∀ u ∈ A', Fintype.card Uc' - m - 1 ≤
      (Finset.univ.filter (fun w => Gc'.Adj u w)).card := by
    intro u hu
    have hdeg_ge : resDeg F u.1 + (if (fc' u).isSome then 1 else 0) ≤
        (Finset.univ.filter (fun w => Gc'.Adj u w)).card + (S c').card := colorGraph_deg_ge F c' u
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, hres⟩ | ⟨hcov, hres⟩
    · omega
    · rw [if_pos hcov] at hdeg_ge
      omega
  have htutte1 : ∀ St' : Finset Uc',
      let GS' := ((⊤ : Gc'.Subgraph).deleteVerts (St' : Set Uc')).coe
      ({comp ∈ GS'.oddComponents | ∀ u ∈ comp.supp, u.1 ∈ A'}).ncard ≤ St'.card + 1 := by
    intro St'
    by_contra hgt; push Not at hgt
    have hpack := tutteset_component_size_bound Gc' A' St' (Fintype.card Uc' - m - 1) hA'_deg
    have harg : Fintype.card Uc' - m - 1 + 1 - St'.card = Fintype.card Uc' - m - St'.card := by omega
    rw [harg] at hpack
    exact parabola_contradiction_d1 hhc'_cap (by omega) hpack
  obtain ⟨g2, hg2, hg2_miss⟩ := tutte_involution_cover Gc' A' 1 htutte1
  by_contra hge2; push Not at hge2
  have hfc'_miss_ge2 : 2 ≤ (A'.filter (fun u => (fc' u).isNone)).card := by
    set Mv := Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)
    have hsub : Mv ⊆ (A'.filter (fun u => (fc' u).isNone)).image Subtype.val := by
      intro v hv
      obtain ⟨hvKx, hvS, hvN⟩ := Finset.mem_filter.mp hv
      have hnone : (fc' ⟨v, hvS⟩).isNone := by
        dsimp only [fc', restrictMatch]; split
        · rfl
        · rename_i w hw; rw [hw] at hvN; simp at hvN
      have hvA' : (⟨v, hvS⟩ : Uc') ∈ A' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hnone, hKx_resDeg v hvKx⟩⟩
      exact Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨hvA', hnone⟩, rfl⟩
    have hle : Mv.card ≤ (A'.filter (fun u => (fc' u).isNone)).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have hmax_c' : ∀ u : Uc', coveredCount (swapComp fc' g2 u) ≤ coveredCount fc' := by
    intro u
    have htot : totalCov (replaceColor F c' (swapComp fc' g2 u) (isMatchFn_swapComp hfc' hg2 u)) +
        coveredCount fc' = totalCov F + coveredCount (swapComp fc' g2 u) :=
      totalCov_replaceColor_eq F c' (swapComp fc' g2 u) (isMatchFn_swapComp hfc' hg2 u)
    have hmax := hF_max (replaceColor F c' (swapComp fc' g2 u) (isMatchFn_swapComp hfc' hg2 u))
    omega
  obtain ⟨z, y, hzA, hy_notA, hyz, hz_old, hy_old, hcov_eq, hz_new, hy_new, hother⟩ :=
    swapComp_pigeonhole hfc' hg2 hmax_c' A' (by omega)
  have hz_deg : n - m - 1 ≤ resDeg F z.1 := by
    rcases (Finset.mem_filter.mp hzA).2 with ⟨_, h⟩ | ⟨hcov, _⟩
    · exact h
    · exfalso; cases h : fc' z <;> simp [h] at hz_old hcov
  have hy_deg : resDeg F y.1 + 2 ≤ resDeg F z.1 := by
    have hnot : ¬ (n - m - 2 ≤ resDeg F y.1) := fun h =>
      hy_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hy_old, h⟩⟩)
    omega
  have htot : totalCov (replaceColor F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)) +
      coveredCount fc' = totalCov F + coveredCount (swapComp fc' g2 z) :=
    totalCov_replaceColor_eq F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)
  have htot_eq : totalCov (replaceColor F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)) = totalCov F := by
    omega
  have hmin := hF_minSq (replaceColor F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)) htot_eq
  have hstrict := sumSqResDeg_swap_lt F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)
    z y hyz hz_old hy_old hz_new hy_new hother hy_deg
  omega

/-- **Place 3 Helper:** Double-counting contradiction on `Rc × Kx`! -/
private lemma opt_place3_contra {n m : ℕ} (hm : 1 ≤ m)
    (H_large : Finset (Finset (Fin n)))
    (colL : H_large → Fin m)
    (hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ c, S c = (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1))
    (F : ValidMatchings H_large S)
    (c : Fin m) (hcap_c : 2 * m + (S c).card + 1 ≤ n)
    (hex_out_c : m ≤ ∑ v ∈ Finset.univ \ S c, largeExcess H_large v)
    (Kx : Finset (Fin n))
    (hKx_sub_Uc : Kx ⊆ Finset.univ \ S c)
    (hKx_size_ge : (n - (S c).card) - m + 1 ≤ Kx.card)
    (hKx_closed : ∀ u ∈ Kx, ∀ v : Fin n, v ∉ S c → (compGraph H_large).Adj u v →
      (∀ c' : Fin m, c' ≠ c → F.N c' u ≠ some v) → v ∈ Kx)
    (hsum_ex_Kx : ∑ v ∈ Kx, largeExcess H_large v ≤ m - 1) : False := by
  set Rc := (Finset.univ \ S c) \ Kx
  have hUc_fin : (Finset.univ \ S c).card = n - (S c).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  by_cases hRc0 : Rc.card = 0
  · have hRc_emp : Rc = ∅ := Finset.card_eq_zero.mp hRc0
    have hKx_eq : Kx = Finset.univ \ S c :=
      Finset.Subset.antisymm hKx_sub_Uc (Finset.sdiff_eq_empty_iff_subset.mp hRc_emp)
    rw [← hKx_eq] at hex_out_c
    omega
  · have hr1 : 1 ≤ Rc.card := by omega
    have hRc_add_Kx : Rc.card + Kx.card = n - (S c).card := by
      have h1 : Rc.card + Kx.card = (Finset.univ \ S c).card := Finset.card_sdiff_add_card_eq_card hKx_sub_Uc
      omega
    have hr_lt_m : Rc.card ≤ m - 1 := by omega
    have hpair_cov : ∀ w ∈ Rc, ∀ y ∈ Kx,
        ∃ β ∈ Finset.univ.erase c,
          (∃ B : H_large, colL B = β ∧ w ∈ B.1 ∧ y ∈ B.1) ∨ F.N β w = some y := by
      intro w hw y hy
      have hwUc : w ∈ Finset.univ \ S c := (Finset.mem_sdiff.mp hw).1
      have hwNotKx : w ∉ Kx := (Finset.mem_sdiff.mp hw).2
      have hwNotS : w ∉ S c := (Finset.mem_sdiff.mp hwUc).2
      have hwy : w ≠ y := fun h => hwNotKx (h ▸ hy)
      by_cases hadj : (compGraph H_large).Adj y w
      · by_cases hFother : ∃ β ∈ Finset.univ.erase c, F.N β y = some w
        · obtain ⟨β, hβ, hNy⟩ := hFother
          exact ⟨β, hβ, Or.inr (F.isMatch β y w hNy).2⟩
        · exfalso; push Not at hFother
          exact hwNotKx (hKx_closed y hy w hwNotS hadj
            (fun c' hne => hFother c' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
      · have hexB : ∃ B ∈ H_large, y ∈ B ∧ w ∈ B := by
          by_contra hno; push Not at hno
          exact hadj ⟨hwy.symm, fun B hB ⟨hyB, hwB⟩ => hno B hB hyB hwB⟩
        obtain ⟨B, hB, hyB, hwB⟩ := hexB
        let Bs : H_large := ⟨B, hB⟩
        have hne_c : colL Bs ≠ c := by
          intro hcol; apply hwNotS; rw [hS]
          exact Finset.mem_biUnion.mpr ⟨Bs, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcol⟩, hwB⟩
        exact ⟨colL Bs, Finset.mem_erase.mpr ⟨hne_c, Finset.mem_univ _⟩, Or.inl ⟨Bs, rfl, hwB, hyB⟩⟩
    let OtherB : Finset H_large := H_large.attach.filter (fun B => colL B ≠ c)
    have hrow_bound : ∀ w ∈ Rc, Kx.card ≤ (m - 1) +
        ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) := by
      intro w hw
      let covBy (β : Fin m) : Finset (Fin n) :=
        Kx.filter (fun y => (∃ B : H_large, colL B = β ∧ w ∈ B.1 ∧ y ∈ B.1) ∨ F.N β w = some y)
      have hcover_Kx : Kx ⊆ (Finset.univ.erase c).biUnion covBy := by
        intro y hy
        obtain ⟨β, hβ, hcov⟩ := hpair_cov w hw y hy
        exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨hy, hcov⟩⟩
      have hcov_card : ∀ β ∈ Finset.univ.erase c,
          (covBy β).card ≤ 1 + ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
            ((B.1 ∩ Kx).card - 1) := by
        intro β hβ
        by_cases hwSβ : w ∈ S β
        · have hwSβ' := hwSβ; rw [hS] at hwSβ'
          obtain ⟨B0, hB0f, hwB0⟩ := Finset.mem_biUnion.mp hwSβ'
          have hcol0 : colL B0 = β := (Finset.mem_filter.mp hB0f).2
          have hB0_mem : B0 ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_attach _ _, hcol0.symm ▸ (Finset.mem_erase.mp hβ).1⟩, hwB0⟩, hcol0⟩
          have hcov_sub : covBy β ⊆ B0.1 ∩ Kx := by
            intro y hy
            obtain ⟨hyKx, hdisj⟩ := Finset.mem_filter.mp hy
            rcases hdisj with ⟨B', hcol', hwB', hyB'⟩ | hNβ
            · have hBeq : B' = B0 := by
                by_contra hne
                exact hcolL B' B0 hne ⟨w, Finset.mem_inter.mpr ⟨hwB', hwB0⟩⟩ (hcol'.trans hcol0.symm)
              exact Finset.mem_inter.mpr ⟨hBeq ▸ hyB', hyKx⟩
            · rw [F.avoids β w hwSβ] at hNβ; cases hNβ
          have hsum_ge : (B0.1 ∩ Kx).card - 1 ≤
              ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
                ((B.1 ∩ Kx).card - 1) :=
            Finset.single_le_sum (f := fun B : H_large => (B.1 ∩ Kx).card - 1)
              (fun _ _ => Nat.zero_le _) hB0_mem
          have hle := Finset.card_le_card hcov_sub
          omega
        · have hcov_sub : covBy β ⊆ (F.N β w).toFinset := by
            intro y hy
            rcases (Finset.mem_filter.mp hy).2 with ⟨B', hcol', hwB', _⟩ | hNβ
            · exfalso; apply hwSβ; rw [hS]
              exact Finset.mem_biUnion.mpr ⟨B', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcol'⟩, hwB'⟩
            · simp [hNβ]
          calc (covBy β).card ≤ (F.N β w).toFinset.card := Finset.card_le_card hcov_sub
            _ ≤ 1 := option_toFinset_card_le_one _
            _ ≤ 1 + _ := Nat.le_add_right _ _
      calc Kx.card ≤ ((Finset.univ.erase c).biUnion covBy).card := Finset.card_le_card hcover_Kx
        _ ≤ ∑ β ∈ Finset.univ.erase c, (covBy β).card := Finset.card_biUnion_le
        _ ≤ ∑ β ∈ Finset.univ.erase c,
              (1 + ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
                ((B.1 ∩ Kx).card - 1)) := Finset.sum_le_sum hcov_card
        _ = (Finset.univ.erase c).card +
              ∑ β ∈ Finset.univ.erase c,
                ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
                  ((B.1 ∩ Kx).card - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = (m - 1) + ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) := by
            congr 1
            · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
            · rw [← Finset.sum_fiberwise_of_maps_to (g := colL)
                (fun B hB => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2, Finset.mem_univ _⟩)]
    have hdouble : Rc.card * Kx.card ≤ Rc.card * (m - 1) +
        ∑ B ∈ OtherB, (B.1 ∩ Rc).card * ((B.1 ∩ Kx).card - 1) := by
      calc Rc.card * Kx.card = ∑ _w ∈ Rc, Kx.card := by simp
        _ ≤ ∑ w ∈ Rc, ((m - 1) + ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1)) :=
            Finset.sum_le_sum hrow_bound
        _ = Rc.card * (m - 1) + ∑ w ∈ Rc, ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = Rc.card * (m - 1) + ∑ B ∈ OtherB, (B.1 ∩ Rc).card * ((B.1 ∩ Kx).card - 1) := by
            congr 1
            have hswap : ∑ w ∈ Rc, ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) =
                ∑ w ∈ Rc, ∑ B ∈ OtherB, (if w ∈ B.1 then (B.1 ∩ Kx).card - 1 else 0) :=
              Finset.sum_congr rfl fun w _ => by rw [Finset.sum_filter]
            rw [hswap, Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            congr 2; ext w; simp [Finset.mem_inter, and_comm]
    have hmul_sum : (Rc.card + 1) * (∑ B ∈ OtherB, (B.1 ∩ Rc).card * ((B.1 ∩ Kx).card - 1)) ≤
        Rc.card * ∑ B ∈ OtherB, (B.1 ∩ Kx).card * (B.1.card - 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ => ?_
      have hdisj_RK : Disjoint (B.1 ∩ Kx) (B.1 ∩ Rc) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have hab : (B.1 ∩ Kx).card + (B.1 ∩ Rc).card ≤ B.1.card := by
        rw [← Finset.card_union_of_disjoint hdisj_RK]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hbr : (B.1 ∩ Rc).card ≤ Rc.card := Finset.card_le_card Finset.inter_subset_right
      have hkey := block_pair_excess_ineq hr1 hbr hab
      linarith
    have hsum_ex_eq : ∑ B ∈ OtherB, (B.1 ∩ Kx).card * (B.1.card - 2) ≤ ∑ v ∈ Kx, largeExcess H_large v := by
      calc ∑ B ∈ OtherB, (B.1 ∩ Kx).card * (B.1.card - 2)
          ≤ ∑ B ∈ H_large.attach, (B.1 ∩ Kx).card * (B.1.card - 2) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ B ∈ H_large, (B ∩ Kx).card * (B.card - 2) :=
            Finset.sum_attach H_large (fun B => (B ∩ Kx).card * (B.card - 2))
        _ = ∑ B ∈ H_large, ∑ v ∈ Kx, (if v ∈ B then B.card - 2 else 0) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            congr 2; ext v; simp [Finset.mem_inter, and_comm]
        _ = ∑ v ∈ Kx, ∑ B ∈ H_large, (if v ∈ B then B.card - 2 else 0) := Finset.sum_comm
        _ = ∑ v ∈ Kx, largeExcess H_large v := by
            refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, largeExcess]
    have hcomb1 : Rc.card * ((Rc.card + 1) * Kx.card) ≤ Rc.card * ((Rc.card + 2) * (m - 1)) := by
      have h1 := Nat.mul_le_mul_left (Rc.card + 1) hdouble
      have h2 := Nat.mul_le_mul_left Rc.card (hsum_ex_eq.trans hsum_ex_Kx)
      linarith
    have hcomb2 : (Rc.card + 1) * Kx.card ≤ (Rc.card + 2) * (m - 1) :=
      Nat.le_of_mul_le_mul_left hcomb1 (by omega)
    have hhc_2m : 2 * m ≤ n - (S c).card := by omega
    zify [show 1 ≤ m by omega] at hcomb2 hhc_2m hRc_add_Kx hr1 hr_lt_m
    nlinarith

/-- **THE CORE OPT-MCVC THEOREM (General `m`-Coloring of `H_{≥3}`, All `n`):** -/
theorem opt_mcvc_exists_matchings {n m : ℕ} (hm : 1 ≤ m)
    (H_large : Finset (Finset (Fin n)))
    (hsize : ∀ B ∈ H_large, 3 ≤ B.card)
    (hlin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (colL : H_large → Fin m)
    (hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ c, S c = (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1))
    (hcap : ∀ c : Fin m, 2 * m + (S c).card + 1 ≤ n)
    (hex_out : ∀ c : Fin m, m ≤ ∑ v ∈ Finset.univ \ S c, largeExcess H_large v) :
    ∃ F : ValidMatchings H_large S, ∀ v : Fin n, resDeg F v ≤ n - m - 1 := by
  have hm_lt : m + 1 ≤ n := by have := hcap ⟨0, by omega⟩; omega
  let IsValidFn (N : Fin m → Fin n → Option (Fin n)) : Prop :=
    (∀ c, IsMatchFn (compGraph H_large) (N c)) ∧
    (∀ c u, u ∈ S c → N c u = none) ∧
    (∀ c₁ c₂ u v, N c₁ u = some v → N c₂ u = some v → c₁ = c₂)
  let ValidFinset := (Finset.univ : Finset (Fin m → Fin n → Option (Fin n))).filter IsValidFn
  have hzero_mem : (fun (_ : Fin m) (_ : Fin n) => (none : Option (Fin n))) ∈ ValidFinset := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro _ _ _ h; cases h
    · intro _ _ _; rfl
    · intro _ _ _ _ h; cases h
  let toVM (N : Fin m → Fin n → Option (Fin n)) (h : N ∈ ValidFinset) : ValidMatchings H_large S :=
    ⟨N, (Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1, (Finset.mem_filter.mp h).2.2.2⟩
  obtain ⟨Nmax, hNmax_mem, hNmax_opt⟩ :=
    Finset.exists_max_image ValidFinset (fun N => if h : N ∈ ValidFinset then totalCov (toVM N h) else 0)
      ⟨_, hzero_mem⟩
  let maxVal := totalCov (toVM Nmax hNmax_mem)
  let BestSet := ValidFinset.filter (fun N => ∃ h : N ∈ ValidFinset, totalCov (toVM N h) = maxVal)
  have hNmax_best : Nmax ∈ BestSet := Finset.mem_filter.mpr ⟨hNmax_mem, hNmax_mem, rfl⟩
  obtain ⟨Nstar, hNstar_best, hNstar_min⟩ :=
    Finset.exists_min_image BestSet (fun N => if h : N ∈ ValidFinset then sumSqResDeg (toVM N h) else 0)
      ⟨Nmax, hNmax_best⟩
  have hNstar_val : Nstar ∈ ValidFinset := (Finset.mem_filter.mp hNstar_best).1
  let F : ValidMatchings H_large S := toVM Nstar hNstar_val
  have hF_max : ∀ F' : ValidMatchings H_large S, totalCov F' ≤ totalCov F := by
    intro F'
    have hF'_mem : F'.N ∈ ValidFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, F'.isMatch, F'.avoids, F'.edgeDisj⟩
    have h1 := hNmax_opt F'.N hF'_mem
    simp only [dif_pos hF'_mem, dif_pos hNmax_mem] at h1
    obtain ⟨_, hFeq⟩ := (Finset.mem_filter.mp hNstar_best).2
    change totalCov (toVM F'.N hF'_mem) ≤ totalCov F
    exact h1.trans (le_of_eq hFeq.symm)
  have hF_minSq : ∀ F' : ValidMatchings H_large S, totalCov F' = totalCov F →
      sumSqResDeg F ≤ sumSqResDeg F' := by
    intro F' htot
    have hF'_mem : F'.N ∈ ValidFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, F'.isMatch, F'.avoids, F'.edgeDisj⟩
    obtain ⟨_, hFeq⟩ := (Finset.mem_filter.mp hNstar_best).2
    have hF'_best : F'.N ∈ BestSet := Finset.mem_filter.mpr ⟨hF'_mem, hF'_mem, htot.trans hFeq⟩
    have h1 := hNstar_min F'.N hF'_best
    simp only [dif_pos hNstar_val, dif_pos hF'_mem] at h1
    exact h1
  refine ⟨F, ?_⟩
  by_contra hbad; push Not at hbad
  obtain ⟨x0, hx0_deg⟩ := hbad
  have hcons_x0 := resDeg_excess_conservation hm_lt H_large hsize hlin colL hcolL S hS F x0
  have hmiss_pos : 1 ≤ missCount F x0 := by omega
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hmiss_pos
  have hx0_notS : x0 ∉ S c := (Finset.mem_filter.mp hc_mem).2.1
  have hx0_none : (F.N c x0).isNone := (Finset.mem_filter.mp hc_mem).2.2
  -- Place 1: obtain odd component Kx
  obtain ⟨Kx, hKx_sub_Uc, hx0_mem_Kx, hKx_size_ge, hKx_resDeg, hKx_closed⟩ :=
    opt_place1_component F hF_max hF_minSq c (hcap c) x0 hx0_notS hx0_none hx0_deg
  -- Place 2: each color c' misses at most 1 vertex of Kx
  have hKx_miss_le_one : ∀ c' : Fin m, (Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)).card ≤ 1 :=
    fun c' => opt_place2_miss_le_one F hF_max hF_minSq Kx hKx_resDeg c' (hcap c')
  -- Sum of excess on Kx is at most m - 1
  have hsum_ex_Kx : ∑ v ∈ Kx, largeExcess H_large v ≤ m - 1 := by
    have hsum_miss_le : ∑ v ∈ Kx, missCount F v ≤ m := by
      unfold missCount
      calc ∑ v ∈ Kx, (Finset.univ.filter (fun c' : Fin m => v ∉ S c' ∧ (F.N c' v).isNone)).card
          = ∑ v ∈ Kx, ∑ c' : Fin m, (if v ∉ S c' ∧ (F.N c' v).isNone then 1 else 0) :=
              Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
        _ = ∑ c' : Fin m, ∑ v ∈ Kx, (if v ∉ S c' ∧ (F.N c' v).isNone then 1 else 0) := Finset.sum_comm
        _ = ∑ c' : Fin m, (Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)).card :=
              Finset.sum_congr rfl fun c' _ => by rw [← Finset.card_filter]
        _ ≤ ∑ _c' : Fin m, 1 := Finset.sum_le_sum (fun c' _ => hKx_miss_le_one c')
        _ = m := by simp
    have hpoint : ∀ v ∈ Kx, largeExcess H_large v ≤ missCount F v := fun v hv => by
      have h1 := resDeg_excess_conservation hm_lt H_large hsize hlin colL hcolL S hS F v
      have h2 := hKx_resDeg v hv; omega
    have hx0_strict : largeExcess H_large x0 + 1 ≤ missCount F x0 := by omega
    have hsum_ge : (∑ v ∈ Kx, largeExcess H_large v) + 1 ≤ ∑ v ∈ Kx, missCount F v := by
      rw [← Finset.add_sum_erase _ _ hx0_mem_Kx, ← Finset.add_sum_erase _ _ hx0_mem_Kx]
      have hrest : ∑ v ∈ Kx.erase x0, largeExcess H_large v ≤ ∑ v ∈ Kx.erase x0, missCount F v :=
        Finset.sum_le_sum fun v hv => hpoint v (Finset.mem_of_mem_erase hv)
      omega
    omega
  -- Place 3: double-counting contradiction!
  exact opt_place3_contra hm H_large colL hcolL S hS F c (hcap c) (hex_out c)
    Kx hKx_sub_Uc hKx_size_ge hKx_closed hsum_ex_Kx

/- ============================================================================
   SECTION 5: SELF-CONTAINED VIZING'S THEOREM (VERIFIED CORE FROM `hyper_vizing.lean`)
   ============================================================================ -/

namespace VizingCore

section Basics

variable {n k : ℕ}

/-- A linear hypergraph on `Fin n`: edges of size ≥ 2 pairwise intersecting in ≤ 1 vertex. -/
private def IsLinearHypergraph (H : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
  (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)

/-- Total branching excess `B(H) = ∑ e ∈ H, (|e| - 2)`. -/
private def totalBranching (H : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ H, (e.card - 2)

/-- Edges of `H` incident to vertex `v`. -/
private def inc (H : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  H.filter (fun e => v ∈ e)

/-- Vertex excess `ex(v) = ∑_{e ∋ v} (|e| - 2)`. -/
private def vertexExcess (H : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  ∑ e ∈ inc H v, (e.card - 2)

/-- A proper partial `k`-edge-coloring of `H`: edges outside `H` have color `none`,
and distinct edges sharing a vertex never share the same color. -/
private def IsProper (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k)) : Prop :=
  (∀ e, (col e).isSome → e ∈ H) ∧
  (∀ e f c, col e = some c → col f = some c → e ≠ f → Disjoint e f)

/-- Color class `M_c`. -/
private def colorClass (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (c : Fin k) : Finset (Finset (Fin n)) :=
  H.filter (fun e => col e = some c)

/-- Branching capacity `B(c) = ∑_{e ∈ M_c} (|e| - 2)`. -/
private def colorBranching (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (c : Fin k) : ℕ :=
  ∑ e ∈ colorClass H col c, (e.card - 2)

/-- Colors missing at vertex `v`. -/
private def missing (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (v : Fin n) : Finset (Fin k) :=
  Finset.univ.filter (fun c => ∀ e ∈ H, v ∈ e → col e ≠ some c)

/-- Colored edges of `H` incident to `v`. -/
private def incCol (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (v : Fin n) : Finset (Finset (Fin n)) :=
  (inc H v).filter (fun e => (col e).isSome)

/-- All colored edges in `H`. -/
private def coloredEdges (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k)) :
    Finset (Finset (Fin n)) :=
  H.filter (fun e => (col e).isSome)

lemma mem_missing_iff {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {v : Fin n} {c : Fin k} :
    c ∈ missing H col v ↔ ∀ e ∈ H, v ∈ e → col e ≠ some c := by
  simp [missing]

lemma color_unique_at_vertex {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {e f : Finset (Fin n)} {v : Fin n} {c : Fin k}
    (he : col e = some c) (hf : col f = some c) (hve : v ∈ e) (hvf : v ∈ f) : e = f := by
  by_contra hne
  exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf

lemma linear_pair_unique {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {e f : Finset (Fin n)} (he : e ∈ H) (hf : f ∈ H) {u v : Fin n} (huv : u ≠ v)
    (hue : u ∈ e) (hve : v ∈ e) (huf : u ∈ f) (hvf : v ∈ f) : e = f := by
  by_contra hne
  have hle := hlin.2 e he f hf hne
  have hsub : ({u, v} : Finset (Fin n)) ⊆ e ∩ f := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hue, huf⟩
    · exact Finset.mem_inter.2 ⟨hve, hvf⟩
  have hcard : 2 ≤ (e ∩ f).card := by
    rw [← Finset.card_pair huv]
    exact Finset.card_le_card hsub
  omega

/-- Fundamental degree-excess inequality in a linear hypergraph:
`∑_{e ∋ v} (|e| - 1) ≤ n - 1`, equivalently `deg(v) + ex(v) ≤ n - 1`. -/
lemma linear_deg_add_excess_le {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    (v : Fin n) : (inc H v).card + vertexExcess H v ≤ n - 1 := by
  have hdisj : Set.PairwiseDisjoint (inc H v : Set (Finset (Fin n))) (fun e => e.erase v) := by
    intro e he f hf hne
    rw [Finset.mem_coe, inc, Finset.mem_filter] at he hf
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwe hwf
    rw [Finset.mem_erase] at hwe hwf
    exact hne (linear_pair_unique hlin he.1 hf.1 hwe.1 hwe.2 he.2 hwf.2 hf.2)
  have hsub : (inc H v).biUnion (fun e => e.erase v) ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨e, _, hwe⟩ := hw
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hwe).1, Finset.mem_univ w⟩
  have hcard1 : ((inc H v).biUnion (fun e => e.erase v)).card =
      ∑ e ∈ inc H v, (e.erase v).card := Finset.card_biUnion hdisj
  have hcard2 : ((inc H v).biUnion (fun e => e.erase v)).card ≤ n - 1 := by
    calc ((inc H v).biUnion (fun e => e.erase v)).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have hsum : (inc H v).card + vertexExcess H v = ∑ e ∈ inc H v, (e.erase v).card := by
    unfold vertexExcess
    have h1 : (inc H v).card = ∑ _e ∈ inc H v, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [inc, Finset.mem_filter] at he
    have h2 := hlin.1 e he.1
    rw [Finset.card_erase_of_mem he.2]
    omega
  rw [hcard1] at hcard2
  omega

/-- Number of missing colors at `v` is at least `k - deg_colored(v)`. -/
lemma card_missing_ge_sub_incCol {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (v : Fin n) :
    k - (incCol H col v).card ≤ (missing H col v).card := by
  let used := (Finset.univ : Finset (Fin k)).filter (fun c => ∃ e ∈ H, v ∈ e ∧ col e = some c)
  have hcomp : used.card + (missing H col v).card = k := by
    have : missing H col v = (Finset.univ : Finset (Fin k)).filter
        (fun c => ¬ ∃ e ∈ H, v ∈ e ∧ col e = some c) := by
      ext c; simp [missing]
    rw [this]
    simpa [used] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun c => ∃ e ∈ H, v ∈ e ∧ col e = some c)
  have hused_le : used.card ≤ (incCol H col v).card := by
    have hinj : ∀ c ∈ used, ∃ e ∈ incCol H col v, col e = some c := by
      intro c hc
      simp only [used, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨e, heH, hve, hce⟩ := hc
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heH, hve⟩, by simp [hce]⟩, hce⟩
    choose f hf_mem hf_col using hinj
    have hsub : used ⊆ (incCol H col v).biUnion (fun e => match col e with | some c => {c} | none => ∅) := by
      intro c hc
      rw [Finset.mem_biUnion]
      exact ⟨f c hc, hf_mem c hc, by simp [hf_col c hc]⟩
    calc used.card
        ≤ ((incCol H col v).biUnion (fun e => match col e with | some c => {c} | none => ∅)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ incCol H col v, (match col e with | some c => ({c} : Finset (Fin k)) | none => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ incCol H col v, 1 := by
          refine Finset.sum_le_sum fun e _ => ?_
          cases col e <;> simp
      _ = (incCol H col v).card := by simp
  omega

/-- Exact missing-color lower bound in a linear hypergraph with `n` colors. -/
lemma card_missing_ge_linear {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin n)} (_hp : IsProper H col) (v : Fin n)
    (hn : 0 < n) :
    1 + vertexExcess H v + ((inc H v).filter (fun e => (col e).isNone)).card ≤
      (missing H col v).card := by
  have hdeg := linear_deg_add_excess_le hlin v
  have hsplit : (incCol H col v).card + ((inc H v).filter (fun e => (col e).isNone)).card =
      (inc H v).card := by
    have : (inc H v).filter (fun e => (col e).isNone) =
        (inc H v).filter (fun e => ¬ (col e).isSome) := by
      ext e; simp
    rw [incCol, this]
    exact Finset.card_filter_add_card_filter_not _
  have hmiss := card_missing_ge_sub_incCol (H := H) (col := col) v
  omega

/-- Sum of `colorBranching` over any subset of colors is at most `totalBranching`. -/
lemma sum_colorBranching_le_total {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (S : Finset (Fin k)) :
    ∑ c ∈ S, colorBranching H col c ≤ totalBranching H := by
  unfold colorBranching totalBranching
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin k)) (fun c => colorClass H col c) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e hea heb
    simp only [colorClass, Finset.mem_filter] at hea heb
    exact hab (Option.some.inj (hea.2.symm.trans heb.2))
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset ?_
  intro e he
  rw [Finset.mem_biUnion] at he
  obtain ⟨c, _, hce⟩ := he
  exact (Finset.mem_filter.1 hce).1

end Basics

/- ### Section 2: Hyperedge Kempe Components & Exact Leaf–Cyclomatic Identity -/

section Kempe

variable {n k : ℕ}

/-- One step in the `2`-colored hypergraph `M_α ∪ M_β`. -/
private def KempeStep (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (u v : Fin n) : Prop :=
  ∃ e ∈ H, (col e = some α ∨ col e = some β) ∧ u ∈ e ∧ v ∈ e

/-- Reachability in `M_α ∪ M_β`. -/
private def KempeReach (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (KempeStep H col α β)

lemma kempeStep_symm {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {α β : Fin k} {u v : Fin n} (h : KempeStep H col α β u v) :
    KempeStep H col α β v u := by
  obtain ⟨e, he, hc, hu, hv⟩ := h
  exact ⟨e, he, hc, hv, hu⟩

lemma kempeReach_symm {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {α β : Fin k} {u v : Fin n} (h : KempeReach H col α β u v) :
    KempeReach H col α β v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih => exact (Relation.ReflTransGen.single (kempeStep_symm huv)).trans ih

lemma kempeReach_trans {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {α β : Fin k} {u v w : Fin n}
    (h1 : KempeReach H col α β u v) (h2 : KempeReach H col α β v w) :
    KempeReach H col α β u w :=
  h1.trans h2

/-- Vertex set of the `(α, β)`-component containing `x`. -/
private def compVerts (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (KempeReach H col α β x)

/-- Edge set of the `(α, β)`-component containing `x`. -/
private def compEdges (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : Finset (Finset (Fin n)) :=
  (H.filter (fun e => col e = some α ∨ col e = some β)).filter
    (fun e => ∃ v ∈ e, KempeReach H col α β x v)

lemma mem_compVerts_of_mem_compEdges {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x w : Fin n}
    {e : Finset (Fin n)} (he : e ∈ compEdges H col α β x) (hw : w ∈ e) :
    w ∈ compVerts H col α β x := by
  simp only [compEdges, Finset.mem_filter] at he
  obtain ⟨⟨heH, hc⟩, v, hv, hxv⟩ := he
  simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hxv.tail ⟨e, heH, hc, hv, hw⟩

lemma mem_compEdges_of_mem_compVerts {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x v : Fin n}
    {e : Finset (Fin n)} (heH : e ∈ H) (hc : col e = some α ∨ col e = some β)
    (hv : v ∈ e) (hxv : v ∈ compVerts H col α β x) :
    e ∈ compEdges H col α β x := by
  simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hxv
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heH, hc⟩, ⟨v, hv, hxv⟩⟩

/-- Swap colors `α ↔ β` on the connected component of `x` in `M_α ∪ M_β`. -/
private def kempeSwap (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) (e : Finset (Fin n)) : Option (Fin k) :=
  if e ∈ compEdges H col α β x then
    if col e = some α then some β else if col e = some β then some α else col e
  else col e

/-- Lemma 1.1: Hyperedge Kempe swap ALWAYS produces a valid proper coloring. -/
theorem isProper_kempeSwap {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    (α β : Fin k) (x : Fin n) : IsProper H (kempeSwap H col α β x) := by
  refine ⟨?_, ?_⟩
  · intro e he
    unfold kempeSwap at he
    split_ifs at he with h1 h2 h3
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).1
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).1
    · exact hp.1 e he
    · exact hp.1 e he
  · intro e f c he hf hne
    rw [Finset.disjoint_left]
    intro v hve hvf
    unfold kempeSwap at he hf
    by_cases hce : e ∈ compEdges H col α β x <;> by_cases hcf : f ∈ compEdges H col α β x
    · simp only [hce, hcf, ↓reduceIte] at he hf
      split_ifs at he with hae hbe <;> split_ifs at hf with haf hbf
      · exact Finset.disjoint_left.1 (hp.2 e f α hae haf hne) hve hvf
      · have hab : β = α := Option.some.inj (he.trans hf.symm)
        subst hab; exact Finset.disjoint_left.1 (hp.2 e f β hae hbf hne) hve hvf
      · exact (Finset.mem_filter.1 hcf).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · have hab : α = β := Option.some.inj (he.trans hf.symm)
        subst hab; exact Finset.disjoint_left.1 (hp.2 e f α hbe haf hne) hve hvf
      · exact Finset.disjoint_left.1 (hp.2 e f β hbe hbf hne) hve hvf
      · exact (Finset.mem_filter.1 hcf).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · exact (Finset.mem_filter.1 hce).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · exact (Finset.mem_filter.1 hce).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf
    · simp only [hce, hcf, ↓reduceIte] at he hf
      have hv_comp : v ∈ compVerts H col α β x := mem_compVerts_of_mem_compEdges hce hve
      have hfH : f ∈ H := hp.1 f (by simp [hf])
      split_ifs at he with hae hbe
      · have hfc : col f = some β := hf.trans (congrArg some (Option.some.inj he).symm)
        exact hcf (mem_compEdges_of_mem_compVerts hfH (Or.inr hfc) hvf hv_comp)
      · have hfc : col f = some α := hf.trans (congrArg some (Option.some.inj he).symm)
        exact hcf (mem_compEdges_of_mem_compVerts hfH (Or.inl hfc) hvf hv_comp)
      · exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf
    · simp only [hce, hcf, ↓reduceIte] at he hf
      have hv_comp : v ∈ compVerts H col α β x := mem_compVerts_of_mem_compEdges hcf hvf
      have heH : e ∈ H := hp.1 e (by simp [he])
      split_ifs at hf with haf hbf
      · have hec : col e = some β := he.trans (congrArg some (Option.some.inj hf).symm)
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inr hec) hve hv_comp)
      · have hec : col e = some α := he.trans (congrArg some (Option.some.inj hf).symm)
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inl hec) hve hv_comp)
      · exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf
    · simp only [hce, hcf, ↓reduceIte] at he hf
      exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf

lemma kempeSwap_eq_of_not_mem {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x : Fin n}
    {e : Finset (Fin n)} (h : e ∉ compEdges H col α β x) :
    kempeSwap H col α β x e = col e := by
  simp [kempeSwap, h]

lemma kempeSwap_coloredEdges_eq {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (α β : Fin k) (x : Fin n) :
    coloredEdges H (kempeSwap H col α β x) = coloredEdges H col := by
  ext e
  simp only [coloredEdges, Finset.mem_filter]
  unfold kempeSwap
  by_cases h : e ∈ compEdges H col α β x
  · simp only [h, ↓reduceIte]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · rfl
  · simp [h]

lemma missing_kempeSwap_outside {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x v : Fin n}
    (hv : v ∉ compVerts H col α β x) :
    missing H (kempeSwap H col α β x) v = missing H col v := by
  ext c
  simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h e heH hve
  · have hnot : e ∉ compEdges H col α β x := fun hce => hv (mem_compVerts_of_mem_compEdges hce hve)
    simpa [kempeSwap_eq_of_not_mem hnot] using h e heH hve
  · have hnot : e ∉ compEdges H col α β x := fun hce => hv (mem_compVerts_of_mem_compEdges hce hve)
    simpa [kempeSwap_eq_of_not_mem hnot] using h e heH hve

lemma missing_kempeSwap_other_color {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β c : Fin k} {x v : Fin n}
    (hcα : c ≠ α) (hcβ : c ≠ β) :
    c ∈ missing H (kempeSwap H col α β x) v ↔ c ∈ missing H col v := by
  simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h e heH hve hec
  · apply h e heH hve
    unfold kempeSwap
    split_ifs with h1 h2 h3
    · rw [hec] at h2; exact absurd (Option.some.inj h2) hcα
    · rw [hec] at h3; exact absurd (Option.some.inj h3) hcβ
    · exact hec
    · exact hec
  · apply h e heH hve
    unfold kempeSwap at hec
    split_ifs at hec with h1 h2 h3
    · exact absurd (Option.some.inj hec).symm hcβ
    · exact absurd (Option.some.inj hec).symm hcα
    · exact hec
    · exact hec

lemma missing_kempeSwap_swap_inside {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x v : Fin n}
    (hαβ : α ≠ β) (hv : v ∈ compVerts H col α β x) :
    (β ∈ missing H (kempeSwap H col α β x) v ↔ α ∈ missing H col v) ∧
    (α ∈ missing H (kempeSwap H col α β x) v ↔ β ∈ missing H col v) := by
  constructor
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h e heH hve hec
    · have hce := mem_compEdges_of_mem_compVerts heH (Or.inl hec) hve hv
      apply h e heH hve
      simp [kempeSwap, hce, hec]
    · unfold kempeSwap at hec
      by_cases hce : e ∈ compEdges H col α β x
      · simp only [hce, ↓reduceIte] at hec
        split_ifs at hec with ha hb
        · exact h e heH hve ha
        · exact absurd (Option.some.inj hec) hαβ
        · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hce).1).2 (by push Not; exact ⟨ha, hb⟩)
      · simp only [hce, ↓reduceIte] at hec
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inr hec) hve hv)
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h e heH hve hec
    · have hce := mem_compEdges_of_mem_compVerts heH (Or.inr hec) hve hv
      apply h e heH hve
      simp [kempeSwap, hce, hec, hαβ.symm]
    · unfold kempeSwap at hec
      by_cases hce : e ∈ compEdges H col α β x
      · simp only [hce, ↓reduceIte] at hec
        split_ifs at hec with ha hb
        · exact absurd (Option.some.inj hec).symm hαβ
        · exact h e heH hve hb
        · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hce).1).2 (by push Not; exact ⟨ha, hb⟩)
      · simp only [hce, ↓reduceIte] at hec
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inl hec) hve hv)

/-- Leaves of the `(α, β)`-component of `x`: vertices of degree 1 in `compEdges`. -/
private def compLeaves (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : Finset (Fin n) :=
  (compVerts H col α β x).filter (fun v => ((compEdges H col α β x).filter (fun e => v ∈ e)).card = 1)

/-- Cyclomatic number of the bipartite incidence graph of the `(α, β)`-component of `x`. -/
private def compCyc (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : ℕ :=
  (∑ e ∈ compEdges H col α β x, e.card) + 1 -
    ((compVerts H col α β x).card + (compEdges H col α β x).card)

/-- Core spanning-tree inequality for any connected edge family:
`|V_K| + |E_K| ≤ (∑_{e ∈ E_K} |e|) + 1`. -/
lemma connected_incidence_ineq {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (α β : Fin k) (x : Fin n) :
    (compVerts H col α β x).card + (compEdges H col α β x).card ≤
      (∑ e ∈ compEdges H col α β x, e.card) + 1 := by
  let V := compVerts H col α β x
  let E := compEdges H col α β x
  -- Induction on the number of remaining edges `E \ F`, maintaining a subset `F ⊆ E`
  -- with covered vertex set `U(F) = insert x (F.biUnion id)` satisfying
  -- `U(F).card + F.card ≤ (∑ e ∈ F, e.card) + 1`!
  have hstep : ∀ (m : ℕ) (F : Finset (Finset (Fin n))),
      F ⊆ E → (E \ F).card = m →
      (insert x (F.biUnion id)).card + F.card ≤ (∑ e ∈ F, e.card) + 1 →
      (∀ v ∈ insert x (F.biUnion id), v ∈ V) →
      V.card + E.card ≤ (∑ e ∈ E, e.card) + 1 := by
    intro m
    induction m with
    | zero =>
      intro F hFE hzero hineq _
      have hEF : F = E := by
        apply Finset.Subset.antisymm hFE
        intro e he
        by_contra hnot
        have : e ∈ E \ F := Finset.mem_sdiff.2 ⟨he, hnot⟩
        rw [Finset.card_eq_zero] at hzero
        rw [hzero] at this
        exact Finset.notMem_empty e this
      have hVsub : V ⊆ insert x (E.biUnion id) := by
        intro v hv
        simp only [V, compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases Relation.ReflTransGen.cases_tail hv with hvx | ⟨u, hxu, huv⟩
        · rw [hvx]; exact Finset.mem_insert_self x _
        · obtain ⟨e, heH, hc, hu, hve⟩ := huv
          have heE : e ∈ E := mem_compEdges_of_mem_compVerts heH hc hu
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxu⟩)
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨e, heE, hve⟩)
      rw [hEF] at hineq
      have hVle := Finset.card_le_card hVsub
      omega
    | succ m ih =>
      intro F hFE hcard hineq hUsub
      -- Find an edge `e ∈ E \ F` intersecting `U := insert x (F.biUnion id)`!
      let U := insert x (F.biUnion id)
      have hexists : ∃ e ∈ E \ F, (e ∩ U).Nonempty := by
        have hne : (E \ F).Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨e0, he0⟩ := hne
        have he0E : e0 ∈ E := (Finset.mem_sdiff.1 he0).1
        obtain ⟨v0, hv0e0, hxv0⟩ := (Finset.mem_filter.1 he0E).2
        -- Walk along the Kempe path from `x ∈ U` to `v0`:
        -- Either `v0 ∈ U` (so `e0` already intersects `U`), or some step crosses from `U` to `V \ U`!
        by_cases hv0U : v0 ∈ U
        · exact ⟨e0, he0, ⟨v0, Finset.mem_inter.2 ⟨hv0e0, hv0U⟩⟩⟩
        · have hcross : ∀ w, KempeReach H col α β x w → w ∉ U →
              ∃ e ∈ E \ F, (e ∩ U).Nonempty := by
            intro w hxw
            induction hxw with
            | refl => intro hnot; exact absurd (Finset.mem_insert_self x _) hnot
            | tail hxu huv ihw =>
              rename_i u w'
              intro hw'U
              by_cases huU : u ∈ U
              · obtain ⟨e, heH, hc, hue, hw'e⟩ := huv
                have heE : e ∈ E := mem_compEdges_of_mem_compVerts heH hc hue
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxu⟩)
                have henotF : e ∉ F := fun heF =>
                  hw'U (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨e, heF, hw'e⟩))
                exact ⟨e, Finset.mem_sdiff.2 ⟨heE, henotF⟩, ⟨u, Finset.mem_inter.2 ⟨hue, huU⟩⟩⟩
              · exact ihw huU
          exact hcross v0 hxv0 hv0U
      obtain ⟨e, heEF, ⟨w0, hw0⟩⟩ := hexists
      have heE : e ∈ E := (Finset.mem_sdiff.1 heEF).1
      have henotF : e ∉ F := (Finset.mem_sdiff.1 heEF).2
      let F' := insert e F
      have hF'E : F' ⊆ E := Finset.insert_subset heE hFE
      have hcard' : (E \ F').card = m := by
        have : E \ F' = (E \ F).erase e := by
          ext a; simp [F', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [this, Finset.card_erase_of_mem heEF, hcard]; simp
      have hU' : insert x (F'.biUnion id) = U ∪ e := by
        ext a
        simp only [F', U, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, id_eq]
        constructor
        · rintro (rfl | ⟨b, rfl | hb, hab⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hab
          · exact Or.inl (Or.inr ⟨b, hb, hab⟩)
        · rintro ((rfl | ⟨b, hb, hab⟩) | hae)
          · exact Or.inl rfl
          · exact Or.inr ⟨b, Or.inr hb, hab⟩
          · exact Or.inr ⟨e, Or.inl rfl, hae⟩
      have hU'card : (insert x (F'.biUnion id)).card + 1 ≤ (insert x (F.biUnion id)).card + e.card := by
        rw [hU']
        have h1 := Finset.card_union_add_card_inter U e
        have hpos : 1 ≤ (U ∩ e).card := Finset.card_pos.2 ⟨w0, by rwa [Finset.inter_comm]⟩
        dsimp [U] at h1 hpos ⊢
        omega
      have hineq' : (insert x (F'.biUnion id)).card + F'.card ≤ (∑ a ∈ F', a.card) + 1 := by
        rw [Finset.card_insert_of_notMem henotF, Finset.sum_insert henotF]
        omega
      have hU'sub : ∀ v ∈ insert x (F'.biUnion id), v ∈ V := by
        rw [hU']
        intro v hv
        rcases Finset.mem_union.1 hv with hvU | hve
        · exact hUsub v hvU
        · exact mem_compVerts_of_mem_compEdges heE hve
      exact ih F' hF'E hcard' hineq' hU'sub
  exact hstep E.card ∅ (Finset.empty_subset E) (by simp) (by simp) (by
    intro v hv
    simp only [Finset.biUnion_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hv
    subst hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)

/-- **Theorem 1.2 (Exact Leaf–Cyclomatic Identity)**:
For any nontrivial connected component `K` (`(compEdges H col α β x).Nonempty`) of `M_α ∪ M_β`
with `α ≠ β`, `|L(K)| + 2 * cyc(K) = 2 + ∑_{e ∈ E_K} (|e| - 2)`. -/
theorem leaf_cyclomatic_identity {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {α β : Fin k} (_hαβ : α ≠ β) (x : Fin n) (hne : (compEdges H col α β x).Nonempty) :
    (compLeaves H col α β x).card + 2 * compCyc H col α β x =
      2 + ∑ e ∈ compEdges H col α β x, (e.card - 2) := by
  let V := compVerts H col α β x
  let E := compEdges H col α β x
  let L := compLeaves H col α β x
  -- 1. Every `v ∈ V` has degree 1 or 2 in `E`.
  have hdeg_bounds : ∀ v ∈ V, 1 ≤ (E.filter (fun e => v ∈ e)).card ∧
      (E.filter (fun e => v ∈ e)).card ≤ 2 := by
    intro v hv
    constructor
    · -- At least 1: since E is nonempty, some edge e0 ∈ E contains some u ∈ V;
      -- if v = x and x ∈ e0 done; otherwise follow path between v and u!
      obtain ⟨e0, he0E⟩ := hne
      obtain ⟨u, hue0, hxu⟩ := (Finset.mem_filter.1 he0E).2
      have hxv : KempeReach H col α β x v := (Finset.mem_filter.1 hv).2
      have huv : KempeReach H col α β u v := (kempeReach_symm hxu).trans hxv
      rcases Relation.ReflTransGen.cases_tail huv with rfl | ⟨w, _, hwv⟩
      · exact Finset.card_pos.2 ⟨e0, Finset.mem_filter.2 ⟨he0E, hue0⟩⟩
      · obtain ⟨e, heH, hc, _, hve⟩ := hwv
        exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨mem_compEdges_of_mem_compVerts heH hc hve hv, hve⟩⟩
    · -- At most 2: every e ∈ E touching v has color α or β, and at most one of each!
      let Eα := (E.filter (fun e => v ∈ e)).filter (fun e => col e = some α)
      let Eβ := (E.filter (fun e => v ∈ e)).filter (fun e => col e = some β)
      have hsub : E.filter (fun e => v ∈ e) ⊆ Eα ∪ Eβ := by
        intro e he
        rw [Finset.mem_union]
        have heE := (Finset.mem_filter.1 he).1
        rcases (Finset.mem_filter.1 (Finset.mem_filter.1 heE).1).2 with ha | hb
        · exact Or.inl (Finset.mem_filter.2 ⟨he, ha⟩)
        · exact Or.inr (Finset.mem_filter.2 ⟨he, hb⟩)
      have hα1 : Eα.card ≤ 1 := Finset.card_le_one.2 fun e he f hf => by
        simp only [Eα, Finset.mem_filter] at he hf
        exact color_unique_at_vertex hp he.2 hf.2 he.1.2 hf.1.2
      have hβ1 : Eβ.card ≤ 1 := Finset.card_le_one.2 fun e he f hf => by
        simp only [Eβ, Finset.mem_filter] at he hf
        exact color_unique_at_vertex hp he.2 hf.2 he.1.2 hf.1.2
      calc (E.filter (fun e => v ∈ e)).card
          ≤ (Eα ∪ Eβ).card := Finset.card_le_card hsub
        _ ≤ Eα.card + Eβ.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
  -- 2. Double counting: `∑_{e ∈ E} |e| = ∑_{v ∈ V} deg_E(v) = 2 * |V| - |L|`.
  have hdouble : ∑ e ∈ E, e.card = ∑ v ∈ V, (E.filter (fun e => v ∈ e)).card := by
    have h1 : ∀ e ∈ E, e.card = ∑ v ∈ V, if v ∈ e then 1 else 0 := by
      intro e he
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun hv => ⟨mem_compVerts_of_mem_compEdges he hv, hv⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hdeg_sum : (∑ v ∈ V, (E.filter (fun e => v ∈ e)).card) + L.card = 2 * V.card := by
    have hsplit : L.card = ∑ v ∈ V, if (E.filter (fun e => v ∈ e)).card = 1 then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]; rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    have h2 : 2 * V.card = ∑ _v ∈ V, 2 := by simp [mul_comm]
    rw [h2]
    refine Finset.sum_congr rfl fun v hv => ?_
    have ⟨hlo, hhi⟩ := hdeg_bounds v hv
    split_ifs with h1 <;> omega
  -- 3. Edge size split: `∑_{e ∈ E} |e| = 2 * |E| + ∑_{e ∈ E} (|e| - 2)`.
  have hedge_sum : ∑ e ∈ E, e.card = 2 * E.card + ∑ e ∈ E, (e.card - 2) := by
    have h2 : 2 * E.card = ∑ _e ∈ E, 2 := by simp [mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have heH : e ∈ H := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
    have hge2 := hlin.1 e heH
    omega
  -- 4. Combine with `connected_incidence_ineq`!
  have hinc : V.card + E.card ≤ (∑ e ∈ E, e.card) + 1 :=
    connected_incidence_ineq (H := H) (col := col) α β x
  unfold compCyc
  change L.card + 2 * ((∑ e ∈ E, e.card) + 1 - (V.card + E.card)) =
    2 + ∑ e ∈ E, (e.card - 2)
  omega

/-- Leaf bound corollary: `|L(K)| ≤ 2 + B(α) + B(β)`. -/
lemma card_compLeaves_le {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {α β : Fin k} (hαβ : α ≠ β) (x : Fin n) (hne : (compEdges H col α β x).Nonempty) :
    (compLeaves H col α β x).card ≤ 2 + colorBranching H col α + colorBranching H col β := by
  have hid := leaf_cyclomatic_identity hlin hp hαβ x hne
  have hsub : compEdges H col α β x ⊆ colorClass H col α ∪ colorClass H col β := by
    intro e he
    rw [Finset.mem_union]
    have h1 := Finset.mem_filter.1 (Finset.mem_filter.1 he).1
    rcases h1.2 with ha | hb
    · exact Or.inl (Finset.mem_filter.2 ⟨h1.1, ha⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨h1.1, hb⟩)
  have hdisj : Disjoint (colorClass H col α) (colorClass H col β) := by
    rw [Finset.disjoint_left]
    intro e ha hb
    simp only [colorClass, Finset.mem_filter] at ha hb
    exact hαβ (Option.some.inj (ha.2.symm.trans hb.2))
  have hsum_le : ∑ e ∈ compEdges H col α β x, (e.card - 2) ≤
      colorBranching H col α + colorBranching H col β := by
    calc ∑ e ∈ compEdges H col α β x, (e.card - 2)
        ≤ ∑ e ∈ colorClass H col α ∪ colorClass H col β, (e.card - 2) :=
          Finset.sum_le_sum_of_subset hsub
      _ = colorBranching H col α + colorBranching H col β := by
          rw [Finset.sum_union hdisj]; rfl
  omega

/-- A vertex `v ∈ compVerts x α β` that misses exactly one of `α, β` is a leaf of `K`. -/
lemma mem_compLeaves_of_missing_one {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {α β : Fin k} {x v : Fin n} (hv : v ∈ compVerts H col α β x)
    (hxor : (α ∈ missing H col v ∧ β ∉ missing H col v) ∨
            (β ∈ missing H col v ∧ α ∉ missing H col v)) :
    v ∈ compLeaves H col α β x := by
  rw [compLeaves, Finset.mem_filter]
  refine ⟨hv, ?_⟩
  rcases hxor with ⟨hα, hβ⟩ | ⟨hβ, hα⟩
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hα hβ
    obtain ⟨e, heH, hve, hce⟩ := hβ
    have heE := mem_compEdges_of_mem_compVerts heH (Or.inr hce) hve hv
    have hEq : (compEdges H col α β x).filter (fun f => v ∈ f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hfE, hvf⟩
        have h1 := Finset.mem_filter.1 (Finset.mem_filter.1 hfE).1
        rcases h1.2 with hfa | hfb
        · exact absurd hfa (hα f h1.1 hvf)
        · exact color_unique_at_vertex hp hfb hce hvf hve
      · rintro rfl; exact ⟨heE, hve⟩
    rw [hEq, Finset.card_singleton]
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hα hβ
    obtain ⟨e, heH, hve, hce⟩ := hα
    have heE := mem_compEdges_of_mem_compVerts heH (Or.inl hce) hve hv
    have hEq : (compEdges H col α β x).filter (fun f => v ∈ f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hfE, hvf⟩
        have h1 := Finset.mem_filter.1 (Finset.mem_filter.1 hfE).1
        rcases h1.2 with hfa | hfb
        · exact color_unique_at_vertex hp hfa hce hvf hve
        · exact absurd hfb (hβ f h1.1 hvf)
      · rintro rfl; exact ⟨heE, hve⟩
    rw [hEq, Finset.card_singleton]

end Kempe

/- ### Section 3: Generalized 2-Edge Vizing Fan & Master Fan–Branching Inequality -/

section VizingFan

variable {n k : ℕ}

/-- Update a single edge's color. -/
private def setCol (col : Finset (Fin n) → Option (Fin k)) (e : Finset (Fin n))
    (oc : Option (Fin k)) (f : Finset (Fin n)) : Option (Fin k) :=
  if f = e then oc else col f

lemma isProper_setCol_some {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {e : Finset (Fin n)} (heH : e ∈ H) {c : Fin k}
    (hfree : ∀ v ∈ e, c ∈ missing H col v) :
    IsProper H (setCol col e (some c)) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    unfold setCol at hf
    split_ifs at hf with h
    · exact h ▸ heH
    · exact hp.1 f hf
  · intro f1 f2 d h1 h2 hne
    unfold setCol at h1 h2
    split_ifs at h1 with hf1 <;> split_ifs at h2 with hf2
    · exact absurd (hf1.trans hf2.symm) hne
    · subst hf1
      have hcd : c = d := Option.some.inj h1
      subst hcd
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (mem_missing_iff.1 (hfree v hv1)) f2 (hp.1 f2 (by simp [h2])) hv2 h2
    · subst hf2
      have hcd : c = d := Option.some.inj h2
      subst hcd
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (mem_missing_iff.1 (hfree v hv2)) f1 (hp.1 f1 (by simp [h1])) hv1 h1
    · exact hp.2 f1 f2 d h1 h2 hne

/-- Recoloring an already-colored 2-edge `{x, w}` to a color `c` missing at `x` and `w`. -/
lemma isProper_recolor_pair {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {x w : Fin n} (heH : ({x, w} : Finset (Fin n)) ∈ H) {c : Fin k}
    (hx : c ∈ missing H col x) (hw : c ∈ missing H col w) :
    IsProper H (setCol col {x, w} (some c)) := by
  apply isProper_setCol_some hp heH
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> assumption

/-- A valid Vizing fan chain `[w₀, w₁, ..., w_r]` around pivot `x` starting from `w₀ = y`:
- `L` is nonempty and `Nodup`, with head `y`,
- all `w ∈ L` satisfy `w ≠ x` and `{x, w} ∈ H`,
- `{x, y}` is uncolored,
- for every adjacent pair `w_i, w_{i+1}` in `L`, `{x, w_{i+1}}` has a color `c` missing at `w_i`. -/
private inductive FanChain (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (x y : Fin n) : List (Fin n) → Prop
  | base (hxy : x ≠ y) (heH : ({x, y} : Finset (Fin n)) ∈ H)
      (huncol : col {x, y} = none) :
      FanChain H col x y [y]
  | snoc {L : List (Fin n)} {w w' : Fin n} {c : Fin k}
      (hL : FanChain H col x y L)
      (hlast : L.getLast? = some w)
      (hnotmem : w' ∉ L)
      (hxw' : x ≠ w')
      (heH : ({x, w'} : Finset (Fin n)) ∈ H)
      (hcol : col {x, w'} = some c)
      (hmiss : c ∈ missing H col w) :
      FanChain H col x y (L ++ [w'])

lemma fanChain_nodup {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) : L.Nodup := by
  induction h with
  | base => simp
  | snoc _ _ hnotmem _ _ _ _ ih =>
    rw [List.nodup_append]
    exact ⟨ih, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton.1 hb]; rintro rfl; exact hnotmem ha⟩

lemma fanChain_head_mem {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) : y ∈ L := by
  induction h with
  | base => simp
  | snoc _ _ _ _ _ _ _ ih => exact List.mem_append_left _ ih

lemma fanChain_ne_x {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) :
    ∀ w ∈ L, x ≠ w := by
  induction h with
  | base hxy _ _ => intro w hw; simp at hw; rwa [hw]
  | snoc _ _ _ hxw' _ _ _ ih =>
    intro w hw
    rcases List.mem_append.1 hw with hwL | hww'
    · exact ih w hwL
    · rw [List.mem_singleton.1 hww']; exact hxw'

lemma fanChain_mem_H {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) :
    ∀ w ∈ L, ({x, w} : Finset (Fin n)) ∈ H := by
  induction h with
  | base _ heH _ => intro w hw; simp at hw; rwa [hw]
  | snoc _ _ _ _ heH _ _ ih =>
    intro w hw
    rcases List.mem_append.1 hw with hwL | hww'
    · exact ih w hwL
    · rw [List.mem_singleton.1 hww']; exact heH

lemma fanChain_tail_colored {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) :
    ∀ w ∈ L, w ≠ y → (col {x, w}).isSome := by
  induction h with
  | base => intro w hw hne; simp at hw; exact absurd hw hne
  | snoc _ _ _ _ _ hcol _ ih =>
    intro w hw hne
    rcases List.mem_append.1 hw with hwL | hww'
    · exact ih w hwL hne
    · rw [List.mem_singleton.1 hww', hcol]; simp

/-- Peeling a fan chain from the back: if a color `c` is missing at both `x` and the last vertex `w`
of a `FanChain`, then we can extend `coloredEdges` strictly by `{x, y}`! -/
lemma extend_of_fanChain_missing {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {x y : Fin n} {L : List (Fin n)} (hL : FanChain H col x y L)
    {w : Fin n} (hlast : L.getLast? = some w) {c : Fin k}
    (hx : c ∈ missing H col x) (hw : c ∈ missing H col w) :
    ∃ col' : Finset (Fin n) → Option (Fin k),
      IsProper H col' ∧ coloredEdges H col' = insert {x, y} (coloredEdges H col) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing col L w c with
  | h m ih =>
    cases hL with
    | base hxy heH huncol =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      refine ⟨setCol col {x, y} (some c), isProper_recolor_pair hp heH hx hw, ?_⟩
      ext e
      simp only [coloredEdges, Finset.mem_filter, Finset.mem_insert]
      unfold setCol
      by_cases he : e = {x, y}
      · subst he; simp [heH]
      · simp [he]
    | @snoc L₀ w₀ w' c' hprev hprev_last hnotmem hxw' heH hcol hmiss =>
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      -- Recolor `{x, w'}` from `c'` to `c`, obtaining `col1`!
      let col1 := setCol col {x, w'} (some c)
      have hp1 : IsProper H col1 := isProper_recolor_pair hp heH hx hw
      have hce1 : coloredEdges H col1 = coloredEdges H col := by
        ext e
        simp only [coloredEdges, Finset.mem_filter, col1, setCol]
        by_cases he : e = {x, w'}
        · subst he; simp [heH, hcol]
        · simp [he]
      have hcc' : c ≠ c' := by
        rintro rfl
        exact (mem_missing_iff.1 hx) {x, w'} heH (Finset.mem_insert_self _ _) hcol
      have hx1 : c' ∈ missing H col1 x := by
        rw [mem_missing_iff]
        intro e heH' hxe hec'
        unfold col1 setCol at hec'
        split_ifs at hec' with h
        · exact hcc' (Option.some.inj hec')
        · exact h (color_unique_at_vertex hp hec' hcol hxe (Finset.mem_insert_self _ _))
      have hw0_mem : w₀ ∈ L₀ := List.mem_of_getLast? hprev_last
      have hw01 : c' ∈ missing H col1 w₀ := by
        rw [mem_missing_iff]
        intro e heH' hw0e hec'
        unfold col1 setCol at hec'
        split_ifs at hec' with h
        · exact hcc' (Option.some.inj hec')
        · exact (mem_missing_iff.1 hmiss) e heH' hw0e hec'
      have hprev1 : FanChain H col1 x y L₀ := by
        have hpres : ∀ {M : List (Fin n)}, FanChain H col x y M → w' ∉ M → FanChain H col1 x y M := by
          intro M hM
          induction hM with
          | base hxy' heH' huncol' =>
            intro hnm
            have hneq : ({x, y} : Finset (Fin n)) ≠ {x, w'} := by
              intro h
              have hy_in : y ∈ ({x, w'} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with rfl | rfl
              · exact hxy' rfl
              · exact hnm (List.mem_singleton_self _)
            exact FanChain.base hxy' heH' (by simp [col1, setCol, hneq, huncol'])
          | @snoc M₀ u₀ u' d hM0 hM0last hM0nm hxu' heHu' hcolu' hmissu' ihM =>
            intro hnm
            have hu'_ne_w' : u' ≠ w' := fun h => hnm (by simp [h])
            have hnm0 : w' ∉ M₀ := fun h => hnm (List.mem_append_left _ h)
            have hneq : ({x, u'} : Finset (Fin n)) ≠ {x, w'} := by
              intro h
              have hu'_in : u' ∈ ({x, w'} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in
              rcases hu'_in with rfl | rfl
              · exact hxu' rfl
              · exact hu'_ne_w' rfl
            have hcolu'1 : col1 {x, u'} = some d := by simp [col1, setCol, hneq, hcolu']
            have hd_ne_c : d ≠ c := by
              rintro rfl
              exact (mem_missing_iff.1 hx) {x, u'} heHu' (Finset.mem_insert_self _ _) hcolu'
            have hmissu'1 : d ∈ missing H col1 u₀ := by
              rw [mem_missing_iff]
              intro e heHe hu0e hed
              unfold col1 setCol at hed
              split_ifs at hed with h
              · exact hd_ne_c (Option.some.inj hed).symm
              · exact (mem_missing_iff.1 hmissu') e heHe hu0e hed
            exact FanChain.snoc (ihM hnm0) hM0last hM0nm hxu' heHu' hcolu'1 hmissu'1
        exact hpres hprev hnotmem
      have hlt : L₀.length < m := by simp only [List.length_append, List.length_singleton] at hlen; omega
      obtain ⟨col2, hp2, hce2⟩ := ih L₀.length hlt hp1 hprev1 hprev_last hx1 hw01 rfl
      exact ⟨col2, hp2, by rw [hce2, hce1]⟩

/-- If `w_c` appears on a `FanChain` `L`, we can split `L` at `w_c` to get a prefix `L₁` ending at
its predecessor `p` (not containing `w_c`), where `col {x, w_c} ∈ missing col p`. -/
lemma fanChain_pred_of_mem {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (hL : FanChain H col x y L)
    {z : Fin n} (hz : z ∈ L) (hzy : z ≠ y) :
    ∃ (L₁ : List (Fin n)) (p : Fin n) (c : Fin k),
      FanChain H col x y L₁ ∧ L₁.getLast? = some p ∧ z ∉ L₁ ∧
      col {x, z} = some c ∧ c ∈ missing H col p := by
  induction hL with
  | base => simp at hz; exact absurd hz hzy
  | @snoc L₀ w₀ w' c' hprev hprev_last hnotmem _ _ hcol hmiss ih =>
    rcases List.mem_append.1 hz with hzL | hzw'
    · exact ih hzL
    · rw [List.mem_singleton.1 hzw']
      exact ⟨L₀, w₀, c', hprev, hprev_last, hnotmem, hcol, hmiss⟩

/-- If `v ∈ L` for a `FanChain` `L`, then some prefix of `L` is a `FanChain` ending at `v`. -/
lemma fanChain_prefix_to {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (hL : FanChain H col x y L)
    {v : Fin n} (hv : v ∈ L) :
    ∃ L', FanChain H col x y L' ∧ L'.getLast? = some v := by
  induction hL with
  | base hxy heH huncol =>
    simp only [List.mem_singleton] at hv
    exact ⟨[y], FanChain.base hxy heH huncol, by simp [hv]⟩
  | @snoc L₀ w₀ w' c' hprev hprev_last hnotmem hxw' heH hcol hmiss ih =>
    rcases List.mem_append.1 hv with hvL | hvw'
    · exact ih hvL
    · rw [List.mem_singleton.1 hvw']
      exact ⟨L₀ ++ [w'], FanChain.snoc hprev hprev_last hnotmem hxw' heH hcol hmiss, by simp⟩

lemma fanChain_preserved_swap_x {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {α c : Fin k} (hαx : α ∈ missing H col x)
    {L : List (Fin n)} (hL : FanChain H col x y L)
    (hno_c : ∀ u ∈ L, col {x, u} ≠ some c) :
    FanChain H (kempeSwap H col α c x) x y L := by
  induction hL with
  | base hxy heH huncol =>
    refine FanChain.base hxy heH ?_
    have hnot : ({x, y} : Finset (Fin n)) ∉ compEdges H col α c x := by
      intro h; rcases (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2 with h1 | h1 <;> simp [huncol] at h1
    rw [kempeSwap_eq_of_not_mem hnot, huncol]
  | @snoc L₀ w₀ w' d hprev hprev_last hnotmem hxw' heH hcol hmiss ih =>
    have hno_c0 : ∀ u ∈ L₀, col {x, u} ≠ some c := fun u hu => hno_c u (List.mem_append_left _ hu)
    have hd_ne_c : d ≠ c := fun h => hno_c w' (by simp) (h ▸ hcol)
    have hd_ne_α : d ≠ α := fun h =>
      (mem_missing_iff.1 hαx) {x, w'} heH (Finset.mem_insert_self _ _) (h ▸ hcol)
    have hnot : ({x, w'} : Finset (Fin n)) ∉ compEdges H col α c x := by
      intro h
      rcases (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2 with h1 | h1
      · exact hd_ne_α (Option.some.inj (hcol.symm.trans h1))
      · exact hd_ne_c (Option.some.inj (hcol.symm.trans h1))
    refine FanChain.snoc (ih hno_c0) hprev_last hnotmem hxw' heH
      (by rw [kempeSwap_eq_of_not_mem hnot, hcol]) ?_
    exact (missing_kempeSwap_other_color hd_ne_α hd_ne_c).2 hmiss

/-- Preservation of a `FanChain` `L` when swapping `α ↔ c` on `compEdges w α c`. -/
lemma fanChain_preserved_swap_outside {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)}
    {x y w : Fin n} {α c : Fin k} (hαx : α ∈ missing H col x)
    (hx_out : x ∉ compVerts H col α c w)
    {L : List (Fin n)} (hL : FanChain H col x y L)
    (hp_out : ∀ {u u' : Fin n}, u ∈ L → u' ∈ L → col {x, u'} = some c →
      c ∈ missing H col u → (∃ M, FanChain H col x y M ∧ M.getLast? = some u ∧ u' ∉ M) →
      u ∉ compVerts H col α c w) :
    FanChain H (kempeSwap H col α c w) x y L := by
  have hcol_x : ∀ e : Finset (Fin n), x ∈ e → kempeSwap H col α c w e = col e := by
    intro e hxe
    exact kempeSwap_eq_of_not_mem (fun hce => hx_out (mem_compVerts_of_mem_compEdges hce hxe))
  induction hL with
  | base hxy heH huncol =>
    exact FanChain.base hxy heH (by rw [hcol_x _ (Finset.mem_insert_self _ _), huncol])
  | @snoc L₀ w₀ w' d hprev hprev_last hnotmem hxw' heH hcol hmiss ih =>
    have hp_out0 : ∀ {u u' : Fin n}, u ∈ L₀ → u' ∈ L₀ → col {x, u'} = some c →
        c ∈ missing H col u → (∃ M, FanChain H col x y M ∧ M.getLast? = some u ∧ u' ∉ M) →
        u ∉ compVerts H col α c w := fun hu hu' h1 h2 h3 =>
      hp_out (List.mem_append_left _ hu) (List.mem_append_left _ hu') h1 h2 h3
    have hd_ne_α : d ≠ α := fun h =>
      (mem_missing_iff.1 hαx) {x, w'} heH (Finset.mem_insert_self _ _) (h ▸ hcol)
    have hmiss' : d ∈ missing H (kempeSwap H col α c w) w₀ := by
      by_cases hdc : d = c
      · subst hdc
        have hw0_out : w₀ ∉ compVerts H col α d w :=
          hp_out (List.mem_append_left _ (List.mem_of_getLast? hprev_last)) (by simp)
            hcol hmiss ⟨L₀, hprev, hprev_last, hnotmem⟩
        rw [missing_kempeSwap_outside hw0_out]
        exact hmiss
      · exact (missing_kempeSwap_other_color hd_ne_α hdc).2 hmiss
    exact FanChain.snoc (ih hp_out0) hprev_last hnotmem hxw' heH
      (by rw [hcol_x _ (Finset.mem_insert_self _ _), hcol]) hmiss'

/-- **Theorem 2.1 (Master Fan–Branching Inequality — Unified Engine)**:
Let `H` be a linear hypergraph on `Fin n`, `col` a proper partial `k`-coloring, and `{x, y} ∈ H`
an uncolored 2-edge (`x ≠ y`) such that every colored edge incident to `x` has size `2`.
If NO proper partial `k`-coloring `col'` satisfies `coloredEdges H col' = insert {x, y} (coloredEdges H col)`,
then for every `α ∈ missing H col x`, there exists a nonempty `W ⊆ Finset.univ` (`y ∈ W`, `x ∉ W`)
and a color set `C_F` (`C_F.card = W.card - 1`) such that:
$$\sum_{w \in W} (\text{missing } H\, \text{col}\, w).\text{card} \le (W.\text{card} - 1) +
  \sum_{c \in C_F,\, 2 \le m(c)} (\text{colorBranching } H\, \text{col}\, \alpha + \text{colorBranching } H\, \text{col}\, c).$$ -/
theorem master_fan_branching_ineq {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {x y : Fin n} (hxy : x ≠ y) (he0 : ({x, y} : Finset (Fin n)) ∈ H) (huncol : col {x, y} = none)
    (hx2 : ∀ e ∈ incCol H col x, e.card = 2)
    (hno_ext : ¬ ∃ col' : Finset (Fin n) → Option (Fin k),
      IsProper H col' ∧ coloredEdges H col' = insert {x, y} (coloredEdges H col))
    {α : Fin k} (hαx : α ∈ missing H col x) :
    ∃ W : Finset (Fin n), y ∈ W ∧ (∀ w ∈ W, x ≠ w) ∧
      ∃ C_F : Finset (Fin k), C_F.card + 1 = W.card ∧
        (∀ w ∈ W, missing H col w ⊆ C_F) ∧
        ∑ w ∈ W, (missing H col w).card ≤ (W.card - 1) +
          ∑ c ∈ C_F.filter (fun c => 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card),
            (colorBranching H col α + colorBranching H col c) := by
  let W : Finset (Fin n) := Finset.univ.filter (fun w => ∃ L, FanChain H col x y L ∧ L.getLast? = some w)
  have hyW : y ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ _, [y], FanChain.base hxy he0 huncol, by simp⟩
  have hxnotW : ∀ w ∈ W, x ≠ w := by
    intro w hw
    obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hw).2
    exact fanChain_ne_x hL w (List.mem_of_getLast? hlast)
  -- For every w ∈ W, no color in `missing col w` can be in `missing col x` (else pure shift extends!)
  have hdisj_miss : ∀ w ∈ W, ∀ c ∈ missing H col w, c ∉ missing H col x := by
    intro w hw c hcw hcx
    obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hw).2
    exact hno_ext (extend_of_fanChain_missing hp hL hlast hcx hcw)
  -- Define C_F = colors of `{x, w}` for `w ∈ W.erase y`.
  have hcol_some : ∀ w ∈ W.erase y, ∃ c, col {x, w} = some c := by
    intro w hw
    obtain ⟨hwy, hwW⟩ := Finset.mem_erase.1 hw
    obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hwW).2
    exact Option.isSome_iff_exists.1 (fanChain_tail_colored hL w (List.mem_of_getLast? hlast) hwy)
  let edgeCol : Fin n → Fin k := fun w =>
    if h : w ∈ W.erase y then Classical.choose (hcol_some w h) else α
  have hedgeCol_spec : ∀ w (h : w ∈ W.erase y), col {x, w} = some (edgeCol w) := by
    intro w h; simp only [edgeCol, dif_pos h]; exact Classical.choose_spec (hcol_some w h)
  let C_F : Finset (Fin k) := (W.erase y).image edgeCol
  have hedgeCol_inj : Set.InjOn edgeCol (W.erase y : Set (Fin n)) := by
    intro w1 hw1 w2 hw2 heq
    have h1 := hedgeCol_spec w1 hw1
    have h2 := hedgeCol_spec w2 hw2
    rw [heq] at h1
    have heq_set : ({x, w1} : Finset (Fin n)) = {x, w2} :=
      color_unique_at_vertex hp h1 h2 (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hw1_in : w1 ∈ ({x, w2} : Finset (Fin n)) :=
      heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
    rcases hw1_in with rfl | h
    · exact absurd rfl (hxnotW w1 (Finset.mem_erase.1 hw1).2)
    · exact h
  have hCF_card : C_F.card + 1 = W.card := by
    rw [Finset.card_image_of_injOn hedgeCol_inj, Finset.card_erase_of_mem hyW]
    have : 1 ≤ W.card := Finset.card_pos.2 ⟨y, hyW⟩
    omega
  -- Every missing color `c ∈ missing col w` (for `w ∈ W`) lies in `C_F`!
  have hmiss_sub : ∀ w ∈ W, missing H col w ⊆ C_F := by
    intro w hw c hcw
    have hnotx := hdisj_miss w hw c hcw
    simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnotx
    obtain ⟨e, heH, hxe, hce⟩ := hnotx
    have he_incCol : e ∈ incCol H col x :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heH, hxe⟩, by simp [hce]⟩
    have he2 : e.card = 2 := hx2 e he_incCol
    obtain ⟨u, v, huv, heuv⟩ := Finset.card_eq_two.1 he2
    have hxuv : x = u ∨ x = v := by simpa [heuv] using hxe
    have hex_w' : ∃ w', x ≠ w' ∧ e = {x, w'} := by
      rcases hxuv with rfl | rfl
      · exact ⟨v, huv, heuv⟩
      · exact ⟨u, huv.symm, by rw [heuv, Finset.pair_comm]⟩
    obtain ⟨w', hxw', he_eq⟩ := hex_w'
    subst he_eq
    have hw'_ne_y : w' ≠ y := by
      rintro rfl; rw [huncol] at hce; cases hce
    have hw'W : w' ∈ W := by
      obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hw).2
      by_cases hmem : w' ∈ L
      · obtain ⟨L', hL', hL'last⟩ := fanChain_prefix_to hL hmem
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, L', hL', hL'last⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, L ++ [w'],
          FanChain.snoc hL hlast hmem hxw' heH hce hcw, by simp⟩
    have hw'er : w' ∈ W.erase y := Finset.mem_erase.2 ⟨hw'_ne_y, hw'W⟩
    have hc_eq : edgeCol w' = c := Option.some.inj ((hedgeCol_spec w' hw'er).symm.trans hce)
    exact Finset.mem_image.2 ⟨w', hw'er, hc_eq⟩
  -- Key Lemma: for any `c ∈ C_F` with `m(c) ≥ 2`, ALL vertices of `insert x (W_c)` lie in `compLeaves x α c`!
  have hmc_le : ∀ c ∈ C_F, 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card →
      (W.filter (fun w => c ∈ missing H col w)).card - 1 ≤
        colorBranching H col α + colorBranching H col c := by
    intro c hcCF hge2
    obtain ⟨w_c, hw_c_er, hwc_col_eq⟩ := Finset.mem_image.1 hcCF
    have hwc_col : col {x, w_c} = some c := hwc_col_eq ▸ hedgeCol_spec w_c hw_c_er
    have hwcW : w_c ∈ W := (Finset.mem_erase.1 hw_c_er).2
    have hwcH : ({x, w_c} : Finset (Fin n)) ∈ H := by
      obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hwcW).2
      exact fanChain_mem_H hL w_c (List.mem_of_getLast? hlast)
    have hα_ne_c : α ≠ c := by
      rintro rfl
      exact (mem_missing_iff.1 hαx) {x, w_c} hwcH (Finset.mem_insert_self _ _) hwc_col
    let W_c := W.filter (fun w => c ∈ missing H col w)
    -- Step A: Every `w ∈ W_c` having a `FanChain` avoiding `w_c` MUST lie in `compVerts x α c`!
    have hStepA : ∀ w ∈ W_c, (∃ L, FanChain H col x y L ∧ L.getLast? = some w ∧ w_c ∉ L) →
        w ∈ compVerts H col α c x := by
      intro w hw ⟨L, hL, hlast, hnowc⟩
      by_contra hw_out
      have hno_c : ∀ u ∈ L, col {x, u} ≠ some c := by
        intro u hu hcu
        have heq := color_unique_at_vertex hp hcu hwc_col
          (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        have hu_in : u ∈ ({x, w_c} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with hux | huwc
        · exact fanChain_ne_x hL u hu hux.symm
        · exact hnowc (huwc ▸ hu)
      let col1 := kempeSwap H col α c x
      have hp1 : IsProper H col1 := isProper_kempeSwap hp α c x
      have hL1 : FanChain H col1 x y L := fanChain_preserved_swap_x hαx hL hno_c
      have hx_comp : x ∈ compVerts H col α c x :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hcx1 : c ∈ missing H col1 x := (missing_kempeSwap_swap_inside hα_ne_c hx_comp).1.2 hαx
      have hcw1 : c ∈ missing H col1 w := by
        rw [missing_kempeSwap_outside hw_out]
        exact (Finset.mem_filter.1 hw).2
      obtain ⟨col2, hp2, hce2⟩ := extend_of_fanChain_missing hp1 hL1 hlast hcx1 hcw1
      rw [kempeSwap_coloredEdges_eq] at hce2
      exact hno_ext ⟨col2, hp2, hce2⟩
    -- Step B: EVERY `w ∈ W_c` MUST lie in `compVerts x α c`!
    have hStepB : ∀ w ∈ W_c, w ∈ compVerts H col α c x := by
      intro w hw
      obtain ⟨hwW, hcw⟩ := Finset.mem_filter.1 hw
      obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hwW).2
      by_cases hmem : w_c ∈ L
      · by_contra hw_out
        -- Swap `α ↔ c` on `compEdges w α c`!
        let col1 := kempeSwap H col α c w
        have hp1 : IsProper H col1 := isProper_kempeSwap hp α c w
        have hx_out : x ∉ compVerts H col α c w := fun h =>
          hw_out (Finset.mem_filter.2 ⟨Finset.mem_univ _, kempeReach_symm (Finset.mem_filter.1 h).2⟩)
        have hL1 : FanChain H col1 x y L := by
          apply fanChain_preserved_swap_outside hαx hx_out hL
          intro u u' huL hu'L hu'c hcu ⟨M, hM, hMlast, hu'notM⟩
          -- `u'` must be `w_c` (unique c-edge at x!), so `u ∈ W_c` has a chain avoiding `w_c`!
          have hu'_eq : u' = w_c := by
            have heq := color_unique_at_vertex hp hu'c hwc_col
              (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
            have hin : u' ∈ ({x, w_c} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with hux | huwc
            · exact absurd hux.symm (fanChain_ne_x hL u' hu'L)
            · exact huwc
          subst hu'_eq
          have huW : u ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ _, M, hM, hMlast⟩
          have hu_in_x : u ∈ compVerts H col α c x :=
            hStepA u (Finset.mem_filter.2 ⟨huW, hcu⟩) ⟨M, hM, hMlast, hu'notM⟩
          intro hu_in_w
          exact hw_out (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            kempeReach_trans (Finset.mem_filter.1 hu_in_x).2
              (kempeReach_symm (Finset.mem_filter.1 hu_in_w).2)⟩)
        have hαx1 : α ∈ missing H col1 x := by
          rw [missing_kempeSwap_outside hx_out]; exact hαx
        have hw_comp : w ∈ compVerts H col α c w :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        have hαw1 : α ∈ missing H col1 w := (missing_kempeSwap_swap_inside hα_ne_c hw_comp).2.2 hcw
        obtain ⟨col2, hp2, hce2⟩ := extend_of_fanChain_missing hp1 hL1 hlast hαx1 hαw1
        rw [kempeSwap_coloredEdges_eq] at hce2
        exact hno_ext ⟨col2, hp2, hce2⟩
      · exact hStepA w hw ⟨L, hL, hlast, hmem⟩
    -- Step C: Apply `card_compLeaves_le` to `insert x W_c ⊆ compLeaves x α c`!
    have hcomp_ne : (compEdges H col α c x).Nonempty :=
      ⟨{x, w_c}, mem_compEdges_of_mem_compVerts hwcH (Or.inr hwc_col) (Finset.mem_insert_self _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)⟩
    have hsub_leaves : insert x W_c ⊆ compLeaves H col α c x := by
      intro v hv
      rcases Finset.mem_insert.1 hv with hvx | hvWc
      · rw [hvx]
        apply mem_compLeaves_of_missing_one hp
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
        refine Or.inl ⟨hαx, fun hc_miss => ?_⟩
        exact (mem_missing_iff.1 hc_miss) {x, w_c} hwcH (Finset.mem_insert_self _ _) hwc_col
      · apply mem_compLeaves_of_missing_one hp (hStepB v hvWc)
        have hvW : v ∈ W := (Finset.mem_filter.1 hvWc).1
        have hcv : c ∈ missing H col v := (Finset.mem_filter.1 hvWc).2
        exact Or.inr ⟨hcv, fun hαv => hdisj_miss v hvW α hαv hαx⟩
    have hx_not_Wc : x ∉ W_c := fun h => hxnotW x (Finset.mem_filter.1 h).1 rfl
    have hcard_le := card_compLeaves_le hlin hp hα_ne_c x hcomp_ne
    have hcard_ins : W_c.card + 1 ≤ (compLeaves H col α c x).card := by
      rw [← Finset.card_insert_of_notMem hx_not_Wc]
      exact Finset.card_le_card hsub_leaves
    dsimp [W_c] at hcard_ins
    omega
  -- Finally, double-count `∑ w ∈ W, (missing col w).card = ∑ c ∈ C_F, m(c)`!
  refine ⟨W, hyW, hxnotW, C_F, hCF_card, hmiss_sub, ?_⟩
  have hdouble : ∑ w ∈ W, (missing H col w).card =
      ∑ c ∈ C_F, (W.filter (fun w => c ∈ missing H col w)).card := by
    have h1 : ∀ w ∈ W, (missing H col w).card = ∑ c ∈ C_F, if c ∈ missing H col w then 1 else 0 := by
      intro w hw
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      exact ⟨fun hc => ⟨hmiss_sub w hw hc, hc⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hdouble]
  let C_hi := C_F.filter (fun c => 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card)
  let C_lo := C_F.filter (fun c => ¬ 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card)
  have hsplit : ∑ c ∈ C_F, (W.filter (fun w => c ∈ missing H col w)).card =
      (∑ c ∈ C_hi, (W.filter (fun w => c ∈ missing H col w)).card) +
      (∑ c ∈ C_lo, (W.filter (fun w => c ∈ missing H col w)).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not C_F (fun c => 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card)]
  have hhi_le : ∑ c ∈ C_hi, (W.filter (fun w => c ∈ missing H col w)).card ≤
      C_hi.card + ∑ c ∈ C_hi, (colorBranching H col α + colorBranching H col c) := by
    have h1 : C_hi.card = ∑ _c ∈ C_hi, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨hcCF, hge2⟩ := Finset.mem_filter.1 hc
    have := hmc_le c hcCF hge2
    omega
  have hlo_le : ∑ c ∈ C_lo, (W.filter (fun w => c ∈ missing H col w)).card ≤ C_lo.card := by
    calc ∑ c ∈ C_lo, (W.filter (fun w => c ∈ missing H col w)).card
        ≤ ∑ _c ∈ C_lo, 1 := Finset.sum_le_sum fun c hc => by
          have := (Finset.mem_filter.1 hc).2; omega
      _ = C_lo.card := by simp
  have hcard_split : C_hi.card + C_lo.card = C_F.card :=
    Finset.card_filter_add_card_filter_not _
  change ∑ c ∈ C_F, (W.filter (fun w => c ∈ missing H col w)).card ≤
    (W.card - 1) + ∑ c ∈ C_hi, (colorBranching H col α + colorBranching H col c)
  omega

end VizingFan

/- ### Section 4: Universal Corollaries (Vizing, Vizing Adjacency, $B(H) \le 1$, $|H_{\ge 3}| \le 2$) -/

section Corollaries

variable {n k : ℕ}

/-- **Unified Vizing Extension Lemma** for a 2-edge `{x, y}` in a simple graph `G`
(all edges of size 2) when `x` has at least one missing color and every vertex `w ≠ x`
has at least one missing color. -/
lemma simple_graph_extend_edge {G : Finset (Finset (Fin n))} (hG2 : ∀ e ∈ G, e.card = 2)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper G col)
    {x y : Fin n} (hxy : x ≠ y) (he0 : ({x, y} : Finset (Fin n)) ∈ G) (huncol : col {x, y} = none)
    (hx_miss : (missing G col x).Nonempty)
    (hother_miss : ∀ w : Fin n, w ≠ x → 1 ≤ (missing G col w).card) :
    ∃ col' : Finset (Fin n) → Option (Fin k),
      IsProper G col' ∧ coloredEdges G col' = insert {x, y} (coloredEdges G col) := by
  by_contra hno
  have hlin : IsLinearHypergraph G := by
    refine ⟨fun e he => by have := hG2 e he; omega, fun e he f hf hne => ?_⟩
    by_contra hgt
    have he2 := hG2 e he
    have hf2 := hG2 f hf
    have hsub : e ∩ f ⊆ e := Finset.inter_subset_left
    have heq1 : e ∩ f = e := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hsub2 : e ∩ f ⊆ f := Finset.inter_subset_right
    have heq2 : e ∩ f = f := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne (heq1.symm.trans heq2)
  have hx2 : ∀ e ∈ incCol G col x, e.card = 2 := fun e he =>
    hG2 e (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
  obtain ⟨α, hαx⟩ := hx_miss
  obtain ⟨W, hyW, hxnotW, C_F, _, _, hineq⟩ :=
    master_fan_branching_ineq hlin hp hxy he0 huncol hx2 hno hαx
  have hB0 : ∀ c : Fin k, colorBranching G col c = 0 := fun c => by
    unfold colorBranching
    exact Finset.sum_eq_zero fun e he => by
      have := hG2 e (Finset.mem_filter.1 he).1; omega
  have hsum_zero : ∑ c ∈ C_F.filter (fun c => 2 ≤ (W.filter (fun w => c ∈ missing G col w)).card),
      (colorBranching G col α + colorBranching G col c) = 0 := by
    exact Finset.sum_eq_zero fun c _ => by simp [hB0]
  have hsum_ge : W.card ≤ ∑ w ∈ W, (missing G col w).card := by
    calc W.card = ∑ _w ∈ W, 1 := by simp
      _ ≤ ∑ w ∈ W, (missing G col w).card := Finset.sum_le_sum fun w hw => hother_miss w (hxnotW w hw).symm
  have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨y, hyW⟩
  omega

/-- **Vizing's Theorem (on `Fin n`)**: Any simple graph `G` with maximum degree `≤ k - 1`
(i.e. `∀ v, (inc G v).card + 1 ≤ k`) is properly `k`-edge-colorable. -/
theorem vizing_theorem {G : Finset (Finset (Fin n))} (hG2 : ∀ e ∈ G, e.card = 2)
    (hdeg : ∀ v : Fin n, (inc G v).card + 1 ≤ k) :
    ∃ col : Finset (Fin n) → Option (Fin k), IsProper G col ∧ coloredEdges G col = G := by
  -- Induction on the number of uncolored edges `|G \ coloredEdges G col|`!
  suffices ∀ (m : ℕ) (col : Finset (Fin n) → Option (Fin k)),
      IsProper G col → (G \ coloredEdges G col).card = m →
      ∃ col', IsProper G col' ∧ coloredEdges G col' = G by
    exact this G.card (fun _ => none) ⟨by simp, by simp⟩ (by simp [coloredEdges])
  intro m
  induction m with
  | zero =>
    intro col hp hzero
    refine ⟨col, hp, Finset.Subset.antisymm (Finset.filter_subset _ _) ?_⟩
    intro e he
    by_contra hnot
    have hmem : e ∈ G \ coloredEdges G col := Finset.mem_sdiff.2 ⟨he, hnot⟩
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    exact Finset.notMem_empty e hmem
  | succ m ih =>
    intro col hp hcard
    obtain ⟨e0, he0⟩ := Finset.card_pos.1 (show 0 < (G \ coloredEdges G col).card by omega)
    obtain ⟨he0G, he0not⟩ := Finset.mem_sdiff.1 he0
    have huncol : col e0 = none := by
      simp only [coloredEdges, Finset.mem_filter, he0G, true_and] at he0not
      exact Option.not_isSome_iff_eq_none.1 he0not
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (hG2 e0 he0G)
    have hmiss_all : ∀ v : Fin n, 1 ≤ (missing G col v).card := by
      intro v
      have h1 := card_missing_ge_sub_incCol (H := G) (col := col) v
      have h2 : (incCol G col v).card ≤ (inc G v).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h3 := hdeg v
      omega
    obtain ⟨col', hp', hce'⟩ := simple_graph_extend_edge hG2 hp hxy he0G huncol
      (Finset.card_pos.1 (by have := hmiss_all x; omega)) (fun w _ => hmiss_all w)
    have hcard' : (G \ coloredEdges G col').card = m := by
      rw [hce']
      have : G \ insert {x, y} (coloredEdges G col) = (G \ coloredEdges G col).erase {x, y} := by
        ext a; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [this, Finset.card_erase_of_mem he0, hcard]; simp
    exact ih col' hp' hcard'



end Corollaries

end VizingCore

/- ============================================================================
   SECTION 6: MAIN OPT-MCVC EFL THEOREMS & UNIVERSAL ALL-`n` COROLLARIES
   ============================================================================ -/

/-- The subfamily of large blocks (`|e| ≥ 3`) of a hypergraph `H` on `Fin n`. -/
private def largeBlocks {n : ℕ} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H.filter (fun e => 3 ≤ e.card)

/-- The vertex support `S_c = V(M_c) = ⋃_{B ∈ H_large, colL B = c} B` of color `c`. -/
private def colorSupport {n m : ℕ} (H_large : Finset (Finset (Fin n)))
    (colL : H_large → Fin m) (c : Fin m) : Finset (Fin n) :=
  (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1)

/-- **THEOREM 1 (General `m`-Coloring Opt-MCVC Extension Theorem, All `n`):**
For ANY linear hypergraph `H` on `Fin n` (with arbitrary 2-edges and large blocks `largeBlocks H`),
if `colL : largeBlocks H → Fin m` (`m ≥ 1`) is a proper `m`-coloring of `largeBlocks H` with
supports `S c = colorSupport (largeBlocks H) colL c` satisfying:
1. `2 * m + (S c).card + 1 ≤ n` for all `c : Fin m`, and
2. `m ≤ ∑ v ∈ univ \ S c, largeExcess (largeBlocks H) v` for all `c : Fin m`,
then `colL` extends to a proper `n`-edge-coloring of `H`! -/
theorem hypergraph_efl_of_opt_mcvc {n m : ℕ} (hm : 1 ≤ m)
    (H : Finset (Finset (Fin n)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hlin : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)
    (colL : largeBlocks H → Fin m)
    (hcolL : ∀ B₁ B₂ : largeBlocks H, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (hcap : ∀ c : Fin m, 2 * m + (colorSupport (largeBlocks H) colL c).card + 1 ≤ n)
    (hex_out : ∀ c : Fin m,
      m ≤ ∑ v ∈ Finset.univ \ colorSupport (largeBlocks H) colL c,
        largeExcess (largeBlocks H) v) :
    ∃ col : H → Fin n,
      (∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) ∧
      (∀ (e : H) (he3 : 3 ≤ e.1.card), (col e).1 = (colL ⟨e.1, Finset.mem_filter.mpr ⟨e.2, he3⟩⟩).1) := by
  let H_large := largeBlocks H
  let S : Fin m → Finset (Fin n) := colorSupport H_large colL
  have hm_lt : m + 1 ≤ n := by have := hcap ⟨0, by omega⟩; omega
  have hL_size : ∀ B ∈ H_large, 3 ≤ B.card := fun B hB => (Finset.mem_filter.mp hB).2
  have hL_lin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1 :=
    fun B₁ h₁ B₂ h₂ => hlin B₁ (Finset.mem_filter.mp h₁).1 B₂ (Finset.mem_filter.mp h₂).1
  obtain ⟨F, hF_deg⟩ := opt_mcvc_exists_matchings hm H_large hL_size hL_lin colL hcolL S
    (fun _ => rfl) hcap hex_out
  let isMatchedEdge (e : Finset (Fin n)) (c : Fin m) : Prop :=
    ∃ u v : Fin n, e = {u, v} ∧ F.N c u = some v
  let G_rem : Finset (Finset (Fin n)) :=
    H.filter (fun e => e.card = 2 ∧ ∀ c : Fin m, ¬ isMatchedEdge e c)
  have hG2 : ∀ e ∈ G_rem, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2.1
  have hGrem_deg : ∀ v : Fin n, (VizingCore.inc G_rem v).card + 1 ≤ n - m := by
    intro v
    let RemW := Finset.univ.filter (fun w : Fin n => (compGraph H_large).Adj v w ∧
      ∀ c : Fin m, F.N c v ≠ some w)
    have hle_rem : (VizingCore.inc G_rem v).card ≤ RemW.card := by
      have hother : ∀ e ∈ VizingCore.inc G_rem v, ∃ w : Fin n, e = {v, w} ∧ w ∈ RemW := by
        intro e he
        have heG : e ∈ G_rem := (Finset.mem_filter.mp he).1
        have hve : v ∈ e := (Finset.mem_filter.mp he).2
        have heH : e ∈ H := (Finset.mem_filter.mp heG).1
        have he2 : e.card = 2 := (Finset.mem_filter.mp heG).2.1
        have hnoM : ∀ c : Fin m, ¬ isMatchedEdge e c := (Finset.mem_filter.mp heG).2.2
        have her : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, he2]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her
        have hwe_er : w ∈ e.erase v := by rw [hw_eq]; exact Finset.mem_singleton_self w
        have hwv : w ≠ v := (Finset.mem_erase.mp hwe_er).1
        have hwe : w ∈ e := (Finset.mem_erase.mp hwe_er).2
        have he_pair : e = {v, w} := by
          ext z; constructor
          · intro hz
            by_cases hzv : z = v
            · subst hzv; simp
            · have : z ∈ e.erase v := Finset.mem_erase.mpr ⟨hzv, hz⟩
              rw [hw_eq] at this; simp [Finset.mem_singleton.mp this]
          · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
        have hadj : (compGraph H_large).Adj v w := by
          refine ⟨hwv.symm, fun B hB ⟨hvB, hwB⟩ => ?_⟩
          have hBH : B ∈ H := (Finset.mem_filter.mp hB).1
          have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
          have hne_eB : e ≠ B := fun h => by rw [h] at he2; omega
          have hsub : e ⊆ e ∩ B := by
            rw [he_pair]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by simp, hvB⟩
            · exact Finset.mem_inter.mpr ⟨by simp, hwB⟩
          have h2 : 2 ≤ (e ∩ B).card := he2 ▸ Finset.card_le_card hsub
          have h1 := hlin e heH B hBH hne_eB
          omega
        have hnoF : ∀ c : Fin m, F.N c v ≠ some w := fun c hc => hnoM c ⟨v, w, he_pair, hc⟩
        exact ⟨w, he_pair, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hnoF⟩⟩
      let pickW : Finset (Fin n) → Fin n := fun e =>
        if h : e ∈ VizingCore.inc G_rem v then Classical.choose (hother e h) else v
      have hinj : Set.InjOn pickW (VizingCore.inc G_rem v : Set (Finset (Fin n))) := by
        intro e₁ h₁ e₂ h₂ heq
        have h₁' : e₁ ∈ VizingCore.inc G_rem v := h₁
        have h₂' : e₂ ∈ VizingCore.inc G_rem v := h₂
        dsimp only [pickW] at heq
        rw [dif_pos h₁', dif_pos h₂'] at heq
        have s1 := (Classical.choose_spec (hother e₁ h₁')).1
        have s2 := (Classical.choose_spec (hother e₂ h₂')).1
        rw [s1, s2, heq]
      have hmaps : Set.MapsTo pickW (VizingCore.inc G_rem v : Set (Finset (Fin n))) (RemW : Set (Fin n)) := by
        intro e he
        have he' : e ∈ VizingCore.inc G_rem v := he
        dsimp only [pickW]; rw [dif_pos he']
        exact (Classical.choose_spec (hother e he')).2
      exact Finset.card_le_card_of_injOn pickW hmaps hinj
    have hdeg := hF_deg v
    change RemW.card ≤ n - m - 1 at hdeg
    omega
  obtain ⟨colR, hcolR_prop, hcolR_full⟩ := VizingCore.vizing_theorem (k := n - m) hG2 hGrem_deg
  let col : H → Fin n := fun e =>
    if h3 : 3 ≤ e.1.card then
      ⟨(colL ⟨e.1, Finset.mem_filter.mpr ⟨e.2, h3⟩⟩).1, by omega⟩
    else if hM : ∃ c : Fin m, isMatchedEdge e.1 c then
      ⟨(Classical.choose hM).1, by omega⟩
    else
      have heG : e.1 ∈ G_rem := by
        refine Finset.mem_filter.mpr ⟨e.2, ?_, ?_⟩
        · have := hsize e.1 e.2; omega
        · intro c hc; exact hM ⟨c, hc⟩
      have heCol : e.1 ∈ VizingCore.coloredEdges G_rem colR := by rw [hcolR_full]; exact heG
      ⟨m + ((colR e.1).get (Finset.mem_filter.mp heCol).2).1, by
        have hlt := ((colR e.1).get (Finset.mem_filter.mp heCol).2).2; omega⟩
  refine ⟨col, ?_, ?_⟩
  · intro A B hne ⟨v, hvAB⟩ heq
    have hvA : v ∈ A.1 := (Finset.mem_inter.mp hvAB).1
    have hvB : v ∈ B.1 := (Finset.mem_inter.mp hvAB).2
    have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hmatched_prop : ∀ (e : Finset (Fin n)) (c : Fin m),
        isMatchedEdge e c → v ∈ e → ∃ w : Fin n, e = {v, w} ∧ F.N c v = some w ∧ v ∉ S c := by
      rintro e c ⟨u, w, rfl, hN⟩ hve
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · refine ⟨w, rfl, hN, fun hvS => ?_⟩
        rw [F.avoids c v hvS] at hN; cases hN
      · have hback := (F.isMatch c u v hN).2
        refine ⟨u, Finset.pair_comm u v, hback, fun hvS => ?_⟩
        rw [F.avoids c v hvS] at hback; cases hback
    have hlarge_in_S : ∀ (e : H) (he3 : 3 ≤ e.1.card), v ∈ e.1 →
        v ∈ S (colL ⟨e.1, Finset.mem_filter.mpr ⟨e.2, he3⟩⟩) := by
      intro e he3 hve
      exact Finset.mem_biUnion.mpr ⟨⟨e.1, Finset.mem_filter.mpr ⟨e.2, he3⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hve⟩
    have hval := congrArg Fin.val heq
    dsimp only [col] at hval
    by_cases hA3 : 3 ≤ A.1.card
    · rw [dif_pos hA3] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have hc : colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ =
            colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ := Fin.ext hval
        have hne_L : (⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ : H_large) ≠
            ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ :=
          fun h => hne_val (congrArg (fun z : H_large => z.1) h)
        exact hcolL _ _ hne_L ⟨v, hvAB⟩ hc
      · rw [dif_neg hB3] at hval
        by_cases hBM : ∃ c : Fin m, isMatchedEdge B.1 c
        · rw [dif_pos hBM] at hval
          have hc : colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = Classical.choose hBM := Fin.ext hval
          obtain ⟨_, _, _, hvNotS⟩ := hmatched_prop B.1 (Classical.choose hBM) (Classical.choose_spec hBM) hvB
          exact hvNotS (hc ▸ hlarge_in_S A hA3 hvA)
        · rw [dif_neg hBM] at hval
          have hlt := (colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩).2
          dsimp at hval; omega
    · rw [dif_neg hA3] at hval
      by_cases hAM : ∃ c : Fin m, isMatchedEdge A.1 c
      · rw [dif_pos hAM] at hval
        by_cases hB3 : 3 ≤ B.1.card
        · rw [dif_pos hB3] at hval
          have hc : Classical.choose hAM = colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ := Fin.ext hval
          obtain ⟨_, _, _, hvNotS⟩ := hmatched_prop A.1 (Classical.choose hAM) (Classical.choose_spec hAM) hvA
          exact hvNotS (hc.symm ▸ hlarge_in_S B hB3 hvB)
        · rw [dif_neg hB3] at hval
          by_cases hBM : ∃ c : Fin m, isMatchedEdge B.1 c
          · rw [dif_pos hBM] at hval
            have hc : Classical.choose hAM = Classical.choose hBM := Fin.ext hval
            obtain ⟨wA, hAe, hNA, _⟩ := hmatched_prop A.1 (Classical.choose hAM) (Classical.choose_spec hAM) hvA
            obtain ⟨wB, hBe, hNB, _⟩ := hmatched_prop B.1 (Classical.choose hBM) (Classical.choose_spec hBM) hvB
            rw [← hc] at hNB
            have hw : wA = wB := Option.some.inj (hNA.symm.trans hNB)
            exact hne_val (by rw [hAe, hBe, hw])
          · rw [dif_neg hBM] at hval
            have hlt := (Classical.choose hAM).2
            dsimp at hval; omega
      · rw [dif_neg hAM] at hval
        by_cases hB3 : 3 ≤ B.1.card
        · rw [dif_pos hB3] at hval
          have hlt := (colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩).2
          dsimp at hval; omega
        · rw [dif_neg hB3] at hval
          by_cases hBM : ∃ c : Fin m, isMatchedEdge B.1 c
          · rw [dif_pos hBM] at hval
            have hlt := (Classical.choose hBM).2
            dsimp at hval; omega
          · rw [dif_neg hBM] at hval
            have hAG : A.1 ∈ G_rem := Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega,
              fun c hc => hAM ⟨c, hc⟩⟩
            have hBG : B.1 ∈ G_rem := Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega,
              fun c hc => hBM ⟨c, hc⟩⟩
            have hAG_col : A.1 ∈ VizingCore.coloredEdges G_rem colR := by rw [hcolR_full]; exact hAG
            have hBG_col : B.1 ∈ VizingCore.coloredEdges G_rem colR := by rw [hcolR_full]; exact hBG
            have hAsome : (colR A.1).isSome := (Finset.mem_filter.mp hAG_col).2
            have hBsome : (colR B.1).isSome := (Finset.mem_filter.mp hBG_col).2
            dsimp at hval
            have hceq : (colR A.1).get hAsome = (colR B.1).get hBsome := Fin.ext (by omega)
            have hdisj := hcolR_prop.2 A.1 B.1 ((colR A.1).get hAsome)
              (Option.some_get hAsome).symm (hceq ▸ (Option.some_get hBsome).symm) hne_val
            exact Finset.disjoint_left.mp hdisj hvA hvB
  · intro e he3
    dsimp only [col]; rw [dif_pos he3]

/-- **THEOREM 2 (Sharp Half-Order Conjecture 9.1 — All `n`, ZERO `Δ₃` Restriction!):**
For ANY linear hypergraph `H` on `Fin n` with `m = |largeBlocks H| ≥ 2` large blocks satisfying
`2 * m + B.card + 1 ≤ n` for every large block `B ∈ largeBlocks H`, assigning distinct colors to
the `m` large blocks extends to a proper `n`-edge-coloring of `H`! -/
theorem hypergraph_efl_of_card_large_half {n : ℕ}
    (H : Finset (Finset (Fin n)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hlin : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)
    (hm2 : 2 ≤ (largeBlocks H).card)
    (hbound : ∀ B ∈ largeBlocks H, 2 * (largeBlocks H).card + B.card + 1 ≤ n) :
    ∃ col : H → Fin n, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  set H_large := largeBlocks H
  set m := H_large.card
  let eqv : H_large ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe H_large)
  have hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → eqv B₁ ≠ eqv B₂ :=
    fun _ _ hne _ h => hne (eqv.injective h)
  have hS_eq : ∀ c : Fin m, colorSupport H_large eqv c = (eqv.symm c).1 := by
    intro c
    unfold colorSupport
    have hfilt : H_large.attach.filter (fun B => eqv B = c) = {eqv.symm c} := by
      ext B; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    rw [hfilt, Finset.singleton_biUnion]
  have hcap : ∀ c : Fin m, 2 * m + (colorSupport H_large eqv c).card + 1 ≤ n := by
    intro c; rw [hS_eq c]
    exact hbound (eqv.symm c).1 (eqv.symm c).2
  have hex_out : ∀ c : Fin m,
      m ≤ ∑ v ∈ Finset.univ \ colorSupport H_large eqv c, largeExcess H_large v := by
    intro c; rw [hS_eq c]
    set B0 := (eqv.symm c).1
    have hB0_mem : B0 ∈ H_large := (eqv.symm c).2
    have hsum_ge : 2 * (m - 1) ≤ ∑ v ∈ Finset.univ \ B0, largeExcess H_large v := by
      have hswap : ∑ v ∈ Finset.univ \ B0, largeExcess H_large v =
          ∑ B ∈ H_large, (B \ B0).card * (B.card - 2) := by
        unfold largeExcess
        calc ∑ v ∈ Finset.univ \ B0, ∑ B ∈ H_large.filter (fun B => v ∈ B), (B.card - 2)
            = ∑ v ∈ Finset.univ \ B0, ∑ B ∈ H_large, (if v ∈ B then B.card - 2 else 0) :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
          _ = ∑ B ∈ H_large, ∑ v ∈ Finset.univ \ B0, (if v ∈ B then B.card - 2 else 0) := Finset.sum_comm
          _ = ∑ B ∈ H_large, (B \ B0).card * (B.card - 2) := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              congr 2; ext v; simp [Finset.mem_sdiff, and_comm]
      rw [hswap]
      have hterm : ∀ B ∈ H_large.erase B0, 2 ≤ (B \ B0).card * (B.card - 2) := by
        intro B hB
        have hne : B ≠ B0 := (Finset.mem_erase.mp hB).1
        have hBL : B ∈ H_large := (Finset.mem_erase.mp hB).2
        have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL).2
        have hinter : (B ∩ B0).card ≤ 1 :=
          hlin B (Finset.mem_filter.mp hBL).1 B0 (Finset.mem_filter.mp hB0_mem).1 hne
        have hsdiff := Finset.card_sdiff_add_card_inter B B0
        have hdiff2 : 2 ≤ (B \ B0).card := by omega
        have hex1 : 1 ≤ B.card - 2 := by omega
        nlinarith
      calc 2 * (m - 1) = (H_large.erase B0).card * 2 := by
              rw [Finset.card_erase_of_mem hB0_mem, mul_comm]
        _ = ∑ _B ∈ H_large.erase B0, 2 := by simp
        _ ≤ ∑ B ∈ H_large.erase B0, (B \ B0).card * (B.card - 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ B ∈ H_large, (B \ B0).card * (B.card - 2) :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega
  obtain ⟨col, hprop, _⟩ := hypergraph_efl_of_opt_mcvc (by omega) H hsize hlin eqv hcolL hcap hex_out
  exact ⟨col, hprop⟩


end

end OptMCVC

open Finset
open scoped Classical

namespace E19FixedBlocks

private lemma pair_at {n : ℕ} {a : Finset (Fin n)} {v : Fin n}
    (h : a.card = 2) (hv : v ∈ a) : ∃ w, v ≠ w ∧ a = {v,w} := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
  rcases Finset.mem_insert.mp hv with rfl | hy
  · exact ⟨y,hxy,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨x,hxy.symm,Finset.pair_comm ..⟩

/-- The blocks other than b with at least two outside points use at most one
color per remaining large block plus one color per outside point. -/
theorem color_of_few_large_outside {n : ℕ} (L : Finset (Finset (Fin n)))
    (b : Finset (Fin n)) (hb : b ∈ L) (hbsize : 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hroom : (univ \ b).card + (L.filter (fun a => 3 ≤ a.card)).card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let U := univ \ b
  let W := (L.filter (fun a => 3 ≤ a.card)).erase b
  let S := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  have hbW : b ∈ L.filter (fun a => 3 ≤ a.card) := mem_filter.mpr ⟨hb,hbsize⟩
  have hcount : W.card + 1 = (L.filter (fun a => 3 ≤ a.card)).card := by
    exact Finset.card_erase_add_one hbW
  have hroom' : W.card + U.card + 1 ≤ b.card := by
    change U.card + _ ≤ b.card at hroom
    omega
  refine E19NearBlock.color_of_small_outside (k := W.card + U.card) L b hb hsize hlin hcov
    ∅ (Finset.empty_subset _) (by simp) (by simp) ?_ hroom'
  rw [Finset.sdiff_empty]
  change ∃ c : S → Fin (W.card + U.card), ∀ A B : S, A ≠ B →
    (A.val ∩ B.val).Nonempty → c A ≠ c B
  have hS (A : S) : (A.1 ≠ b ∧ A.1 ∈ L) ∧ 2 ≤ (A.1 ∩ U).card := by
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp A.2
    exact ⟨Finset.mem_erase.mp he, hi⟩
  by_cases hu : U.card = 0
  · have hempty (A : S) : False := by
      have h := (hS A).2
      have := card_le_card (inter_subset_right : A.1 ∩ U ⊆ U)
      omega
    exact ⟨fun A => (hempty A).elim, fun A => (hempty A).elim⟩
  let _ : NeZero U.card := ⟨hu⟩
  let f (x : Fin n) : Fin U.card := if h : x ∈ U then U.equivFin ⟨x,h⟩ else 0
  have hfinj {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U) (h : f x = f y) : x = y := by
    simp only [f, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (U.equivFin.injective h)
  have inW (A : S) (h : 3 ≤ A.1.card) : A.1 ∈ W :=
    mem_erase.mpr ⟨(hS A).1.1, mem_filter.mpr ⟨(hS A).1.2,h⟩⟩
  have asPair (A : S) (h : ¬ 3 ≤ A.1.card) : A.1.card = 2 ∧ A.1 ⊆ U := by
    have hlo := hsize _ (hS A).1.2
    have heq : A.1.card = 2 := by omega
    have hi : A.1 ∩ U = A.1 :=
      eq_of_subset_of_card_le inter_subset_left (heq ▸ (hS A).2)
    exact ⟨heq, hi ▸ inter_subset_right⟩
  let big (A : S) (h : 3 ≤ A.1.card) := W.equivFin ⟨A.1,inW A h⟩
  let small (A : S) : Fin U.card := ∑ v ∈ A.1, f v
  let color (A : S) : Fin (W.card + U.card) :=
    if h : 3 ≤ A.1.card then Fin.castAdd U.card (big A h)
    else Fin.natAdd W.card (small A)
  refine ⟨color, ?_⟩
  intro A B hne hmeet hc
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · simp only [color, dif_pos hA, dif_pos hB] at hc
    have eqv := congrArg Fin.val hc
    have heq : big A hA = big B hB := Fin.ext eqv
    exact hne (Subtype.ext (congrArg (fun X : W => X.1) (W.equivFin.injective heq)))
  · have eqv := congrArg Fin.val hc
    simp only [color,dif_pos hA,dif_neg hB,Fin.val_castAdd,Fin.val_natAdd] at eqv
    have := (big A hA).isLt
    omega
  · have eqv := congrArg Fin.val hc
    simp only [color,dif_neg hA,dif_pos hB,Fin.val_castAdd,Fin.val_natAdd] at eqv
    have := (big B hB).isLt
    omega
  · simp only [color, dif_neg hA, dif_neg hB] at hc
    have hs : small A = small B := by
      apply Fin.ext
      have h := congrArg Fin.val hc
      simp only [Fin.val_natAdd] at h
      omega
    obtain ⟨v,hv⟩ := hmeet
    obtain ⟨hva,hvb⟩ := mem_inter.mp hv
    obtain ⟨w, hvw, hw⟩ := pair_at (asPair A hA).1 hva
    obtain ⟨z, hvz, hz⟩ := pair_at (asPair B hB).1 hvb
    have hwU : w ∈ U := (asPair A hA).2 (by simp [hw])
    have hzU : z ∈ U := (asPair B hB).2 (by simp [hz])
    simp only [small,hw,hz,Finset.sum_pair hvw, Finset.sum_pair hvz] at hs
    exact hne (Subtype.ext (hw.trans ((hfinj hwU hzU (add_left_cancel hs)) ▸ hz.symm)))


end E19FixedBlocks


/-! Restrict outside blocks to the points that preserve their intersections. -/

namespace E19Projection
open Finset
open scoped Classical

/-- Restrict to a set of points containing two points of each block and every
intersection of distinct blocks. This preserves the entire coloring problem. -/
theorem restrict_color {n : ℕ} (S : Finset (Finset (Fin n))) (W : Finset (Fin n))
    (hs : ∀ a ∈ S, 2 ≤ (a ∩ W).card)
    (hl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ∩ b ⊆ W)
    (colorable : ∀ T : Finset (Finset (Fin W.card)),
      (∀ A ∈ T, 2 ≤ A.card) →
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ c : T → Fin W.card, ∀ A B : T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : S → Fin W.card, ∀ A B : S, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let f : Fin W.card ↪ Fin n := W.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let trace (a : Finset (Fin n)) := (univ : Finset (Fin W.card)).filter (fun x => f x ∈ a)
  have hmap (a : Finset (Fin n)) : (trace a).map f = a ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2,(W.equivFin.symm y).2⟩
    · intro hx
      obtain ⟨hxa,hxW⟩ := mem_inter.mp hx
      let y := W.equivFin ⟨x,hxW⟩
      have he : f y = x := congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨x,hxW⟩)
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,he ▸ hxa⟩,he⟩
  have hcard (a : Finset (Fin n)) : (trace a).card = (a ∩ W).card := by
    rw [← hmap,card_map]
  have linearTrace (a) (ha : a ∈ S) (b) (hb : b ∈ S) (hne : a ≠ b) :
      (trace a ∩ trace b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hpoint {i : Fin W.card} (hi : i ∈ trace a ∩ trace b) : f i ∈ a ∩ b :=
      mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hi).1).2,(mem_filter.mp (mem_inter.mp hi).2).2⟩
    exact f.injective (card_le_one.mp (hl a ha b hb hne) _ (hpoint hx) _ (hpoint hy))
  let T := S.image trace
  obtain ⟨c,hc⟩ := colorable T (by
    rintro A hA
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    exact (hcard a).symm ▸ hs a ha) (by
    intro A hA B hB hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    exact linearTrace a ha b hb (fun e => hne (congrArg trace e)))
  let g (A : S) : T := ⟨trace A.1, mem_image_of_mem trace A.2⟩
  refine ⟨fun A => c (g A), ?_⟩
  intro A B hne hmeet
  have hAB : A.1 ≠ B.1 := fun e => hne (Subtype.ext e)
  apply hc
  · intro he
    have eqTr : trace A.1 = trace B.1 := congrArg Subtype.val he
    have h1 := linearTrace _ A.2 _ B.2 hAB
    rw [← eqTr,inter_self,hcard] at h1
    have h2 := hs _ A.2
    omega
  · obtain ⟨x,hx⟩ := hmeet
    have hxW := hm _ A.2 _ B.2 hAB hx
    let y := W.equivFin ⟨x,hxW⟩
    have he : f y = x := congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨x,hxW⟩)
    refine ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    · exact he ▸ (mem_inter.mp hx).1
    · exact he ▸ (mem_inter.mp hx).2

/-- If smaller orders are colorable, only the outside points and the points
of the distinguished block incident with multiple other large blocks are
needed to color the outside family. -/
theorem color_of_projection {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L) (hb3 : 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hroom : (univ \ b).card + ((L.filter (fun a => 3 ≤ a.card)).card-1)/2 < b.card)
    (smaller : ∀ t < n, ∀ T : Finset (Finset (Fin t)),
      (∀ a ∈ T, 2 ≤ a.card) →
      (∀ a ∈ T, ∀ c ∈ T, a ≠ c → (a ∩ c).card ≤ 1) →
      ∃ col : T → Fin t, ∀ A B : T, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) :
    ∃ col : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  classical
  let U := univ \ b
  let S := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let big := (L.filter (fun a => 3 ≤ a.card)).erase b
  let R := b.filter (fun x => 2 ≤ (big.filter (fun a => x ∈ a)).card)
  let W := U ∪ R
  have hbig : big.card + 1 = (L.filter (fun a => 3 ≤ a.card)).card :=
    card_erase_add_one (mem_filter.mpr ⟨hb,hb3⟩)
  have hrB : R ⊆ b := filter_subset ..
  have bound : R.card * 2 ≤ big.card := by
    have count := card_nsmul_le_card_nsmul (s := R) (t := big)
      (fun (x : Fin n) (a : Finset (Fin n)) => x ∈ a) (m := (2:ℕ)) (n := (1:ℕ))
      (fun x hx => (mem_filter.mp hx).2) (by
        intro a ha
        apply (card_le_card (show R.bipartiteBelow (fun (x : Fin n) (c : Finset (Fin n)) => x ∈ c) a ⊆ a ∩ b from
          fun x hx => mem_inter.mpr ⟨(mem_filter.mp hx).2,hrB (mem_filter.mp hx).1⟩)).trans
        exact hlin a (mem_filter.mp (mem_erase.mp ha).2).1 b hb (mem_erase.mp ha).1)
    simpa using count
  have hW : W.card ≤ U.card + R.card := card_union_le ..
  have hfin : W.card < b.card := by
    change U.card + _ < b.card at hroom
    omega
  have hn : W.card < n := lt_of_lt_of_le hfin (by simpa using card_le_univ b)
  have hs (a) (ha : a ∈ S) : (a ≠ b ∧ a ∈ L) ∧ 2 ≤ (a ∩ U).card :=
    ⟨mem_erase.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have toBig (a) (ha : a ∈ S) (x) (hx : x ∈ a) (hxB : x ∈ b) : a ∈ big := by
    have hxU : x ∉ a ∩ U := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hxB
    have hsub : insert x (a ∩ U) ⊆ a :=
      insert_subset hx inter_subset_left
    have le := card_le_card hsub
    rw [card_insert_of_notMem hxU] at le
    exact mem_erase.mpr ⟨(hs a ha).1.1,mem_filter.mpr ⟨(hs a ha).1.2,by have := (hs a ha).2; omega⟩⟩
  refine E19NearBlock.color_of_small_outside (k := W.card) L b hb hsize hlin hcov
    ∅ (empty_subset _) (by simp) (by simp) ?_ hfin
  rw [sdiff_empty]
  apply restrict_color S W
  · intro a ha
    exact (hs a ha).2.trans (card_le_card (show a ∩ U ⊆ a ∩ W from fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩))
  · intro a ha c hc hne
    exact hlin a (hs a ha).1.2 c (hs c hc).1.2 hne
  · intro a ha c hc hne x hx
    obtain ⟨hxa,hxc⟩ := mem_inter.mp hx
    by_cases hxB : x ∈ b
    · apply mem_union_right U
      apply mem_filter.mpr
      refine ⟨hxB,one_lt_card_iff.mpr ⟨a,c,mem_filter.mpr ⟨toBig a ha x hxa hxB,hxa⟩,
        mem_filter.mpr ⟨toBig c hc x hxc hxB,hxc⟩,hne⟩⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hxB⟩)
  · exact smaller _ hn

end E19Projection


/-! A least-order reduction using intersections outside a largest block. -/

namespace OMA.R_Erdos19_erdos_19_R2

open Finset Erdos19
open scoped Classical

/-- Finite residual families with three through five large blocks. The
displayed alternatives record the exact order and outside-size cutoffs. -/
def H1 : Prop := ∀ (n k : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (L.filter (fun a => 3 ≤ a.card)).card = k →
    b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
    b.card < n-b.card+k →
    ((k=3 ∧ n≤14 ∧ n-b.card<7) ∨
     (k=4 ∧ n≤23 ∧ n-b.card<11) ∨
     (k=5 ∧ n≤28 ∧ n-b.card<13)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- Every remaining unbounded case has at least six large blocks. Their
number must grow at least linearly with the order. -/
def H2 : Prop := ∀ (n k : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (L.filter (fun a => 3 ≤ a.card)).card = k →
    6 ≤ k → n ≤ 4*k+(k-1)/2 →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem color_families (finiteFamilies : H1) (denseFamilies : H2) :
    ∀ n, ∀ H : Finset (Finset (Fin n)), (∀ a ∈ H, 2 ≤ a.card) →
    (∀ a ∈ H, ∀ c ∈ H, a ≠ c → (a ∩ c).card ≤ 1) →
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    intro H hs hl
    obtain ⟨L,hsub,hsize,hlin,hcov,_⟩ := E19Completion.complete_family H hs hl
    suffices good : ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B by
      obtain ⟨c,hc⟩ := good
      refine ⟨fun A => c ⟨A.1,hsub A.2⟩,fun A B hne hi => hc _ _ ?_ hi⟩
      exact fun e => hne (Subtype.ext (congrArg (fun x : L => x.1) e))
    by_cases hn : n = 0
    · subst n
      have empty (A : L) : False := by
        have := hsize A.1 A.2
        have hcard : A.1.card ≤ 0 := by simpa only [Fintype.card_fin] using card_le_univ A.1
        omega
      exact ⟨fun A => (empty A).elim,fun A => (empty A).elim⟩
    let large := L.filter (fun a => 3 ≤ a.card)
    let k := large.card
    by_cases few : k ≤ 2
    · obtain ⟨e,he⟩ := EFLInterval.relabel_at_most_two L few
      apply E19Transfer.pullback_support_coloring L e
      obtain ⟨ls,ll⟩ := E19Transfer.relabel_support_bounds L e hsize hlin
      exact EFLInterval.color_family (by omega) _ ll ls he
    have hpos : large.Nonempty := card_pos.mp (by change 0 < k; omega)
    obtain ⟨b,hb,hmax⟩ := large.exists_max_image Finset.card hpos
    obtain ⟨hbL,hb3⟩ := mem_filter.mp hb
    have hbn : b.card ≤ n := by simpa using card_le_univ b
    have huEq : (univ \ b).card = n-b.card := by
      rw [card_sdiff_of_subset (subset_univ b),card_univ,Fintype.card_fin]
    by_cases wide : 2*k+1 ≤ n-b.card
    · apply OptMCVC.hypergraph_efl_of_card_large_half L hsize hlin (by change 2 ≤ k; omega)
      intro a ha
      have hle := hmax a ha
      change 2*k+a.card+1 ≤ n
      omega
    by_cases hk : k ≤ 5
    · by_cases short : n-b.card+k ≤ b.card
      · apply E19FixedBlocks.color_of_few_large_outside L b hbL hb3 hsize hlin hcov
        rwa [huEq]
      · apply finiteFamilies n k L b hsize hlin hcov rfl hbL hb3
          (fun a ha h3 => hmax a (mem_filter.mpr ⟨ha,h3⟩)) (by omega)
        omega
    · by_cases dense : n ≤ 4*k + (k-1)/2
      · exact denseFamilies n k L hsize hlin hcov rfl (by omega) dense
      · apply E19Projection.color_of_projection L b hbL hb3 hsize hlin hcov _ smaller
        rw [huEq]
        change n-b.card+(k-1)/2 < b.card
        omega

theorem main : H1 → H2 → type_of% @Erdos19.erdos_19 := by
  intro finiteFamilies denseFamilies V n C
  classical
  obtain ⟨_,H,_,_,_,hs,hl,lift⟩ := E19Transfer.support_transfer C (Equiv.refl _)
  exact lift (color_families finiteFamilies denseFamilies n H hs hl)

end OMA.R_Erdos19_erdos_19_R2
