import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- A finite coverage proof: first four rows are sorted and oriented,
-- then any remaining case is certified using the fifth row.
-- All finite certificate checks use kernel reduction.

namespace FourFinite
def rows : List Nat := [0,1,2,3]
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def rowCount (l : List Nat) (i : Nat) := (l.filter fun m=>m.testBit i).length
def pairCount (l : List Nat) (ij : Nat × Nat) := (l.filter fun m=>m.testBit ij.1 && m.testBit ij.2).length

theorem row_append (l t : List Nat) (i : Nat) :
    rowCount (l++t) i = rowCount l i+rowCount t i := by simp [rowCount,List.filter_append]
theorem pair_append (l t : List Nat) (ij : Nat×Nat) :
    pairCount (l++t) ij = pairCount l ij+pairCount t ij := by simp [pairCount,List.filter_append]

end FourFinite

namespace FourFinite
def forced (lo i : Nat) : Prop := 16-2^i≤lo
instance (lo i : Nat) : Decidable (forced lo i) := inferInstanceAs (Decidable (16-2^i≤lo))

theorem forced_bit (lo i a : Nat) (hi : i<4) (hl : lo≤a) (ha : a<16)
    (hf : forced lo i) : a.testBit i=true := by
  have check : ∀ i : Fin 4, ∀ a : Fin 16, 16-2^i.val≤a.val → a.val.testBit i.val=true := by decide
  exact check ⟨i,hi⟩ ⟨a,ha⟩ (hf.trans hl)

theorem row_full (t : List Nat) (i : Nat) (h : ∀ a∈t,a.testBit i=true) :
    rowCount t i=t.length := by
  unfold rowCount
  rw [List.filter_eq_self.mpr h]

theorem pair_full (t : List Nat) (ij : Nat × Nat)
    (h : ∀ a∈t,a.testBit ij.1=true ∧ a.testBit ij.2=true) :
    pairCount t ij=t.length := by
  unfold pairCount
  rw [List.filter_eq_self.mpr (fun a ha=> by simp [(h a ha).1,(h a ha).2])]

theorem pair_bounds (t : List Nat) (i j : Nat) :
    pairCount t (i,j)≤rowCount t i ∧ pairCount t (i,j)≤rowCount t j ∧
      rowCount t i+rowCount t j≤t.length+pairCount t (i,j) := by
  induction t with
  | nil => simp [rowCount,pairCount]
  | cons a t ih =>
    have h1 := ih.1
    have h2 := ih.2.1
    have h3 := ih.2.2
    cases hi : a.testBit i <;> cases hj : a.testBit j <;>
      simp [rowCount,pairCount,hi,hj] at * <;> omega

theorem pair_index (ij : Nat×Nat) (hi : ij∈pairs) : ij.1<4 ∧ ij.2<4 := by
  simp [pairs] at hi
  rcases hi with hi|hi|hi|hi|hi|hi <;> subst ij <;> decide

end FourFinite

namespace FourFinite

def goodWide (l : List Nat) (n : Nat) : Bool :=
  rows.all (fun i=> decide (rowCount l i≤5) && decide (5≤rowCount l i+n)) &&
  pairs.all (fun ij=> decide (pairCount l ij≤4) && decide (1≤pairCount l ij+n))

theorem wide_prefix (l t : List Nat) (h : goodWide (l++t) 0=true) :
    goodWide l t.length=true := by
  unfold goodWide at *
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at *
  refine ⟨?_,?_⟩
  · intro i hi
    have hh := h.1 i hi
    rw [row_append] at hh
    have hbound : rowCount t i ≤ t.length := List.length_filter_le _ _
    omega
  · intro ij hij
    have hh := h.2 ij hij
    rw [pair_append] at hh
    have hbound : pairCount t ij ≤ t.length := List.length_filter_le _ _
    omega
def goodWideStrong (l : List Nat) (n lo : Nat) : Bool :=
  goodWide l n &&
  rows.all (fun i=> decide (forced lo i → rowCount l i+n≤5)) &&
  pairs.all (fun ij=>
    decide (forced lo ij.1 ∧ forced lo ij.2 → pairCount l ij+n≤4) &&
    decide (pairCount l ij+(5-rowCount l ij.1+ (5-rowCount l ij.2)-n)≤4) &&
    decide (1≤pairCount l ij+min (5-rowCount l ij.1) (5-rowCount l ij.2)))

theorem wide_final_rows (l : List Nat) (h : goodWide l 0=true) :
    ∀ i<4,rowCount l i=5 := by
  unfold goodWide at h
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  intro i hi
  have hm : i∈rows := by simp [rows]; omega
  have hh := h.1 i hm
  omega

theorem wide_final_pair (l : List Nat) (h : goodWide l 0=true) (ij : Nat×Nat) (hm : ij∈pairs) :
    1≤pairCount l ij ∧ pairCount l ij≤4 := by
  unfold goodWide at h
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hh := h.2 ij hm
  omega

theorem wide_strong_prefix (l t : List Nat) (lo : Nat) (hr : ∀ a∈t,lo≤a ∧ a<16)
    (h : goodWide (l++t) 0=true) : goodWideStrong l t.length lo=true := by
  have hp := wide_prefix l t h
  unfold goodWideStrong
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨hp,?_⟩,?_⟩
  · intro i hi hf
    have hi' : i<4 := by simp [rows] at hi; omega
    have hh := wide_final_rows (l++t) h i hi'
    rw [row_append] at hh
    have ht := row_full t i (fun a ha=>forced_bit lo i a hi' (hr a ha).1 (hr a ha).2 hf)
    omega
  · intro ij hm
    have hi := (pair_index ij hm).1
    have hj := (pair_index ij hm).2
    have hi' := wide_final_rows (l++t) h ij.1 hi
    have hj' := wide_final_rows (l++t) h ij.2 hj
    rw [row_append] at hi' hj'
    have hc := wide_final_pair (l++t) h ij hm
    rw [pair_append] at hc
    have hb := pair_bounds t ij.1 ij.2
    have he : (ij.1,ij.2)=ij := Prod.eta _
    rw [he] at hb
    refine ⟨⟨?_,by omega⟩,by omega⟩
    intro hforce
    have ht := pair_full t ij (fun a ha=>⟨forced_bit lo ij.1 a hi (hr a ha).1 (hr a ha).2 hforce.1,
      forced_bit lo ij.2 a hj (hr a ha).1 (hr a ha).2 hforce.2⟩)
    omega


def unionB (m i j : Nat) (a b : Bool) : Bool :=
  (m.testBit i ^^ a) || (m.testBit j ^^ b)
def unionCount (l : List Nat) (i j : Nat) (a b : Bool) : Nat :=
  (l.filter fun m=>unionB m i j a b).length
def unionThirdCount (l : List Nat) (i j k : Nat) (a b : Bool) : Nat :=
  (l.filter fun m=>unionB m i j a b && m.testBit k).length
def noTriple (l : List Nat) (r : Nat) : Bool :=
  (List.range r).all (fun i=>(List.range r).all (fun j=>
    if i<j then
      [false,true].all (fun a=>[false,true].all (fun b=>
        if unionCount l i j a b=6 then
          (List.range r).all (fun k=> if i=k ∨ j=k then true else decide (unionThirdCount l i j k a b≠3))
        else true))
    else true))

def genWide : Nat → Nat → List Nat → List (List Nat)
  | 0, _, l => if goodWide l 0 && noTriple l 4 then [l] else []
  | n+1, lo, l => ((List.range 16).filter fun a=>decide (lo≤a)).flatMap fun a=>
      if goodWideStrong (l++[a]) n a then genWide n a (l++[a]) else []

theorem genWide_complete (l t : List Nat) (lo : Nat) (hs : t.Pairwise (·≤·))
    (hr : ∀ a∈t, lo≤a ∧ a<16) (hg : goodWide (l++t) 0=true)
    (hn : noTriple (l++t) 4=true) :
    l++t ∈ genWide t.length lo l := by
  induction t generalizing l lo with
  | nil =>
    simp only [List.append_nil] at hg hn
    simp [genWide,hg,hn]
  | cons a t ih =>
    have ha := hr a (by simp)
    have hst : t.Pairwise (·≤·) := (List.pairwise_cons.mp hs).2
    have hrt : ∀ b∈t,a≤b ∧ b<16 := fun b hb=>⟨(List.pairwise_cons.mp hs).1 b hb,(hr b (by simp [hb])).2⟩
    have hga : goodWide ((l++[a])++t) 0=true := by simpa using hg
    have hna : noTriple ((l++[a])++t) 4=true := by simpa using hn
    have hgp := wide_strong_prefix (l++[a]) t a hrt hga
    rw [List.length_cons,genWide,List.mem_flatMap]
    refine ⟨a,?_,?_⟩
    · simp [ha.1,ha.2]
    · rw [if_pos hgp]
      simpa using ih (l++[a]) a hst hrt hga hna
end FourFinite

namespace FourFinite
theorem noTriple_spec (l : List Nat) (r : Nat) :
    noTriple l r=true ↔
      ∀ i<r, ∀ j<r, i<j → ∀ k<r, i≠k → j≠k → ∀ a b : Bool,
        unionCount l i j a b=6 → unionThirdCount l i j k a b≠3 := by
  constructor
  · intro h i hi j hj hij k hk hik hjk a b hU
    have h0 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    have h1 := List.all_eq_true.mp h0 j (List.mem_range.mpr hj)
    simp only [if_pos hij] at h1
    have ha : a∈([false,true] : List Bool) := by cases a <;> simp
    have hb : b∈([false,true] : List Bool) := by cases b <;> simp
    have h2 := List.all_eq_true.mp h1 a ha
    have h3 := List.all_eq_true.mp h2 b hb
    rw [if_pos hU] at h3
    have h4 := List.all_eq_true.mp h3 k (List.mem_range.mpr hk)
    simpa [hik,hjk] using h4
  · intro h
    unfold noTriple
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    split
    · rename_i hij
      apply List.all_eq_true.mpr
      intro a ha
      apply List.all_eq_true.mpr
      intro b hb
      split
      · rename_i hU
        apply List.all_eq_true.mpr
        intro k hk
        split
        · rfl
        · rename_i hne
          push Not at hne
          exact decide_eq_true (h i (List.mem_range.mp hi) j (List.mem_range.mp hj) hij
            k (List.mem_range.mp hk) hne.1 hne.2 a b hU)
      · rfl
    · rfl

theorem noTriple_perm {l l' : List Nat} (h : l.Perm l') (r : Nat) (hn : noTriple l r=true) :
    noTriple l' r=true := by
  apply (noTriple_spec _ _).mpr
  intro i hi j hj hij k hk hik hjk a b hu
  have hU : unionCount l i j a b=unionCount l' i j a b := (h.filter _).length_eq
  have hK : unionThirdCount l i j k a b=unionThirdCount l' i j k a b := (h.filter _).length_eq
  rw [←hK]
  exact (noTriple_spec _ _).mp hn i hi j hj hij k hk hik hjk a b (hU.trans hu)

end FourFinite

namespace FourFinite
def pack (f : Fin 4→Bool) : Nat :=
    (if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0)+(if f 3 then 8 else 0)

theorem pack_bit (f : Fin 4→Bool) (i : Fin 4) : (pack f).testBit i.val=f i := by
  have h : ∀ a b c d : Bool, ∀ i : Fin 4,
    ((if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+(if d then 8 else 0) : Nat).testBit i.val =
      (![a,b,c,d] : Fin 4→Bool) i := by decide
  have hh := h (f 0) (f 1) (f 2) (f 3) i
  fin_cases i <;> exact hh

theorem pack_lt (f : Fin 4→Bool) : pack f<16 := by
  unfold pack
  split <;> split <;> split <;> split <;> omega

theorem perm_lift {α β : Type*} [DecidableEq α] (f : α→β) (l : List α) (m : List β)
    (h : m.Perm (l.map f)) : ∃ l' : List α, l'.Perm l ∧ l'.map f=m := by
  induction m generalizing l with
  | nil =>
    have hl : l=[] := by
      have := h.length_eq
      simp at this
      exact List.eq_nil_of_length_eq_zero this.symm
    subst l
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons b t ih =>
    have hb : b∈l.map f := h.mem_iff.mp (by simp)
    obtain ⟨a,ha,hfa⟩:=List.mem_map.mp hb
    have hp := List.perm_cons_erase ha
    have hh := h.trans (hp.map f)
    rw [List.map_cons,hfa] at hh
    have ht := List.Perm.cons_inv hh
    obtain ⟨v,hv,hvm⟩:=ih (l.erase a) ht
    exact ⟨a::v,(List.Perm.cons a hv).trans hp.symm,by simp [hfa,hvm]⟩

end FourFinite

open Finset SimpleGraph
namespace FourColumn
def G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
end FourColumn

open Finset SimpleGraph
namespace DirectModel

def adjB (cols : List Nat) (i j : Nat) : Bool :=
  if i<10 then
    if j<10 then false else cols[i]!.testBit ((j-10)/2) ^^ decide ((j-10)%2=1)
  else if j<10 then cols[j]!.testBit ((i-10)/2) ^^ decide ((i-10)%2=1)
  else decide ((i-10)/2=(j-10)/2 ∧ (i-10)%2≠(j-10)%2)

def targetEdge (i j : Nat) : Bool :=
  decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)

def validMap (r : Nat) (cols f : List Nat) : Bool :=
  decide (cols.length=10) && decide (f.length=11) && decide f.Nodup &&
  f.all (fun i=>decide (i<10+2*r)) &&
  (List.range 11).all (fun i=>(List.range 11).all (fun j=>
    !targetEdge i j || !adjB cols f[i]! f[j]!))

theorem targetEdge_actual (i j : Fin 11) (h : FourColumn.G.Adj i j) :
    targetEdge i.val j.val=true := by
  change i≠j ∧ (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)=false at h
  have hn : i.val≠j.val := fun he=>h.1 (Fin.ext he)
  simp [targetEdge,hn]
  simpa using h.2

open scoped Classical in
theorem validMap_graph (r : Nat) (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (hS : C.IsIndepSet (S : Set (Fin 21))) (v : List (Fin 21))
    (hv : v.length=10) (hvn : v.Nodup) (hvs : ∀ u∈v,u∈S)
    (e : Fin r × Fin 2 ↪ Fin 21) (he : ∀ p, e p∉S)
    (hedge : ∀ j : Fin r, C.Adj (e (j,0)) (e (j,1)))
    (hm : ∀ x y z : Fin 21, x∉S → y∉S → z∉S → C.Adj x y → C.Adj x z → y=z)
    (hcomp : ∀ (j : Fin r) (u : Fin 21), u∈S →
      (C.Adj (e (j,1)) u ↔ ¬C.Adj (e (j,0)) u))
    (cols f : List Nat) (hbit : ∀ i<10, ∀ j : Fin r,
      cols[i]!.testBit j.val=decide (C.Adj (e (j,0)) v[i]!))
    (h : validMap r cols f=true) : FourColumn.G ⊑ Cᶜ := by
  classical
  simp only [validMap,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hcl,hfl⟩,hfn⟩,hfr⟩,hcheck⟩:=h
  let row (i : Fin (10+2*r)) (hi : ¬i.val<10) : Fin r :=
     ⟨(i.val-10)/2,by omega⟩
  let side (i : Fin (10+2*r)) : Fin 2 := ⟨(i.val-10)%2,by omega⟩
  let g (i : Fin (10+2*r)) : Fin 21 :=
    if hi : i.val<10 then v[i.val]! else e (row i hi,side i)
  have gv (i : Fin (10+2*r)) (hi : i.val<10) : g i∈S := by
    simp only [g,dif_pos hi]
    apply hvs
    rw [getElem!_pos v i.val (by omega)]
    exact List.getElem_mem _
  have gOut (i : Fin (10+2*r)) (hi : ¬i.val<10) : g i∉S := by
    simpa [g,hi] using he (row i hi,side i)
  have gInj : Function.Injective g := by
    intro i j hh
    by_cases hi : i.val<10 <;> by_cases hj : j.val<10
    · apply Fin.ext
      simp only [g,dif_pos hi,dif_pos hj] at hh
      rw [getElem!_pos v i.val (by omega),getElem!_pos v j.val (by omega)] at hh
      exact hvn.getElem_inj_iff.mp hh
    · exact (gOut j hj (hh ▸ gv i hi)).elim
    · exact (gOut i hi (hh.symm ▸ gv j hj)).elim
    · simp only [g,dif_neg hi,dif_neg hj] at hh
      have hh' := e.injective hh
      have he₁ := congrArg (fun p : Fin r × Fin 2 => p.1.val) hh'
      have he₂ := congrArg (fun p : Fin r × Fin 2 => p.2.val) hh'
      change (i.val-10)/2=(j.val-10)/2 at he₁
      change (i.val-10)%2=(j.val-10)%2 at he₂
      apply Fin.ext
      omega
  have lowHigh (i j : Fin (10+2*r)) (hi : i.val<10) (hj : ¬j.val<10)
      (hA : C.Adj (g i) (g j)) :
      (cols[i.val]!.testBit ((j.val-10)/2) ^^ decide ((j.val-10)%2=1))=true := by
    have hiS : v[i.val]!∈S := by
      apply hvs
      rw [getElem!_pos v i.val (by omega)]
      exact List.getElem_mem _
    have hA' : C.Adj (e (row j hj,side j)) v[i.val]! := by
      simpa [g,hi,hj] using hA.symm
    have hB := hbit i.val hi (row j hj)
    change cols[i.val]!.testBit ((j.val-10)/2)=_ at hB
    rw [hB]
    have hs : (j.val-10)%2=(side j).val := rfl
    rw [hs]
    generalize hside : side j=k at *
    fin_cases k
    · simp_all
    · have hc := hcomp (row j hj) v[i.val]! hiS
      simp_all
  have sound (i j : Fin (10+2*r)) (hA : C.Adj (g i) (g j)) : adjB cols i.val j.val=true := by
    by_cases hi : i.val<10 <;> by_cases hj : j.val<10
    · exact (hS (gv i hi) (gv j hj) hA.ne hA).elim
    · simpa [adjB,hi,hj] using lowHigh i j hi hj hA
    · simpa [adjB,hi,hj] using lowHigh j i hj hi hA.symm
    · have hA' : C.Adj (e (row i hi,side i)) (e (row j hj,side j)) := by simpa [g,hi,hj] using hA
      let w := e (row i hi,1-side i)
      have hw : C.Adj (e (row i hi,side i)) w := by
        unfold w
        generalize hs : side i=k
        fin_cases k
        · simpa using hedge (row i hi)
        · simpa using (hedge (row i hi)).symm
      have heq := e.injective (hm _ _ _ (he _) (he _) (he _) hA' hw)
      have hrow : row j hj=row i hi := congrArg Prod.fst heq
      have hside : side j=1-side i := congrArg Prod.snd heq
      have hsne : side i≠side j := by
        rw [hside]
        generalize hk : side i=k
        fin_cases k <;> decide
      have hrv := congrArg Fin.val hrow
      have hsv : (side i).val≠(side j).val := fun heq=>hsne (Fin.ext heq)
      change (j.val-10)/2=(i.val-10)/2 at hrv
      change (i.val-10)%2≠(j.val-10)%2 at hsv
      simp [adjB,hi,hj,hrv,hsv]
  let idx (i : Fin 11) : Fin (10+2*r) :=
    ⟨f[i.val]!,by
      apply hfr
      rw [getElem!_pos f i.val (by omega)]
      exact List.getElem_mem _⟩
  have idxInj : Function.Injective idx := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change f[i.val]! = f[j.val]! at hh
    rw [getElem!_pos f i.val (by omega),getElem!_pos f j.val (by omega)] at hh
    exact hfn.getElem_inj_iff.mp hh
  let F (i : Fin 11) := g (idx i)
  exact ⟨⟨⟨F,fun {i j} hG=> (compl_adj C _ _).mpr ⟨fun heq=>hG.ne (idxInj (gInj heq)),fun hA=>by
    have hs := sound _ _ hA
    have hh := hcheck _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
    have ht := targetEdge_actual i j hG
    rw [ht] at hh
    change adjB cols f[i.val]! f[j.val]! = true at hs
    simp_all⟩⟩,gInj.comp idxInj⟩⟩

end DirectModel

open Finset SimpleGraph
open scoped Classical
namespace FourFinite
theorem list_filter_card {α : Type*} [DecidableEq α] (S : Finset α) (p : α→Prop)
    [DecidablePred p] : (S.toList.filter (fun x=>decide (p x))).length=(S.filter p).card := by
  have hEq : (S.toList.filter (fun x=>decide (p x))).toFinset=S.filter p := by
    ext x
    simp
  rw [←hEq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]

end FourFinite

open Finset SimpleGraph
open scoped Classical
namespace FourFinite

theorem actual_noTriple (r : Nat) (C : SimpleGraph (Fin 21))
    (S : Finset (Fin 21)) (hS : S.card=10) (hi : C.IsIndepSet (S : Set (Fin 21)))
    (e : Fin r × Fin 2 ↪ Fin 21) (he : ∀ p, e p∉S)
    (hedge : ∀ j : Fin r, C.Adj (e (j,0)) (e (j,1)))
    (hm : ∀ x y z : Fin 21, x∉S → y∉S → z∉S → C.Adj x y → C.Adj x z → y=z)
    (hcomp : ∀ (j : Fin r) (u : Fin 21), u∈S →
      (C.Adj (e (j,1)) u ↔ ¬C.Adj (e (j,0)) u))
    (hfive : ∀ j : Fin r, (S.filter (C.Adj (e (j,0)))).card=5)
    (hno : ¬ ∃ (S : Finset (Fin 21)) (x y z : Fin 21),
        S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ x∉S ∧ y∉S ∧ z∉S ∧
        x≠y ∧ x≠z ∧ y≠z ∧ ¬C.Adj x y ∧ ¬C.Adj x z ∧ ¬C.Adj y z ∧
        (S.filter (fun t=>C.Adj x t ∨ C.Adj y t)).card=6 ∧
        (S.filter (C.Adj z)).card=5 ∧
        (S.filter (fun t=>(C.Adj x t ∨ C.Adj y t) ∧ C.Adj z t)).card=3)
    (f : Fin 21 → Nat)
    (hb : ∀ u∈S, ∀ j : Fin r, (f u).testBit j.val=decide (C.Adj (e (j,0)) u)) :
    noTriple (S.toList.map f) r=true := by
  classical
  apply (noTriple_spec _ _).mpr
  intro i hii j hjj hij k hkk hik hjk a b hU hK
  let I : Fin r := ⟨i,hii⟩
  let J : Fin r := ⟨j,hjj⟩
  let K : Fin r := ⟨k,hkk⟩
  let side (x : Bool) : Fin 2 := if x then 1 else 0
  let x := e (I,side a)
  let y := e (J,side b)
  let z := e (K,0)
  have distinct (i j : Fin r) (a b : Fin 2) (h : i≠j) : e (i,a) ≠ e (j,b) :=
    fun heq=>h (congrArg Prod.fst (e.injective heq))
  have anti (i j : Fin r) (a b : Fin 2) (h : i≠j) : ¬ C.Adj (e (i,a)) (e (j,b)) := by
    intro ha
    have hh : C.Adj (e (i,a)) (e (i,1-a)) := by
      fin_cases a
      · exact hedge i
      · exact (hedge i).symm
    exact distinct j i b (1-a) h.symm (hm _ _ _ (he _) (he _) (he _) ha hh)
  have hij' : I≠J := fun h=>Nat.ne_of_lt hij (congrArg Fin.val h)
  have hik' : I≠K := fun h=>hik (congrArg Fin.val h)
  have hjk' : J≠K := fun h=>hjk (congrArg Fin.val h)
  have bit (u : Fin 21) (hu : u∈S) (i : Fin r) (a : Bool) :
      ((f u).testBit i.val ^^ a) = decide (C.Adj (e (i,side a)) u) := by
    rw [hb u hu i]
    cases a <;> simp [side,hcomp i u hu]
  have hu_eq (u : Fin 21) (hu : u∈S) : unionB (f u) i j a b =
      decide (C.Adj x u ∨ C.Adj y u) := by
    unfold unionB
    change (((f u).testBit I.val ^^ a) || ((f u).testBit J.val ^^ b)) = _
    rw [bit u hu I a,bit u hu J b]
    simp [x,y]
  have hk_eq (u : Fin 21) (hu : u∈S) :
      (unionB (f u) i j a b && (f u).testBit k) =
      decide ((C.Adj x u ∨ C.Adj y u) ∧ C.Adj z u) := by
    rw [hu_eq u hu]
    change (decide _ && (f u).testBit K.val) = _
    rw [hb u hu K]
    simp [z]
  have hU' : unionCount (S.toList.map f) i j a b =
      (S.filter (fun t=>C.Adj x t ∨ C.Adj y t)).card := by
    unfold unionCount
    rw [List.filter_map,List.length_map,←list_filter_card]
    congr 1
    apply List.filter_congr
    intro u hu
    exact hu_eq u (Finset.mem_toList.mp hu)
  have hK' : unionThirdCount (S.toList.map f) i j k a b =
      (S.filter (fun t=>(C.Adj x t ∨ C.Adj y t) ∧ C.Adj z t)).card := by
    unfold unionThirdCount
    rw [List.filter_map,List.length_map,←list_filter_card]
    congr 1
    apply List.filter_congr
    intro u hu
    exact hk_eq u (Finset.mem_toList.mp hu)
  exact hno ⟨S,x,y,z,hS,hi,he _,he _,he _,distinct _ _ _ _ hij',
    distinct _ _ _ _ hik',distinct _ _ _ _ hjk',anti _ _ _ _ hij',
    anti _ _ _ _ hik',anti _ _ _ _ hjk',hU'.symm.trans hU,hfive K,hK'.symm.trans hK⟩

end FourFinite

namespace FourFinite

open scoped Classical in
theorem actual_pair_bounds (r : Nat) (C : SimpleGraph (Fin 21))
    (S : Finset (Fin 21)) (e : Fin r × Fin 2 ↪ Fin 21)
    (hcomp : ∀ (j : Fin r) (u : Fin 21), u∈S →
      (C.Adj (e (j,1)) u ↔ ¬C.Adj (e (j,0)) u))
    (hfive : ∀ j : Fin r, (S.filter (C.Adj (e (j,0)))).card=5)
    (hneq : ∀ x y : Fin r × Fin 2, x≠y →
      (S.filter (C.Adj (e x))).card=5 →
      S.filter (C.Adj (e x)) ≠ S.filter (C.Adj (e y)))
    (hS : S.card=10) (i j : Fin r) (hij : i≠j) :
    1≤((S.filter (C.Adj (e (i,0)))) ∩ (S.filter (C.Adj (e (j,0))))).card ∧
      ((S.filter (C.Adj (e (i,0)))) ∩ (S.filter (C.Adj (e (j,0))))).card≤4 := by
  classical
  let A := S.filter (C.Adj (e (i,0)))
  let B := S.filter (C.Adj (e (j,0)))
  let B' := S.filter (C.Adj (e (j,1)))
  have hA : A.card=5 := hfive i
  have hB : B.card=5 := hfive j
  have hb : B'=S\B := by
    ext u
    by_cases hu : u∈S
    · simp [B',B,hu,hcomp j u hu]
    · simp [B',B,hu]
  have hsubA : A⊆S := filter_subset _ _
  have hsubB : B⊆S := filter_subset _ _
  have hB' : B'.card=5 := by rw [hb,card_sdiff_of_subset hsubB,hS,hB]
  have hn : A≠B := hneq _ _ (fun q=>hij (congrArg Prod.fst q)) hA
  have hn' : A≠B' := hneq _ _ (fun q=>hij (congrArg Prod.fst q)) hA
  have hu : (A∩B).card≤A.card := card_le_card inter_subset_left
  change 1≤(A∩B).card ∧ (A∩B).card≤4
  constructor
  · by_contra hh
    have hz : A∩B=∅ := card_eq_zero.mp (by omega)
    have hsub : A⊆B' := by
      intro u hu'
      rw [hb]
      refine mem_sdiff.mpr ⟨hsubA hu',?_⟩
      intro hv
      have huab := mem_inter.mpr ⟨hu',hv⟩
      simpa [hz] using huab
    exact hn' (eq_of_subset_of_card_le hsub (by omega))
  · by_contra hh
    have hEq : A∩B=A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ha : A⊆B := by
      intro u hu'
      have h := mem_inter.mp (hEq ▸ hu')
      exact h.2
    exact hn (eq_of_subset_of_card_le ha (by omega))

end FourFinite

namespace FourFinite
def packFive (f : Fin 5 → Bool) : Nat :=
  pack (fun i => f i.castSucc)+(if f 4 then 16 else 0)

theorem packFive_bit (f : Fin 5 → Bool) (i : Fin 5) :
    (packFive f).testBit i.val=f i := by
  have h : ∀ a b c d e : Bool, ∀ i : Fin 5,
    ((if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+(if d then 8 else 0)+(if e then 16 else 0) : Nat).testBit i.val =
      (![a,b,c,d,e] : Fin 5 → Bool) i := by decide
  have hh := h (f 0) (f 1) (f 2) (f 3) (f 4) i
  fin_cases i <;> exact hh

theorem packFive_lt (f : Fin 5→Bool) : packFive f<32 := by
  have h := pack_lt (fun i=>f i.castSucc)
  unfold packFive
  split <;> omega

end FourFinite

open Finset SimpleGraph
open scoped Classical
namespace FourFinite

def sortKey (a : Nat) : Nat := 2*(a%16)+a/16
/-- Exact finite matrix suffices for the actual registered matching-five child.
No assumption about the unused exterior vertex or degree-seven count is needed here. -/
theorem actualH2_of_normalized
    (cover : ∀ l : List Nat, l.length=10 → (∀ m∈l,m<32) →
      (∀ i : Fin 5,rowCount l i.val=5) →
      (∀ i j : Fin 5,i≠j → 1≤pairCount l (i.val,j.val) ∧ pairCount l (i.val,j.val)≤4) →
      noTriple l 5=true → (l.map sortKey).Pairwise (·≤·) → l.head! % 16=0 → ∃ f,DirectModel.validMap 5 l f=true) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro C ht hd ha hex hatt hneq hm hno hm5 hdeg7
  obtain ⟨S,e0,hS,hi,he0,hedge0⟩:=hm5
  obtain ⟨u0,hu0⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  have attach0 (i : Fin 5) :=
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1.attachment_complement
      C ht S hS (e0 (i,0)) (e0 (i,1)) (hedge0 i) (hatt S _ hS (he0 _) hi) (hatt S _ hS (he0 _) hi)
  have hc0 (i : Fin 5) : C.Adj (e0 (i,1)) u0 ↔ ¬C.Adj (e0 (i,0)) u0 := by
    have hh := (attach0 i).2.2
    have heq : u0∈S.filter (C.Adj (e0 (i,1))) ↔
        u0∈S\S.filter (C.Adj (e0 (i,0))) := by rw [hh]
    simpa [hu0] using heq
  let g (p : Fin 5 × Fin 2) : Fin 5 × Fin 2 :=
    (p.1, if C.Adj (e0 (p.1,0)) u0 then 1-p.2 else p.2)
  let e : Fin 5 × Fin 2 ↪ Fin 21 := ⟨fun p=>e0 (g p),by
    intro p q h
    have h' := e0.injective h
    have h1 := congrArg Prod.fst h'
    change p.1=q.1 at h1
    have h2 := congrArg Prod.snd h'
    simp only [g] at h2
    rw [←h1] at h2
    apply Prod.ext h1
    split at h2
    · have hinj : Function.Injective (fun x : Fin 2 => 1-x) := by decide
      exact hinj h2
    · exact h2⟩
  have he : ∀ p,e p∉S := fun p=>he0 (g p)
  have hedge (i : Fin 5) : C.Adj (e (i,0)) (e (i,1)) := by
    change C.Adj (e0 (g (i,0))) (e0 (g (i,1)))
    by_cases h : C.Adj (e0 (i,0)) u0
    · simpa [g,h] using (hedge0 i).symm
    · simpa [g,h] using hedge0 i
  have hzero (i : Fin 5) : ¬C.Adj (e (i,0)) u0 := by
    change ¬C.Adj (e0 (g (i,0))) u0
    by_cases h : C.Adj (e0 (i,0)) u0
    · simpa [g,h,hc0 i]
    · simpa [g,h] using h
  change FourColumn.G ⊑ Cᶜ
  have attach (i : Fin 5) :=
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1.attachment_complement
      C ht S hS (e (i,0)) (e (i,1)) (hedge i) (hatt S _ hS (he _) hi) (hatt S _ hS (he _) hi)
  have hcomp (i : Fin 5) (u : Fin 21) (hu : u∈S) :
      C.Adj (e (i,1)) u ↔ ¬C.Adj (e (i,0)) u := by
    have hh := attach i |>.2.2
    have heq : u∈S.filter (C.Adj (e (i,1))) ↔
        u∈S\S.filter (C.Adj (e (i,0))) := by rw [hh]
    simpa [hu] using heq
  let f (u : Fin 21) := packFive (fun i=>decide (C.Adj (e (i,0)) u))
  let l := S.toList.map f
  have hl : l.length=10 := by simp [l,hS]
  have hrange : ∀ m∈l,m<32 := by
    intro m hh
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hh
    exact packFive_lt _
  have hb (u : Fin 21) (hu : u∈S) (j : Fin 5) :
      (f u).testBit j.val=decide (C.Adj (e (j,0)) u) := packFive_bit _ _
  have hrow (i : Fin 5) : rowCount l i.val=(S.filter (C.Adj (e (i,0)))).card := by
    unfold rowCount l
    rw [List.filter_map,List.length_map]
    simp only [Function.comp_def,f,packFive_bit]
    exact list_filter_card S (C.Adj (e (i,0)))
  have hpair (i j : Fin 5) : pairCount l (i.val,j.val)=
        ((S.filter (C.Adj (e (i,0))))∩(S.filter (C.Adj (e (j,0))))).card := by
    unfold pairCount l
    rw [List.filter_map,List.length_map]
    simp only [Function.comp_def,f,packFive_bit]
    have hEq : S.filter (fun u=> C.Adj (e (i,0)) u ∧ C.Adj (e (j,0)) u)=
        (S.filter (C.Adj (e (i,0))))∩(S.filter (C.Adj (e (j,0)))) := by
      ext u; simp; tauto
    rw [←hEq,←list_filter_card]
    congr 1
    congr 1
    funext u
    simp
  have hfive : ∀ i : Fin 5, (S.filter (C.Adj (e (i,0)))).card=5 := fun i=>(attach i).1
  have hp (i j : Fin 5) (hne : i≠j) :
      1≤pairCount l (i.val,j.val) ∧ pairCount l (i.val,j.val)≤4 := by
    rw [hpair]
    exact actual_pair_bounds 5 C S e hcomp hfive
      (fun x y hne hc=>hneq S (e x) (e y) hS hi (he x) (he y) (e.injective.ne hne) hc) hS i j hne
  have hm' := fun x y z hx hy hz hxy hxz=>hm S x y z hS hi hx hy hz hxy hxz
  have hnt := actual_noTriple 5 C S hS hi e he hedge hm' hcomp hfive hno f hb
  let L := l.mergeSort (fun a b => decide (sortKey a ≤ sortKey b))
  have hperm : L.Perm l := List.mergeSort_perm _ _
  have hs : L.Pairwise (fun a b => sortKey a ≤ sortKey b) := by
    apply List.pairwise_mergeSort'
  have hs' : (L.map sortKey).Pairwise (·≤·) := by
    rw [List.pairwise_map]
    exact hs
  have hLc : L.length=10 := hperm.length_eq.trans hl
  have hR : ∀ m∈L,m<32 := fun m hm=>hrange m (hperm.mem_iff.mp hm)
  have hrows (i : Fin 5) : rowCount L i.val=5 :=
    ((hperm.filter _).length_eq).trans ((hrow i).trans (hfive i))
  have hpairs (i j : Fin 5) (hne : i≠j) :
      1≤pairCount L (i.val,j.val) ∧ pairCount L (i.val,j.val)≤4 := by
    have hh : pairCount L (i.val,j.val)=pairCount l (i.val,j.val) := (hperm.filter _).length_eq
    rw [hh]
    exact hp i j hne
  have hz : 0∈L := by
    apply hperm.mem_iff.mpr
    apply List.mem_map.mpr
    exact ⟨u0,Finset.mem_toList.mpr hu0,by simp [f,packFive,pack,hzero]⟩
  have hhead : L.head! % 16=0 := by
    cases hL : L with
    | nil => simp [hL] at hz
    | cons a t =>
      rw [hL] at hz hs
      rcases List.mem_cons.mp hz with h|h
      · subst a
        simp
      · have hh := (List.pairwise_cons.mp hs).1 0 h
        have hka : sortKey a=0 := by simpa [sortKey] using hh
        simp [sortKey] at hka
        simp [hL]
        omega
  obtain ⟨w,hw⟩ := cover L hLc hR hrows hpairs (noTriple_perm hperm.symm 5 hnt) hs' hhead
  obtain ⟨v,hv,hvm⟩ := perm_lift f S.toList L hperm
  have hv' : v.length=10 := hv.length_eq.trans (by simp [hS])
  have hvn : v.Nodup := hv.nodup_iff.mpr S.nodup_toList
  apply DirectModel.validMap_graph 5 C S hi v hv' hvn
    (fun u hu=>Finset.mem_toList.mp (hv.mem_iff.mp hu)) e he hedge hm' hcomp L w _ hw
  intro i hii j
  have hi' : i<v.length := by omega
  have hl' : i<L.length := by omega
  rw [←hvm,getElem!_pos _ i (by simp; omega), List.getElem_map,getElem!_pos v i hi']
  exact packFive_bit _ _

end FourFinite

namespace FourFinite
def legalWide0_0 : List (List Nat) := [
  [0, 0, 0, 0, 7, 11, 13, 14, 15, 15],
  [0, 0, 0, 1, 6, 10, 13, 15, 15, 15],
  [0, 0, 0, 1, 6, 11, 12, 15, 15, 15],
  [0, 0, 0, 1, 7, 10, 12, 15, 15, 15],
  [0, 0, 0, 2, 5, 9, 14, 15, 15, 15],
  [0, 0, 0, 2, 5, 11, 12, 15, 15, 15],
  [0, 0, 0, 2, 7, 9, 12, 15, 15, 15],
  [0, 0, 0, 3, 4, 9, 14, 15, 15, 15],
  [0, 0, 0, 3, 4, 10, 13, 15, 15, 15],
  [0, 0, 0, 3, 5, 8, 14, 15, 15, 15],
  [0, 0, 0, 3, 5, 10, 12, 15, 15, 15],
  [0, 0, 0, 3, 6, 8, 13, 15, 15, 15],
  [0, 0, 0, 3, 6, 9, 12, 15, 15, 15],
  [0, 0, 0, 4, 7, 9, 10, 15, 15, 15],
  [0, 0, 0, 5, 6, 8, 11, 15, 15, 15],
  [0, 0, 0, 5, 6, 9, 10, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_0 : genWide 7 0 [0,0,0] = legalWide0_0 := by decide
def legalWide0_1 : List (List Nat) := [
  [0, 0, 1, 2, 4, 8, 15, 15, 15, 15],
  [0, 0, 1, 2, 4, 11, 13, 14, 15, 15],
  [0, 0, 1, 2, 7, 8, 13, 14, 15, 15],
  [0, 0, 1, 4, 7, 8, 11, 14, 15, 15],
  [0, 0, 1, 6, 7, 10, 11, 12, 13, 15],
  [0, 0, 1, 6, 7, 10, 11, 13, 13, 14],
  [0, 0, 1, 6, 7, 11, 11, 12, 13, 14],
  [0, 0, 1, 7, 7, 10, 11, 12, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_1 : genWide 7 1 [0,0,1] = legalWide0_1 := by decide
def legalWide0_2 : List (List Nat) := [
  [0, 0, 2, 4, 7, 8, 11, 13, 15, 15],
  [0, 0, 2, 5, 7, 9, 11, 12, 14, 15],
  [0, 0, 2, 5, 7, 9, 11, 13, 14, 14],
  [0, 0, 2, 5, 7, 11, 11, 12, 13, 14],
  [0, 0, 2, 7, 7, 9, 11, 12, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_2 : genWide 7 2 [0,0,2] = legalWide0_2 := by decide
def legalWide0_3 : List (List Nat) := [
  [0, 0, 3, 4, 7, 9, 10, 13, 14, 15],
  [0, 0, 3, 4, 7, 9, 11, 13, 14, 14],
  [0, 0, 3, 4, 7, 10, 11, 13, 13, 14],
  [0, 0, 3, 5, 6, 8, 11, 13, 14, 15],
  [0, 0, 3, 5, 6, 9, 10, 12, 15, 15],
  [0, 0, 3, 5, 6, 9, 10, 13, 14, 15],
  [0, 0, 3, 5, 6, 9, 11, 12, 14, 15],
  [0, 0, 3, 5, 6, 9, 11, 13, 14, 14],
  [0, 0, 3, 5, 6, 10, 11, 12, 13, 15],
  [0, 0, 3, 5, 6, 10, 11, 13, 13, 14],
  [0, 0, 3, 5, 6, 11, 11, 12, 13, 14],
  [0, 0, 3, 5, 7, 8, 11, 13, 14, 14],
  [0, 0, 3, 5, 7, 9, 10, 12, 14, 15],
  [0, 0, 3, 5, 7, 9, 10, 13, 14, 14],
  [0, 0, 3, 5, 7, 9, 11, 12, 14, 14],
  [0, 0, 3, 5, 7, 10, 11, 12, 13, 14],
  [0, 0, 3, 6, 7, 8, 11, 13, 13, 14],
  [0, 0, 3, 6, 7, 9, 10, 12, 13, 15],
  [0, 0, 3, 6, 7, 9, 10, 13, 13, 14],
  [0, 0, 3, 6, 7, 9, 11, 12, 13, 14],
  [0, 0, 3, 6, 7, 10, 11, 12, 13, 13],
  [0, 0, 3, 7, 7, 9, 10, 12, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_3 : genWide 7 3 [0,0,3] = legalWide0_3 := by decide
def legalWide0_4 : List (List Nat) := [
  [0, 0, 4, 7, 7, 9, 10, 11, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_4 : genWide 7 4 [0,0,4] = legalWide0_4 := by decide
def legalWide0_5 : List (List Nat) := [
  [0, 0, 5, 6, 7, 8, 11, 11, 13, 14],
  [0, 0, 5, 6, 7, 9, 10, 11, 12, 15],
  [0, 0, 5, 6, 7, 9, 10, 11, 13, 14],
  [0, 0, 5, 6, 7, 9, 11, 11, 12, 14],
  [0, 0, 5, 6, 7, 10, 11, 11, 12, 13],
  [0, 0, 5, 7, 7, 9, 10, 11, 12, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_5 : genWide 7 5 [0,0,5] = legalWide0_5 := by decide
def legalWide0_6 : List (List Nat) := [
  [0, 0, 6, 7, 7, 9, 10, 11, 12, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_6 : genWide 7 6 [0,0,6] = legalWide0_6 := by decide
def legalWide0_7 : List (List Nat) := [

]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket0_7 : genWide 7 7 [0,0,7] = legalWide0_7 := by decide
end FourFinite

namespace FourFinite
def legalWide4_4 : List (List Nat) := [
  [0, 4, 4, 4, 7, 9, 11, 11, 11, 14],
  [0, 4, 4, 4, 7, 10, 11, 11, 11, 13],
  [0, 4, 4, 5, 6, 9, 10, 11, 11, 15],
  [0, 4, 4, 5, 6, 11, 11, 11, 11, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket4_4 : genWide 7 4 [0,4,4] = legalWide4_4 := by decide
def legalWide4_5 : List (List Nat) := [

]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket4_5 : genWide 7 5 [0,4,5] = legalWide4_5 := by decide
def legalWide4_6 : List (List Nat) := [

]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket4_6 : genWide 7 6 [0,4,6] = legalWide4_6 := by decide
def legalWide4_7 : List (List Nat) := [

]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket4_7 : genWide 7 7 [0,4,7] = legalWide4_7 := by decide
end FourFinite

namespace FourFinite
def legalWide5_5 : List (List Nat) := [
  [0, 5, 5, 5, 6, 9, 10, 10, 10, 15],
  [0, 5, 5, 5, 6, 10, 10, 10, 11, 13],
  [0, 5, 5, 5, 7, 9, 10, 10, 10, 14],
  [0, 5, 5, 5, 7, 10, 10, 10, 11, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket5_5 : genWide 7 5 [0,5,5] = legalWide5_5 := by decide
def legalWide5_6 : List (List Nat) := [
  [0, 5, 6, 6, 6, 9, 9, 9, 10, 15],
  [0, 5, 6, 6, 6, 9, 9, 9, 11, 14],
  [0, 5, 6, 7, 7, 8, 8, 9, 10, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket5_6 : genWide 7 6 [0,5,6] = legalWide5_6 := by decide
def legalWide5_7 : List (List Nat) := [
  [0, 5, 7, 7, 7, 8, 8, 8, 11, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket5_7 : genWide 7 7 [0,5,7] = legalWide5_7 := by decide
end FourFinite

namespace FourFinite
def legalWide6_6 : List (List Nat) := [
  [0, 6, 6, 6, 7, 9, 9, 9, 10, 13],
  [0, 6, 6, 6, 7, 9, 9, 9, 11, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket6_6 : genWide 7 6 [0,6,6] = legalWide6_6 := by decide
def legalWide6_7 : List (List Nat) := [
  [0, 6, 7, 7, 7, 8, 8, 8, 11, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket6_7 : genWide 7 7 [0,6,7] = legalWide6_7 := by decide
end FourFinite

namespace FourFinite
def legalWide7_7 : List (List Nat) := [
  [0, 7, 7, 7, 7, 8, 8, 9, 10, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket7_7 : genWide 7 7 [0,7,7] = legalWide7_7 := by decide
end FourFinite

namespace FourFinite
def legalWide1_1 : List (List Nat) := [
  [0, 1, 1, 1, 6, 11, 13, 14, 14, 14],
  [0, 1, 1, 1, 7, 10, 13, 14, 14, 14],
  [0, 1, 1, 1, 7, 11, 12, 14, 14, 14],
  [0, 1, 1, 3, 5, 9, 14, 14, 14, 14],
  [0, 1, 1, 3, 5, 10, 12, 14, 14, 15],
  [0, 1, 1, 3, 6, 9, 12, 14, 14, 15],
  [0, 1, 1, 5, 6, 9, 10, 14, 14, 15],
  [0, 1, 1, 6, 6, 10, 11, 12, 13, 15],
  [0, 1, 1, 6, 7, 10, 10, 12, 13, 15],
  [0, 1, 1, 6, 7, 10, 11, 12, 12, 15],
  [0, 1, 1, 6, 7, 10, 11, 12, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket1_1 : genWide 7 1 [0,1,1] = legalWide1_1 := by decide
end FourFinite

namespace FourFinite
def legalWide1_2 : List (List Nat) := [
  [0, 1, 2, 4, 7, 8, 11, 13, 14, 15],
  [0, 1, 2, 4, 7, 9, 10, 12, 15, 15],
  [0, 1, 2, 4, 7, 9, 10, 13, 14, 15],
  [0, 1, 2, 4, 7, 9, 11, 12, 14, 15],
  [0, 1, 2, 4, 7, 9, 11, 13, 14, 14],
  [0, 1, 2, 4, 7, 10, 11, 12, 13, 15],
  [0, 1, 2, 4, 7, 10, 11, 13, 13, 14],
  [0, 1, 2, 4, 7, 11, 11, 12, 13, 14],
  [0, 1, 2, 5, 6, 8, 11, 12, 15, 15],
  [0, 1, 2, 5, 6, 8, 11, 13, 14, 15],
  [0, 1, 2, 5, 6, 9, 10, 12, 15, 15],
  [0, 1, 2, 5, 6, 9, 11, 12, 14, 15],
  [0, 1, 2, 5, 6, 10, 11, 12, 13, 15],
  [0, 1, 2, 5, 6, 11, 11, 12, 12, 15],
  [0, 1, 2, 5, 6, 11, 11, 12, 13, 14],
  [0, 1, 2, 5, 7, 8, 11, 12, 14, 15],
  [0, 1, 2, 5, 7, 8, 11, 13, 14, 14],
  [0, 1, 2, 5, 7, 9, 10, 12, 14, 15],
  [0, 1, 2, 5, 7, 9, 11, 12, 14, 14],
  [0, 1, 2, 5, 7, 10, 11, 12, 12, 15],
  [0, 1, 2, 5, 7, 10, 11, 12, 13, 14],
  [0, 1, 2, 5, 7, 11, 11, 12, 12, 14],
  [0, 1, 2, 6, 7, 8, 11, 12, 13, 15],
  [0, 1, 2, 6, 7, 8, 11, 13, 13, 14],
  [0, 1, 2, 6, 7, 9, 10, 12, 13, 15],
  [0, 1, 2, 6, 7, 9, 11, 12, 12, 15],
  [0, 1, 2, 6, 7, 9, 11, 12, 13, 14],
  [0, 1, 2, 6, 7, 10, 11, 12, 13, 13],
  [0, 1, 2, 6, 7, 11, 11, 12, 12, 13],
  [0, 1, 2, 7, 7, 8, 11, 12, 13, 14],
  [0, 1, 2, 7, 7, 9, 10, 12, 12, 15],
  [0, 1, 2, 7, 7, 9, 10, 12, 13, 14],
  [0, 1, 2, 7, 7, 9, 11, 12, 12, 14],
  [0, 1, 2, 7, 7, 10, 11, 12, 12, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket1_2 : genWide 7 2 [0,1,2] = legalWide1_2 := by decide
end FourFinite

namespace FourFinite
def legalWide1_3 : List (List Nat) := [
  [0, 1, 3, 4, 6, 8, 10, 13, 15, 15],
  [0, 1, 3, 4, 6, 8, 11, 13, 14, 15],
  [0, 1, 3, 4, 6, 9, 10, 12, 15, 15],
  [0, 1, 3, 4, 6, 9, 10, 13, 14, 15],
  [0, 1, 3, 4, 6, 10, 10, 13, 13, 15],
  [0, 1, 3, 4, 6, 10, 11, 12, 13, 15],
  [0, 1, 3, 4, 6, 10, 11, 13, 13, 14],
  [0, 1, 3, 4, 7, 8, 10, 13, 14, 15],
  [0, 1, 3, 4, 7, 8, 11, 13, 14, 14],
  [0, 1, 3, 4, 7, 9, 10, 12, 14, 15],
  [0, 1, 3, 4, 7, 9, 10, 13, 14, 14],
  [0, 1, 3, 4, 7, 10, 10, 12, 13, 15],
  [0, 1, 3, 4, 7, 10, 10, 13, 13, 14],
  [0, 1, 3, 4, 7, 10, 11, 12, 13, 14],
  [0, 1, 3, 5, 6, 8, 10, 12, 15, 15],
  [0, 1, 3, 5, 6, 8, 10, 13, 14, 15],
  [0, 1, 3, 5, 6, 8, 11, 12, 14, 15],
  [0, 1, 3, 5, 6, 8, 11, 13, 14, 14],
  [0, 1, 3, 5, 6, 9, 10, 12, 14, 15],
  [0, 1, 3, 5, 6, 10, 10, 12, 13, 15],
  [0, 1, 3, 5, 6, 10, 11, 12, 12, 15],
  [0, 1, 3, 5, 6, 10, 11, 12, 13, 14],
  [0, 1, 3, 6, 6, 8, 10, 13, 13, 15],
  [0, 1, 3, 6, 6, 8, 11, 12, 13, 15],
  [0, 1, 3, 6, 6, 8, 11, 13, 13, 14],
  [0, 1, 3, 6, 6, 9, 10, 12, 13, 15],
  [0, 1, 3, 6, 6, 10, 11, 12, 13, 13],
  [0, 1, 3, 6, 7, 8, 10, 12, 13, 15],
  [0, 1, 3, 6, 7, 8, 10, 13, 13, 14],
  [0, 1, 3, 6, 7, 8, 11, 12, 13, 14],
  [0, 1, 3, 6, 7, 9, 10, 12, 12, 15],
  [0, 1, 3, 6, 7, 9, 10, 12, 13, 14],
  [0, 1, 3, 6, 7, 10, 10, 12, 13, 13],
  [0, 1, 3, 6, 7, 10, 11, 12, 12, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket1_3 : genWide 7 3 [0,1,3] = legalWide1_3 := by decide
end FourFinite

namespace FourFinite
def legalWide1_4 : List (List Nat) := [
  [0, 1, 4, 6, 7, 8, 10, 11, 13, 15],
  [0, 1, 4, 6, 7, 8, 11, 11, 13, 14],
  [0, 1, 4, 6, 7, 9, 10, 10, 13, 15],
  [0, 1, 4, 6, 7, 9, 10, 11, 12, 15],
  [0, 1, 4, 6, 7, 9, 10, 11, 13, 14],
  [0, 1, 4, 6, 7, 10, 10, 11, 13, 13],
  [0, 1, 4, 6, 7, 10, 11, 11, 12, 13],
  [0, 1, 4, 7, 7, 8, 10, 11, 13, 14],
  [0, 1, 4, 7, 7, 9, 10, 10, 12, 15],
  [0, 1, 4, 7, 7, 9, 10, 10, 13, 14],
  [0, 1, 4, 7, 7, 9, 10, 11, 12, 14],
  [0, 1, 4, 7, 7, 10, 10, 11, 12, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket1_4 : genWide 7 4 [0,1,4] = legalWide1_4 := by decide
end FourFinite

namespace FourFinite
def legalWide1_5 : List (List Nat) := [
  [0, 1, 5, 6, 6, 8, 10, 11, 13, 15],
  [0, 1, 5, 6, 6, 8, 11, 11, 12, 15],
  [0, 1, 5, 6, 6, 8, 11, 11, 13, 14],
  [0, 1, 5, 6, 6, 9, 10, 11, 12, 15],
  [0, 1, 5, 6, 6, 10, 11, 11, 12, 13],
  [0, 1, 5, 6, 7, 8, 10, 11, 12, 15],
  [0, 1, 5, 6, 7, 8, 10, 11, 13, 14],
  [0, 1, 5, 6, 7, 8, 11, 11, 12, 14],
  [0, 1, 5, 6, 7, 9, 10, 10, 12, 15],
  [0, 1, 5, 6, 7, 9, 10, 11, 12, 14],
  [0, 1, 5, 6, 7, 10, 10, 11, 12, 13],
  [0, 1, 5, 6, 7, 10, 11, 11, 12, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket1_5 : genWide 7 5 [0,1,5] = legalWide1_5 := by decide
end FourFinite

namespace FourFinite
def legalWide1_6 : List (List Nat) := [
  [0, 1, 6, 6, 7, 8, 10, 11, 13, 13],
  [0, 1, 6, 6, 7, 8, 11, 11, 12, 13],
  [0, 1, 6, 6, 7, 9, 10, 11, 12, 13],
  [0, 1, 6, 7, 7, 8, 10, 11, 12, 13],
  [0, 1, 6, 7, 7, 9, 10, 10, 12, 13],
  [0, 1, 6, 7, 7, 9, 10, 11, 12, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket1_6 : genWide 7 6 [0,1,6] = legalWide1_6 := by decide
end FourFinite

namespace FourFinite
def legalWide1_7 : List (List Nat) := [

]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket1_7 : genWide 7 7 [0,1,7] = legalWide1_7 := by decide
end FourFinite

namespace FourFinite
def legalWide2_2 : List (List Nat) := [
  [0, 2, 2, 2, 5, 11, 13, 13, 13, 14],
  [0, 2, 2, 2, 7, 9, 13, 13, 13, 14],
  [0, 2, 2, 2, 7, 11, 12, 13, 13, 13],
  [0, 2, 2, 3, 5, 10, 12, 13, 13, 15],
  [0, 2, 2, 3, 6, 9, 12, 13, 13, 15],
  [0, 2, 2, 3, 6, 10, 13, 13, 13, 13],
  [0, 2, 2, 5, 5, 9, 11, 12, 14, 15],
  [0, 2, 2, 5, 6, 9, 10, 13, 13, 15],
  [0, 2, 2, 5, 7, 9, 9, 12, 14, 15],
  [0, 2, 2, 5, 7, 9, 11, 12, 12, 15],
  [0, 2, 2, 5, 7, 9, 11, 12, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket2_2 : genWide 7 2 [0,2,2] = legalWide2_2 := by decide
end FourFinite

namespace FourFinite
def legalWide2_3 : List (List Nat) := [
  [0, 2, 3, 4, 5, 8, 9, 14, 15, 15],
  [0, 2, 3, 4, 5, 8, 11, 13, 14, 15],
  [0, 2, 3, 4, 5, 9, 9, 14, 14, 15],
  [0, 2, 3, 4, 5, 9, 10, 12, 15, 15],
  [0, 2, 3, 4, 5, 9, 10, 13, 14, 15],
  [0, 2, 3, 4, 5, 9, 11, 12, 14, 15],
  [0, 2, 3, 4, 5, 9, 11, 13, 14, 14],
  [0, 2, 3, 4, 7, 8, 9, 13, 14, 15],
  [0, 2, 3, 4, 7, 8, 11, 13, 13, 14],
  [0, 2, 3, 4, 7, 9, 9, 12, 14, 15],
  [0, 2, 3, 4, 7, 9, 9, 13, 14, 14],
  [0, 2, 3, 4, 7, 9, 10, 12, 13, 15],
  [0, 2, 3, 4, 7, 9, 10, 13, 13, 14],
  [0, 2, 3, 4, 7, 9, 11, 12, 13, 14],
  [0, 2, 3, 5, 5, 8, 9, 14, 14, 15],
  [0, 2, 3, 5, 5, 8, 11, 12, 14, 15],
  [0, 2, 3, 5, 5, 8, 11, 13, 14, 14],
  [0, 2, 3, 5, 5, 9, 10, 12, 14, 15],
  [0, 2, 3, 5, 5, 9, 11, 12, 14, 14],
  [0, 2, 3, 5, 6, 8, 9, 12, 15, 15],
  [0, 2, 3, 5, 6, 8, 9, 13, 14, 15],
  [0, 2, 3, 5, 6, 8, 11, 12, 13, 15],
  [0, 2, 3, 5, 6, 8, 11, 13, 13, 14],
  [0, 2, 3, 5, 6, 9, 9, 12, 14, 15],
  [0, 2, 3, 5, 6, 9, 10, 12, 13, 15],
  [0, 2, 3, 5, 6, 9, 11, 12, 12, 15],
  [0, 2, 3, 5, 6, 9, 11, 12, 13, 14],
  [0, 2, 3, 5, 7, 8, 9, 12, 14, 15],
  [0, 2, 3, 5, 7, 8, 9, 13, 14, 14],
  [0, 2, 3, 5, 7, 8, 11, 12, 13, 14],
  [0, 2, 3, 5, 7, 9, 9, 12, 14, 14],
  [0, 2, 3, 5, 7, 9, 10, 12, 12, 15],
  [0, 2, 3, 5, 7, 9, 10, 12, 13, 14],
  [0, 2, 3, 5, 7, 9, 11, 12, 12, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket2_3 : genWide 7 3 [0,2,3] = legalWide2_3 := by decide
end FourFinite

namespace FourFinite
def legalWide2_4 : List (List Nat) := [
  [0, 2, 4, 5, 7, 8, 9, 11, 14, 15],
  [0, 2, 4, 5, 7, 8, 11, 11, 13, 14],
  [0, 2, 4, 5, 7, 9, 9, 10, 14, 15],
  [0, 2, 4, 5, 7, 9, 9, 11, 14, 14],
  [0, 2, 4, 5, 7, 9, 10, 11, 12, 15],
  [0, 2, 4, 5, 7, 9, 10, 11, 13, 14],
  [0, 2, 4, 5, 7, 9, 11, 11, 12, 14],
  [0, 2, 4, 7, 7, 8, 9, 11, 13, 14],
  [0, 2, 4, 7, 7, 9, 9, 10, 12, 15],
  [0, 2, 4, 7, 7, 9, 9, 10, 13, 14],
  [0, 2, 4, 7, 7, 9, 9, 11, 12, 14],
  [0, 2, 4, 7, 7, 9, 10, 11, 12, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket2_4 : genWide 7 4 [0,2,4] = legalWide2_4 := by decide
end FourFinite

namespace FourFinite
def legalWide2_5 : List (List Nat) := [
  [0, 2, 5, 5, 6, 8, 9, 11, 14, 15],
  [0, 2, 5, 5, 6, 8, 11, 11, 12, 15],
  [0, 2, 5, 5, 6, 8, 11, 11, 13, 14],
  [0, 2, 5, 5, 6, 9, 10, 11, 12, 15],
  [0, 2, 5, 5, 6, 9, 11, 11, 12, 14],
  [0, 2, 5, 5, 7, 8, 9, 11, 14, 14],
  [0, 2, 5, 5, 7, 8, 11, 11, 12, 14],
  [0, 2, 5, 5, 7, 9, 10, 11, 12, 14],
  [0, 2, 5, 6, 7, 8, 9, 11, 12, 15],
  [0, 2, 5, 6, 7, 8, 9, 11, 13, 14],
  [0, 2, 5, 6, 7, 8, 11, 11, 12, 13],
  [0, 2, 5, 6, 7, 9, 9, 10, 12, 15],
  [0, 2, 5, 6, 7, 9, 9, 11, 12, 14],
  [0, 2, 5, 6, 7, 9, 10, 11, 12, 13],
  [0, 2, 5, 6, 7, 9, 11, 11, 12, 12],
  [0, 2, 5, 7, 7, 8, 9, 11, 12, 14],
  [0, 2, 5, 7, 7, 9, 9, 10, 12, 14],
  [0, 2, 5, 7, 7, 9, 10, 11, 12, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket2_5 : genWide 7 5 [0,2,5] = legalWide2_5 := by decide
end FourFinite

namespace FourFinite
def legalWide2_6 : List (List Nat) := [

]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket2_6 : genWide 7 6 [0,2,6] = legalWide2_6 := by decide
end FourFinite

namespace FourFinite
def legalWide2_7 : List (List Nat) := [

]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket2_7 : genWide 7 7 [0,2,7] = legalWide2_7 := by decide
end FourFinite

namespace FourFinite
def legalWide3_3 : List (List Nat) := [
  [0, 3, 3, 3, 5, 10, 12, 12, 12, 15],
  [0, 3, 3, 3, 5, 11, 12, 12, 12, 14],
  [0, 3, 3, 3, 6, 9, 12, 12, 12, 15],
  [0, 3, 3, 3, 6, 11, 12, 12, 12, 13],
  [0, 3, 3, 3, 7, 9, 12, 12, 12, 14],
  [0, 3, 3, 3, 7, 10, 12, 12, 12, 13],
  [0, 3, 3, 4, 4, 9, 10, 13, 14, 15],
  [0, 3, 3, 4, 5, 8, 9, 14, 14, 15],
  [0, 3, 3, 4, 5, 8, 10, 13, 14, 15],
  [0, 3, 3, 4, 5, 8, 11, 13, 14, 14],
  [0, 3, 3, 4, 5, 9, 10, 12, 14, 15],
  [0, 3, 3, 4, 5, 9, 10, 13, 14, 14],
  [0, 3, 3, 4, 6, 8, 9, 13, 14, 15],
  [0, 3, 3, 4, 6, 8, 10, 13, 13, 15],
  [0, 3, 3, 4, 6, 8, 11, 13, 13, 14],
  [0, 3, 3, 4, 6, 9, 10, 12, 13, 15],
  [0, 3, 3, 4, 6, 9, 10, 13, 13, 14],
  [0, 3, 3, 4, 7, 8, 9, 13, 14, 14],
  [0, 3, 3, 4, 7, 8, 10, 13, 13, 14],
  [0, 3, 3, 4, 7, 9, 10, 12, 13, 14],
  [0, 3, 3, 5, 6, 8, 8, 13, 14, 15],
  [0, 3, 3, 5, 6, 8, 9, 12, 14, 15],
  [0, 3, 3, 5, 6, 8, 9, 13, 14, 14],
  [0, 3, 3, 5, 6, 8, 10, 12, 13, 15],
  [0, 3, 3, 5, 6, 8, 10, 13, 13, 14],
  [0, 3, 3, 5, 6, 8, 11, 12, 13, 14],
  [0, 3, 3, 5, 6, 9, 10, 12, 12, 15],
  [0, 3, 3, 5, 6, 9, 10, 12, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket3_3 : genWide 7 3 [0,3,3] = legalWide3_3 := by decide
end FourFinite

namespace FourFinite
def legalWide3_4 : List (List Nat) := [
  [0, 3, 4, 4, 4, 11, 11, 11, 13, 14],
  [0, 3, 4, 4, 5, 10, 11, 11, 12, 15],
  [0, 3, 4, 4, 6, 9, 11, 11, 12, 15],
  [0, 3, 4, 4, 7, 9, 9, 10, 14, 15],
  [0, 3, 4, 4, 7, 9, 10, 10, 13, 15],
  [0, 3, 4, 4, 7, 9, 10, 11, 13, 14],
  [0, 3, 4, 5, 6, 8, 9, 10, 15, 15],
  [0, 3, 4, 5, 6, 8, 9, 11, 14, 15],
  [0, 3, 4, 5, 6, 8, 10, 11, 13, 15],
  [0, 3, 4, 5, 6, 8, 11, 11, 13, 14],
  [0, 3, 4, 5, 6, 9, 9, 10, 14, 15],
  [0, 3, 4, 5, 6, 9, 10, 10, 13, 15],
  [0, 3, 4, 5, 6, 9, 10, 11, 12, 15],
  [0, 3, 4, 5, 6, 9, 10, 11, 13, 14],
  [0, 3, 4, 5, 7, 8, 9, 10, 14, 15],
  [0, 3, 4, 5, 7, 8, 9, 11, 14, 14],
  [0, 3, 4, 5, 7, 8, 10, 11, 13, 14],
  [0, 3, 4, 5, 7, 9, 9, 10, 14, 14],
  [0, 3, 4, 5, 7, 9, 10, 10, 12, 15],
  [0, 3, 4, 5, 7, 9, 10, 10, 13, 14],
  [0, 3, 4, 5, 7, 9, 10, 11, 12, 14],
  [0, 3, 4, 6, 7, 8, 9, 10, 13, 15],
  [0, 3, 4, 6, 7, 8, 9, 11, 13, 14],
  [0, 3, 4, 6, 7, 8, 10, 11, 13, 13],
  [0, 3, 4, 6, 7, 9, 9, 10, 12, 15],
  [0, 3, 4, 6, 7, 9, 9, 10, 13, 14],
  [0, 3, 4, 6, 7, 9, 10, 10, 13, 13],
  [0, 3, 4, 6, 7, 9, 10, 11, 12, 13],
  [0, 3, 4, 7, 7, 8, 9, 10, 13, 14],
  [0, 3, 4, 7, 7, 9, 9, 10, 12, 14],
  [0, 3, 4, 7, 7, 9, 10, 10, 12, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket3_4 : genWide 7 4 [0,3,4] = legalWide3_4 := by decide
end FourFinite

namespace FourFinite
def legalWide3_5 : List (List Nat) := [
  [0, 3, 5, 5, 5, 10, 10, 10, 12, 15],
  [0, 3, 5, 5, 5, 10, 10, 10, 13, 14],
  [0, 3, 5, 5, 6, 8, 8, 11, 14, 15],
  [0, 3, 5, 5, 6, 8, 9, 10, 14, 15],
  [0, 3, 5, 5, 6, 8, 9, 11, 14, 14],
  [0, 3, 5, 5, 6, 8, 10, 11, 12, 15],
  [0, 3, 5, 5, 6, 8, 10, 11, 13, 14],
  [0, 3, 5, 5, 6, 8, 11, 11, 12, 14],
  [0, 3, 5, 5, 6, 9, 10, 10, 12, 15],
  [0, 3, 5, 5, 6, 9, 10, 11, 12, 14],
  [0, 3, 5, 6, 6, 8, 8, 11, 13, 15],
  [0, 3, 5, 6, 6, 8, 9, 10, 13, 15],
  [0, 3, 5, 6, 6, 8, 9, 11, 12, 15],
  [0, 3, 5, 6, 6, 8, 9, 11, 13, 14],
  [0, 3, 5, 6, 6, 8, 10, 11, 13, 13],
  [0, 3, 5, 6, 6, 8, 11, 11, 12, 13],
  [0, 3, 5, 6, 6, 9, 9, 10, 12, 15],
  [0, 3, 5, 6, 6, 9, 10, 11, 12, 13],
  [0, 3, 5, 6, 7, 8, 8, 11, 13, 14],
  [0, 3, 5, 6, 7, 8, 9, 10, 12, 15],
  [0, 3, 5, 6, 7, 8, 9, 10, 13, 14],
  [0, 3, 5, 6, 7, 8, 9, 11, 12, 14],
  [0, 3, 5, 6, 7, 8, 10, 11, 12, 13],
  [0, 3, 5, 6, 7, 9, 9, 10, 12, 14],
  [0, 3, 5, 6, 7, 9, 10, 10, 12, 13],
  [0, 3, 5, 6, 7, 9, 10, 11, 12, 12],
  [0, 3, 5, 7, 7, 8, 8, 10, 12, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket3_5 : genWide 7 5 [0,3,5] = legalWide3_5 := by decide
end FourFinite

namespace FourFinite
def legalWide3_6 : List (List Nat) := [
  [0, 3, 6, 6, 6, 9, 9, 9, 12, 15],
  [0, 3, 6, 6, 6, 9, 9, 9, 13, 14],
  [0, 3, 6, 7, 7, 8, 8, 9, 12, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket3_6 : genWide 7 6 [0,3,6] = legalWide3_6 := by decide
end FourFinite

namespace FourFinite
def legalWide3_7 : List (List Nat) := [
  [0, 3, 7, 7, 7, 8, 8, 8, 13, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem wide_bucket3_7 : genWide 7 7 [0,3,7] = legalWide3_7 := by decide
end FourFinite

namespace FourFinite
def wideLegal : Nat → Nat → List (List Nat)
  | 0, 0 => legalWide0_0
  | 0, 1 => legalWide0_1
  | 0, 2 => legalWide0_2
  | 0, 3 => legalWide0_3
  | 0, 4 => legalWide0_4
  | 0, 5 => legalWide0_5
  | 0, 6 => legalWide0_6
  | 0, 7 => legalWide0_7
  | 1, 1 => legalWide1_1
  | 1, 2 => legalWide1_2
  | 1, 3 => legalWide1_3
  | 1, 4 => legalWide1_4
  | 1, 5 => legalWide1_5
  | 1, 6 => legalWide1_6
  | 1, 7 => legalWide1_7
  | 2, 2 => legalWide2_2
  | 2, 3 => legalWide2_3
  | 2, 4 => legalWide2_4
  | 2, 5 => legalWide2_5
  | 2, 6 => legalWide2_6
  | 2, 7 => legalWide2_7
  | 3, 3 => legalWide3_3
  | 3, 4 => legalWide3_4
  | 3, 5 => legalWide3_5
  | 3, 6 => legalWide3_6
  | 3, 7 => legalWide3_7
  | 4, 4 => legalWide4_4
  | 4, 5 => legalWide4_5
  | 4, 6 => legalWide4_6
  | 4, 7 => legalWide4_7
  | 5, 5 => legalWide5_5
  | 5, 6 => legalWide5_6
  | 5, 7 => legalWide5_7
  | 6, 6 => legalWide6_6
  | 6, 7 => legalWide6_7
  | 7, 7 => legalWide7_7
  | _, _ => []
theorem wide_root_prune (a b : Nat) (ha : a≤b) (hb : b<16)
    (h : goodWideStrong [0,a,b] 7 b=true) : b<8 := by
  have hh : ∀ a b : Fin 16, a≤b → goodWideStrong [0,a.val,b.val] 7 b.val=true → b.val<8 := by decide
  exact hh ⟨a,ha.trans_lt hb⟩ ⟨b,hb⟩ ha h

theorem wide_cell_eq (a b : Nat) (hab : a≤b) (hb : b<8) :
    genWide 7 b [0,a,b]=wideLegal a b := by
  have ha : a<8 := by omega
  interval_cases a <;> interval_cases b
  · exact wide_bucket0_0
  · exact wide_bucket0_1
  · exact wide_bucket0_2
  · exact wide_bucket0_3
  · exact wide_bucket0_4
  · exact wide_bucket0_5
  · exact wide_bucket0_6
  · exact wide_bucket0_7
  · exact wide_bucket1_1
  · exact wide_bucket1_2
  · exact wide_bucket1_3
  · exact wide_bucket1_4
  · exact wide_bucket1_5
  · exact wide_bucket1_6
  · exact wide_bucket1_7
  · exact wide_bucket2_2
  · exact wide_bucket2_3
  · exact wide_bucket2_4
  · exact wide_bucket2_5
  · exact wide_bucket2_6
  · exact wide_bucket2_7
  · exact wide_bucket3_3
  · exact wide_bucket3_4
  · exact wide_bucket3_5
  · exact wide_bucket3_6
  · exact wide_bucket3_7
  · exact wide_bucket4_4
  · exact wide_bucket4_5
  · exact wide_bucket4_6
  · exact wide_bucket4_7
  · exact wide_bucket5_5
  · exact wide_bucket5_6
  · exact wide_bucket5_7
  · exact wide_bucket6_6
  · exact wide_bucket6_7
  · exact wide_bucket7_7
theorem normalized_wide_complete (t : List Nat) (hc : t.length=9)
    (hs : t.Pairwise (·≤·)) (hr : ∀ a∈t,a<16) (hg : goodWide (0::t) 0=true)
    (hn : noTriple (0::t) 4=true) :
    ∃ a b, a≤b ∧ b<8 ∧ 0::t ∈ wideLegal a b := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (show t ≠ [] by intro h; simp [h] at hc)
  obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil (show t ≠ [] by intro h; simp [h] at hc)
  have hu : u.length=7 := by simp at hc; omega
  have hb : b<16 := hr b (by simp)
  have hab : a≤b := (List.pairwise_cons.mp hs).1 b (by simp)
  have hsu := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
  have hru : ∀ c∈u, b≤c ∧ c<16 :=
    fun c hc=>⟨(List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c hc,hr c (by simp [hc])⟩
  have hg' : goodWide ([0,a,b]++u) 0=true := hg
  have hn' : noTriple ([0,a,b]++u) 4=true := hn
  have hpr := wide_strong_prefix [0,a,b] u b hru hg'
  rw [hu] at hpr
  have hb' := wide_root_prune a b hab hb hpr
  have hgen := genWide_complete [0,a,b] u b hsu hru hg' hn'
  rw [hu,wide_cell_eq a b hab hb'] at hgen
  exact ⟨a,b,hab,hb',hgen⟩
end FourFinite

namespace FourFinite

theorem low_bit (m i : Nat) (hi : i<4) :
    (m%16).testBit i=m.testBit i := by
  change (m % 2^4).testBit i=_
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

theorem low_row (l : List Nat) (i : Nat) (hi : i<4) :
    rowCount (l.map (·%16)) i=rowCount l i := by
  simp [rowCount,List.filter_map,Function.comp_def,low_bit _ _ hi]

theorem low_pair (l : List Nat) (i j : Nat) (hi : i<4) (hj : j<4) :
    pairCount (l.map (·%16)) (i,j)=pairCount l (i,j) := by
  simp [pairCount,List.filter_map,Function.comp_def,low_bit _ _ hi,low_bit _ _ hj]

theorem low_noTriple (l : List Nat) (h : noTriple l 5=true) :
    noTriple (l.map (·%16)) 4=true := by
  apply (noTriple_spec _ _).mpr
  intro i hi j hj hij k hk hik hjk a b hU
  have hU' : unionCount (l.map (·%16)) i j a b = unionCount l i j a b := by
    simp [unionCount,List.filter_map,Function.comp_def,unionB,low_bit _ _ hi,low_bit _ _ hj]
  have hK' : unionThirdCount (l.map (·%16)) i j k a b = unionThirdCount l i j k a b := by
    simp [unionThirdCount,List.filter_map,Function.comp_def,unionB,low_bit _ _ hi,low_bit _ _ hj,low_bit _ _ hk]
  rw [hU'] at hU
  rw [hK']
  exact (noTriple_spec _ _).mp h i (by omega) j (by omega) hij k (by omega) hik hjk a b hU

theorem low_sorted (l : List Nat) (hr : ∀ x∈l,x<32)
    (hs : (l.map sortKey).Pairwise (·≤·)) : (l.map (·%16)).Pairwise (·≤·) := by
  rw [List.pairwise_map] at *
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at *
    refine ⟨?_,ih (fun x hx=>hr x (by simp [hx])) hs.2⟩
    intro b hb
    have ht := hs.1 b hb
    have hA := hr a (by simp)
    have hB := hr b (by simp [hb])
    unfold sortKey at ht
    omega

theorem normalized_low_complete (l : List Nat) (hl : l.length=10)
    (hr : ∀ m∈l,m<32)
    (hrow : ∀ i : Fin 5,rowCount l i.val=5)
    (hpair : ∀ i j : Fin 5,i≠j → 1≤pairCount l (i.val,j.val) ∧ pairCount l (i.val,j.val)≤4)
    (hno : noTriple l 5=true)
    (hord : (l.map sortKey).Pairwise (·≤·)) (hzero : l.head!%16=0) :
    ∃ a b, a≤b ∧ b<8 ∧ l.map (·%16) ∈ wideLegal a b := by
  let L := l.map (·%16)
  have hg : goodWide L 0=true := by
    unfold goodWide
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨?_,?_⟩
    · intro i hi
      have hi4 : i<4 := by simp [rows] at hi; omega
      have hi5 : i<5 := by omega
      have hh := hrow ⟨i,hi5⟩
      rw [low_row l i hi4]
      change rowCount l i=5 at hh
      omega
    · intro ij hij
      have h := pair_index ij hij
      have hn : ij.1≠ij.2 := by
        simp [pairs] at hij
        rcases hij with hp|hp|hp|hp|hp|hp <;> subst ij <;> decide
      have hp := hpair ⟨ij.1,by omega⟩ ⟨ij.2,by omega⟩ (fun he=>hn (congrArg Fin.val he))
      change 1≤pairCount l (ij.1,ij.2) ∧ pairCount l (ij.1,ij.2)≤4 at hp
      rw [←Prod.eta ij,low_pair l ij.1 ij.2 h.1 h.2]
      omega
  have hs : L.Pairwise (·≤·) := low_sorted l hr hord
  have hn : noTriple L 4=true := low_noTriple l hno
  have hL : L.length=10 := by simp [L,hl]
  have hR : ∀ x∈L,x<16 := by
    intro x hx
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
    omega
  cases ht : L with
  | nil => simp [ht] at hL
  | cons a t =>
    have ha : a=0 := by
      cases hll : l with
      | nil => simp [hll] at hl
      | cons b u =>
        have he : b%16=a := by simpa [L,hll] using congrArg List.head! ht
        simp [hll] at hzero
        omega
    subst a
    rw [ht] at hg hn hs hL hR
    change ∃ a b, a≤b ∧ b<8 ∧ L ∈ wideLegal a b
    rw [ht]
    exact normalized_wide_complete t (by simp at hL; omega)
      (List.pairwise_cons.mp hs).2 (fun a ha=>hR a (by simp [ha])) hg hn

end FourFinite

namespace FourFinite

def genHigh : List Nat → Nat → List (List Nat)
  | [], k => if k=0 then [[]] else []
  | a::t, k =>
    ((genHigh t k).map (a::·)) ++
      (if k=0 then [] else (genHigh t (k-1)).map ((a+16)::·))

theorem genHigh_complete (l : List Nat) (hr : ∀ x∈l,x<32) :
    l∈genHigh (l.map (·%16)) (rowCount l 4) := by
  induction l with
  | nil => simp [genHigh,rowCount]
  | cons a t ih =>
    have ha := hr a (by simp)
    have hbit : a.testBit 4 = decide (16≤a) := by
      have hh : ∀ a : Fin 32,a.val.testBit 4 = decide (16≤a.val) := by decide
      exact hh ⟨a,ha⟩
    have ht := ih (fun x hx=>hr x (by simp [hx]))
    by_cases h : 16≤a
    · have he : a%16+16=a := by omega
      have hrc : rowCount (a::t) 4 = rowCount t 4+1 := by simp [rowCount,hbit,h]
      rw [List.map_cons,hrc,genHigh]
      apply List.mem_append.mpr
      right
      simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false,Nat.add_sub_cancel,List.mem_map]
      exact ⟨t,ht,by rw [he]⟩
    · have he : a%16=a := by omega
      have hrc : rowCount (a::t) 4 = rowCount t 4 := by simp [rowCount,hbit,h]
      rw [List.map_cons,hrc,genHigh]
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨t,ht,by rw [he]⟩

def genFiveHigh (l : List Nat) : List (List Nat) :=
  (genHigh l 5).filter fun L =>
    decide ((L.map sortKey).Pairwise (·≤·)) &&
    (List.range 4).all (fun i=>decide (1≤pairCount L (i,4)) && decide (pairCount L (i,4)≤4)) &&
    noTriple L 5

theorem genFiveHigh_complete (l : List Nat) (hr : ∀ x∈l,x<32)
    (hrow : rowCount l 4=5)
    (hpair : ∀ i<4, 1≤pairCount l (i,4) ∧ pairCount l (i,4)≤4)
    (hno : noTriple l 5=true)
    (hord : (l.map sortKey).Pairwise (·≤·)) :
    l∈genFiveHigh (l.map (·%16)) := by
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · rw [←hrow]
    exact genHigh_complete l hr
  · simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range]
    exact ⟨⟨hord,hpair⟩,hno⟩
end FourFinite

namespace DirectModel
open FourFinite

theorem low_adj (l : List Nat) (hl : l.length=10) (i j : Nat) (hi : i<18) (hj : j<18) :
    adjB (l.map (·%16)) i j=adjB l i j := by
  unfold adjB
  split
  · rename_i h
    split
    · rfl
    · have hi' : i<l.length := by omega
      rw [getElem!_pos _ i (by simp [hi']),List.getElem_map,getElem!_pos l i hi',low_bit _ _ (by omega)]
  · split
    · rename_i h
      have hj' : j<l.length := by omega
      rw [getElem!_pos _ j (by simp [hj']),List.getElem_map,getElem!_pos l j hj',low_bit _ _ (by omega)]
    · rfl

theorem lift_four (l f : List Nat) (h : validMap 4 (l.map (·%16)) f=true) :
    validMap 5 l f=true := by
  simp only [validMap,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.length_map] at *
  obtain ⟨⟨⟨⟨hl,hf⟩,hn⟩,hb⟩,hc⟩:=h
  refine ⟨⟨⟨⟨hl,hf⟩,hn⟩,?_⟩,?_⟩
  · intro x hx
    have hh := hb x hx
    omega
  · intro i hi j hj
    have hii := List.mem_range.mp hi
    have hjj := List.mem_range.mp hj
    have hfi : f[i]!<18 := by
      rw [getElem!_pos f i (by omega)]
      exact hb _ (List.getElem_mem _)
    have hfj : f[j]!<18 := by
      rw [getElem!_pos f j (by omega)]
      exact hb _ (List.getElem_mem _)
    rw [←low_adj l hl _ _ hfi hfj]
    exact hc i hi j hj

end DirectModel

namespace DirectModel
def four0 : List (List Nat × List Nat) := [
  ([0, 0, 0, 0, 7, 11, 13, 14, 15, 15], [6, 11, 9, 13, 7, 5, 15, 0, 17, 4, 8]),
  ([0, 0, 1, 2, 4, 8, 15, 15, 15, 15], [3, 10, 2, 12, 1, 4, 14, 6, 16, 5, 0]),
  ([0, 0, 1, 2, 4, 11, 13, 14, 15, 15], [2, 10, 1, 16, 5, 12, 3, 6, 14, 4, 0]),
  ([0, 0, 1, 2, 7, 8, 13, 14, 15, 15], [2, 10, 1, 14, 4, 12, 3, 6, 16, 5, 0]),
  ([0, 0, 1, 4, 7, 8, 11, 14, 15, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 0, 1, 6, 7, 10, 11, 12, 13, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 0, 1, 6, 7, 10, 11, 13, 13, 14], [8, 10, 7, 13, 6, 15, 5, 4, 17, 3, 9]),
  ([0, 0, 1, 6, 7, 11, 11, 12, 13, 14], [5, 10, 6, 15, 8, 13, 7, 4, 17, 3, 9])
]
set_option maxHeartbeats 1000000 in
theorem four0_ok : four0.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four8 : List (List Nat × List Nat) := [
  ([0, 0, 1, 7, 7, 10, 11, 12, 13, 14], [3, 10, 4, 17, 8, 13, 7, 6, 15, 5, 9]),
  ([0, 0, 2, 4, 7, 8, 11, 13, 15, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 0, 2, 5, 7, 9, 11, 12, 14, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 0, 2, 5, 7, 9, 11, 13, 14, 14], [9, 11, 8, 12, 6, 15, 5, 4, 17, 3, 7]),
  ([0, 0, 2, 5, 7, 11, 11, 12, 13, 14], [1, 11, 0, 15, 2, 12, 4, 7, 16, 8, 3]),
  ([0, 0, 2, 7, 7, 9, 11, 12, 13, 14], [1, 11, 0, 17, 2, 12, 6, 7, 14, 8, 5]),
  ([0, 0, 3, 4, 7, 9, 10, 13, 14, 15], [8, 11, 6, 15, 5, 13, 7, 2, 17, 4, 9]),
  ([0, 0, 3, 4, 7, 9, 11, 13, 14, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2])
]
set_option maxHeartbeats 1000000 in
theorem four8_ok : four8.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four16 : List (List Nat × List Nat) := [
  ([0, 0, 3, 4, 7, 10, 11, 13, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 3, 5, 6, 8, 11, 13, 14, 15], [8, 11, 4, 17, 3, 13, 7, 2, 15, 6, 9]),
  ([0, 0, 3, 5, 6, 9, 10, 13, 14, 15], [9, 11, 8, 12, 6, 15, 5, 4, 17, 3, 7]),
  ([0, 0, 3, 5, 6, 9, 11, 12, 14, 15], [9, 11, 8, 14, 7, 13, 5, 4, 17, 2, 6]),
  ([0, 0, 3, 5, 6, 9, 11, 13, 14, 14], [9, 11, 8, 12, 6, 15, 5, 4, 17, 3, 7]),
  ([0, 0, 3, 5, 6, 10, 11, 12, 13, 15], [9, 13, 8, 14, 7, 11, 5, 3, 17, 2, 6]),
  ([0, 0, 3, 5, 6, 10, 11, 13, 13, 14], [8, 10, 7, 13, 6, 15, 5, 3, 17, 4, 9]),
  ([0, 0, 3, 5, 6, 11, 11, 12, 13, 14], [5, 10, 6, 15, 8, 13, 7, 2, 17, 4, 9])
]
set_option maxHeartbeats 1000000 in
theorem four16_ok : four16.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four24 : List (List Nat × List Nat) := [
  ([0, 0, 3, 5, 7, 8, 11, 13, 14, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 3, 5, 7, 9, 10, 12, 14, 15], [9, 11, 8, 16, 7, 13, 3, 6, 15, 2, 4]),
  ([0, 0, 3, 5, 7, 9, 10, 13, 14, 14], [9, 11, 8, 12, 6, 15, 5, 4, 17, 3, 7]),
  ([0, 0, 3, 5, 7, 9, 11, 12, 14, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 3, 5, 7, 10, 11, 12, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 3, 6, 7, 8, 11, 13, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 3, 6, 7, 9, 10, 12, 13, 15], [9, 13, 8, 16, 7, 11, 3, 5, 15, 2, 4]),
  ([0, 0, 3, 6, 7, 9, 10, 13, 13, 14], [8, 10, 7, 13, 5, 15, 6, 4, 17, 3, 9])
]
set_option maxHeartbeats 1000000 in
theorem four24_ok : four24.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four32 : List (List Nat × List Nat) := [
  ([0, 0, 3, 6, 7, 9, 11, 12, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 3, 6, 7, 10, 11, 12, 13, 13], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 3, 7, 7, 9, 10, 12, 13, 14], [3, 10, 4, 17, 8, 13, 7, 2, 15, 6, 9]),
  ([0, 0, 4, 7, 7, 9, 10, 11, 13, 14], [1, 11, 0, 17, 6, 12, 7, 2, 14, 8, 5]),
  ([0, 0, 5, 6, 7, 8, 11, 11, 13, 14], [1, 11, 0, 15, 3, 12, 4, 5, 16, 8, 2]),
  ([0, 0, 5, 6, 7, 9, 10, 11, 12, 15], [9, 15, 7, 16, 6, 11, 3, 5, 13, 2, 4]),
  ([0, 0, 5, 6, 7, 9, 10, 11, 13, 14], [1, 11, 0, 15, 3, 12, 4, 5, 16, 8, 2]),
  ([0, 0, 5, 6, 7, 9, 11, 11, 12, 14], [7, 10, 6, 15, 5, 13, 8, 4, 17, 3, 9])
]
set_option maxHeartbeats 1000000 in
theorem four32_ok : four32.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four40 : List (List Nat × List Nat) := [
  ([0, 0, 5, 6, 7, 10, 11, 11, 12, 13], [1, 11, 0, 15, 3, 12, 4, 8, 16, 9, 2]),
  ([0, 0, 5, 7, 7, 9, 10, 11, 12, 14], [3, 10, 4, 17, 2, 13, 8, 7, 15, 6, 9]),
  ([0, 0, 6, 7, 7, 9, 10, 11, 12, 13], [1, 11, 0, 17, 6, 12, 7, 8, 14, 9, 5]),
  ([0, 1, 1, 3, 5, 9, 14, 14, 14, 14], [3, 11, 0, 12, 2, 4, 14, 6, 16, 5, 1]),
  ([0, 1, 1, 3, 5, 10, 12, 14, 14, 15], [2, 11, 0, 16, 5, 12, 3, 6, 14, 4, 1]),
  ([0, 1, 1, 3, 6, 9, 12, 14, 14, 15], [2, 11, 0, 14, 4, 12, 3, 6, 16, 5, 1]),
  ([0, 1, 1, 5, 6, 9, 10, 14, 14, 15], [2, 11, 0, 12, 4, 14, 3, 6, 16, 5, 1]),
  ([0, 1, 1, 6, 6, 10, 11, 12, 13, 15], [3, 11, 4, 17, 7, 13, 8, 5, 15, 6, 9])
]
set_option maxHeartbeats 1000000 in
theorem four40_ok : four40.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four48 : List (List Nat × List Nat) := [
  ([0, 1, 1, 6, 7, 10, 10, 12, 13, 15], [5, 11, 6, 15, 7, 13, 8, 3, 17, 4, 9]),
  ([0, 1, 1, 6, 7, 10, 11, 12, 12, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 1, 1, 6, 7, 10, 11, 12, 13, 14], [8, 10, 7, 13, 6, 15, 5, 4, 17, 3, 9]),
  ([0, 1, 2, 4, 7, 8, 11, 13, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 1, 2, 4, 7, 9, 10, 12, 15, 15], [5, 10, 1, 16, 6, 12, 2, 7, 14, 3, 0]),
  ([0, 1, 2, 4, 7, 9, 10, 13, 14, 15], [8, 11, 6, 15, 5, 13, 7, 2, 17, 4, 9]),
  ([0, 1, 2, 4, 7, 9, 11, 12, 14, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 1, 2, 4, 7, 9, 11, 13, 14, 14], [5, 10, 1, 16, 6, 12, 2, 7, 14, 3, 0])
]
set_option maxHeartbeats 1000000 in
theorem four48_ok : four48.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four56 : List (List Nat × List Nat) := [
  ([0, 1, 2, 4, 7, 10, 11, 12, 13, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 1, 2, 4, 7, 10, 11, 13, 13, 14], [5, 12, 2, 16, 6, 10, 1, 9, 14, 3, 0]),
  ([0, 1, 2, 4, 7, 11, 11, 12, 13, 14], [7, 14, 3, 16, 8, 10, 1, 9, 12, 2, 0]),
  ([0, 1, 2, 5, 6, 8, 11, 12, 15, 15], [3, 10, 1, 14, 4, 12, 2, 7, 16, 5, 0]),
  ([0, 1, 2, 5, 6, 8, 11, 13, 14, 15], [3, 10, 1, 14, 4, 12, 2, 7, 16, 5, 0]),
  ([0, 1, 2, 5, 6, 9, 10, 12, 15, 15], [2, 11, 0, 12, 4, 14, 3, 6, 16, 5, 1]),
  ([0, 1, 2, 5, 6, 9, 11, 12, 14, 15], [2, 11, 0, 12, 4, 14, 3, 6, 16, 5, 1]),
  ([0, 1, 2, 5, 6, 10, 11, 12, 13, 15], [1, 10, 0, 13, 3, 14, 4, 6, 16, 5, 2])
]
set_option maxHeartbeats 1000000 in
theorem four56_ok : four56.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def fourChunks0 : Fin 8 → List (List Nat × List Nat) := ![four0, four8, four16, four24, four32, four40, four48, four56]
theorem fourChunks0_valid (k : Fin 8) : (fourChunks0 k).all (fun p=>validMap 4 p.1 p.2)=true := by
  fin_cases k
  · exact four0_ok
  · exact four8_ok
  · exact four16_ok
  · exact four24_ok
  · exact four32_ok
  · exact four40_ok
  · exact four48_ok
  · exact four56_ok
def four64 : List (List Nat × List Nat) := [
  ([0, 1, 2, 5, 6, 11, 11, 12, 12, 15], [6, 10, 5, 16, 1, 13, 0, 9, 14, 4, 2]),
  ([0, 1, 2, 5, 6, 11, 11, 12, 13, 14], [5, 10, 6, 15, 8, 13, 7, 2, 17, 4, 9]),
  ([0, 1, 2, 5, 7, 8, 11, 12, 14, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 1, 2, 5, 7, 8, 11, 13, 14, 14], [3, 10, 1, 14, 4, 12, 2, 7, 16, 5, 0]),
  ([0, 1, 2, 5, 7, 9, 10, 12, 14, 15], [2, 11, 0, 12, 4, 14, 3, 6, 16, 5, 1]),
  ([0, 1, 2, 5, 7, 9, 11, 12, 14, 14], [2, 11, 0, 12, 4, 14, 3, 6, 16, 5, 1]),
  ([0, 1, 2, 5, 7, 10, 11, 12, 12, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 1, 2, 5, 7, 10, 11, 12, 13, 14], [1, 11, 0, 15, 2, 12, 4, 7, 16, 8, 3])
]
set_option maxHeartbeats 1000000 in
theorem four64_ok : four64.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four72 : List (List Nat × List Nat) := [
  ([0, 1, 2, 5, 7, 11, 11, 12, 12, 14], [8, 11, 7, 16, 9, 12, 4, 0, 15, 1, 3]),
  ([0, 1, 2, 6, 7, 8, 11, 12, 13, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 1, 2, 6, 7, 8, 11, 13, 13, 14], [3, 12, 2, 14, 4, 10, 1, 9, 16, 5, 0]),
  ([0, 1, 2, 6, 7, 9, 10, 12, 13, 15], [1, 10, 0, 13, 4, 14, 3, 5, 16, 6, 2]),
  ([0, 1, 2, 6, 7, 9, 11, 12, 12, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 1, 2, 6, 7, 9, 11, 12, 13, 14], [8, 11, 7, 14, 9, 12, 6, 0, 17, 1, 5]),
  ([0, 1, 2, 6, 7, 10, 11, 12, 13, 13], [1, 10, 0, 13, 4, 14, 3, 6, 16, 5, 2]),
  ([0, 1, 2, 6, 7, 11, 11, 12, 12, 13], [6, 10, 5, 16, 1, 13, 0, 4, 14, 3, 2])
]
set_option maxHeartbeats 1000000 in
theorem four72_ok : four72.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four80 : List (List Nat × List Nat) := [
  ([0, 1, 2, 7, 7, 8, 11, 12, 13, 14], [7, 14, 5, 16, 8, 10, 1, 9, 12, 2, 0]),
  ([0, 1, 2, 7, 7, 9, 10, 12, 12, 15], [4, 10, 3, 14, 1, 13, 0, 9, 16, 6, 2]),
  ([0, 1, 2, 7, 7, 9, 10, 12, 13, 14], [4, 10, 3, 14, 1, 13, 0, 9, 16, 6, 2]),
  ([0, 1, 2, 7, 7, 9, 11, 12, 12, 14], [8, 11, 7, 14, 9, 12, 6, 0, 17, 1, 5]),
  ([0, 1, 2, 7, 7, 10, 11, 12, 12, 13], [4, 10, 3, 14, 1, 13, 0, 6, 16, 5, 2]),
  ([0, 1, 3, 4, 6, 8, 10, 13, 15, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 1, 3, 4, 6, 8, 11, 13, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 1, 3, 4, 6, 9, 10, 12, 15, 15], [3, 11, 0, 14, 4, 12, 2, 7, 16, 5, 1])
]
set_option maxHeartbeats 1000000 in
theorem four80_ok : four80.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four88 : List (List Nat × List Nat) := [
  ([0, 1, 3, 4, 6, 9, 10, 13, 14, 15], [7, 10, 9, 13, 5, 15, 6, 3, 17, 4, 8]),
  ([0, 1, 3, 4, 6, 10, 10, 13, 13, 15], [8, 10, 7, 16, 9, 12, 4, 1, 15, 0, 3]),
  ([0, 1, 3, 4, 6, 10, 11, 12, 13, 15], [1, 10, 0, 15, 2, 12, 4, 8, 16, 7, 3]),
  ([0, 1, 3, 4, 6, 10, 11, 13, 13, 14], [8, 10, 7, 13, 6, 15, 5, 3, 17, 4, 9]),
  ([0, 1, 3, 4, 7, 8, 10, 13, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 1, 3, 4, 7, 8, 11, 13, 14, 14], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 1, 3, 4, 7, 9, 10, 12, 14, 15], [3, 11, 0, 14, 4, 12, 2, 7, 16, 5, 1]),
  ([0, 1, 3, 4, 7, 9, 10, 13, 14, 14], [3, 11, 0, 14, 4, 12, 2, 7, 16, 5, 1])
]
set_option maxHeartbeats 1000000 in
theorem four88_ok : four88.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four96 : List (List Nat × List Nat) := [
  ([0, 1, 3, 4, 7, 10, 10, 12, 13, 15], [5, 11, 6, 15, 7, 13, 8, 2, 17, 4, 9]),
  ([0, 1, 3, 4, 7, 10, 10, 13, 13, 14], [6, 11, 5, 16, 0, 13, 1, 9, 14, 4, 2]),
  ([0, 1, 3, 4, 7, 10, 11, 12, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 1, 3, 5, 6, 8, 10, 12, 15, 15], [5, 11, 0, 16, 6, 12, 2, 7, 14, 3, 1]),
  ([0, 1, 3, 5, 6, 8, 10, 13, 14, 15], [7, 10, 9, 13, 5, 15, 6, 3, 17, 4, 8]),
  ([0, 1, 3, 5, 6, 8, 11, 12, 14, 15], [6, 10, 9, 15, 5, 13, 7, 2, 17, 4, 8]),
  ([0, 1, 3, 5, 6, 8, 11, 13, 14, 14], [5, 11, 0, 16, 6, 12, 2, 7, 14, 3, 1]),
  ([0, 1, 3, 5, 6, 9, 10, 12, 14, 15], [2, 11, 0, 12, 4, 14, 3, 6, 16, 5, 1])
]
set_option maxHeartbeats 1000000 in
theorem four96_ok : four96.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four104 : List (List Nat × List Nat) := [
  ([0, 1, 3, 5, 6, 10, 10, 12, 13, 15], [8, 14, 3, 16, 7, 11, 0, 9, 12, 2, 1]),
  ([0, 1, 3, 5, 6, 10, 11, 12, 12, 15], [6, 12, 2, 16, 5, 11, 0, 9, 14, 3, 1]),
  ([0, 1, 3, 5, 6, 10, 11, 12, 13, 14], [8, 10, 7, 13, 6, 15, 5, 3, 17, 4, 9]),
  ([0, 1, 3, 6, 6, 8, 10, 13, 13, 15], [8, 10, 7, 14, 9, 12, 6, 1, 17, 0, 5]),
  ([0, 1, 3, 6, 6, 8, 11, 12, 13, 15], [4, 11, 3, 14, 0, 13, 1, 9, 16, 6, 2]),
  ([0, 1, 3, 6, 6, 8, 11, 13, 13, 14], [4, 11, 3, 14, 0, 13, 1, 9, 16, 6, 2]),
  ([0, 1, 3, 6, 6, 9, 10, 12, 13, 15], [8, 14, 5, 16, 7, 11, 0, 9, 12, 2, 1]),
  ([0, 1, 3, 6, 6, 10, 11, 12, 13, 13], [4, 11, 3, 14, 0, 13, 1, 5, 16, 6, 2])
]
set_option maxHeartbeats 1000000 in
theorem four104_ok : four104.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four112 : List (List Nat × List Nat) := [
  ([0, 1, 3, 6, 7, 8, 10, 12, 13, 15], [8, 10, 7, 14, 9, 12, 6, 1, 17, 0, 5]),
  ([0, 1, 3, 6, 7, 8, 10, 13, 13, 14], [8, 10, 7, 13, 5, 15, 6, 4, 17, 3, 9]),
  ([0, 1, 3, 6, 7, 8, 11, 12, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 1, 3, 6, 7, 9, 10, 12, 12, 15], [4, 12, 2, 14, 3, 11, 0, 9, 16, 5, 1]),
  ([0, 1, 3, 6, 7, 9, 10, 12, 13, 14], [8, 10, 7, 13, 5, 15, 6, 4, 17, 3, 9]),
  ([0, 1, 3, 6, 7, 10, 10, 12, 13, 13], [6, 11, 5, 16, 0, 13, 1, 3, 14, 4, 2]),
  ([0, 1, 3, 6, 7, 10, 11, 12, 12, 13], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 1, 4, 6, 7, 8, 10, 11, 13, 15], [7, 11, 6, 15, 5, 13, 8, 3, 17, 4, 9])
]
set_option maxHeartbeats 1000000 in
theorem four112_ok : four112.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four120 : List (List Nat × List Nat) := [
  ([0, 1, 4, 6, 7, 8, 11, 11, 13, 14], [3, 12, 2, 14, 4, 10, 1, 9, 16, 5, 0]),
  ([0, 1, 4, 6, 7, 9, 10, 10, 13, 15], [7, 11, 6, 12, 9, 14, 8, 0, 17, 1, 5]),
  ([0, 1, 4, 6, 7, 9, 10, 11, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 1, 4, 6, 7, 9, 10, 11, 13, 14], [7, 11, 6, 12, 9, 14, 8, 0, 17, 1, 5]),
  ([0, 1, 4, 6, 7, 10, 10, 11, 13, 13], [9, 10, 8, 16, 4, 12, 3, 1, 15, 0, 2]),
  ([0, 1, 4, 6, 7, 10, 11, 11, 12, 13], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 1, 4, 7, 7, 8, 10, 11, 13, 14], [6, 12, 5, 16, 7, 10, 1, 9, 14, 2, 0]),
  ([0, 1, 4, 7, 7, 9, 10, 10, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2])
]
set_option maxHeartbeats 1000000 in
theorem four120_ok : four120.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def fourChunks64 : Fin 8 → List (List Nat × List Nat) := ![four64, four72, four80, four88, four96, four104, four112, four120]
theorem fourChunks64_valid (k : Fin 8) : (fourChunks64 k).all (fun p=>validMap 4 p.1 p.2)=true := by
  fin_cases k
  · exact four64_ok
  · exact four72_ok
  · exact four80_ok
  · exact four88_ok
  · exact four96_ok
  · exact four104_ok
  · exact four112_ok
  · exact four120_ok
def four128 : List (List Nat × List Nat) := [
  ([0, 1, 4, 7, 7, 9, 10, 10, 13, 14], [7, 11, 6, 12, 9, 14, 8, 0, 17, 1, 5]),
  ([0, 1, 4, 7, 7, 9, 10, 11, 12, 14], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 1, 4, 7, 7, 10, 10, 11, 12, 13], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 1, 5, 6, 6, 8, 10, 11, 13, 15], [4, 11, 3, 12, 0, 15, 1, 9, 16, 8, 2]),
  ([0, 1, 5, 6, 6, 8, 11, 11, 12, 15], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 1, 5, 6, 6, 8, 11, 11, 13, 14], [4, 11, 3, 12, 0, 15, 1, 9, 16, 8, 2]),
  ([0, 1, 5, 6, 6, 9, 10, 11, 12, 15], [7, 12, 5, 16, 6, 11, 0, 9, 14, 2, 1]),
  ([0, 1, 5, 6, 6, 10, 11, 11, 12, 13], [4, 11, 3, 12, 0, 15, 1, 8, 16, 9, 2])
]
set_option maxHeartbeats 1000000 in
theorem four128_ok : four128.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four136 : List (List Nat × List Nat) := [
  ([0, 1, 5, 6, 7, 8, 10, 11, 12, 15], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 1, 5, 6, 7, 8, 10, 11, 13, 14], [4, 11, 3, 12, 0, 15, 1, 9, 16, 8, 2]),
  ([0, 1, 5, 6, 7, 8, 11, 11, 12, 14], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 1, 5, 6, 7, 9, 10, 10, 12, 15], [4, 12, 2, 14, 3, 11, 0, 9, 16, 5, 1]),
  ([0, 1, 5, 6, 7, 9, 10, 11, 12, 14], [7, 10, 6, 15, 5, 13, 8, 4, 17, 3, 9]),
  ([0, 1, 5, 6, 7, 10, 10, 11, 12, 13], [4, 11, 3, 12, 0, 15, 1, 8, 16, 9, 2]),
  ([0, 1, 5, 6, 7, 10, 11, 11, 12, 12], [9, 11, 8, 16, 3, 12, 4, 0, 15, 1, 2]),
  ([0, 1, 6, 6, 7, 8, 10, 11, 13, 13], [9, 10, 8, 14, 7, 12, 6, 1, 17, 0, 5])
]
set_option maxHeartbeats 1000000 in
theorem four136_ok : four136.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four144 : List (List Nat × List Nat) := [
  ([0, 1, 6, 6, 7, 8, 11, 11, 12, 13], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 1, 6, 6, 7, 9, 10, 11, 12, 13], [7, 11, 6, 12, 8, 14, 9, 0, 17, 1, 5]),
  ([0, 1, 6, 7, 7, 8, 10, 11, 12, 13], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 1, 6, 7, 7, 9, 10, 10, 12, 13], [7, 11, 6, 12, 8, 14, 9, 0, 17, 1, 5]),
  ([0, 1, 6, 7, 7, 9, 10, 11, 12, 12], [9, 11, 8, 14, 6, 12, 7, 0, 17, 1, 5]),
  ([0, 2, 2, 3, 5, 10, 12, 13, 13, 15], [3, 10, 2, 14, 4, 13, 0, 9, 16, 5, 1]),
  ([0, 2, 2, 3, 6, 9, 12, 13, 13, 15], [3, 10, 2, 16, 5, 13, 0, 9, 14, 4, 1]),
  ([0, 2, 2, 3, 6, 10, 13, 13, 13, 13], [3, 10, 0, 13, 2, 4, 14, 6, 16, 5, 1])
]
set_option maxHeartbeats 1000000 in
theorem four144_ok : four144.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four152 : List (List Nat × List Nat) := [
  ([0, 2, 2, 5, 5, 9, 11, 12, 14, 15], [1, 11, 2, 17, 0, 13, 5, 8, 14, 9, 6]),
  ([0, 2, 2, 5, 6, 9, 10, 13, 13, 15], [2, 10, 0, 13, 3, 14, 4, 5, 16, 6, 1]),
  ([0, 2, 2, 5, 7, 9, 9, 12, 14, 15], [1, 11, 2, 15, 0, 13, 3, 8, 16, 9, 4]),
  ([0, 2, 2, 5, 7, 9, 11, 12, 12, 15], [8, 11, 7, 13, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 2, 2, 5, 7, 9, 11, 12, 13, 14], [7, 11, 9, 12, 6, 15, 5, 4, 17, 3, 8]),
  ([0, 2, 3, 4, 5, 8, 9, 14, 15, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 2, 3, 4, 5, 8, 11, 13, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 2, 3, 4, 5, 9, 9, 14, 14, 15], [6, 10, 5, 16, 2, 12, 1, 4, 14, 3, 0])
]
set_option maxHeartbeats 1000000 in
theorem four152_ok : four152.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four160 : List (List Nat × List Nat) := [
  ([0, 2, 3, 4, 5, 9, 10, 12, 15, 15], [3, 13, 0, 14, 4, 10, 2, 7, 16, 6, 1]),
  ([0, 2, 3, 4, 5, 9, 10, 13, 14, 15], [9, 11, 8, 12, 6, 15, 5, 3, 17, 4, 7]),
  ([0, 2, 3, 4, 5, 9, 11, 12, 14, 15], [9, 11, 8, 14, 7, 13, 5, 1, 17, 2, 6]),
  ([0, 2, 3, 4, 5, 9, 11, 13, 14, 14], [9, 11, 8, 12, 6, 15, 5, 3, 17, 4, 7]),
  ([0, 2, 3, 4, 7, 8, 9, 13, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 2, 3, 4, 7, 8, 11, 13, 13, 14], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 2, 3, 4, 7, 9, 9, 12, 14, 15], [5, 10, 6, 15, 9, 12, 8, 0, 17, 3, 7]),
  ([0, 2, 3, 4, 7, 9, 9, 13, 14, 14], [6, 10, 5, 16, 2, 12, 1, 7, 14, 3, 0])
]
set_option maxHeartbeats 1000000 in
theorem four160_ok : four160.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four168 : List (List Nat × List Nat) := [
  ([0, 2, 3, 4, 7, 9, 10, 12, 13, 15], [4, 10, 2, 14, 3, 13, 0, 9, 16, 6, 1]),
  ([0, 2, 3, 4, 7, 9, 10, 13, 13, 14], [4, 10, 2, 14, 3, 13, 0, 9, 16, 6, 1]),
  ([0, 2, 3, 4, 7, 9, 11, 12, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 2, 3, 5, 5, 8, 9, 14, 14, 15], [4, 10, 3, 14, 2, 12, 1, 6, 16, 5, 0]),
  ([0, 2, 3, 5, 5, 8, 11, 12, 14, 15], [4, 10, 3, 14, 2, 12, 1, 7, 16, 5, 0]),
  ([0, 2, 3, 5, 5, 8, 11, 13, 14, 14], [4, 10, 3, 14, 2, 12, 1, 7, 16, 5, 0]),
  ([0, 2, 3, 5, 5, 9, 10, 12, 14, 15], [8, 14, 6, 16, 9, 10, 2, 7, 13, 0, 1]),
  ([0, 2, 3, 5, 5, 9, 11, 12, 14, 14], [9, 11, 8, 14, 7, 13, 5, 1, 17, 2, 6])
]
set_option maxHeartbeats 1000000 in
theorem four168_ok : four168.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four176 : List (List Nat × List Nat) := [
  ([0, 2, 3, 5, 6, 8, 9, 12, 15, 15], [5, 13, 0, 16, 6, 10, 2, 7, 14, 4, 1]),
  ([0, 2, 3, 5, 6, 8, 9, 13, 14, 15], [9, 11, 8, 12, 5, 15, 6, 4, 17, 3, 7]),
  ([0, 2, 3, 5, 6, 8, 11, 12, 13, 15], [5, 11, 7, 15, 6, 12, 9, 0, 17, 3, 8]),
  ([0, 2, 3, 5, 6, 8, 11, 13, 13, 14], [6, 10, 2, 16, 5, 13, 0, 9, 14, 4, 1]),
  ([0, 2, 3, 5, 6, 9, 9, 12, 14, 15], [8, 14, 4, 16, 9, 10, 2, 7, 13, 0, 1]),
  ([0, 2, 3, 5, 6, 9, 10, 12, 13, 15], [2, 10, 0, 13, 3, 14, 4, 5, 16, 6, 1]),
  ([0, 2, 3, 5, 6, 9, 11, 12, 12, 15], [6, 10, 2, 16, 5, 13, 0, 9, 14, 4, 1]),
  ([0, 2, 3, 5, 6, 9, 11, 12, 13, 14], [7, 11, 9, 12, 6, 15, 5, 4, 17, 3, 8])
]
set_option maxHeartbeats 1000000 in
theorem four176_ok : four176.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four184 : List (List Nat × List Nat) := [
  ([0, 2, 3, 5, 7, 8, 9, 12, 14, 15], [1, 11, 2, 15, 0, 13, 3, 8, 16, 9, 4]),
  ([0, 2, 3, 5, 7, 8, 9, 13, 14, 14], [9, 11, 8, 12, 5, 15, 6, 4, 17, 3, 7]),
  ([0, 2, 3, 5, 7, 8, 11, 12, 13, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 2, 3, 5, 7, 9, 9, 12, 14, 14], [9, 11, 8, 16, 7, 13, 3, 1, 15, 2, 4]),
  ([0, 2, 3, 5, 7, 9, 10, 12, 12, 15], [4, 10, 2, 14, 3, 13, 0, 9, 16, 6, 1]),
  ([0, 2, 3, 5, 7, 9, 10, 12, 13, 14], [7, 11, 9, 12, 6, 15, 5, 4, 17, 3, 8]),
  ([0, 2, 3, 5, 7, 9, 11, 12, 12, 14], [1, 11, 0, 13, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 2, 4, 5, 7, 8, 9, 11, 14, 15], [3, 10, 2, 14, 4, 12, 1, 6, 16, 5, 0])
]
set_option maxHeartbeats 1000000 in
theorem four184_ok : four184.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def fourChunks128 : Fin 8 → List (List Nat × List Nat) := ![four128, four136, four144, four152, four160, four168, four176, four184]
theorem fourChunks128_valid (k : Fin 8) : (fourChunks128 k).all (fun p=>validMap 4 p.1 p.2)=true := by
  fin_cases k
  · exact four128_ok
  · exact four136_ok
  · exact four144_ok
  · exact four152_ok
  · exact four160_ok
  · exact four168_ok
  · exact four176_ok
  · exact four184_ok
def four192 : List (List Nat × List Nat) := [
  ([0, 2, 4, 5, 7, 8, 11, 11, 13, 14], [3, 10, 2, 14, 4, 12, 1, 8, 16, 5, 0]),
  ([0, 2, 4, 5, 7, 9, 9, 10, 14, 15], [5, 10, 6, 13, 9, 14, 8, 0, 17, 1, 7]),
  ([0, 2, 4, 5, 7, 9, 9, 11, 14, 14], [6, 10, 5, 16, 7, 12, 1, 3, 14, 2, 0]),
  ([0, 2, 4, 5, 7, 9, 10, 11, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 2, 4, 5, 7, 9, 10, 11, 13, 14], [7, 10, 5, 13, 8, 14, 9, 0, 17, 1, 6]),
  ([0, 2, 4, 5, 7, 9, 11, 11, 12, 14], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 2, 4, 7, 7, 8, 9, 11, 13, 14], [6, 10, 5, 16, 7, 12, 1, 8, 14, 2, 0]),
  ([0, 2, 4, 7, 7, 9, 9, 10, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2])
]
set_option maxHeartbeats 1000000 in
theorem four192_ok : four192.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four200 : List (List Nat × List Nat) := [
  ([0, 2, 4, 7, 7, 9, 9, 10, 13, 14], [5, 10, 6, 13, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 2, 4, 7, 7, 9, 9, 11, 12, 14], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 2, 4, 7, 7, 9, 10, 11, 12, 13], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 2, 5, 5, 6, 8, 9, 11, 14, 15], [2, 10, 3, 13, 0, 15, 1, 9, 16, 8, 4]),
  ([0, 2, 5, 5, 6, 8, 11, 11, 12, 15], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 2, 5, 5, 6, 8, 11, 11, 13, 14], [2, 10, 3, 13, 0, 15, 1, 8, 16, 9, 4]),
  ([0, 2, 5, 5, 6, 9, 10, 11, 12, 15], [7, 10, 6, 16, 5, 13, 0, 9, 14, 4, 1]),
  ([0, 2, 5, 5, 6, 9, 11, 11, 12, 14], [2, 10, 3, 13, 0, 15, 1, 8, 16, 9, 4])
]
set_option maxHeartbeats 1000000 in
theorem four200_ok : four200.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four208 : List (List Nat × List Nat) := [
  ([0, 2, 5, 5, 7, 8, 9, 11, 14, 14], [3, 10, 2, 14, 4, 12, 1, 6, 16, 5, 0]),
  ([0, 2, 5, 5, 7, 8, 11, 11, 12, 14], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 2, 5, 5, 7, 9, 10, 11, 12, 14], [7, 10, 5, 13, 8, 14, 9, 0, 17, 1, 6]),
  ([0, 2, 5, 6, 7, 8, 9, 11, 12, 15], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 2, 5, 6, 7, 8, 9, 11, 13, 14], [4, 10, 2, 13, 0, 15, 1, 8, 16, 9, 3]),
  ([0, 2, 5, 6, 7, 8, 11, 11, 12, 13], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 2, 5, 6, 7, 9, 9, 10, 12, 15], [4, 10, 3, 14, 2, 13, 0, 9, 16, 7, 1]),
  ([0, 2, 5, 6, 7, 9, 9, 11, 12, 14], [4, 10, 2, 13, 0, 15, 1, 8, 16, 9, 3])
]
set_option maxHeartbeats 1000000 in
theorem four208_ok : four208.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four216 : List (List Nat × List Nat) := [
  ([0, 2, 5, 6, 7, 9, 10, 11, 12, 13], [4, 10, 3, 14, 2, 13, 0, 7, 16, 6, 1]),
  ([0, 2, 5, 6, 7, 9, 11, 11, 12, 12], [7, 10, 6, 16, 5, 13, 0, 4, 14, 3, 1]),
  ([0, 2, 5, 7, 7, 8, 9, 11, 12, 14], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 2, 5, 7, 7, 9, 9, 10, 12, 14], [5, 10, 6, 13, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 2, 5, 7, 7, 9, 10, 11, 12, 12], [4, 10, 3, 14, 2, 13, 0, 7, 16, 6, 1]),
  ([0, 3, 3, 4, 4, 9, 10, 13, 14, 15], [3, 11, 4, 17, 8, 12, 9, 0, 15, 5, 7]),
  ([0, 3, 3, 4, 5, 8, 9, 14, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 3, 3, 4, 5, 8, 10, 13, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0])
]
set_option maxHeartbeats 1000000 in
theorem four216_ok : four216.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four224 : List (List Nat × List Nat) := [
  ([0, 3, 3, 4, 5, 8, 11, 13, 14, 14], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 3, 3, 4, 5, 9, 10, 12, 14, 15], [8, 12, 7, 16, 9, 10, 4, 6, 15, 0, 3]),
  ([0, 3, 3, 4, 5, 9, 10, 13, 14, 14], [9, 11, 8, 12, 6, 15, 5, 3, 17, 4, 7]),
  ([0, 3, 3, 4, 6, 8, 9, 13, 14, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 3, 3, 4, 6, 8, 10, 13, 13, 15], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 3, 3, 4, 6, 8, 11, 13, 13, 14], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 3, 3, 4, 6, 9, 10, 12, 13, 15], [8, 10, 7, 16, 9, 12, 4, 5, 15, 0, 3]),
  ([0, 3, 3, 4, 6, 9, 10, 13, 13, 14], [8, 10, 7, 13, 5, 15, 6, 3, 17, 4, 9])
]
set_option maxHeartbeats 1000000 in
theorem four224_ok : four224.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four232 : List (List Nat × List Nat) := [
  ([0, 3, 3, 4, 7, 8, 9, 13, 14, 14], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 3, 3, 4, 7, 8, 10, 13, 13, 14], [2, 10, 1, 12, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 3, 3, 4, 7, 9, 10, 12, 13, 14], [8, 10, 5, 15, 6, 12, 9, 0, 17, 3, 7]),
  ([0, 3, 3, 5, 6, 8, 8, 13, 14, 15], [5, 11, 6, 15, 8, 12, 9, 0, 17, 3, 7]),
  ([0, 3, 3, 5, 6, 8, 9, 12, 14, 15], [8, 12, 7, 14, 9, 10, 6, 4, 17, 0, 5]),
  ([0, 3, 3, 5, 6, 8, 9, 13, 14, 14], [9, 11, 8, 12, 5, 15, 6, 4, 17, 3, 7]),
  ([0, 3, 3, 5, 6, 8, 10, 12, 13, 15], [8, 10, 7, 14, 9, 12, 6, 3, 17, 0, 5]),
  ([0, 3, 3, 5, 6, 8, 10, 13, 13, 14], [8, 10, 7, 13, 5, 15, 6, 3, 17, 4, 9])
]
set_option maxHeartbeats 1000000 in
theorem four232_ok : four232.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four240 : List (List Nat × List Nat) := [
  ([0, 3, 3, 5, 6, 8, 11, 12, 13, 14], [8, 10, 3, 17, 4, 12, 9, 0, 15, 5, 7]),
  ([0, 3, 3, 5, 6, 9, 10, 12, 13, 14], [7, 11, 9, 12, 6, 15, 5, 4, 17, 3, 8]),
  ([0, 3, 4, 4, 5, 10, 11, 11, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 4, 6, 9, 11, 11, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 4, 7, 9, 9, 10, 14, 15], [2, 11, 3, 13, 0, 15, 1, 8, 16, 9, 4]),
  ([0, 3, 4, 4, 7, 9, 10, 10, 13, 15], [2, 11, 3, 13, 0, 15, 1, 8, 16, 9, 4]),
  ([0, 3, 4, 4, 7, 9, 10, 11, 13, 14], [9, 11, 6, 14, 8, 13, 5, 4, 17, 1, 7]),
  ([0, 3, 4, 5, 6, 8, 9, 10, 15, 15], [5, 15, 0, 16, 6, 10, 3, 7, 12, 4, 2])
]
set_option maxHeartbeats 1000000 in
theorem four240_ok : four240.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four248 : List (List Nat × List Nat) := [
  ([0, 3, 4, 5, 6, 8, 9, 11, 14, 15], [5, 11, 6, 13, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 3, 4, 5, 6, 8, 10, 11, 13, 15], [5, 11, 6, 13, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 3, 4, 5, 6, 8, 11, 11, 13, 14], [8, 10, 3, 16, 9, 12, 4, 5, 15, 0, 2]),
  ([0, 3, 4, 5, 6, 9, 9, 10, 14, 15], [8, 12, 4, 16, 9, 10, 3, 7, 15, 0, 2]),
  ([0, 3, 4, 5, 6, 9, 10, 10, 13, 15], [8, 10, 3, 16, 9, 12, 4, 5, 15, 0, 2]),
  ([0, 3, 4, 5, 6, 9, 10, 11, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 5, 6, 9, 10, 11, 13, 14], [9, 11, 6, 14, 8, 13, 5, 4, 17, 1, 7]),
  ([0, 3, 4, 5, 7, 8, 9, 10, 14, 15], [2, 11, 3, 13, 0, 15, 1, 8, 16, 9, 4])
]
set_option maxHeartbeats 1000000 in
theorem four248_ok : four248.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def fourChunks192 : Fin 8 → List (List Nat × List Nat) := ![four192, four200, four208, four216, four224, four232, four240, four248]
theorem fourChunks192_valid (k : Fin 8) : (fourChunks192 k).all (fun p=>validMap 4 p.1 p.2)=true := by
  fin_cases k
  · exact four192_ok
  · exact four200_ok
  · exact four208_ok
  · exact four216_ok
  · exact four224_ok
  · exact four232_ok
  · exact four240_ok
  · exact four248_ok
def four256 : List (List Nat × List Nat) := [
  ([0, 3, 4, 5, 7, 8, 9, 11, 14, 14], [9, 11, 8, 14, 5, 13, 6, 4, 17, 1, 7]),
  ([0, 3, 4, 5, 7, 8, 10, 11, 13, 14], [2, 11, 0, 15, 1, 12, 4, 5, 16, 8, 3]),
  ([0, 3, 4, 5, 7, 9, 9, 10, 14, 14], [9, 11, 8, 16, 2, 13, 3, 7, 15, 1, 4]),
  ([0, 3, 4, 5, 7, 9, 10, 10, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 5, 7, 9, 10, 10, 13, 14], [2, 11, 0, 15, 1, 12, 4, 5, 16, 8, 3]),
  ([0, 3, 4, 5, 7, 9, 10, 11, 12, 14], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 6, 7, 8, 9, 10, 13, 15], [2, 11, 3, 13, 0, 15, 1, 8, 16, 9, 4]),
  ([0, 3, 4, 6, 7, 8, 9, 11, 13, 14], [4, 10, 1, 15, 0, 13, 2, 7, 16, 9, 3])
]
set_option maxHeartbeats 1000000 in
theorem four256_ok : four256.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four264 : List (List Nat × List Nat) := [
  ([0, 3, 4, 6, 7, 8, 10, 11, 13, 13], [9, 10, 8, 14, 7, 12, 6, 2, 17, 0, 5]),
  ([0, 3, 4, 6, 7, 9, 9, 10, 12, 15], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 6, 7, 9, 9, 10, 13, 14], [4, 10, 1, 15, 0, 13, 2, 7, 16, 9, 3]),
  ([0, 3, 4, 6, 7, 9, 10, 10, 13, 13], [9, 10, 8, 16, 4, 12, 3, 5, 15, 0, 2]),
  ([0, 3, 4, 6, 7, 9, 10, 11, 12, 13], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 7, 7, 8, 9, 10, 13, 14], [8, 10, 6, 14, 9, 12, 7, 2, 17, 0, 5]),
  ([0, 3, 4, 7, 7, 9, 9, 10, 12, 14], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 4, 7, 7, 9, 10, 10, 12, 13], [4, 10, 3, 12, 1, 15, 0, 9, 16, 8, 2])
]
set_option maxHeartbeats 1000000 in
theorem four264_ok : four264.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four272 : List (List Nat × List Nat) := [
  ([0, 3, 5, 5, 6, 8, 8, 11, 14, 15], [5, 11, 6, 13, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 3, 5, 5, 6, 8, 9, 10, 14, 15], [8, 12, 7, 14, 9, 10, 6, 4, 17, 0, 5]),
  ([0, 3, 5, 5, 6, 8, 9, 11, 14, 14], [9, 11, 8, 14, 5, 13, 6, 4, 17, 1, 7]),
  ([0, 3, 5, 5, 6, 8, 10, 11, 12, 15], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 5, 5, 6, 8, 10, 11, 13, 14], [7, 10, 1, 17, 0, 13, 5, 4, 14, 9, 6]),
  ([0, 3, 5, 5, 6, 8, 11, 11, 12, 14], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 5, 5, 6, 9, 10, 11, 12, 14], [9, 11, 6, 14, 8, 13, 5, 4, 17, 1, 7]),
  ([0, 3, 5, 6, 6, 8, 8, 11, 13, 15], [5, 11, 6, 13, 8, 14, 9, 0, 17, 1, 7])
]
set_option maxHeartbeats 1000000 in
theorem four272_ok : four272.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four280 : List (List Nat × List Nat) := [
  ([0, 3, 5, 6, 6, 8, 9, 10, 13, 15], [8, 10, 6, 14, 9, 12, 7, 2, 17, 0, 5]),
  ([0, 3, 5, 6, 6, 8, 9, 11, 12, 15], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 5, 6, 6, 8, 9, 11, 13, 14], [5, 11, 0, 17, 1, 12, 7, 2, 14, 8, 6]),
  ([0, 3, 5, 6, 6, 8, 10, 11, 13, 13], [9, 10, 8, 14, 7, 12, 6, 2, 17, 0, 5]),
  ([0, 3, 5, 6, 6, 8, 11, 11, 12, 13], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 5, 6, 6, 9, 10, 11, 12, 13], [9, 13, 5, 14, 8, 11, 6, 2, 17, 1, 7]),
  ([0, 3, 5, 6, 7, 8, 8, 11, 13, 14], [9, 11, 3, 16, 8, 13, 2, 7, 15, 1, 4]),
  ([0, 3, 5, 6, 7, 8, 9, 10, 12, 15], [2, 11, 3, 13, 0, 15, 1, 8, 16, 9, 4])
]
set_option maxHeartbeats 1000000 in
theorem four280_ok : four280.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four288 : List (List Nat × List Nat) := [
  ([0, 3, 5, 6, 7, 8, 9, 10, 13, 14], [8, 10, 6, 14, 9, 12, 7, 2, 17, 0, 5]),
  ([0, 3, 5, 6, 7, 8, 9, 11, 12, 14], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 5, 6, 7, 8, 10, 11, 12, 13], [7, 10, 6, 12, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 5, 6, 7, 9, 9, 10, 12, 14], [9, 11, 3, 16, 8, 13, 2, 7, 15, 1, 4]),
  ([0, 3, 5, 6, 7, 9, 10, 10, 12, 13], [9, 13, 2, 16, 8, 11, 3, 5, 15, 1, 4]),
  ([0, 3, 5, 6, 7, 9, 10, 11, 12, 12], [7, 15, 1, 16, 6, 11, 3, 5, 13, 2, 4]),
  ([0, 3, 5, 7, 7, 8, 8, 10, 12, 15], [4, 11, 2, 13, 0, 15, 1, 8, 16, 9, 3]),
  ([0, 3, 6, 7, 7, 8, 8, 9, 12, 15], [4, 11, 2, 13, 0, 15, 1, 8, 16, 9, 3])
]
set_option maxHeartbeats 1000000 in
theorem four288_ok : four288.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def four296 : List (List Nat × List Nat) := [
  ([0, 4, 4, 5, 6, 9, 10, 11, 11, 15], [6, 11, 8, 17, 0, 13, 5, 4, 14, 9, 7]),
  ([0, 4, 4, 5, 6, 11, 11, 11, 11, 12], [4, 10, 3, 12, 2, 0, 15, 5, 16, 9, 1]),
  ([0, 5, 6, 7, 7, 8, 8, 9, 10, 15], [4, 11, 2, 15, 0, 13, 1, 8, 16, 9, 3]),
  ([0, 7, 7, 7, 7, 8, 8, 9, 10, 12], [8, 10, 7, 12, 6, 9, 14, 1, 17, 0, 5])
]
set_option maxHeartbeats 1000000 in
theorem four296_ok : four296.all (fun p=>validMap 4 p.1 p.2)=true := by decide
def fourChunks256 : Fin 6 → List (List Nat × List Nat) := ![four256, four264, four272, four280, four288, four296]
theorem fourChunks256_valid (k : Fin 6) : (fourChunks256 k).all (fun p=>validMap 4 p.1 p.2)=true := by
  fin_cases k
  · exact four256_ok
  · exact four264_ok
  · exact four272_ok
  · exact four280_ok
  · exact four288_ok
  · exact four296_ok
def five0 : List (List Nat × List Nat) := [
  ([16, 16, 16, 1, 22, 10, 29, 15, 15, 15], [9, 11, 5, 15, 13, 6, 17, 4, 18, 8, 7]),
  ([16, 16, 16, 1, 6, 26, 29, 15, 15, 15], [4, 11, 9, 17, 13, 6, 15, 5, 18, 8, 7]),
  ([0, 0, 0, 17, 22, 10, 13, 31, 31, 31], [4, 11, 9, 17, 13, 6, 15, 5, 19, 8, 7]),
  ([0, 0, 0, 17, 6, 26, 13, 31, 31, 31], [9, 11, 5, 15, 13, 6, 17, 4, 19, 8, 7]),
  ([16, 16, 16, 1, 22, 27, 12, 15, 15, 15], [9, 11, 6, 13, 15, 5, 17, 4, 18, 8, 7]),
  ([16, 16, 16, 1, 6, 27, 28, 15, 15, 15], [4, 11, 9, 17, 15, 5, 13, 6, 18, 8, 7]),
  ([0, 0, 0, 17, 22, 11, 12, 31, 31, 31], [4, 11, 9, 17, 15, 5, 13, 6, 19, 8, 7]),
  ([0, 0, 0, 17, 6, 11, 28, 31, 31, 31], [9, 11, 6, 13, 15, 5, 17, 4, 19, 8, 7])
]
set_option maxHeartbeats 1000000 in
theorem five0_ok : five0.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five8 : List (List Nat × List Nat) := [
  ([16, 16, 16, 1, 23, 26, 12, 15, 15, 15], [9, 11, 6, 13, 17, 4, 15, 5, 18, 8, 7]),
  ([16, 16, 16, 1, 23, 10, 28, 15, 15, 15], [5, 11, 9, 15, 17, 4, 13, 6, 18, 8, 7]),
  ([0, 0, 0, 17, 7, 26, 12, 31, 31, 31], [5, 11, 9, 15, 17, 4, 13, 6, 19, 8, 7]),
  ([0, 0, 0, 17, 7, 10, 28, 31, 31, 31], [9, 11, 6, 13, 17, 4, 15, 5, 19, 8, 7]),
  ([16, 16, 16, 2, 21, 9, 30, 15, 15, 15], [4, 10, 2, 14, 12, 3, 16, 5, 19, 1, 0]),
  ([16, 16, 16, 2, 5, 25, 30, 15, 15, 15], [5, 10, 2, 16, 12, 3, 14, 4, 19, 1, 0]),
  ([0, 0, 0, 18, 21, 9, 14, 31, 31, 31], [5, 10, 2, 16, 12, 3, 14, 4, 18, 1, 0]),
  ([0, 0, 0, 18, 5, 25, 14, 31, 31, 31], [4, 10, 2, 14, 12, 3, 16, 5, 18, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five8_ok : five8.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five16 : List (List Nat × List Nat) := [
  ([16, 16, 16, 2, 21, 27, 12, 15, 15, 15], [9, 11, 6, 13, 15, 5, 17, 4, 18, 8, 7]),
  ([16, 16, 16, 2, 5, 27, 28, 15, 15, 15], [4, 13, 9, 17, 15, 5, 11, 6, 18, 8, 7]),
  ([0, 0, 0, 18, 21, 11, 12, 31, 31, 31], [4, 13, 9, 17, 15, 5, 11, 6, 19, 8, 7]),
  ([0, 0, 0, 18, 5, 11, 28, 31, 31, 31], [9, 11, 6, 13, 15, 5, 17, 4, 19, 8, 7]),
  ([16, 16, 16, 2, 23, 25, 12, 15, 15, 15], [9, 11, 6, 13, 17, 4, 15, 5, 18, 8, 7]),
  ([16, 16, 16, 2, 23, 9, 28, 15, 15, 15], [5, 13, 9, 15, 17, 4, 11, 6, 18, 8, 7]),
  ([0, 0, 0, 18, 7, 25, 12, 31, 31, 31], [5, 13, 9, 15, 17, 4, 11, 6, 19, 8, 7]),
  ([0, 0, 0, 18, 7, 9, 28, 31, 31, 31], [9, 11, 6, 13, 17, 4, 15, 5, 19, 8, 7])
]
set_option maxHeartbeats 1000000 in
theorem five16_ok : five16.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five24 : List (List Nat × List Nat) := [
  ([16, 16, 16, 19, 4, 9, 30, 15, 15, 15], [3, 10, 2, 12, 14, 4, 16, 5, 19, 1, 0]),
  ([16, 16, 16, 3, 4, 25, 30, 15, 15, 15], [5, 10, 2, 16, 14, 4, 12, 3, 19, 1, 0]),
  ([0, 0, 0, 19, 20, 9, 14, 31, 31, 31], [5, 10, 2, 16, 14, 4, 12, 3, 18, 1, 0]),
  ([0, 0, 0, 3, 20, 25, 14, 31, 31, 31], [3, 10, 2, 12, 14, 4, 16, 5, 18, 1, 0]),
  ([16, 16, 16, 19, 4, 10, 29, 15, 15, 15], [3, 10, 2, 12, 14, 4, 16, 5, 19, 1, 0]),
  ([16, 16, 16, 3, 4, 26, 29, 15, 15, 15], [5, 12, 2, 16, 14, 4, 10, 3, 19, 1, 0]),
  ([0, 0, 0, 19, 20, 10, 13, 31, 31, 31], [5, 12, 2, 16, 14, 4, 10, 3, 18, 1, 0]),
  ([0, 0, 0, 3, 20, 26, 13, 31, 31, 31], [3, 10, 2, 12, 14, 4, 16, 5, 18, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five24_ok : five24.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five32 : List (List Nat × List Nat) := [
  ([16, 16, 16, 19, 5, 8, 30, 15, 15, 15], [3, 10, 2, 12, 16, 5, 14, 4, 19, 1, 0]),
  ([16, 16, 16, 3, 21, 8, 30, 15, 15, 15], [4, 10, 2, 14, 16, 5, 12, 3, 19, 1, 0]),
  ([0, 0, 0, 19, 5, 24, 14, 31, 31, 31], [4, 10, 2, 14, 16, 5, 12, 3, 18, 1, 0]),
  ([0, 0, 0, 3, 21, 24, 14, 31, 31, 31], [3, 10, 2, 12, 16, 5, 14, 4, 18, 1, 0]),
  ([16, 16, 16, 19, 5, 10, 28, 15, 15, 15], [3, 10, 2, 12, 14, 6, 16, 5, 19, 1, 0]),
  ([16, 16, 16, 3, 21, 26, 12, 15, 15, 15], [9, 11, 6, 13, 15, 3, 17, 4, 18, 8, 7]),
  ([0, 0, 0, 19, 5, 10, 28, 31, 31, 31], [9, 11, 6, 13, 15, 3, 17, 4, 19, 8, 7]),
  ([0, 0, 0, 3, 21, 26, 12, 31, 31, 31], [3, 10, 2, 12, 14, 6, 16, 5, 18, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five32_ok : five32.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five40 : List (List Nat × List Nat) := [
  ([16, 16, 16, 19, 6, 8, 29, 15, 15, 15], [3, 10, 2, 12, 16, 5, 14, 4, 19, 1, 0]),
  ([16, 16, 16, 3, 22, 8, 29, 15, 15, 15], [4, 12, 2, 14, 16, 5, 10, 3, 19, 1, 0]),
  ([0, 0, 0, 19, 6, 24, 13, 31, 31, 31], [4, 12, 2, 14, 16, 5, 10, 3, 18, 1, 0]),
  ([0, 0, 0, 3, 22, 24, 13, 31, 31, 31], [3, 10, 2, 12, 16, 5, 14, 4, 18, 1, 0]),
  ([16, 16, 16, 19, 6, 9, 28, 15, 15, 15], [3, 10, 2, 12, 14, 6, 16, 5, 19, 1, 0]),
  ([16, 16, 16, 3, 22, 25, 12, 15, 15, 15], [9, 11, 6, 13, 15, 3, 17, 4, 18, 8, 7]),
  ([0, 0, 0, 19, 6, 9, 28, 31, 31, 31], [9, 11, 6, 13, 15, 3, 17, 4, 19, 8, 7]),
  ([0, 0, 0, 3, 22, 25, 12, 31, 31, 31], [3, 10, 2, 12, 14, 6, 16, 5, 18, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five40_ok : five40.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five48 : List (List Nat × List Nat) := [
  ([16, 16, 16, 4, 23, 25, 10, 15, 15, 15], [9, 11, 6, 15, 17, 4, 13, 5, 18, 8, 7]),
  ([16, 16, 16, 4, 23, 9, 26, 15, 15, 15], [5, 13, 9, 15, 17, 4, 11, 6, 18, 8, 7]),
  ([0, 0, 0, 20, 7, 25, 10, 31, 31, 31], [5, 13, 9, 15, 17, 4, 11, 6, 19, 8, 7]),
  ([0, 0, 0, 20, 7, 9, 26, 31, 31, 31], [9, 11, 6, 15, 17, 4, 13, 5, 19, 8, 7]),
  ([16, 16, 16, 21, 6, 8, 27, 15, 15, 15], [3, 10, 2, 14, 16, 5, 12, 4, 19, 1, 0]),
  ([16, 16, 16, 5, 22, 8, 27, 15, 15, 15], [4, 12, 2, 14, 16, 5, 10, 3, 19, 1, 0]),
  ([0, 0, 0, 21, 6, 24, 11, 31, 31, 31], [4, 12, 2, 14, 16, 5, 10, 3, 18, 1, 0]),
  ([0, 0, 0, 5, 22, 24, 11, 31, 31, 31], [3, 10, 2, 14, 16, 5, 12, 4, 18, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five48_ok : five48.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five56 : List (List Nat × List Nat) := [
  ([16, 16, 16, 21, 6, 9, 26, 15, 15, 15], [3, 10, 2, 14, 12, 6, 16, 5, 19, 1, 0]),
  ([16, 16, 16, 5, 22, 25, 10, 15, 15, 15], [9, 11, 6, 15, 13, 3, 17, 4, 18, 8, 7]),
  ([0, 0, 0, 21, 6, 9, 26, 31, 31, 31], [9, 11, 6, 15, 13, 3, 17, 4, 19, 8, 7]),
  ([0, 0, 0, 5, 22, 25, 10, 31, 31, 31], [3, 10, 2, 14, 12, 6, 16, 5, 18, 1, 0]),
  ([16, 16, 19, 5, 6, 9, 10, 28, 31, 15], [5, 13, 6, 15, 3, 17, 4, 7, 18, 8, 9]),
  ([16, 16, 19, 5, 6, 9, 10, 28, 15, 31], [5, 13, 6, 15, 3, 17, 4, 7, 18, 9, 8]),
  ([16, 16, 19, 5, 6, 9, 10, 12, 31, 31], [9, 12, 8, 18, 6, 15, 5, 4, 17, 3, 7]),
  ([16, 16, 3, 21, 6, 9, 26, 12, 31, 15], [5, 13, 7, 15, 2, 17, 4, 6, 18, 8, 9])
]
set_option maxHeartbeats 1000000 in
theorem five56_ok : five56.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks0 : Fin 8 → List (List Nat × List Nat) := ![five0, five8, five16, five24, five32, five40, five48, five56]
theorem fiveChunks0_valid (k : Fin 8) : (fiveChunks0 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five0_ok
  · exact five8_ok
  · exact five16_ok
  · exact five24_ok
  · exact five32_ok
  · exact five40_ok
  · exact five48_ok
  · exact five56_ok
def five64 : List (List Nat × List Nat) := [
  ([16, 16, 3, 21, 6, 9, 26, 12, 15, 31], [5, 13, 7, 15, 2, 17, 4, 6, 18, 9, 8]),
  ([16, 16, 3, 21, 6, 9, 10, 12, 31, 31], [1, 13, 0, 18, 3, 14, 4, 5, 16, 6, 2]),
  ([16, 16, 3, 5, 22, 25, 10, 12, 31, 15], [3, 13, 7, 17, 2, 15, 6, 4, 18, 8, 9]),
  ([16, 16, 3, 5, 22, 25, 10, 12, 15, 31], [3, 13, 7, 17, 2, 15, 6, 4, 18, 9, 8]),
  ([16, 16, 3, 5, 22, 9, 10, 12, 31, 31], [9, 12, 8, 18, 6, 15, 5, 4, 17, 3, 7]),
  ([16, 16, 3, 5, 6, 25, 10, 12, 31, 31], [1, 13, 0, 18, 3, 14, 4, 5, 16, 6, 2]),
  ([16, 16, 3, 5, 6, 9, 26, 12, 31, 31], [9, 12, 8, 18, 6, 15, 5, 4, 17, 3, 7]),
  ([16, 16, 3, 5, 6, 9, 10, 28, 31, 31], [1, 13, 0, 18, 3, 14, 4, 5, 16, 6, 2])
]
set_option maxHeartbeats 1000000 in
theorem five64_ok : five64.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five72 : List (List Nat × List Nat) := [
  ([16, 0, 19, 21, 6, 9, 26, 28, 15, 15], [6, 12, 2, 16, 7, 14, 3, 5, 19, 1, 0]),
  ([16, 0, 19, 21, 6, 9, 26, 12, 31, 15], [5, 13, 7, 15, 1, 17, 4, 6, 18, 8, 9]),
  ([16, 0, 19, 21, 6, 9, 26, 12, 15, 31], [5, 13, 7, 15, 1, 17, 4, 6, 18, 9, 8]),
  ([16, 0, 19, 21, 6, 9, 10, 28, 31, 15], [5, 13, 6, 15, 1, 17, 4, 7, 18, 8, 9]),
  ([16, 0, 19, 21, 6, 9, 10, 28, 15, 31], [5, 13, 6, 15, 1, 17, 4, 7, 18, 9, 8]),
  ([16, 0, 19, 5, 22, 25, 10, 28, 15, 15], [4, 12, 2, 14, 7, 16, 5, 3, 19, 1, 0]),
  ([16, 0, 19, 5, 22, 25, 10, 12, 31, 15], [4, 12, 2, 14, 8, 16, 5, 3, 19, 1, 0]),
  ([16, 0, 19, 5, 22, 25, 10, 12, 15, 31], [4, 12, 2, 14, 9, 16, 5, 3, 19, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five72_ok : five72.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five80 : List (List Nat × List Nat) := [
  ([16, 0, 19, 5, 22, 9, 10, 28, 31, 15], [6, 12, 5, 16, 9, 14, 3, 2, 18, 0, 1]),
  ([16, 0, 19, 5, 22, 9, 10, 28, 15, 31], [6, 12, 5, 16, 8, 14, 3, 2, 18, 0, 1]),
  ([16, 0, 19, 5, 6, 25, 10, 28, 31, 15], [3, 13, 4, 17, 1, 15, 6, 7, 18, 8, 9]),
  ([16, 0, 19, 5, 6, 25, 10, 28, 15, 31], [3, 13, 4, 17, 1, 15, 6, 7, 18, 9, 8]),
  ([16, 0, 19, 5, 6, 9, 26, 28, 31, 15], [4, 12, 3, 14, 9, 16, 5, 2, 18, 0, 1]),
  ([16, 0, 19, 5, 6, 9, 26, 28, 15, 31], [4, 12, 3, 14, 8, 16, 5, 2, 18, 0, 1]),
  ([16, 0, 19, 5, 6, 9, 10, 28, 31, 31], [4, 12, 3, 14, 6, 16, 5, 2, 18, 0, 1]),
  ([16, 0, 3, 21, 22, 25, 26, 12, 15, 15], [4, 12, 3, 14, 6, 16, 5, 2, 19, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five80_ok : five80.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five88 : List (List Nat × List Nat) := [
  ([16, 0, 3, 21, 22, 25, 10, 12, 31, 15], [4, 12, 3, 14, 8, 16, 5, 2, 19, 1, 0]),
  ([16, 0, 3, 21, 22, 25, 10, 12, 15, 31], [4, 12, 3, 14, 9, 16, 5, 2, 19, 1, 0]),
  ([16, 0, 3, 21, 22, 9, 26, 12, 31, 15], [3, 13, 4, 17, 0, 15, 6, 7, 19, 9, 8]),
  ([16, 0, 3, 21, 22, 9, 26, 12, 15, 31], [3, 13, 4, 17, 0, 15, 6, 7, 19, 8, 9]),
  ([16, 0, 3, 21, 6, 25, 26, 12, 31, 15], [6, 12, 5, 16, 8, 14, 3, 2, 19, 1, 0]),
  ([16, 0, 3, 21, 6, 25, 26, 12, 15, 31], [6, 12, 5, 16, 9, 14, 3, 2, 19, 1, 0]),
  ([16, 0, 3, 21, 6, 9, 26, 28, 31, 15], [4, 12, 2, 14, 9, 16, 5, 3, 18, 0, 1]),
  ([16, 0, 3, 21, 6, 9, 26, 28, 15, 31], [4, 12, 2, 14, 8, 16, 5, 3, 18, 0, 1])
]
set_option maxHeartbeats 1000000 in
theorem five88_ok : five88.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five96 : List (List Nat × List Nat) := [
  ([16, 0, 3, 21, 6, 9, 26, 12, 31, 31], [4, 12, 2, 14, 7, 16, 5, 3, 18, 0, 1]),
  ([16, 0, 3, 5, 22, 25, 26, 12, 31, 15], [5, 13, 6, 15, 0, 17, 4, 7, 19, 9, 8]),
  ([16, 0, 3, 5, 22, 25, 26, 12, 15, 31], [5, 13, 6, 15, 0, 17, 4, 7, 19, 8, 9]),
  ([16, 0, 3, 5, 22, 25, 10, 28, 31, 15], [5, 13, 7, 15, 0, 17, 4, 6, 19, 9, 8]),
  ([16, 0, 3, 5, 22, 25, 10, 28, 15, 31], [5, 13, 7, 15, 0, 17, 4, 6, 19, 8, 9]),
  ([16, 0, 3, 5, 22, 25, 10, 12, 31, 31], [6, 12, 2, 16, 7, 14, 3, 5, 18, 0, 1]),
  ([0, 16, 19, 21, 6, 9, 26, 28, 15, 15], [6, 12, 2, 16, 7, 14, 3, 5, 19, 0, 1]),
  ([0, 16, 19, 21, 6, 9, 26, 12, 31, 15], [5, 13, 7, 15, 0, 17, 4, 6, 18, 8, 9])
]
set_option maxHeartbeats 1000000 in
theorem five96_ok : five96.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five104 : List (List Nat × List Nat) := [
  ([0, 16, 19, 21, 6, 9, 26, 12, 15, 31], [5, 13, 7, 15, 0, 17, 4, 6, 18, 9, 8]),
  ([0, 16, 19, 21, 6, 9, 10, 28, 31, 15], [5, 13, 6, 15, 0, 17, 4, 7, 18, 8, 9]),
  ([0, 16, 19, 21, 6, 9, 10, 28, 15, 31], [5, 13, 6, 15, 0, 17, 4, 7, 18, 9, 8]),
  ([0, 16, 19, 5, 22, 25, 10, 28, 15, 15], [4, 12, 2, 14, 7, 16, 5, 3, 19, 0, 1]),
  ([0, 16, 19, 5, 22, 25, 10, 12, 31, 15], [4, 12, 2, 14, 8, 16, 5, 3, 19, 0, 1]),
  ([0, 16, 19, 5, 22, 25, 10, 12, 15, 31], [4, 12, 2, 14, 9, 16, 5, 3, 19, 0, 1]),
  ([0, 16, 19, 5, 22, 9, 10, 28, 31, 15], [6, 12, 5, 16, 9, 14, 3, 2, 18, 1, 0]),
  ([0, 16, 19, 5, 22, 9, 10, 28, 15, 31], [6, 12, 5, 16, 8, 14, 3, 2, 18, 1, 0])
]
set_option maxHeartbeats 1000000 in
theorem five104_ok : five104.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five112 : List (List Nat × List Nat) := [
  ([0, 16, 19, 5, 6, 25, 10, 28, 31, 15], [3, 13, 4, 17, 0, 15, 6, 7, 18, 8, 9]),
  ([0, 16, 19, 5, 6, 25, 10, 28, 15, 31], [3, 13, 4, 17, 0, 15, 6, 7, 18, 9, 8]),
  ([0, 16, 19, 5, 6, 9, 26, 28, 31, 15], [4, 12, 3, 14, 9, 16, 5, 2, 18, 1, 0]),
  ([0, 16, 19, 5, 6, 9, 26, 28, 15, 31], [4, 12, 3, 14, 8, 16, 5, 2, 18, 1, 0]),
  ([0, 16, 19, 5, 6, 9, 10, 28, 31, 31], [4, 12, 3, 14, 6, 16, 5, 2, 18, 1, 0]),
  ([0, 16, 3, 21, 22, 25, 26, 12, 15, 15], [4, 12, 3, 14, 6, 16, 5, 2, 19, 0, 1]),
  ([0, 16, 3, 21, 22, 25, 10, 12, 31, 15], [4, 12, 3, 14, 8, 16, 5, 2, 19, 0, 1]),
  ([0, 16, 3, 21, 22, 25, 10, 12, 15, 31], [4, 12, 3, 14, 9, 16, 5, 2, 19, 0, 1])
]
set_option maxHeartbeats 1000000 in
theorem five112_ok : five112.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five120 : List (List Nat × List Nat) := [
  ([0, 16, 3, 21, 22, 9, 26, 12, 31, 15], [3, 13, 4, 17, 1, 15, 6, 7, 19, 9, 8]),
  ([0, 16, 3, 21, 22, 9, 26, 12, 15, 31], [3, 13, 4, 17, 1, 15, 6, 7, 19, 8, 9]),
  ([0, 16, 3, 21, 6, 25, 26, 12, 31, 15], [6, 12, 5, 16, 8, 14, 3, 2, 19, 0, 1]),
  ([0, 16, 3, 21, 6, 25, 26, 12, 15, 31], [6, 12, 5, 16, 9, 14, 3, 2, 19, 0, 1]),
  ([0, 16, 3, 21, 6, 9, 26, 28, 31, 15], [4, 12, 2, 14, 9, 16, 5, 3, 18, 1, 0]),
  ([0, 16, 3, 21, 6, 9, 26, 28, 15, 31], [4, 12, 2, 14, 8, 16, 5, 3, 18, 1, 0]),
  ([0, 16, 3, 21, 6, 9, 26, 12, 31, 31], [4, 12, 2, 14, 7, 16, 5, 3, 18, 1, 0]),
  ([0, 16, 3, 5, 22, 25, 26, 12, 31, 15], [5, 13, 6, 15, 1, 17, 4, 7, 19, 9, 8])
]
set_option maxHeartbeats 1000000 in
theorem five120_ok : five120.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks64 : Fin 8 → List (List Nat × List Nat) := ![five64, five72, five80, five88, five96, five104, five112, five120]
theorem fiveChunks64_valid (k : Fin 8) : (fiveChunks64 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five64_ok
  · exact five72_ok
  · exact five80_ok
  · exact five88_ok
  · exact five96_ok
  · exact five104_ok
  · exact five112_ok
  · exact five120_ok
def five128 : List (List Nat × List Nat) := [
  ([0, 16, 3, 5, 22, 25, 26, 12, 15, 31], [5, 13, 6, 15, 1, 17, 4, 7, 19, 8, 9]),
  ([0, 16, 3, 5, 22, 25, 10, 28, 31, 15], [5, 13, 7, 15, 1, 17, 4, 6, 19, 9, 8]),
  ([0, 16, 3, 5, 22, 25, 10, 28, 15, 31], [5, 13, 7, 15, 1, 17, 4, 6, 19, 8, 9]),
  ([0, 16, 3, 5, 22, 25, 10, 12, 31, 31], [6, 12, 2, 16, 7, 14, 3, 5, 18, 1, 0]),
  ([0, 0, 19, 21, 22, 25, 26, 12, 15, 15], [1, 13, 0, 19, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 19, 21, 22, 25, 10, 28, 15, 15], [9, 12, 8, 19, 6, 15, 5, 4, 17, 3, 7]),
  ([0, 0, 19, 21, 22, 9, 26, 28, 15, 15], [1, 13, 0, 19, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 19, 21, 6, 25, 26, 28, 15, 15], [9, 12, 8, 19, 6, 15, 5, 4, 17, 3, 7])
]
set_option maxHeartbeats 1000000 in
theorem five128_ok : five128.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five136 : List (List Nat × List Nat) := [
  ([0, 0, 19, 21, 6, 9, 26, 28, 31, 15], [3, 13, 7, 17, 2, 15, 6, 4, 19, 9, 8]),
  ([0, 0, 19, 21, 6, 9, 26, 28, 15, 31], [3, 13, 7, 17, 2, 15, 6, 4, 19, 8, 9]),
  ([0, 0, 19, 5, 22, 25, 26, 28, 15, 15], [1, 13, 0, 19, 3, 14, 4, 5, 16, 6, 2]),
  ([0, 0, 19, 5, 22, 25, 10, 28, 31, 15], [5, 13, 7, 15, 2, 17, 4, 6, 19, 9, 8]),
  ([0, 0, 19, 5, 22, 25, 10, 28, 15, 31], [5, 13, 7, 15, 2, 17, 4, 6, 19, 8, 9]),
  ([0, 0, 3, 21, 22, 25, 26, 28, 15, 15], [9, 12, 8, 19, 6, 15, 5, 4, 17, 3, 7]),
  ([0, 0, 3, 21, 22, 25, 26, 12, 31, 15], [5, 13, 6, 15, 3, 17, 4, 7, 19, 9, 8]),
  ([0, 0, 3, 21, 22, 25, 26, 12, 15, 31], [5, 13, 6, 15, 3, 17, 4, 7, 19, 8, 9])
]
set_option maxHeartbeats 1000000 in
theorem five136_ok : five136.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five144 : List (List Nat × List Nat) := [
  ([16, 1, 1, 1, 6, 27, 13, 30, 30, 30], [5, 10, 9, 15, 17, 4, 13, 6, 19, 8, 7]),
  ([16, 1, 1, 1, 6, 11, 29, 30, 30, 30], [9, 10, 6, 13, 17, 4, 15, 5, 19, 8, 7]),
  ([0, 17, 17, 17, 22, 27, 13, 14, 14, 14], [9, 10, 6, 13, 17, 4, 15, 5, 18, 8, 7]),
  ([0, 17, 17, 17, 22, 11, 29, 14, 14, 14], [5, 10, 9, 15, 17, 4, 13, 6, 18, 8, 7]),
  ([16, 1, 1, 1, 23, 10, 13, 30, 30, 30], [4, 10, 9, 17, 15, 5, 13, 6, 19, 8, 7]),
  ([16, 1, 1, 1, 7, 10, 29, 30, 30, 30], [9, 10, 6, 13, 15, 5, 17, 4, 19, 8, 7]),
  ([0, 17, 17, 17, 23, 26, 13, 14, 14, 14], [9, 10, 6, 13, 15, 5, 17, 4, 18, 8, 7]),
  ([0, 17, 17, 17, 7, 26, 29, 14, 14, 14], [4, 10, 9, 17, 15, 5, 13, 6, 18, 8, 7])
]
set_option maxHeartbeats 1000000 in
theorem five144_ok : five144.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five152 : List (List Nat × List Nat) := [
  ([16, 1, 1, 1, 23, 11, 12, 30, 30, 30], [4, 10, 9, 17, 13, 6, 15, 5, 19, 8, 7]),
  ([16, 1, 1, 1, 7, 27, 12, 30, 30, 30], [9, 10, 5, 15, 13, 6, 17, 4, 19, 8, 7]),
  ([0, 17, 17, 17, 23, 11, 28, 14, 14, 14], [9, 10, 5, 15, 13, 6, 17, 4, 18, 8, 7]),
  ([0, 17, 17, 17, 7, 27, 28, 14, 14, 14], [4, 10, 9, 17, 13, 6, 15, 5, 18, 8, 7]),
  ([16, 2, 2, 2, 5, 27, 29, 29, 29, 14], [8, 12, 5, 15, 17, 4, 11, 9, 19, 7, 6]),
  ([16, 2, 2, 2, 5, 11, 29, 29, 29, 30], [9, 11, 8, 12, 17, 4, 15, 5, 19, 7, 6]),
  ([0, 18, 18, 18, 21, 27, 13, 13, 13, 14], [9, 11, 8, 12, 17, 4, 15, 5, 18, 7, 6]),
  ([0, 18, 18, 18, 21, 11, 13, 13, 13, 30], [8, 12, 5, 15, 17, 4, 11, 9, 18, 7, 6])
]
set_option maxHeartbeats 1000000 in
theorem five152_ok : five152.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five160 : List (List Nat × List Nat) := [
  ([16, 2, 2, 2, 23, 9, 29, 29, 29, 14], [8, 12, 4, 17, 15, 5, 11, 9, 19, 7, 6]),
  ([16, 2, 2, 2, 7, 9, 29, 29, 29, 30], [9, 11, 8, 12, 15, 5, 17, 4, 19, 7, 6]),
  ([0, 18, 18, 18, 23, 25, 13, 13, 13, 14], [9, 11, 8, 12, 15, 5, 17, 4, 18, 7, 6]),
  ([0, 18, 18, 18, 7, 25, 13, 13, 13, 30], [8, 12, 4, 17, 15, 5, 11, 9, 18, 7, 6]),
  ([16, 2, 2, 2, 23, 11, 12, 29, 29, 29], [5, 10, 3, 16, 13, 0, 14, 4, 18, 2, 1]),
  ([16, 2, 2, 2, 7, 27, 12, 29, 29, 29], [4, 10, 3, 14, 13, 0, 16, 5, 18, 2, 1]),
  ([0, 18, 18, 18, 23, 11, 28, 13, 13, 13], [4, 10, 3, 14, 13, 0, 16, 5, 19, 2, 1]),
  ([0, 18, 18, 18, 7, 27, 28, 13, 13, 13], [5, 10, 3, 16, 13, 0, 14, 4, 19, 2, 1])
]
set_option maxHeartbeats 1000000 in
theorem five160_ok : five160.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five168 : List (List Nat × List Nat) := [
  ([16, 19, 19, 19, 5, 10, 12, 12, 12, 31], [0, 11, 3, 13, 14, 9, 16, 5, 19, 2, 1]),
  ([16, 3, 3, 3, 5, 10, 28, 28, 28, 31], [9, 10, 8, 12, 15, 0, 17, 4, 19, 7, 6]),
  ([0, 19, 19, 19, 21, 26, 12, 12, 12, 15], [9, 10, 8, 12, 15, 0, 17, 4, 18, 7, 6]),
  ([0, 3, 3, 3, 21, 26, 28, 28, 28, 15], [0, 11, 3, 13, 14, 9, 16, 5, 18, 2, 1]),
  ([16, 19, 19, 19, 5, 11, 12, 12, 12, 30], [0, 11, 3, 13, 16, 5, 14, 4, 19, 2, 1]),
  ([16, 3, 3, 3, 5, 27, 28, 28, 28, 14], [4, 13, 3, 14, 16, 5, 11, 0, 18, 2, 1]),
  ([0, 19, 19, 19, 21, 11, 12, 12, 12, 30], [4, 13, 3, 14, 16, 5, 11, 0, 19, 2, 1]),
  ([0, 3, 3, 3, 21, 27, 28, 28, 28, 14], [0, 11, 3, 13, 16, 5, 14, 4, 18, 2, 1])
]
set_option maxHeartbeats 1000000 in
theorem five168_ok : five168.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five176 : List (List Nat × List Nat) := [
  ([16, 19, 19, 19, 6, 9, 12, 12, 12, 31], [0, 11, 3, 13, 14, 9, 16, 5, 19, 2, 1]),
  ([16, 3, 3, 3, 6, 9, 28, 28, 28, 31], [9, 10, 8, 12, 15, 0, 17, 4, 19, 7, 6]),
  ([0, 19, 19, 19, 22, 25, 12, 12, 12, 15], [9, 10, 8, 12, 15, 0, 17, 4, 18, 7, 6]),
  ([0, 3, 3, 3, 22, 25, 28, 28, 28, 15], [0, 11, 3, 13, 14, 9, 16, 5, 18, 2, 1]),
  ([16, 19, 19, 19, 6, 11, 12, 12, 12, 29], [0, 11, 3, 13, 16, 5, 14, 4, 19, 2, 1]),
  ([16, 3, 3, 3, 6, 27, 28, 28, 28, 13], [4, 11, 3, 14, 16, 5, 13, 0, 18, 2, 1]),
  ([0, 19, 19, 19, 22, 11, 12, 12, 12, 29], [4, 11, 3, 14, 16, 5, 13, 0, 19, 2, 1]),
  ([0, 3, 3, 3, 22, 27, 28, 28, 28, 13], [0, 11, 3, 13, 16, 5, 14, 4, 18, 2, 1])
]
set_option maxHeartbeats 1000000 in
theorem five176_ok : five176.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five184 : List (List Nat × List Nat) := [
  ([16, 19, 19, 19, 7, 9, 12, 12, 12, 30], [0, 11, 3, 13, 14, 4, 16, 5, 19, 2, 1]),
  ([16, 3, 3, 3, 23, 9, 28, 28, 28, 14], [5, 13, 3, 16, 14, 4, 11, 0, 18, 2, 1]),
  ([0, 19, 19, 19, 7, 25, 12, 12, 12, 30], [5, 13, 3, 16, 14, 4, 11, 0, 19, 2, 1]),
  ([0, 3, 3, 3, 23, 25, 28, 28, 28, 14], [0, 11, 3, 13, 14, 4, 16, 5, 18, 2, 1]),
  ([16, 19, 19, 19, 7, 10, 12, 12, 12, 29], [0, 11, 3, 13, 14, 4, 16, 5, 19, 2, 1]),
  ([16, 3, 3, 3, 23, 10, 28, 28, 28, 13], [5, 11, 3, 16, 14, 4, 13, 0, 18, 2, 1]),
  ([0, 19, 19, 19, 7, 26, 12, 12, 12, 29], [5, 11, 3, 16, 14, 4, 13, 0, 19, 2, 1]),
  ([0, 3, 3, 3, 23, 26, 28, 28, 28, 13], [0, 11, 3, 13, 14, 4, 16, 5, 18, 2, 1])
]
set_option maxHeartbeats 1000000 in
theorem five184_ok : five184.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks128 : Fin 8 → List (List Nat × List Nat) := ![five128, five136, five144, five152, five160, five168, five176, five184]
theorem fiveChunks128_valid (k : Fin 8) : (fiveChunks128 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five128_ok
  · exact five136_ok
  · exact five144_ok
  · exact five152_ok
  · exact five160_ok
  · exact five168_ok
  · exact five176_ok
  · exact five184_ok
def five192 : List (List Nat × List Nat) := [
  ([16, 19, 19, 5, 6, 9, 10, 28, 28, 15], [8, 13, 7, 18, 5, 15, 6, 3, 17, 4, 9]),
  ([16, 19, 19, 5, 6, 9, 10, 28, 12, 31], [5, 12, 6, 15, 4, 17, 3, 9, 18, 7, 8]),
  ([16, 19, 19, 5, 6, 9, 10, 12, 28, 31], [5, 12, 6, 15, 4, 17, 3, 9, 18, 8, 7]),
  ([16, 19, 3, 21, 6, 9, 26, 28, 12, 15], [3, 13, 0, 14, 7, 16, 6, 4, 19, 2, 1]),
  ([16, 19, 3, 21, 6, 9, 26, 12, 28, 15], [3, 13, 0, 14, 8, 16, 6, 4, 19, 2, 1]),
  ([16, 19, 3, 21, 6, 9, 26, 12, 12, 31], [3, 13, 0, 14, 9, 16, 6, 4, 19, 2, 1]),
  ([16, 19, 3, 21, 6, 9, 10, 28, 12, 31], [6, 13, 5, 16, 8, 14, 4, 0, 18, 1, 2]),
  ([16, 19, 3, 21, 6, 9, 10, 12, 28, 31], [6, 13, 5, 16, 7, 14, 4, 0, 18, 1, 2])
]
set_option maxHeartbeats 1000000 in
theorem five192_ok : five192.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five200 : List (List Nat × List Nat) := [
  ([16, 19, 3, 5, 22, 25, 10, 28, 12, 15], [6, 12, 9, 15, 2, 17, 3, 5, 18, 7, 8]),
  ([16, 19, 3, 5, 22, 25, 10, 12, 28, 15], [6, 12, 9, 15, 2, 17, 3, 5, 18, 8, 7]),
  ([16, 19, 3, 5, 22, 25, 10, 12, 12, 31], [5, 13, 0, 16, 9, 14, 4, 6, 19, 2, 1]),
  ([16, 19, 3, 5, 22, 9, 10, 28, 12, 31], [5, 12, 6, 15, 2, 17, 3, 9, 18, 7, 8]),
  ([16, 19, 3, 5, 22, 9, 10, 12, 28, 31], [5, 12, 6, 15, 2, 17, 3, 9, 18, 8, 7]),
  ([16, 19, 3, 5, 6, 25, 10, 28, 12, 31], [4, 13, 3, 14, 8, 16, 6, 0, 18, 1, 2]),
  ([16, 19, 3, 5, 6, 25, 10, 12, 28, 31], [4, 13, 3, 14, 7, 16, 6, 0, 18, 1, 2]),
  ([16, 19, 3, 5, 6, 9, 26, 28, 12, 31], [3, 12, 4, 17, 2, 15, 5, 9, 18, 7, 8])
]
set_option maxHeartbeats 1000000 in
theorem five200_ok : five200.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five208 : List (List Nat × List Nat) := [
  ([16, 19, 3, 5, 6, 9, 26, 12, 28, 31], [3, 12, 4, 17, 2, 15, 5, 9, 18, 8, 7]),
  ([16, 19, 3, 5, 6, 9, 10, 28, 28, 31], [4, 13, 3, 14, 5, 16, 6, 0, 18, 1, 2]),
  ([16, 3, 19, 21, 6, 9, 26, 28, 12, 15], [3, 13, 0, 14, 7, 16, 6, 4, 19, 1, 2]),
  ([16, 3, 19, 21, 6, 9, 26, 12, 28, 15], [3, 13, 0, 14, 8, 16, 6, 4, 19, 1, 2]),
  ([16, 3, 19, 21, 6, 9, 26, 12, 12, 31], [3, 13, 0, 14, 9, 16, 6, 4, 19, 1, 2]),
  ([16, 3, 19, 21, 6, 9, 10, 28, 12, 31], [6, 13, 5, 16, 8, 14, 4, 0, 18, 2, 1]),
  ([16, 3, 19, 21, 6, 9, 10, 12, 28, 31], [6, 13, 5, 16, 7, 14, 4, 0, 18, 2, 1]),
  ([16, 3, 19, 5, 22, 25, 10, 28, 12, 15], [6, 12, 9, 15, 1, 17, 3, 5, 18, 7, 8])
]
set_option maxHeartbeats 1000000 in
theorem five208_ok : five208.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five216 : List (List Nat × List Nat) := [
  ([16, 3, 19, 5, 22, 25, 10, 12, 28, 15], [6, 12, 9, 15, 1, 17, 3, 5, 18, 8, 7]),
  ([16, 3, 19, 5, 22, 25, 10, 12, 12, 31], [5, 13, 0, 16, 9, 14, 4, 6, 19, 1, 2]),
  ([16, 3, 19, 5, 22, 9, 10, 28, 12, 31], [5, 12, 6, 15, 1, 17, 3, 9, 18, 7, 8]),
  ([16, 3, 19, 5, 22, 9, 10, 12, 28, 31], [5, 12, 6, 15, 1, 17, 3, 9, 18, 8, 7]),
  ([16, 3, 19, 5, 6, 25, 10, 28, 12, 31], [4, 13, 3, 14, 8, 16, 6, 0, 18, 2, 1]),
  ([16, 3, 19, 5, 6, 25, 10, 12, 28, 31], [4, 13, 3, 14, 7, 16, 6, 0, 18, 2, 1]),
  ([16, 3, 19, 5, 6, 9, 26, 28, 12, 31], [3, 12, 4, 17, 1, 15, 5, 9, 18, 7, 8]),
  ([16, 3, 19, 5, 6, 9, 26, 12, 28, 31], [3, 12, 4, 17, 1, 15, 5, 9, 18, 8, 7])
]
set_option maxHeartbeats 1000000 in
theorem five216_ok : five216.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five224 : List (List Nat × List Nat) := [
  ([16, 3, 19, 5, 6, 9, 10, 28, 28, 31], [4, 13, 3, 14, 5, 16, 6, 0, 18, 2, 1]),
  ([16, 3, 3, 21, 22, 25, 26, 12, 12, 15], [2, 12, 1, 19, 4, 14, 3, 6, 16, 5, 0]),
  ([16, 3, 3, 21, 22, 25, 10, 12, 12, 31], [2, 12, 1, 19, 4, 14, 3, 6, 16, 5, 0]),
  ([16, 3, 3, 21, 22, 9, 26, 12, 12, 31], [8, 13, 7, 19, 5, 15, 6, 3, 17, 4, 9]),
  ([16, 3, 3, 21, 6, 25, 26, 12, 12, 31], [2, 12, 1, 19, 4, 14, 3, 6, 16, 5, 0]),
  ([16, 3, 3, 21, 6, 9, 26, 28, 12, 31], [6, 12, 9, 15, 0, 17, 3, 5, 19, 8, 7]),
  ([16, 3, 3, 21, 6, 9, 26, 12, 28, 31], [6, 12, 9, 15, 0, 17, 3, 5, 19, 7, 8]),
  ([16, 3, 3, 5, 22, 25, 26, 12, 12, 31], [8, 13, 7, 19, 5, 15, 6, 3, 17, 4, 9])
]
set_option maxHeartbeats 1000000 in
theorem five224_ok : five224.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five232 : List (List Nat × List Nat) := [
  ([16, 3, 3, 5, 22, 25, 10, 28, 12, 31], [4, 12, 9, 17, 0, 15, 5, 3, 19, 8, 7]),
  ([16, 3, 3, 5, 22, 25, 10, 12, 28, 31], [4, 12, 9, 17, 0, 15, 5, 3, 19, 7, 8]),
  ([0, 19, 19, 21, 6, 9, 26, 28, 12, 15], [4, 12, 9, 17, 0, 15, 5, 3, 18, 7, 8]),
  ([0, 19, 19, 21, 6, 9, 26, 12, 28, 15], [4, 12, 9, 17, 0, 15, 5, 3, 18, 8, 7]),
  ([0, 19, 19, 21, 6, 9, 10, 28, 28, 15], [8, 13, 7, 18, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 19, 19, 5, 22, 25, 10, 28, 12, 15], [6, 12, 9, 15, 0, 17, 3, 5, 18, 7, 8]),
  ([0, 19, 19, 5, 22, 25, 10, 12, 28, 15], [6, 12, 9, 15, 0, 17, 3, 5, 18, 8, 7]),
  ([0, 19, 19, 5, 22, 9, 10, 28, 28, 15], [2, 12, 1, 18, 4, 14, 3, 6, 16, 5, 0])
]
set_option maxHeartbeats 1000000 in
theorem five232_ok : five232.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five240 : List (List Nat × List Nat) := [
  ([0, 19, 19, 5, 6, 25, 10, 28, 28, 15], [8, 13, 7, 18, 5, 15, 6, 3, 17, 4, 9]),
  ([0, 19, 19, 5, 6, 9, 26, 28, 28, 15], [2, 12, 1, 18, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 19, 19, 5, 6, 9, 10, 28, 28, 31], [2, 12, 1, 18, 4, 14, 3, 6, 16, 5, 0]),
  ([0, 19, 3, 21, 22, 25, 26, 12, 12, 15], [4, 13, 3, 14, 5, 16, 6, 0, 19, 2, 1]),
  ([0, 19, 3, 21, 22, 25, 10, 28, 12, 15], [3, 12, 4, 17, 1, 15, 5, 9, 19, 8, 7]),
  ([0, 19, 3, 21, 22, 25, 10, 12, 28, 15], [3, 12, 4, 17, 1, 15, 5, 9, 19, 7, 8]),
  ([0, 19, 3, 21, 22, 9, 26, 28, 12, 15], [4, 13, 3, 14, 7, 16, 6, 0, 19, 2, 1]),
  ([0, 19, 3, 21, 22, 9, 26, 12, 28, 15], [4, 13, 3, 14, 8, 16, 6, 0, 19, 2, 1])
]
set_option maxHeartbeats 1000000 in
theorem five240_ok : five240.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five248 : List (List Nat × List Nat) := [
  ([0, 19, 3, 21, 6, 25, 26, 28, 12, 15], [5, 12, 6, 15, 1, 17, 3, 9, 19, 8, 7]),
  ([0, 19, 3, 21, 6, 25, 26, 12, 28, 15], [5, 12, 6, 15, 1, 17, 3, 9, 19, 7, 8]),
  ([0, 19, 3, 21, 6, 9, 26, 28, 28, 15], [5, 13, 0, 16, 9, 14, 4, 6, 18, 1, 2]),
  ([0, 19, 3, 21, 6, 9, 26, 28, 12, 31], [6, 12, 9, 15, 1, 17, 3, 5, 19, 8, 7]),
  ([0, 19, 3, 21, 6, 9, 26, 12, 28, 31], [6, 12, 9, 15, 1, 17, 3, 5, 19, 7, 8]),
  ([0, 19, 3, 5, 22, 25, 26, 28, 12, 15], [6, 13, 5, 16, 7, 14, 4, 0, 19, 2, 1]),
  ([0, 19, 3, 5, 22, 25, 26, 12, 28, 15], [6, 13, 5, 16, 8, 14, 4, 0, 19, 2, 1]),
  ([0, 19, 3, 5, 22, 25, 10, 28, 28, 15], [3, 13, 0, 14, 9, 16, 6, 4, 18, 1, 2])
]
set_option maxHeartbeats 1000000 in
theorem five248_ok : five248.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks192 : Fin 8 → List (List Nat × List Nat) := ![five192, five200, five208, five216, five224, five232, five240, five248]
theorem fiveChunks192_valid (k : Fin 8) : (fiveChunks192 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five192_ok
  · exact five200_ok
  · exact five208_ok
  · exact five216_ok
  · exact five224_ok
  · exact five232_ok
  · exact five240_ok
  · exact five248_ok
def five256 : List (List Nat × List Nat) := [
  ([0, 19, 3, 5, 22, 25, 10, 28, 12, 31], [3, 13, 0, 14, 8, 16, 6, 4, 18, 1, 2]),
  ([0, 19, 3, 5, 22, 25, 10, 12, 28, 31], [3, 13, 0, 14, 7, 16, 6, 4, 18, 1, 2]),
  ([0, 3, 19, 21, 22, 25, 26, 12, 12, 15], [4, 13, 3, 14, 5, 16, 6, 0, 19, 1, 2]),
  ([0, 3, 19, 21, 22, 25, 10, 28, 12, 15], [3, 12, 4, 17, 2, 15, 5, 9, 19, 8, 7]),
  ([0, 3, 19, 21, 22, 25, 10, 12, 28, 15], [3, 12, 4, 17, 2, 15, 5, 9, 19, 7, 8]),
  ([0, 3, 19, 21, 22, 9, 26, 28, 12, 15], [4, 13, 3, 14, 7, 16, 6, 0, 19, 1, 2]),
  ([0, 3, 19, 21, 22, 9, 26, 12, 28, 15], [4, 13, 3, 14, 8, 16, 6, 0, 19, 1, 2]),
  ([0, 3, 19, 21, 6, 25, 26, 28, 12, 15], [5, 12, 6, 15, 2, 17, 3, 9, 19, 8, 7])
]
set_option maxHeartbeats 1000000 in
theorem five256_ok : five256.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five264 : List (List Nat × List Nat) := [
  ([0, 3, 19, 21, 6, 25, 26, 12, 28, 15], [5, 12, 6, 15, 2, 17, 3, 9, 19, 7, 8]),
  ([0, 3, 19, 21, 6, 9, 26, 28, 28, 15], [5, 13, 0, 16, 9, 14, 4, 6, 18, 2, 1]),
  ([0, 3, 19, 21, 6, 9, 26, 28, 12, 31], [6, 12, 9, 15, 2, 17, 3, 5, 19, 8, 7]),
  ([0, 3, 19, 21, 6, 9, 26, 12, 28, 31], [6, 12, 9, 15, 2, 17, 3, 5, 19, 7, 8]),
  ([0, 3, 19, 5, 22, 25, 26, 28, 12, 15], [6, 13, 5, 16, 7, 14, 4, 0, 19, 1, 2]),
  ([0, 3, 19, 5, 22, 25, 26, 12, 28, 15], [6, 13, 5, 16, 8, 14, 4, 0, 19, 1, 2]),
  ([0, 3, 19, 5, 22, 25, 10, 28, 28, 15], [3, 13, 0, 14, 9, 16, 6, 4, 18, 2, 1]),
  ([0, 3, 19, 5, 22, 25, 10, 28, 12, 31], [3, 13, 0, 14, 8, 16, 6, 4, 18, 2, 1])
]
set_option maxHeartbeats 1000000 in
theorem five264_ok : five264.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five272 : List (List Nat × List Nat) := [
  ([0, 3, 19, 5, 22, 25, 10, 12, 28, 31], [3, 13, 0, 14, 7, 16, 6, 4, 18, 2, 1]),
  ([0, 3, 3, 21, 22, 25, 26, 28, 12, 15], [5, 12, 6, 15, 4, 17, 3, 9, 19, 8, 7]),
  ([0, 3, 3, 21, 22, 25, 26, 12, 28, 15], [5, 12, 6, 15, 4, 17, 3, 9, 19, 7, 8]),
  ([0, 3, 3, 21, 22, 25, 26, 12, 12, 31], [8, 13, 7, 19, 5, 15, 6, 3, 17, 4, 9]),
  ([16, 3, 4, 4, 4, 27, 27, 27, 29, 14], [8, 13, 7, 14, 17, 1, 11, 9, 19, 6, 5]),
  ([16, 3, 4, 4, 4, 27, 27, 27, 13, 30], [9, 11, 7, 14, 17, 1, 13, 8, 19, 6, 5]),
  ([0, 19, 20, 20, 20, 11, 11, 11, 29, 14], [9, 11, 7, 14, 17, 1, 13, 8, 18, 6, 5]),
  ([0, 19, 20, 20, 20, 11, 11, 11, 13, 30], [8, 13, 7, 14, 17, 1, 11, 9, 18, 6, 5])
]
set_option maxHeartbeats 1000000 in
theorem five272_ok : five272.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five280 : List (List Nat × List Nat) := [
  ([16, 3, 21, 21, 21, 10, 10, 10, 12, 31], [0, 11, 4, 15, 12, 9, 16, 8, 19, 3, 2]),
  ([16, 3, 5, 5, 5, 26, 26, 26, 12, 31], [9, 10, 7, 14, 13, 0, 17, 1, 19, 6, 5]),
  ([0, 19, 21, 21, 21, 10, 10, 10, 28, 15], [9, 10, 7, 14, 13, 0, 17, 1, 18, 6, 5]),
  ([0, 19, 5, 5, 5, 26, 26, 26, 28, 15], [0, 11, 4, 15, 12, 9, 16, 8, 18, 3, 2]),
  ([16, 3, 21, 21, 21, 10, 10, 10, 13, 30], [0, 11, 4, 15, 16, 8, 12, 1, 19, 3, 2]),
  ([16, 3, 5, 5, 5, 26, 26, 26, 29, 14], [4, 12, 1, 15, 16, 8, 11, 0, 18, 3, 2]),
  ([0, 19, 21, 21, 21, 10, 10, 10, 13, 30], [4, 12, 1, 15, 16, 8, 11, 0, 19, 3, 2]),
  ([0, 19, 5, 5, 5, 26, 26, 26, 29, 14], [0, 11, 4, 15, 16, 8, 12, 1, 18, 3, 2])
]
set_option maxHeartbeats 1000000 in
theorem five280_ok : five280.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five288 : List (List Nat × List Nat) := [
  ([16, 19, 21, 5, 6, 9, 26, 10, 28, 15], [1, 12, 0, 15, 6, 16, 8, 4, 19, 3, 2]),
  ([16, 19, 21, 5, 6, 9, 26, 10, 12, 31], [1, 13, 0, 17, 2, 14, 9, 5, 19, 7, 6]),
  ([16, 19, 21, 5, 6, 9, 10, 26, 28, 15], [1, 12, 0, 15, 7, 16, 8, 4, 19, 3, 2]),
  ([16, 19, 21, 5, 6, 9, 10, 26, 12, 31], [1, 13, 0, 17, 2, 14, 9, 5, 19, 6, 7]),
  ([16, 19, 21, 5, 6, 9, 10, 10, 28, 31], [1, 12, 0, 15, 9, 16, 8, 4, 19, 3, 2]),
  ([16, 19, 5, 21, 6, 9, 26, 10, 28, 15], [1, 12, 0, 15, 6, 16, 8, 4, 19, 2, 3]),
  ([16, 19, 5, 21, 6, 9, 26, 10, 12, 31], [1, 13, 0, 17, 3, 14, 9, 5, 19, 7, 6]),
  ([16, 19, 5, 21, 6, 9, 10, 26, 28, 15], [1, 12, 0, 15, 7, 16, 8, 4, 19, 2, 3])
]
set_option maxHeartbeats 1000000 in
theorem five288_ok : five288.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five296 : List (List Nat × List Nat) := [
  ([16, 19, 5, 21, 6, 9, 10, 26, 12, 31], [1, 13, 0, 17, 3, 14, 9, 5, 19, 6, 7]),
  ([16, 19, 5, 21, 6, 9, 10, 10, 28, 31], [1, 12, 0, 15, 9, 16, 8, 4, 19, 2, 3]),
  ([16, 19, 5, 5, 22, 25, 10, 10, 28, 15], [7, 12, 6, 19, 9, 14, 8, 1, 17, 0, 5]),
  ([16, 19, 5, 5, 22, 25, 10, 10, 12, 31], [2, 13, 3, 19, 0, 15, 1, 8, 16, 9, 4]),
  ([16, 19, 5, 5, 22, 9, 10, 10, 28, 31], [2, 13, 3, 19, 0, 15, 1, 8, 16, 9, 4]),
  ([16, 19, 5, 5, 6, 25, 10, 10, 28, 31], [7, 12, 6, 19, 9, 14, 8, 1, 17, 0, 5]),
  ([16, 19, 5, 5, 6, 9, 26, 10, 28, 31], [9, 13, 8, 14, 0, 17, 1, 5, 19, 7, 6]),
  ([16, 19, 5, 5, 6, 9, 10, 26, 28, 31], [9, 13, 8, 14, 0, 17, 1, 5, 19, 6, 7])
]
set_option maxHeartbeats 1000000 in
theorem five296_ok : five296.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five304 : List (List Nat × List Nat) := [
  ([16, 3, 21, 21, 6, 9, 26, 26, 12, 15], [2, 13, 3, 18, 0, 15, 1, 8, 16, 9, 4]),
  ([16, 3, 21, 21, 6, 9, 26, 10, 12, 31], [8, 13, 5, 14, 4, 17, 1, 9, 18, 6, 7]),
  ([16, 3, 21, 21, 6, 9, 10, 26, 12, 31], [8, 13, 5, 14, 4, 17, 1, 9, 18, 7, 6]),
  ([16, 3, 21, 5, 22, 25, 26, 10, 12, 15], [9, 13, 8, 14, 3, 17, 1, 5, 18, 6, 7]),
  ([16, 3, 21, 5, 22, 25, 10, 26, 12, 15], [9, 13, 8, 14, 3, 17, 1, 5, 18, 7, 6]),
  ([16, 3, 21, 5, 22, 25, 10, 10, 12, 31], [9, 12, 4, 16, 5, 15, 0, 8, 19, 3, 2]),
  ([16, 3, 21, 5, 22, 9, 26, 10, 12, 31], [8, 13, 5, 14, 3, 17, 1, 9, 18, 6, 7]),
  ([16, 3, 21, 5, 22, 9, 10, 26, 12, 31], [8, 13, 5, 14, 3, 17, 1, 9, 18, 7, 6])
]
set_option maxHeartbeats 1000000 in
theorem five304_ok : five304.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five312 : List (List Nat × List Nat) := [
  ([16, 3, 21, 5, 6, 25, 26, 10, 12, 31], [4, 12, 1, 15, 7, 16, 8, 0, 18, 2, 3]),
  ([16, 3, 21, 5, 6, 25, 10, 26, 12, 31], [4, 12, 1, 15, 6, 16, 8, 0, 18, 2, 3]),
  ([16, 3, 21, 5, 6, 9, 26, 26, 12, 31], [4, 12, 1, 15, 5, 16, 8, 0, 18, 2, 3]),
  ([16, 3, 21, 5, 6, 9, 26, 10, 28, 31], [9, 12, 8, 16, 6, 15, 0, 4, 19, 3, 2]),
  ([16, 3, 21, 5, 6, 9, 10, 26, 28, 31], [9, 12, 8, 16, 7, 15, 0, 4, 19, 3, 2]),
  ([16, 3, 5, 21, 22, 25, 26, 10, 12, 15], [9, 13, 8, 14, 2, 17, 1, 5, 18, 6, 7]),
  ([16, 3, 5, 21, 22, 25, 10, 26, 12, 15], [9, 13, 8, 14, 2, 17, 1, 5, 18, 7, 6]),
  ([16, 3, 5, 21, 22, 25, 10, 10, 12, 31], [9, 12, 4, 16, 5, 15, 0, 8, 19, 2, 3])
]
set_option maxHeartbeats 1000000 in
theorem five312_ok : five312.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks256 : Fin 8 → List (List Nat × List Nat) := ![five256, five264, five272, five280, five288, five296, five304, five312]
theorem fiveChunks256_valid (k : Fin 8) : (fiveChunks256 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five256_ok
  · exact five264_ok
  · exact five272_ok
  · exact five280_ok
  · exact five288_ok
  · exact five296_ok
  · exact five304_ok
  · exact five312_ok
def five320 : List (List Nat × List Nat) := [
  ([16, 3, 5, 21, 22, 9, 26, 10, 12, 31], [8, 13, 5, 14, 2, 17, 1, 9, 18, 6, 7]),
  ([16, 3, 5, 21, 22, 9, 10, 26, 12, 31], [8, 13, 5, 14, 2, 17, 1, 9, 18, 7, 6]),
  ([16, 3, 5, 21, 6, 25, 26, 10, 12, 31], [4, 12, 1, 15, 7, 16, 8, 0, 18, 3, 2]),
  ([16, 3, 5, 21, 6, 25, 10, 26, 12, 31], [4, 12, 1, 15, 6, 16, 8, 0, 18, 3, 2]),
  ([16, 3, 5, 21, 6, 9, 26, 26, 12, 31], [4, 12, 1, 15, 5, 16, 8, 0, 18, 3, 2]),
  ([16, 3, 5, 21, 6, 9, 26, 10, 28, 31], [9, 12, 8, 16, 6, 15, 0, 4, 19, 2, 3]),
  ([16, 3, 5, 21, 6, 9, 10, 26, 28, 31], [9, 12, 8, 16, 7, 15, 0, 4, 19, 2, 3]),
  ([16, 3, 5, 5, 22, 25, 26, 10, 12, 31], [5, 13, 0, 17, 4, 14, 9, 1, 19, 7, 6])
]
set_option maxHeartbeats 1000000 in
theorem five320_ok : five320.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five328 : List (List Nat × List Nat) := [
  ([16, 3, 5, 5, 22, 25, 10, 26, 12, 31], [5, 13, 0, 17, 4, 14, 9, 1, 19, 6, 7]),
  ([16, 3, 5, 5, 22, 25, 10, 10, 28, 31], [7, 12, 6, 19, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 19, 21, 21, 6, 9, 26, 26, 12, 15], [7, 12, 6, 18, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 19, 21, 21, 6, 9, 26, 10, 28, 15], [5, 13, 0, 17, 4, 14, 9, 1, 18, 6, 7]),
  ([0, 19, 21, 21, 6, 9, 10, 26, 28, 15], [5, 13, 0, 17, 4, 14, 9, 1, 18, 7, 6]),
  ([0, 19, 21, 5, 22, 25, 26, 10, 12, 15], [9, 12, 8, 16, 7, 15, 0, 4, 18, 2, 3]),
  ([0, 19, 21, 5, 22, 25, 10, 26, 12, 15], [9, 12, 8, 16, 6, 15, 0, 4, 18, 2, 3]),
  ([0, 19, 21, 5, 22, 25, 10, 10, 28, 15], [4, 12, 1, 15, 5, 16, 8, 0, 19, 3, 2])
]
set_option maxHeartbeats 1000000 in
theorem five328_ok : five328.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five336 : List (List Nat × List Nat) := [
  ([0, 19, 21, 5, 22, 9, 26, 10, 28, 15], [4, 12, 1, 15, 6, 16, 8, 0, 19, 3, 2]),
  ([0, 19, 21, 5, 22, 9, 10, 26, 28, 15], [4, 12, 1, 15, 7, 16, 8, 0, 19, 3, 2]),
  ([0, 19, 21, 5, 6, 25, 26, 10, 28, 15], [8, 13, 5, 14, 2, 17, 1, 9, 19, 7, 6]),
  ([0, 19, 21, 5, 6, 25, 10, 26, 28, 15], [8, 13, 5, 14, 2, 17, 1, 9, 19, 6, 7]),
  ([0, 19, 21, 5, 6, 9, 26, 26, 28, 15], [9, 12, 4, 16, 5, 15, 0, 8, 18, 2, 3]),
  ([0, 19, 21, 5, 6, 9, 26, 10, 28, 31], [9, 13, 8, 14, 2, 17, 1, 5, 19, 7, 6]),
  ([0, 19, 21, 5, 6, 9, 10, 26, 28, 31], [9, 13, 8, 14, 2, 17, 1, 5, 19, 6, 7]),
  ([0, 19, 5, 21, 22, 25, 26, 10, 12, 15], [9, 12, 8, 16, 7, 15, 0, 4, 18, 3, 2])
]
set_option maxHeartbeats 1000000 in
theorem five336_ok : five336.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five344 : List (List Nat × List Nat) := [
  ([0, 19, 5, 21, 22, 25, 10, 26, 12, 15], [9, 12, 8, 16, 6, 15, 0, 4, 18, 3, 2]),
  ([0, 19, 5, 21, 22, 25, 10, 10, 28, 15], [4, 12, 1, 15, 5, 16, 8, 0, 19, 2, 3]),
  ([0, 19, 5, 21, 22, 9, 26, 10, 28, 15], [4, 12, 1, 15, 6, 16, 8, 0, 19, 2, 3]),
  ([0, 19, 5, 21, 22, 9, 10, 26, 28, 15], [4, 12, 1, 15, 7, 16, 8, 0, 19, 2, 3]),
  ([0, 19, 5, 21, 6, 25, 26, 10, 28, 15], [8, 13, 5, 14, 3, 17, 1, 9, 19, 7, 6]),
  ([0, 19, 5, 21, 6, 25, 10, 26, 28, 15], [8, 13, 5, 14, 3, 17, 1, 9, 19, 6, 7]),
  ([0, 19, 5, 21, 6, 9, 26, 26, 28, 15], [9, 12, 4, 16, 5, 15, 0, 8, 18, 3, 2]),
  ([0, 19, 5, 21, 6, 9, 26, 10, 28, 31], [9, 13, 8, 14, 3, 17, 1, 5, 19, 7, 6])
]
set_option maxHeartbeats 1000000 in
theorem five344_ok : five344.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five352 : List (List Nat × List Nat) := [
  ([0, 19, 5, 21, 6, 9, 10, 26, 28, 31], [9, 13, 8, 14, 3, 17, 1, 5, 19, 6, 7]),
  ([0, 19, 5, 5, 22, 25, 26, 10, 28, 15], [8, 13, 5, 14, 4, 17, 1, 9, 19, 7, 6]),
  ([0, 19, 5, 5, 22, 25, 10, 26, 28, 15], [8, 13, 5, 14, 4, 17, 1, 9, 19, 6, 7]),
  ([0, 19, 5, 5, 22, 25, 10, 10, 28, 31], [2, 13, 3, 19, 0, 15, 1, 8, 16, 9, 4]),
  ([0, 3, 21, 21, 22, 25, 26, 10, 12, 15], [9, 13, 8, 14, 0, 17, 1, 5, 18, 6, 7]),
  ([0, 3, 21, 21, 22, 25, 10, 26, 12, 15], [9, 13, 8, 14, 0, 17, 1, 5, 18, 7, 6]),
  ([0, 3, 21, 21, 22, 9, 26, 26, 12, 15], [7, 12, 6, 18, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 21, 21, 6, 25, 26, 26, 12, 15], [2, 13, 3, 18, 0, 15, 1, 8, 16, 9, 4])
]
set_option maxHeartbeats 1000000 in
theorem five352_ok : five352.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five360 : List (List Nat × List Nat) := [
  ([0, 3, 21, 21, 6, 9, 26, 26, 28, 15], [2, 13, 3, 18, 0, 15, 1, 8, 16, 9, 4]),
  ([0, 3, 21, 21, 6, 9, 26, 26, 12, 31], [7, 12, 6, 18, 9, 14, 8, 1, 17, 0, 5]),
  ([0, 3, 21, 5, 22, 25, 26, 26, 12, 15], [1, 12, 0, 15, 9, 16, 8, 4, 18, 2, 3]),
  ([0, 3, 21, 5, 22, 25, 26, 10, 28, 15], [1, 13, 0, 17, 3, 14, 9, 5, 18, 6, 7]),
  ([0, 3, 21, 5, 22, 25, 26, 10, 12, 31], [1, 12, 0, 15, 7, 16, 8, 4, 18, 2, 3]),
  ([0, 3, 21, 5, 22, 25, 10, 26, 28, 15], [1, 13, 0, 17, 3, 14, 9, 5, 18, 7, 6]),
  ([0, 3, 21, 5, 22, 25, 10, 26, 12, 31], [1, 12, 0, 15, 6, 16, 8, 4, 18, 2, 3]),
  ([0, 3, 5, 21, 22, 25, 26, 26, 12, 15], [1, 12, 0, 15, 9, 16, 8, 4, 18, 3, 2])
]
set_option maxHeartbeats 1000000 in
theorem five360_ok : five360.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five368 : List (List Nat × List Nat) := [
  ([0, 3, 5, 21, 22, 25, 26, 10, 28, 15], [1, 13, 0, 17, 2, 14, 9, 5, 18, 6, 7]),
  ([0, 3, 5, 21, 22, 25, 26, 10, 12, 31], [1, 12, 0, 15, 7, 16, 8, 4, 18, 3, 2]),
  ([0, 3, 5, 21, 22, 25, 10, 26, 28, 15], [1, 13, 0, 17, 2, 14, 9, 5, 18, 7, 6]),
  ([0, 3, 5, 21, 22, 25, 10, 26, 12, 31], [1, 12, 0, 15, 6, 16, 8, 4, 18, 3, 2]),
  ([16, 19, 21, 6, 6, 9, 9, 26, 28, 15], [4, 12, 3, 19, 1, 15, 0, 9, 16, 8, 2]),
  ([16, 19, 21, 6, 6, 9, 9, 26, 12, 31], [5, 13, 6, 19, 8, 14, 9, 0, 17, 1, 7]),
  ([16, 19, 21, 6, 6, 9, 9, 10, 28, 31], [4, 12, 3, 19, 1, 15, 0, 9, 16, 8, 2]),
  ([16, 19, 5, 22, 6, 25, 9, 10, 28, 15], [1, 12, 0, 17, 3, 14, 8, 7, 19, 6, 5])
]
set_option maxHeartbeats 1000000 in
theorem five368_ok : five368.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five376 : List (List Nat × List Nat) := [
  ([16, 19, 5, 22, 6, 25, 9, 10, 12, 31], [1, 13, 0, 15, 5, 16, 9, 2, 19, 4, 3]),
  ([16, 19, 5, 22, 6, 9, 25, 10, 28, 15], [1, 12, 0, 17, 3, 14, 8, 7, 19, 5, 6]),
  ([16, 19, 5, 22, 6, 9, 25, 10, 12, 31], [1, 13, 0, 15, 6, 16, 9, 2, 19, 4, 3]),
  ([16, 19, 5, 22, 6, 9, 9, 10, 28, 31], [1, 13, 0, 15, 8, 16, 9, 2, 19, 4, 3]),
  ([16, 19, 5, 6, 22, 25, 9, 10, 28, 15], [1, 12, 0, 17, 4, 14, 8, 7, 19, 6, 5]),
  ([16, 19, 5, 6, 22, 25, 9, 10, 12, 31], [1, 13, 0, 15, 5, 16, 9, 2, 19, 3, 4]),
  ([16, 19, 5, 6, 22, 9, 25, 10, 28, 15], [1, 12, 0, 17, 4, 14, 8, 7, 19, 5, 6]),
  ([16, 19, 5, 6, 22, 9, 25, 10, 12, 31], [1, 13, 0, 15, 6, 16, 9, 2, 19, 3, 4])
]
set_option maxHeartbeats 1000000 in
theorem five376_ok : five376.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks320 : Fin 8 → List (List Nat × List Nat) := ![five320, five328, five336, five344, five352, five360, five368, five376]
theorem fiveChunks320_valid (k : Fin 8) : (fiveChunks320 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five320_ok
  · exact five328_ok
  · exact five336_ok
  · exact five344_ok
  · exact five352_ok
  · exact five360_ok
  · exact five368_ok
  · exact five376_ok
def five384 : List (List Nat × List Nat) := [
  ([16, 19, 5, 6, 22, 9, 9, 10, 28, 31], [1, 13, 0, 15, 8, 16, 9, 2, 19, 3, 4]),
  ([16, 19, 5, 6, 6, 25, 9, 10, 28, 31], [9, 12, 8, 14, 1, 17, 0, 7, 19, 6, 5]),
  ([16, 19, 5, 6, 6, 9, 25, 10, 28, 31], [9, 12, 8, 14, 1, 17, 0, 7, 19, 5, 6]),
  ([16, 19, 5, 6, 6, 9, 9, 26, 28, 31], [5, 13, 6, 19, 8, 14, 9, 0, 17, 1, 7]),
  ([16, 3, 21, 22, 6, 25, 9, 26, 12, 15], [9, 13, 8, 16, 6, 15, 1, 2, 18, 3, 4]),
  ([16, 3, 21, 22, 6, 25, 9, 10, 12, 31], [2, 13, 0, 15, 5, 16, 9, 1, 19, 4, 3]),
  ([16, 3, 21, 22, 6, 9, 25, 26, 12, 15], [9, 13, 8, 16, 5, 15, 1, 2, 18, 3, 4]),
  ([16, 3, 21, 22, 6, 9, 25, 10, 12, 31], [2, 13, 0, 15, 6, 16, 9, 1, 19, 4, 3])
]
set_option maxHeartbeats 1000000 in
theorem five384_ok : five384.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five392 : List (List Nat × List Nat) := [
  ([16, 3, 21, 22, 6, 9, 9, 26, 12, 31], [2, 13, 0, 15, 7, 16, 9, 1, 19, 4, 3]),
  ([16, 3, 21, 6, 22, 25, 9, 26, 12, 15], [9, 13, 8, 16, 6, 15, 1, 2, 18, 4, 3]),
  ([16, 3, 21, 6, 22, 25, 9, 10, 12, 31], [2, 13, 0, 15, 5, 16, 9, 1, 19, 3, 4]),
  ([16, 3, 21, 6, 22, 9, 25, 26, 12, 15], [9, 13, 8, 16, 5, 15, 1, 2, 18, 4, 3]),
  ([16, 3, 21, 6, 22, 9, 25, 10, 12, 31], [2, 13, 0, 15, 6, 16, 9, 1, 19, 3, 4]),
  ([16, 3, 21, 6, 22, 9, 9, 26, 12, 31], [2, 13, 0, 15, 7, 16, 9, 1, 19, 3, 4]),
  ([16, 3, 21, 6, 6, 25, 9, 26, 12, 31], [9, 12, 7, 14, 2, 17, 0, 8, 19, 6, 5]),
  ([16, 3, 21, 6, 6, 9, 25, 26, 12, 31], [9, 12, 7, 14, 2, 17, 0, 8, 19, 5, 6])
]
set_option maxHeartbeats 1000000 in
theorem five392_ok : five392.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five400 : List (List Nat × List Nat) := [
  ([16, 3, 21, 6, 6, 9, 9, 26, 28, 31], [4, 12, 3, 19, 1, 15, 0, 9, 16, 8, 2]),
  ([16, 3, 5, 22, 22, 25, 25, 10, 12, 15], [5, 13, 6, 18, 8, 14, 9, 0, 17, 1, 7]),
  ([16, 3, 5, 22, 22, 25, 9, 10, 12, 31], [7, 12, 1, 17, 2, 14, 8, 0, 18, 5, 6]),
  ([16, 3, 5, 22, 22, 9, 25, 10, 12, 31], [7, 12, 1, 17, 2, 14, 8, 0, 18, 6, 5]),
  ([16, 3, 5, 22, 6, 25, 25, 10, 12, 31], [8, 13, 2, 16, 7, 15, 1, 9, 18, 3, 4]),
  ([16, 3, 5, 22, 6, 25, 9, 26, 12, 31], [9, 12, 7, 14, 3, 17, 0, 8, 19, 6, 5]),
  ([16, 3, 5, 22, 6, 25, 9, 10, 28, 31], [9, 12, 8, 14, 3, 17, 0, 7, 19, 6, 5]),
  ([16, 3, 5, 22, 6, 9, 25, 26, 12, 31], [9, 12, 7, 14, 3, 17, 0, 8, 19, 5, 6])
]
set_option maxHeartbeats 1000000 in
theorem five400_ok : five400.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five408 : List (List Nat × List Nat) := [
  ([16, 3, 5, 22, 6, 9, 25, 10, 28, 31], [9, 12, 8, 14, 3, 17, 0, 7, 19, 5, 6]),
  ([16, 3, 5, 6, 22, 25, 25, 10, 12, 31], [8, 13, 2, 16, 7, 15, 1, 9, 18, 4, 3]),
  ([16, 3, 5, 6, 22, 25, 9, 26, 12, 31], [9, 12, 7, 14, 4, 17, 0, 8, 19, 6, 5]),
  ([16, 3, 5, 6, 22, 25, 9, 10, 28, 31], [9, 12, 8, 14, 4, 17, 0, 7, 19, 6, 5]),
  ([16, 3, 5, 6, 22, 9, 25, 26, 12, 31], [9, 12, 7, 14, 4, 17, 0, 8, 19, 5, 6]),
  ([16, 3, 5, 6, 22, 9, 25, 10, 28, 31], [9, 12, 8, 14, 4, 17, 0, 7, 19, 5, 6]),
  ([0, 19, 21, 22, 6, 25, 9, 26, 12, 15], [9, 12, 8, 14, 4, 17, 0, 7, 18, 5, 6]),
  ([0, 19, 21, 22, 6, 25, 9, 10, 28, 15], [9, 12, 7, 14, 4, 17, 0, 8, 18, 5, 6])
]
set_option maxHeartbeats 1000000 in
theorem five408_ok : five408.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five416 : List (List Nat × List Nat) := [
  ([0, 19, 21, 22, 6, 9, 25, 26, 12, 15], [9, 12, 8, 14, 4, 17, 0, 7, 18, 6, 5]),
  ([0, 19, 21, 22, 6, 9, 25, 10, 28, 15], [9, 12, 7, 14, 4, 17, 0, 8, 18, 6, 5]),
  ([0, 19, 21, 22, 6, 9, 9, 26, 28, 15], [8, 13, 2, 16, 7, 15, 1, 9, 19, 4, 3]),
  ([0, 19, 21, 6, 22, 25, 9, 26, 12, 15], [9, 12, 8, 14, 3, 17, 0, 7, 18, 5, 6]),
  ([0, 19, 21, 6, 22, 25, 9, 10, 28, 15], [9, 12, 7, 14, 3, 17, 0, 8, 18, 5, 6]),
  ([0, 19, 21, 6, 22, 9, 25, 26, 12, 15], [9, 12, 8, 14, 3, 17, 0, 7, 18, 6, 5]),
  ([0, 19, 21, 6, 22, 9, 25, 10, 28, 15], [9, 12, 7, 14, 3, 17, 0, 8, 18, 6, 5]),
  ([0, 19, 21, 6, 22, 9, 9, 26, 28, 15], [8, 13, 2, 16, 7, 15, 1, 9, 19, 3, 4])
]
set_option maxHeartbeats 1000000 in
theorem five416_ok : five416.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five424 : List (List Nat × List Nat) := [
  ([0, 19, 21, 6, 6, 25, 9, 26, 28, 15], [7, 12, 1, 17, 2, 14, 8, 0, 19, 6, 5]),
  ([0, 19, 21, 6, 6, 9, 25, 26, 28, 15], [7, 12, 1, 17, 2, 14, 8, 0, 19, 5, 6]),
  ([0, 19, 21, 6, 6, 9, 9, 26, 28, 31], [5, 13, 6, 19, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 19, 5, 22, 22, 25, 25, 10, 12, 15], [4, 12, 3, 18, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 19, 5, 22, 22, 25, 9, 10, 28, 15], [9, 12, 7, 14, 2, 17, 0, 8, 18, 5, 6]),
  ([0, 19, 5, 22, 22, 9, 25, 10, 28, 15], [9, 12, 7, 14, 2, 17, 0, 8, 18, 6, 5]),
  ([0, 19, 5, 22, 6, 25, 25, 10, 28, 15], [2, 13, 0, 15, 7, 16, 9, 1, 18, 3, 4]),
  ([0, 19, 5, 22, 6, 25, 9, 26, 28, 15], [2, 13, 0, 15, 6, 16, 9, 1, 18, 3, 4])
]
set_option maxHeartbeats 1000000 in
theorem five424_ok : five424.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five432 : List (List Nat × List Nat) := [
  ([0, 19, 5, 22, 6, 25, 9, 10, 28, 31], [9, 13, 8, 16, 5, 15, 1, 2, 19, 4, 3]),
  ([0, 19, 5, 22, 6, 9, 25, 26, 28, 15], [2, 13, 0, 15, 5, 16, 9, 1, 18, 3, 4]),
  ([0, 19, 5, 22, 6, 9, 25, 10, 28, 31], [9, 13, 8, 16, 6, 15, 1, 2, 19, 4, 3]),
  ([0, 19, 5, 6, 22, 25, 25, 10, 28, 15], [2, 13, 0, 15, 7, 16, 9, 1, 18, 4, 3]),
  ([0, 19, 5, 6, 22, 25, 9, 26, 28, 15], [2, 13, 0, 15, 6, 16, 9, 1, 18, 4, 3]),
  ([0, 19, 5, 6, 22, 25, 9, 10, 28, 31], [9, 13, 8, 16, 5, 15, 1, 2, 19, 3, 4]),
  ([0, 19, 5, 6, 22, 9, 25, 26, 28, 15], [2, 13, 0, 15, 5, 16, 9, 1, 18, 4, 3]),
  ([0, 19, 5, 6, 22, 9, 25, 10, 28, 31], [9, 13, 8, 16, 6, 15, 1, 2, 19, 3, 4])
]
set_option maxHeartbeats 1000000 in
theorem five432_ok : five432.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five440 : List (List Nat × List Nat) := [
  ([0, 3, 21, 22, 22, 25, 25, 10, 12, 15], [5, 13, 6, 18, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 3, 21, 22, 22, 25, 9, 26, 12, 15], [9, 12, 8, 14, 1, 17, 0, 7, 18, 5, 6]),
  ([0, 3, 21, 22, 22, 9, 25, 26, 12, 15], [9, 12, 8, 14, 1, 17, 0, 7, 18, 6, 5]),
  ([0, 3, 21, 22, 6, 25, 25, 26, 12, 15], [1, 13, 0, 15, 8, 16, 9, 2, 18, 3, 4]),
  ([0, 3, 21, 22, 6, 25, 9, 26, 28, 15], [1, 13, 0, 15, 6, 16, 9, 2, 18, 3, 4]),
  ([0, 3, 21, 22, 6, 25, 9, 26, 12, 31], [1, 12, 0, 17, 4, 14, 8, 7, 18, 5, 6]),
  ([0, 3, 21, 22, 6, 9, 25, 26, 28, 15], [1, 13, 0, 15, 5, 16, 9, 2, 18, 3, 4]),
  ([0, 3, 21, 22, 6, 9, 25, 26, 12, 31], [1, 12, 0, 17, 4, 14, 8, 7, 18, 6, 5])
]
set_option maxHeartbeats 1000000 in
theorem five440_ok : five440.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks384 : Fin 8 → List (List Nat × List Nat) := ![five384, five392, five400, five408, five416, five424, five432, five440]
theorem fiveChunks384_valid (k : Fin 8) : (fiveChunks384 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five384_ok
  · exact five392_ok
  · exact five400_ok
  · exact five408_ok
  · exact five416_ok
  · exact five424_ok
  · exact five432_ok
  · exact five440_ok
def five448 : List (List Nat × List Nat) := [
  ([0, 3, 21, 6, 22, 25, 25, 26, 12, 15], [1, 13, 0, 15, 8, 16, 9, 2, 18, 4, 3]),
  ([0, 3, 21, 6, 22, 25, 9, 26, 28, 15], [1, 13, 0, 15, 6, 16, 9, 2, 18, 4, 3]),
  ([0, 3, 21, 6, 22, 25, 9, 26, 12, 31], [1, 12, 0, 17, 3, 14, 8, 7, 18, 5, 6]),
  ([0, 3, 21, 6, 22, 9, 25, 26, 28, 15], [1, 13, 0, 15, 5, 16, 9, 2, 18, 4, 3]),
  ([0, 3, 21, 6, 22, 9, 25, 26, 12, 31], [1, 12, 0, 17, 3, 14, 8, 7, 18, 6, 5]),
  ([0, 3, 5, 22, 22, 25, 25, 26, 12, 15], [4, 12, 3, 18, 1, 15, 0, 9, 16, 8, 2]),
  ([0, 3, 5, 22, 22, 25, 25, 10, 28, 15], [5, 13, 6, 18, 8, 14, 9, 0, 17, 1, 7]),
  ([0, 3, 5, 22, 22, 25, 25, 10, 12, 31], [4, 12, 3, 18, 1, 15, 0, 9, 16, 8, 2])
]
set_option maxHeartbeats 1000000 in
theorem five448_ok : five448.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five456 : List (List Nat × List Nat) := [
  ([16, 3, 22, 22, 22, 9, 9, 9, 12, 31], [8, 11, 7, 14, 12, 1, 17, 0, 18, 6, 5]),
  ([16, 3, 6, 6, 6, 25, 25, 25, 12, 31], [1, 10, 4, 15, 13, 8, 16, 9, 18, 3, 2]),
  ([0, 19, 22, 22, 22, 9, 9, 9, 28, 15], [1, 10, 4, 15, 13, 8, 16, 9, 19, 3, 2]),
  ([0, 19, 6, 6, 6, 25, 25, 25, 28, 15], [8, 11, 7, 14, 12, 1, 17, 0, 19, 6, 5]),
  ([16, 3, 22, 22, 22, 9, 9, 9, 29, 14], [0, 13, 4, 15, 16, 9, 10, 1, 19, 3, 2]),
  ([16, 3, 6, 6, 6, 25, 25, 25, 13, 30], [4, 10, 1, 15, 16, 9, 13, 0, 18, 3, 2]),
  ([0, 19, 22, 22, 22, 9, 9, 9, 29, 14], [4, 10, 1, 15, 16, 9, 13, 0, 19, 3, 2]),
  ([0, 19, 6, 6, 6, 25, 25, 25, 13, 30], [0, 13, 4, 15, 16, 9, 10, 1, 18, 3, 2])
]
set_option maxHeartbeats 1000000 in
theorem five456_ok : five456.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five464 : List (List Nat × List Nat) := [
  ([16, 3, 23, 23, 23, 8, 8, 8, 29, 14], [9, 12, 7, 14, 17, 0, 10, 8, 18, 6, 5]),
  ([16, 3, 23, 23, 23, 8, 8, 8, 13, 30], [8, 10, 7, 14, 17, 0, 12, 9, 18, 6, 5]),
  ([0, 19, 7, 7, 7, 24, 24, 24, 29, 14], [8, 10, 7, 14, 17, 0, 12, 9, 19, 6, 5]),
  ([0, 19, 7, 7, 7, 24, 24, 24, 13, 30], [9, 12, 7, 14, 17, 0, 10, 8, 19, 6, 5]),
  ([16, 4, 4, 4, 23, 9, 27, 27, 27, 14], [9, 12, 3, 16, 15, 0, 10, 4, 18, 2, 1]),
  ([16, 4, 4, 4, 7, 9, 27, 27, 27, 30], [4, 10, 3, 12, 15, 0, 16, 9, 18, 2, 1]),
  ([0, 20, 20, 20, 23, 25, 11, 11, 11, 14], [4, 10, 3, 12, 15, 0, 16, 9, 19, 2, 1]),
  ([0, 20, 20, 20, 7, 25, 11, 11, 11, 30], [9, 12, 3, 16, 15, 0, 10, 4, 19, 2, 1])
]
set_option maxHeartbeats 1000000 in
theorem five464_ok : five464.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five472 : List (List Nat × List Nat) := [
  ([16, 4, 4, 4, 23, 10, 27, 27, 27, 13], [9, 10, 3, 16, 15, 0, 12, 4, 18, 2, 1]),
  ([16, 4, 4, 4, 7, 10, 27, 27, 27, 29], [4, 10, 3, 12, 15, 0, 16, 9, 18, 2, 1]),
  ([0, 20, 20, 20, 23, 26, 11, 11, 11, 13], [4, 10, 3, 12, 15, 0, 16, 9, 19, 2, 1]),
  ([0, 20, 20, 20, 7, 26, 11, 11, 11, 29], [9, 10, 3, 16, 15, 0, 12, 4, 19, 2, 1]),
  ([16, 21, 21, 21, 6, 9, 10, 10, 10, 31], [8, 10, 5, 13, 14, 4, 17, 0, 18, 7, 6]),
  ([16, 5, 5, 5, 6, 9, 26, 26, 26, 31], [4, 11, 3, 12, 15, 5, 16, 9, 18, 2, 1]),
  ([0, 21, 21, 21, 22, 25, 10, 10, 10, 15], [4, 11, 3, 12, 15, 5, 16, 9, 19, 2, 1]),
  ([0, 5, 5, 5, 22, 25, 26, 26, 26, 15], [8, 10, 5, 13, 14, 4, 17, 0, 19, 7, 6])
]
set_option maxHeartbeats 1000000 in
theorem five472_ok : five472.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five480 : List (List Nat × List Nat) := [
  ([16, 21, 21, 21, 6, 10, 10, 10, 27, 13], [0, 11, 3, 15, 16, 9, 12, 4, 19, 2, 1]),
  ([16, 5, 5, 5, 6, 26, 26, 26, 11, 29], [4, 11, 3, 12, 16, 9, 15, 0, 18, 2, 1]),
  ([0, 21, 21, 21, 22, 10, 10, 10, 27, 13], [4, 11, 3, 12, 16, 9, 15, 0, 19, 2, 1]),
  ([0, 5, 5, 5, 22, 26, 26, 26, 11, 29], [0, 11, 3, 15, 16, 9, 12, 4, 18, 2, 1]),
  ([16, 21, 21, 21, 7, 9, 10, 10, 10, 30], [8, 10, 5, 13, 14, 9, 17, 0, 18, 7, 6]),
  ([16, 5, 5, 5, 23, 9, 26, 26, 26, 14], [0, 13, 8, 17, 14, 9, 10, 5, 19, 7, 6]),
  ([0, 21, 21, 21, 7, 25, 10, 10, 10, 30], [0, 13, 8, 17, 14, 9, 10, 5, 18, 7, 6]),
  ([0, 5, 5, 5, 23, 25, 26, 26, 26, 14], [8, 10, 5, 13, 14, 9, 17, 0, 19, 7, 6])
]
set_option maxHeartbeats 1000000 in
theorem five480_ok : five480.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five488 : List (List Nat × List Nat) := [
  ([16, 21, 21, 21, 7, 10, 10, 10, 27, 12], [0, 11, 3, 15, 12, 4, 16, 9, 19, 2, 1]),
  ([16, 5, 5, 5, 23, 26, 26, 26, 11, 12], [9, 11, 3, 16, 12, 4, 15, 0, 18, 2, 1]),
  ([0, 21, 21, 21, 7, 10, 10, 10, 27, 28], [9, 11, 3, 16, 12, 4, 15, 0, 19, 2, 1]),
  ([0, 5, 5, 5, 23, 26, 26, 26, 11, 28], [0, 11, 3, 15, 12, 4, 16, 9, 18, 2, 1]),
  ([16, 5, 22, 22, 22, 9, 9, 9, 10, 31], [8, 11, 7, 12, 14, 1, 17, 0, 18, 6, 5]),
  ([16, 5, 6, 6, 6, 25, 25, 25, 10, 31], [1, 10, 4, 13, 15, 8, 16, 9, 18, 3, 2]),
  ([0, 21, 22, 22, 22, 9, 9, 9, 26, 15], [1, 10, 4, 13, 15, 8, 16, 9, 19, 3, 2]),
  ([0, 21, 6, 6, 6, 25, 25, 25, 26, 15], [8, 11, 7, 12, 14, 1, 17, 0, 19, 6, 5])
]
set_option maxHeartbeats 1000000 in
theorem five488_ok : five488.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five496 : List (List Nat × List Nat) := [
  ([16, 5, 22, 22, 22, 9, 9, 9, 27, 14], [0, 13, 4, 15, 16, 9, 10, 1, 19, 3, 2]),
  ([16, 5, 6, 6, 6, 25, 25, 25, 11, 30], [4, 10, 1, 13, 16, 9, 15, 0, 18, 3, 2]),
  ([0, 21, 22, 22, 22, 9, 9, 9, 27, 14], [4, 10, 1, 13, 16, 9, 15, 0, 19, 3, 2]),
  ([0, 21, 6, 6, 6, 25, 25, 25, 11, 30], [0, 13, 4, 15, 16, 9, 10, 1, 18, 3, 2]),
  ([16, 5, 23, 23, 23, 8, 8, 8, 27, 14], [9, 12, 7, 14, 17, 0, 10, 8, 18, 6, 5]),
  ([16, 5, 23, 23, 23, 8, 8, 8, 11, 30], [8, 10, 7, 12, 17, 0, 14, 9, 18, 6, 5]),
  ([0, 21, 7, 7, 7, 24, 24, 24, 27, 14], [8, 10, 7, 12, 17, 0, 14, 9, 19, 6, 5]),
  ([0, 21, 7, 7, 7, 24, 24, 24, 11, 30], [9, 12, 7, 14, 17, 0, 10, 8, 19, 6, 5])
]
set_option maxHeartbeats 1000000 in
theorem five496_ok : five496.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def five504 : List (List Nat × List Nat) := [
  ([16, 22, 22, 22, 7, 9, 9, 9, 10, 29], [8, 11, 7, 12, 14, 9, 17, 0, 18, 6, 5]),
  ([16, 6, 6, 6, 23, 25, 25, 25, 10, 13], [0, 11, 7, 17, 14, 9, 12, 8, 19, 6, 5]),
  ([0, 22, 22, 22, 7, 9, 9, 9, 26, 29], [0, 11, 7, 17, 14, 9, 12, 8, 18, 6, 5]),
  ([0, 6, 6, 6, 23, 25, 25, 25, 26, 13], [8, 11, 7, 12, 14, 9, 17, 0, 19, 6, 5]),
  ([16, 22, 22, 22, 7, 9, 9, 9, 27, 12], [9, 11, 7, 14, 12, 8, 17, 0, 18, 6, 5]),
  ([16, 6, 6, 6, 23, 25, 25, 25, 11, 12], [0, 11, 7, 17, 12, 8, 14, 9, 19, 6, 5]),
  ([0, 22, 22, 22, 7, 9, 9, 9, 27, 28], [0, 11, 7, 17, 12, 8, 14, 9, 18, 6, 5]),
  ([0, 6, 6, 6, 23, 25, 25, 25, 11, 28], [9, 11, 7, 14, 12, 8, 17, 0, 19, 6, 5])
]
set_option maxHeartbeats 1000000 in
theorem five504_ok : five504.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks448 : Fin 8 → List (List Nat × List Nat) := ![five448, five456, five464, five472, five480, five488, five496, five504]
theorem fiveChunks448_valid (k : Fin 8) : (fiveChunks448 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five448_ok
  · exact five456_ok
  · exact five464_ok
  · exact five472_ok
  · exact five480_ok
  · exact five488_ok
  · exact five496_ok
  · exact five504_ok
def five512 : List (List Nat × List Nat) := [
  ([16, 6, 23, 23, 23, 8, 8, 8, 27, 13], [9, 10, 7, 14, 17, 0, 12, 8, 18, 6, 5]),
  ([16, 6, 23, 23, 23, 8, 8, 8, 11, 29], [8, 10, 7, 12, 17, 0, 14, 9, 18, 6, 5]),
  ([0, 22, 7, 7, 7, 24, 24, 24, 27, 13], [8, 10, 7, 12, 17, 0, 14, 9, 19, 6, 5]),
  ([0, 22, 7, 7, 7, 24, 24, 24, 11, 29], [9, 10, 7, 14, 17, 0, 12, 8, 19, 6, 5])
]
set_option maxHeartbeats 1000000 in
theorem five512_ok : five512.all (fun p=>validMap 5 p.1 p.2)=true := by decide
def fiveChunks512 : Fin 1 → List (List Nat × List Nat) := ![five512]
theorem fiveChunks512_valid (k : Fin 1) : (fiveChunks512 k).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases k
  · exact five512_ok
end DirectModel

namespace DirectModel
def fourChunk : Fin 38 → List (List Nat × List Nat) := ![four0, four8, four16, four24, four32, four40, four48, four56, four64, four72, four80, four88, four96, four104, four112, four120, four128, four136, four144, four152, four160, four168, four176, four184, four192, four200, four208, four216, four224, four232, four240, four248, four256, four264, four272, four280, four288, four296]
theorem fourChunk_ok (i : Fin 38) : (fourChunk i).all (fun p=>validMap 4 p.1 p.2)=true := by
  fin_cases i
  · exact four0_ok
  · exact four8_ok
  · exact four16_ok
  · exact four24_ok
  · exact four32_ok
  · exact four40_ok
  · exact four48_ok
  · exact four56_ok
  · exact four64_ok
  · exact four72_ok
  · exact four80_ok
  · exact four88_ok
  · exact four96_ok
  · exact four104_ok
  · exact four112_ok
  · exact four120_ok
  · exact four128_ok
  · exact four136_ok
  · exact four144_ok
  · exact four152_ok
  · exact four160_ok
  · exact four168_ok
  · exact four176_ok
  · exact four184_ok
  · exact four192_ok
  · exact four200_ok
  · exact four208_ok
  · exact four216_ok
  · exact four224_ok
  · exact four232_ok
  · exact four240_ok
  · exact four248_ok
  · exact four256_ok
  · exact four264_ok
  · exact four272_ok
  · exact four280_ok
  · exact four288_ok
  · exact four296_ok
def fourMatches (l : List Nat) (p : Fin 38 × Nat) : Bool :=
  match (fourChunk p.1)[p.2]? with
  | none => false
  | some c => decide (c.1=l)

theorem fourMatches_sound (l : List Nat) (p : Fin 38 × Nat)
    (h : fourMatches l p=true) : ∃ f,validMap 4 l f=true := by
  cases hc : (fourChunk p.1)[p.2]? with
  | none => simp [fourMatches,hc] at h
  | some c =>
    have he : c.1=l := by simpa [fourMatches,hc] using h
    exact ⟨c.2,he ▸ (List.all_eq_true.mp (fourChunk_ok p.1) c (List.mem_of_getElem? hc))⟩
def fiveChunk : Fin 65 → List (List Nat × List Nat) := ![five0, five8, five16, five24, five32, five40, five48, five56, five64, five72, five80, five88, five96, five104, five112, five120, five128, five136, five144, five152, five160, five168, five176, five184, five192, five200, five208, five216, five224, five232, five240, five248, five256, five264, five272, five280, five288, five296, five304, five312, five320, five328, five336, five344, five352, five360, five368, five376, five384, five392, five400, five408, five416, five424, five432, five440, five448, five456, five464, five472, five480, five488, five496, five504, five512]
theorem fiveChunk_ok (i : Fin 65) : (fiveChunk i).all (fun p=>validMap 5 p.1 p.2)=true := by
  fin_cases i
  · exact five0_ok
  · exact five8_ok
  · exact five16_ok
  · exact five24_ok
  · exact five32_ok
  · exact five40_ok
  · exact five48_ok
  · exact five56_ok
  · exact five64_ok
  · exact five72_ok
  · exact five80_ok
  · exact five88_ok
  · exact five96_ok
  · exact five104_ok
  · exact five112_ok
  · exact five120_ok
  · exact five128_ok
  · exact five136_ok
  · exact five144_ok
  · exact five152_ok
  · exact five160_ok
  · exact five168_ok
  · exact five176_ok
  · exact five184_ok
  · exact five192_ok
  · exact five200_ok
  · exact five208_ok
  · exact five216_ok
  · exact five224_ok
  · exact five232_ok
  · exact five240_ok
  · exact five248_ok
  · exact five256_ok
  · exact five264_ok
  · exact five272_ok
  · exact five280_ok
  · exact five288_ok
  · exact five296_ok
  · exact five304_ok
  · exact five312_ok
  · exact five320_ok
  · exact five328_ok
  · exact five336_ok
  · exact five344_ok
  · exact five352_ok
  · exact five360_ok
  · exact five368_ok
  · exact five376_ok
  · exact five384_ok
  · exact five392_ok
  · exact five400_ok
  · exact five408_ok
  · exact five416_ok
  · exact five424_ok
  · exact five432_ok
  · exact five440_ok
  · exact five448_ok
  · exact five456_ok
  · exact five464_ok
  · exact five472_ok
  · exact five480_ok
  · exact five488_ok
  · exact five496_ok
  · exact five504_ok
  · exact five512_ok
def fiveMatches (l : List Nat) (p : Fin 65 × Nat) : Bool :=
  match (fiveChunk p.1)[p.2]? with
  | none => false
  | some c => decide (c.1=l)

theorem fiveMatches_sound (l : List Nat) (p : Fin 65 × Nat)
    (h : fiveMatches l p=true) : ∃ f,validMap 5 l f=true := by
  cases hc : (fiveChunk p.1)[p.2]? with
  | none => simp [fiveMatches,hc] at h
  | some c =>
    have he : c.1=l := by simpa [fiveMatches,hc] using h
    exact ⟨c.2,he ▸ (List.all_eq_true.mp (fiveChunk_ok p.1) c (List.mem_of_getElem? hc))⟩
end DirectModel

namespace FourFinite
open DirectModel
def fallback : Fin 49 → List Nat := ![[0, 0, 0, 1, 6, 10, 13, 15, 15, 15], [0, 0, 0, 1, 6, 11, 12, 15, 15, 15], [0, 0, 0, 1, 7, 10, 12, 15, 15, 15], [0, 0, 0, 2, 5, 9, 14, 15, 15, 15], [0, 0, 0, 2, 5, 11, 12, 15, 15, 15], [0, 0, 0, 2, 7, 9, 12, 15, 15, 15], [0, 0, 0, 3, 4, 9, 14, 15, 15, 15], [0, 0, 0, 3, 4, 10, 13, 15, 15, 15], [0, 0, 0, 3, 5, 8, 14, 15, 15, 15], [0, 0, 0, 3, 5, 10, 12, 15, 15, 15], [0, 0, 0, 3, 6, 8, 13, 15, 15, 15], [0, 0, 0, 3, 6, 9, 12, 15, 15, 15], [0, 0, 0, 4, 7, 9, 10, 15, 15, 15], [0, 0, 0, 5, 6, 8, 11, 15, 15, 15], [0, 0, 0, 5, 6, 9, 10, 15, 15, 15], [0, 0, 3, 5, 6, 9, 10, 12, 15, 15], [0, 1, 1, 1, 6, 11, 13, 14, 14, 14], [0, 1, 1, 1, 7, 10, 13, 14, 14, 14], [0, 1, 1, 1, 7, 11, 12, 14, 14, 14], [0, 2, 2, 2, 5, 11, 13, 13, 13, 14], [0, 2, 2, 2, 7, 9, 13, 13, 13, 14], [0, 2, 2, 2, 7, 11, 12, 13, 13, 13], [0, 3, 3, 3, 5, 10, 12, 12, 12, 15], [0, 3, 3, 3, 5, 11, 12, 12, 12, 14], [0, 3, 3, 3, 6, 9, 12, 12, 12, 15], [0, 3, 3, 3, 6, 11, 12, 12, 12, 13], [0, 3, 3, 3, 7, 9, 12, 12, 12, 14], [0, 3, 3, 3, 7, 10, 12, 12, 12, 13], [0, 3, 3, 5, 6, 9, 10, 12, 12, 15], [0, 3, 4, 4, 4, 11, 11, 11, 13, 14], [0, 3, 5, 5, 5, 10, 10, 10, 12, 15], [0, 3, 5, 5, 5, 10, 10, 10, 13, 14], [0, 3, 5, 5, 6, 9, 10, 10, 12, 15], [0, 3, 5, 6, 6, 9, 9, 10, 12, 15], [0, 3, 6, 6, 6, 9, 9, 9, 12, 15], [0, 3, 6, 6, 6, 9, 9, 9, 13, 14], [0, 3, 7, 7, 7, 8, 8, 8, 13, 14], [0, 4, 4, 4, 7, 9, 11, 11, 11, 14], [0, 4, 4, 4, 7, 10, 11, 11, 11, 13], [0, 5, 5, 5, 6, 9, 10, 10, 10, 15], [0, 5, 5, 5, 6, 10, 10, 10, 11, 13], [0, 5, 5, 5, 7, 9, 10, 10, 10, 14], [0, 5, 5, 5, 7, 10, 10, 10, 11, 12], [0, 5, 6, 6, 6, 9, 9, 9, 10, 15], [0, 5, 6, 6, 6, 9, 9, 9, 11, 14], [0, 5, 7, 7, 7, 8, 8, 8, 11, 14], [0, 6, 6, 6, 7, 9, 9, 9, 10, 13], [0, 6, 6, 6, 7, 9, 9, 9, 11, 12], [0, 6, 7, 7, 7, 8, 8, 8, 11, 13]]
abbrev WideTag := Sum (Fin 38 × Nat) (Fin 49)
def wideMatches (l : List Nat) (tag : WideTag) : Bool :=
  match tag with
  | .inl p => fourMatches l p
  | .inr k => decide (fallback k=l)

theorem wideMatches_sound (l : List Nat) (tag : WideTag) (h : wideMatches l tag=true) :
    (∃ f,validMap 4 l f=true) ∨ (∃ k : Fin 49, fallback k=l) := by
  cases tag with
  | inl p => exact Or.inl (fourMatches_sound l p h)
  | inr k => exact Or.inr ⟨k,by simpa [wideMatches] using h⟩

theorem wideTags_sound (l : List Nat) (tags : List (List Nat × WideTag))
    (h : tags.all (fun p=>wideMatches p.1 p.2)=true) (hl : l∈tags.map Prod.fst) :
    (∃ f,validMap 4 l f=true) ∨ (∃ k : Fin 49, fallback k=l) := by
  obtain ⟨⟨u,tag⟩,hu,rfl⟩:=List.mem_map.mp hl
  exact wideMatches_sound u tag (List.all_eq_true.mp h (u,tag) hu)
def wideTags0_0 : List (List Nat × WideTag) := [
  ([0, 0, 0, 0, 7, 11, 13, 14, 15, 15], .inl (0,0)),
  ([0, 0, 0, 1, 6, 10, 13, 15, 15, 15], .inr 0),
  ([0, 0, 0, 1, 6, 11, 12, 15, 15, 15], .inr 1),
  ([0, 0, 0, 1, 7, 10, 12, 15, 15, 15], .inr 2),
  ([0, 0, 0, 2, 5, 9, 14, 15, 15, 15], .inr 3),
  ([0, 0, 0, 2, 5, 11, 12, 15, 15, 15], .inr 4),
  ([0, 0, 0, 2, 7, 9, 12, 15, 15, 15], .inr 5),
  ([0, 0, 0, 3, 4, 9, 14, 15, 15, 15], .inr 6),
  ([0, 0, 0, 3, 4, 10, 13, 15, 15, 15], .inr 7),
  ([0, 0, 0, 3, 5, 8, 14, 15, 15, 15], .inr 8),
  ([0, 0, 0, 3, 5, 10, 12, 15, 15, 15], .inr 9),
  ([0, 0, 0, 3, 6, 8, 13, 15, 15, 15], .inr 10),
  ([0, 0, 0, 3, 6, 9, 12, 15, 15, 15], .inr 11),
  ([0, 0, 0, 4, 7, 9, 10, 15, 15, 15], .inr 12),
  ([0, 0, 0, 5, 6, 8, 11, 15, 15, 15], .inr 13),
  ([0, 0, 0, 5, 6, 9, 10, 15, 15, 15], .inr 14)
]
theorem wideTags0_0_eq : wideTags0_0.map Prod.fst=legalWide0_0 := by decide
theorem wideTags0_0_ok : wideTags0_0.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags0_1 : List (List Nat × WideTag) := [
  ([0, 0, 1, 2, 4, 8, 15, 15, 15, 15], .inl (0,1)),
  ([0, 0, 1, 2, 4, 11, 13, 14, 15, 15], .inl (0,2)),
  ([0, 0, 1, 2, 7, 8, 13, 14, 15, 15], .inl (0,3)),
  ([0, 0, 1, 4, 7, 8, 11, 14, 15, 15], .inl (0,4)),
  ([0, 0, 1, 6, 7, 10, 11, 12, 13, 15], .inl (0,5)),
  ([0, 0, 1, 6, 7, 10, 11, 13, 13, 14], .inl (0,6)),
  ([0, 0, 1, 6, 7, 11, 11, 12, 13, 14], .inl (0,7)),
  ([0, 0, 1, 7, 7, 10, 11, 12, 13, 14], .inl (1,0))
]
theorem wideTags0_1_eq : wideTags0_1.map Prod.fst=legalWide0_1 := by decide
theorem wideTags0_1_ok : wideTags0_1.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags0_2 : List (List Nat × WideTag) := [
  ([0, 0, 2, 4, 7, 8, 11, 13, 15, 15], .inl (1,1)),
  ([0, 0, 2, 5, 7, 9, 11, 12, 14, 15], .inl (1,2)),
  ([0, 0, 2, 5, 7, 9, 11, 13, 14, 14], .inl (1,3)),
  ([0, 0, 2, 5, 7, 11, 11, 12, 13, 14], .inl (1,4)),
  ([0, 0, 2, 7, 7, 9, 11, 12, 13, 14], .inl (1,5))
]
theorem wideTags0_2_eq : wideTags0_2.map Prod.fst=legalWide0_2 := by decide
theorem wideTags0_2_ok : wideTags0_2.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags0_3 : List (List Nat × WideTag) := [
  ([0, 0, 3, 4, 7, 9, 10, 13, 14, 15], .inl (1,6)),
  ([0, 0, 3, 4, 7, 9, 11, 13, 14, 14], .inl (1,7)),
  ([0, 0, 3, 4, 7, 10, 11, 13, 13, 14], .inl (2,0)),
  ([0, 0, 3, 5, 6, 8, 11, 13, 14, 15], .inl (2,1)),
  ([0, 0, 3, 5, 6, 9, 10, 12, 15, 15], .inr 15),
  ([0, 0, 3, 5, 6, 9, 10, 13, 14, 15], .inl (2,2)),
  ([0, 0, 3, 5, 6, 9, 11, 12, 14, 15], .inl (2,3)),
  ([0, 0, 3, 5, 6, 9, 11, 13, 14, 14], .inl (2,4)),
  ([0, 0, 3, 5, 6, 10, 11, 12, 13, 15], .inl (2,5)),
  ([0, 0, 3, 5, 6, 10, 11, 13, 13, 14], .inl (2,6)),
  ([0, 0, 3, 5, 6, 11, 11, 12, 13, 14], .inl (2,7)),
  ([0, 0, 3, 5, 7, 8, 11, 13, 14, 14], .inl (3,0)),
  ([0, 0, 3, 5, 7, 9, 10, 12, 14, 15], .inl (3,1)),
  ([0, 0, 3, 5, 7, 9, 10, 13, 14, 14], .inl (3,2)),
  ([0, 0, 3, 5, 7, 9, 11, 12, 14, 14], .inl (3,3)),
  ([0, 0, 3, 5, 7, 10, 11, 12, 13, 14], .inl (3,4)),
  ([0, 0, 3, 6, 7, 8, 11, 13, 13, 14], .inl (3,5)),
  ([0, 0, 3, 6, 7, 9, 10, 12, 13, 15], .inl (3,6)),
  ([0, 0, 3, 6, 7, 9, 10, 13, 13, 14], .inl (3,7)),
  ([0, 0, 3, 6, 7, 9, 11, 12, 13, 14], .inl (4,0)),
  ([0, 0, 3, 6, 7, 10, 11, 12, 13, 13], .inl (4,1)),
  ([0, 0, 3, 7, 7, 9, 10, 12, 13, 14], .inl (4,2))
]
theorem wideTags0_3_eq : wideTags0_3.map Prod.fst=legalWide0_3 := by decide
theorem wideTags0_3_ok : wideTags0_3.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags0_4 : List (List Nat × WideTag) := [
  ([0, 0, 4, 7, 7, 9, 10, 11, 13, 14], .inl (4,3))
]
theorem wideTags0_4_eq : wideTags0_4.map Prod.fst=legalWide0_4 := by decide
theorem wideTags0_4_ok : wideTags0_4.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags0_5 : List (List Nat × WideTag) := [
  ([0, 0, 5, 6, 7, 8, 11, 11, 13, 14], .inl (4,4)),
  ([0, 0, 5, 6, 7, 9, 10, 11, 12, 15], .inl (4,5)),
  ([0, 0, 5, 6, 7, 9, 10, 11, 13, 14], .inl (4,6)),
  ([0, 0, 5, 6, 7, 9, 11, 11, 12, 14], .inl (4,7)),
  ([0, 0, 5, 6, 7, 10, 11, 11, 12, 13], .inl (5,0)),
  ([0, 0, 5, 7, 7, 9, 10, 11, 12, 14], .inl (5,1))
]
theorem wideTags0_5_eq : wideTags0_5.map Prod.fst=legalWide0_5 := by decide
theorem wideTags0_5_ok : wideTags0_5.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags0_6 : List (List Nat × WideTag) := [
  ([0, 0, 6, 7, 7, 9, 10, 11, 12, 13], .inl (5,2))
]
theorem wideTags0_6_eq : wideTags0_6.map Prod.fst=legalWide0_6 := by decide
theorem wideTags0_6_ok : wideTags0_6.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags0_7 : List (List Nat × WideTag) := [

]
theorem wideTags0_7_eq : wideTags0_7.map Prod.fst=legalWide0_7 := by decide
theorem wideTags0_7_ok : wideTags0_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags1_1 : List (List Nat × WideTag) := [
  ([0, 1, 1, 1, 6, 11, 13, 14, 14, 14], .inr 16),
  ([0, 1, 1, 1, 7, 10, 13, 14, 14, 14], .inr 17),
  ([0, 1, 1, 1, 7, 11, 12, 14, 14, 14], .inr 18),
  ([0, 1, 1, 3, 5, 9, 14, 14, 14, 14], .inl (5,3)),
  ([0, 1, 1, 3, 5, 10, 12, 14, 14, 15], .inl (5,4)),
  ([0, 1, 1, 3, 6, 9, 12, 14, 14, 15], .inl (5,5)),
  ([0, 1, 1, 5, 6, 9, 10, 14, 14, 15], .inl (5,6)),
  ([0, 1, 1, 6, 6, 10, 11, 12, 13, 15], .inl (5,7)),
  ([0, 1, 1, 6, 7, 10, 10, 12, 13, 15], .inl (6,0)),
  ([0, 1, 1, 6, 7, 10, 11, 12, 12, 15], .inl (6,1)),
  ([0, 1, 1, 6, 7, 10, 11, 12, 13, 14], .inl (6,2))
]
theorem wideTags1_1_eq : wideTags1_1.map Prod.fst=legalWide1_1 := by decide
theorem wideTags1_1_ok : wideTags1_1.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags1_2 : List (List Nat × WideTag) := [
  ([0, 1, 2, 4, 7, 8, 11, 13, 14, 15], .inl (6,3)),
  ([0, 1, 2, 4, 7, 9, 10, 12, 15, 15], .inl (6,4)),
  ([0, 1, 2, 4, 7, 9, 10, 13, 14, 15], .inl (6,5)),
  ([0, 1, 2, 4, 7, 9, 11, 12, 14, 15], .inl (6,6)),
  ([0, 1, 2, 4, 7, 9, 11, 13, 14, 14], .inl (6,7)),
  ([0, 1, 2, 4, 7, 10, 11, 12, 13, 15], .inl (7,0)),
  ([0, 1, 2, 4, 7, 10, 11, 13, 13, 14], .inl (7,1)),
  ([0, 1, 2, 4, 7, 11, 11, 12, 13, 14], .inl (7,2)),
  ([0, 1, 2, 5, 6, 8, 11, 12, 15, 15], .inl (7,3)),
  ([0, 1, 2, 5, 6, 8, 11, 13, 14, 15], .inl (7,4)),
  ([0, 1, 2, 5, 6, 9, 10, 12, 15, 15], .inl (7,5)),
  ([0, 1, 2, 5, 6, 9, 11, 12, 14, 15], .inl (7,6)),
  ([0, 1, 2, 5, 6, 10, 11, 12, 13, 15], .inl (7,7)),
  ([0, 1, 2, 5, 6, 11, 11, 12, 12, 15], .inl (8,0)),
  ([0, 1, 2, 5, 6, 11, 11, 12, 13, 14], .inl (8,1)),
  ([0, 1, 2, 5, 7, 8, 11, 12, 14, 15], .inl (8,2)),
  ([0, 1, 2, 5, 7, 8, 11, 13, 14, 14], .inl (8,3)),
  ([0, 1, 2, 5, 7, 9, 10, 12, 14, 15], .inl (8,4)),
  ([0, 1, 2, 5, 7, 9, 11, 12, 14, 14], .inl (8,5)),
  ([0, 1, 2, 5, 7, 10, 11, 12, 12, 15], .inl (8,6)),
  ([0, 1, 2, 5, 7, 10, 11, 12, 13, 14], .inl (8,7)),
  ([0, 1, 2, 5, 7, 11, 11, 12, 12, 14], .inl (9,0)),
  ([0, 1, 2, 6, 7, 8, 11, 12, 13, 15], .inl (9,1)),
  ([0, 1, 2, 6, 7, 8, 11, 13, 13, 14], .inl (9,2)),
  ([0, 1, 2, 6, 7, 9, 10, 12, 13, 15], .inl (9,3)),
  ([0, 1, 2, 6, 7, 9, 11, 12, 12, 15], .inl (9,4)),
  ([0, 1, 2, 6, 7, 9, 11, 12, 13, 14], .inl (9,5)),
  ([0, 1, 2, 6, 7, 10, 11, 12, 13, 13], .inl (9,6)),
  ([0, 1, 2, 6, 7, 11, 11, 12, 12, 13], .inl (9,7)),
  ([0, 1, 2, 7, 7, 8, 11, 12, 13, 14], .inl (10,0)),
  ([0, 1, 2, 7, 7, 9, 10, 12, 12, 15], .inl (10,1)),
  ([0, 1, 2, 7, 7, 9, 10, 12, 13, 14], .inl (10,2)),
  ([0, 1, 2, 7, 7, 9, 11, 12, 12, 14], .inl (10,3)),
  ([0, 1, 2, 7, 7, 10, 11, 12, 12, 13], .inl (10,4))
]
theorem wideTags1_2_eq : wideTags1_2.map Prod.fst=legalWide1_2 := by decide
theorem wideTags1_2_ok : wideTags1_2.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags1_3 : List (List Nat × WideTag) := [
  ([0, 1, 3, 4, 6, 8, 10, 13, 15, 15], .inl (10,5)),
  ([0, 1, 3, 4, 6, 8, 11, 13, 14, 15], .inl (10,6)),
  ([0, 1, 3, 4, 6, 9, 10, 12, 15, 15], .inl (10,7)),
  ([0, 1, 3, 4, 6, 9, 10, 13, 14, 15], .inl (11,0)),
  ([0, 1, 3, 4, 6, 10, 10, 13, 13, 15], .inl (11,1)),
  ([0, 1, 3, 4, 6, 10, 11, 12, 13, 15], .inl (11,2)),
  ([0, 1, 3, 4, 6, 10, 11, 13, 13, 14], .inl (11,3)),
  ([0, 1, 3, 4, 7, 8, 10, 13, 14, 15], .inl (11,4)),
  ([0, 1, 3, 4, 7, 8, 11, 13, 14, 14], .inl (11,5)),
  ([0, 1, 3, 4, 7, 9, 10, 12, 14, 15], .inl (11,6)),
  ([0, 1, 3, 4, 7, 9, 10, 13, 14, 14], .inl (11,7)),
  ([0, 1, 3, 4, 7, 10, 10, 12, 13, 15], .inl (12,0)),
  ([0, 1, 3, 4, 7, 10, 10, 13, 13, 14], .inl (12,1)),
  ([0, 1, 3, 4, 7, 10, 11, 12, 13, 14], .inl (12,2)),
  ([0, 1, 3, 5, 6, 8, 10, 12, 15, 15], .inl (12,3)),
  ([0, 1, 3, 5, 6, 8, 10, 13, 14, 15], .inl (12,4)),
  ([0, 1, 3, 5, 6, 8, 11, 12, 14, 15], .inl (12,5)),
  ([0, 1, 3, 5, 6, 8, 11, 13, 14, 14], .inl (12,6)),
  ([0, 1, 3, 5, 6, 9, 10, 12, 14, 15], .inl (12,7)),
  ([0, 1, 3, 5, 6, 10, 10, 12, 13, 15], .inl (13,0)),
  ([0, 1, 3, 5, 6, 10, 11, 12, 12, 15], .inl (13,1)),
  ([0, 1, 3, 5, 6, 10, 11, 12, 13, 14], .inl (13,2)),
  ([0, 1, 3, 6, 6, 8, 10, 13, 13, 15], .inl (13,3)),
  ([0, 1, 3, 6, 6, 8, 11, 12, 13, 15], .inl (13,4)),
  ([0, 1, 3, 6, 6, 8, 11, 13, 13, 14], .inl (13,5)),
  ([0, 1, 3, 6, 6, 9, 10, 12, 13, 15], .inl (13,6)),
  ([0, 1, 3, 6, 6, 10, 11, 12, 13, 13], .inl (13,7)),
  ([0, 1, 3, 6, 7, 8, 10, 12, 13, 15], .inl (14,0)),
  ([0, 1, 3, 6, 7, 8, 10, 13, 13, 14], .inl (14,1)),
  ([0, 1, 3, 6, 7, 8, 11, 12, 13, 14], .inl (14,2)),
  ([0, 1, 3, 6, 7, 9, 10, 12, 12, 15], .inl (14,3)),
  ([0, 1, 3, 6, 7, 9, 10, 12, 13, 14], .inl (14,4)),
  ([0, 1, 3, 6, 7, 10, 10, 12, 13, 13], .inl (14,5)),
  ([0, 1, 3, 6, 7, 10, 11, 12, 12, 13], .inl (14,6))
]
theorem wideTags1_3_eq : wideTags1_3.map Prod.fst=legalWide1_3 := by decide
theorem wideTags1_3_ok : wideTags1_3.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags1_4 : List (List Nat × WideTag) := [
  ([0, 1, 4, 6, 7, 8, 10, 11, 13, 15], .inl (14,7)),
  ([0, 1, 4, 6, 7, 8, 11, 11, 13, 14], .inl (15,0)),
  ([0, 1, 4, 6, 7, 9, 10, 10, 13, 15], .inl (15,1)),
  ([0, 1, 4, 6, 7, 9, 10, 11, 12, 15], .inl (15,2)),
  ([0, 1, 4, 6, 7, 9, 10, 11, 13, 14], .inl (15,3)),
  ([0, 1, 4, 6, 7, 10, 10, 11, 13, 13], .inl (15,4)),
  ([0, 1, 4, 6, 7, 10, 11, 11, 12, 13], .inl (15,5)),
  ([0, 1, 4, 7, 7, 8, 10, 11, 13, 14], .inl (15,6)),
  ([0, 1, 4, 7, 7, 9, 10, 10, 12, 15], .inl (15,7)),
  ([0, 1, 4, 7, 7, 9, 10, 10, 13, 14], .inl (16,0)),
  ([0, 1, 4, 7, 7, 9, 10, 11, 12, 14], .inl (16,1)),
  ([0, 1, 4, 7, 7, 10, 10, 11, 12, 13], .inl (16,2))
]
theorem wideTags1_4_eq : wideTags1_4.map Prod.fst=legalWide1_4 := by decide
theorem wideTags1_4_ok : wideTags1_4.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags1_5 : List (List Nat × WideTag) := [
  ([0, 1, 5, 6, 6, 8, 10, 11, 13, 15], .inl (16,3)),
  ([0, 1, 5, 6, 6, 8, 11, 11, 12, 15], .inl (16,4)),
  ([0, 1, 5, 6, 6, 8, 11, 11, 13, 14], .inl (16,5)),
  ([0, 1, 5, 6, 6, 9, 10, 11, 12, 15], .inl (16,6)),
  ([0, 1, 5, 6, 6, 10, 11, 11, 12, 13], .inl (16,7)),
  ([0, 1, 5, 6, 7, 8, 10, 11, 12, 15], .inl (17,0)),
  ([0, 1, 5, 6, 7, 8, 10, 11, 13, 14], .inl (17,1)),
  ([0, 1, 5, 6, 7, 8, 11, 11, 12, 14], .inl (17,2)),
  ([0, 1, 5, 6, 7, 9, 10, 10, 12, 15], .inl (17,3)),
  ([0, 1, 5, 6, 7, 9, 10, 11, 12, 14], .inl (17,4)),
  ([0, 1, 5, 6, 7, 10, 10, 11, 12, 13], .inl (17,5)),
  ([0, 1, 5, 6, 7, 10, 11, 11, 12, 12], .inl (17,6))
]
theorem wideTags1_5_eq : wideTags1_5.map Prod.fst=legalWide1_5 := by decide
theorem wideTags1_5_ok : wideTags1_5.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags1_6 : List (List Nat × WideTag) := [
  ([0, 1, 6, 6, 7, 8, 10, 11, 13, 13], .inl (17,7)),
  ([0, 1, 6, 6, 7, 8, 11, 11, 12, 13], .inl (18,0)),
  ([0, 1, 6, 6, 7, 9, 10, 11, 12, 13], .inl (18,1)),
  ([0, 1, 6, 7, 7, 8, 10, 11, 12, 13], .inl (18,2)),
  ([0, 1, 6, 7, 7, 9, 10, 10, 12, 13], .inl (18,3)),
  ([0, 1, 6, 7, 7, 9, 10, 11, 12, 12], .inl (18,4))
]
theorem wideTags1_6_eq : wideTags1_6.map Prod.fst=legalWide1_6 := by decide
theorem wideTags1_6_ok : wideTags1_6.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags1_7 : List (List Nat × WideTag) := [

]
theorem wideTags1_7_eq : wideTags1_7.map Prod.fst=legalWide1_7 := by decide
theorem wideTags1_7_ok : wideTags1_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags2_2 : List (List Nat × WideTag) := [
  ([0, 2, 2, 2, 5, 11, 13, 13, 13, 14], .inr 19),
  ([0, 2, 2, 2, 7, 9, 13, 13, 13, 14], .inr 20),
  ([0, 2, 2, 2, 7, 11, 12, 13, 13, 13], .inr 21),
  ([0, 2, 2, 3, 5, 10, 12, 13, 13, 15], .inl (18,5)),
  ([0, 2, 2, 3, 6, 9, 12, 13, 13, 15], .inl (18,6)),
  ([0, 2, 2, 3, 6, 10, 13, 13, 13, 13], .inl (18,7)),
  ([0, 2, 2, 5, 5, 9, 11, 12, 14, 15], .inl (19,0)),
  ([0, 2, 2, 5, 6, 9, 10, 13, 13, 15], .inl (19,1)),
  ([0, 2, 2, 5, 7, 9, 9, 12, 14, 15], .inl (19,2)),
  ([0, 2, 2, 5, 7, 9, 11, 12, 12, 15], .inl (19,3)),
  ([0, 2, 2, 5, 7, 9, 11, 12, 13, 14], .inl (19,4))
]
theorem wideTags2_2_eq : wideTags2_2.map Prod.fst=legalWide2_2 := by decide
theorem wideTags2_2_ok : wideTags2_2.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags2_3 : List (List Nat × WideTag) := [
  ([0, 2, 3, 4, 5, 8, 9, 14, 15, 15], .inl (19,5)),
  ([0, 2, 3, 4, 5, 8, 11, 13, 14, 15], .inl (19,6)),
  ([0, 2, 3, 4, 5, 9, 9, 14, 14, 15], .inl (19,7)),
  ([0, 2, 3, 4, 5, 9, 10, 12, 15, 15], .inl (20,0)),
  ([0, 2, 3, 4, 5, 9, 10, 13, 14, 15], .inl (20,1)),
  ([0, 2, 3, 4, 5, 9, 11, 12, 14, 15], .inl (20,2)),
  ([0, 2, 3, 4, 5, 9, 11, 13, 14, 14], .inl (20,3)),
  ([0, 2, 3, 4, 7, 8, 9, 13, 14, 15], .inl (20,4)),
  ([0, 2, 3, 4, 7, 8, 11, 13, 13, 14], .inl (20,5)),
  ([0, 2, 3, 4, 7, 9, 9, 12, 14, 15], .inl (20,6)),
  ([0, 2, 3, 4, 7, 9, 9, 13, 14, 14], .inl (20,7)),
  ([0, 2, 3, 4, 7, 9, 10, 12, 13, 15], .inl (21,0)),
  ([0, 2, 3, 4, 7, 9, 10, 13, 13, 14], .inl (21,1)),
  ([0, 2, 3, 4, 7, 9, 11, 12, 13, 14], .inl (21,2)),
  ([0, 2, 3, 5, 5, 8, 9, 14, 14, 15], .inl (21,3)),
  ([0, 2, 3, 5, 5, 8, 11, 12, 14, 15], .inl (21,4)),
  ([0, 2, 3, 5, 5, 8, 11, 13, 14, 14], .inl (21,5)),
  ([0, 2, 3, 5, 5, 9, 10, 12, 14, 15], .inl (21,6)),
  ([0, 2, 3, 5, 5, 9, 11, 12, 14, 14], .inl (21,7)),
  ([0, 2, 3, 5, 6, 8, 9, 12, 15, 15], .inl (22,0)),
  ([0, 2, 3, 5, 6, 8, 9, 13, 14, 15], .inl (22,1)),
  ([0, 2, 3, 5, 6, 8, 11, 12, 13, 15], .inl (22,2)),
  ([0, 2, 3, 5, 6, 8, 11, 13, 13, 14], .inl (22,3)),
  ([0, 2, 3, 5, 6, 9, 9, 12, 14, 15], .inl (22,4)),
  ([0, 2, 3, 5, 6, 9, 10, 12, 13, 15], .inl (22,5)),
  ([0, 2, 3, 5, 6, 9, 11, 12, 12, 15], .inl (22,6)),
  ([0, 2, 3, 5, 6, 9, 11, 12, 13, 14], .inl (22,7)),
  ([0, 2, 3, 5, 7, 8, 9, 12, 14, 15], .inl (23,0)),
  ([0, 2, 3, 5, 7, 8, 9, 13, 14, 14], .inl (23,1)),
  ([0, 2, 3, 5, 7, 8, 11, 12, 13, 14], .inl (23,2)),
  ([0, 2, 3, 5, 7, 9, 9, 12, 14, 14], .inl (23,3)),
  ([0, 2, 3, 5, 7, 9, 10, 12, 12, 15], .inl (23,4)),
  ([0, 2, 3, 5, 7, 9, 10, 12, 13, 14], .inl (23,5)),
  ([0, 2, 3, 5, 7, 9, 11, 12, 12, 14], .inl (23,6))
]
theorem wideTags2_3_eq : wideTags2_3.map Prod.fst=legalWide2_3 := by decide
theorem wideTags2_3_ok : wideTags2_3.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags2_4 : List (List Nat × WideTag) := [
  ([0, 2, 4, 5, 7, 8, 9, 11, 14, 15], .inl (23,7)),
  ([0, 2, 4, 5, 7, 8, 11, 11, 13, 14], .inl (24,0)),
  ([0, 2, 4, 5, 7, 9, 9, 10, 14, 15], .inl (24,1)),
  ([0, 2, 4, 5, 7, 9, 9, 11, 14, 14], .inl (24,2)),
  ([0, 2, 4, 5, 7, 9, 10, 11, 12, 15], .inl (24,3)),
  ([0, 2, 4, 5, 7, 9, 10, 11, 13, 14], .inl (24,4)),
  ([0, 2, 4, 5, 7, 9, 11, 11, 12, 14], .inl (24,5)),
  ([0, 2, 4, 7, 7, 8, 9, 11, 13, 14], .inl (24,6)),
  ([0, 2, 4, 7, 7, 9, 9, 10, 12, 15], .inl (24,7)),
  ([0, 2, 4, 7, 7, 9, 9, 10, 13, 14], .inl (25,0)),
  ([0, 2, 4, 7, 7, 9, 9, 11, 12, 14], .inl (25,1)),
  ([0, 2, 4, 7, 7, 9, 10, 11, 12, 13], .inl (25,2))
]
theorem wideTags2_4_eq : wideTags2_4.map Prod.fst=legalWide2_4 := by decide
theorem wideTags2_4_ok : wideTags2_4.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags2_5 : List (List Nat × WideTag) := [
  ([0, 2, 5, 5, 6, 8, 9, 11, 14, 15], .inl (25,3)),
  ([0, 2, 5, 5, 6, 8, 11, 11, 12, 15], .inl (25,4)),
  ([0, 2, 5, 5, 6, 8, 11, 11, 13, 14], .inl (25,5)),
  ([0, 2, 5, 5, 6, 9, 10, 11, 12, 15], .inl (25,6)),
  ([0, 2, 5, 5, 6, 9, 11, 11, 12, 14], .inl (25,7)),
  ([0, 2, 5, 5, 7, 8, 9, 11, 14, 14], .inl (26,0)),
  ([0, 2, 5, 5, 7, 8, 11, 11, 12, 14], .inl (26,1)),
  ([0, 2, 5, 5, 7, 9, 10, 11, 12, 14], .inl (26,2)),
  ([0, 2, 5, 6, 7, 8, 9, 11, 12, 15], .inl (26,3)),
  ([0, 2, 5, 6, 7, 8, 9, 11, 13, 14], .inl (26,4)),
  ([0, 2, 5, 6, 7, 8, 11, 11, 12, 13], .inl (26,5)),
  ([0, 2, 5, 6, 7, 9, 9, 10, 12, 15], .inl (26,6)),
  ([0, 2, 5, 6, 7, 9, 9, 11, 12, 14], .inl (26,7)),
  ([0, 2, 5, 6, 7, 9, 10, 11, 12, 13], .inl (27,0)),
  ([0, 2, 5, 6, 7, 9, 11, 11, 12, 12], .inl (27,1)),
  ([0, 2, 5, 7, 7, 8, 9, 11, 12, 14], .inl (27,2)),
  ([0, 2, 5, 7, 7, 9, 9, 10, 12, 14], .inl (27,3)),
  ([0, 2, 5, 7, 7, 9, 10, 11, 12, 12], .inl (27,4))
]
theorem wideTags2_5_eq : wideTags2_5.map Prod.fst=legalWide2_5 := by decide
theorem wideTags2_5_ok : wideTags2_5.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags2_6 : List (List Nat × WideTag) := [

]
theorem wideTags2_6_eq : wideTags2_6.map Prod.fst=legalWide2_6 := by decide
theorem wideTags2_6_ok : wideTags2_6.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags2_7 : List (List Nat × WideTag) := [

]
theorem wideTags2_7_eq : wideTags2_7.map Prod.fst=legalWide2_7 := by decide
theorem wideTags2_7_ok : wideTags2_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags3_3 : List (List Nat × WideTag) := [
  ([0, 3, 3, 3, 5, 10, 12, 12, 12, 15], .inr 22),
  ([0, 3, 3, 3, 5, 11, 12, 12, 12, 14], .inr 23),
  ([0, 3, 3, 3, 6, 9, 12, 12, 12, 15], .inr 24),
  ([0, 3, 3, 3, 6, 11, 12, 12, 12, 13], .inr 25),
  ([0, 3, 3, 3, 7, 9, 12, 12, 12, 14], .inr 26),
  ([0, 3, 3, 3, 7, 10, 12, 12, 12, 13], .inr 27),
  ([0, 3, 3, 4, 4, 9, 10, 13, 14, 15], .inl (27,5)),
  ([0, 3, 3, 4, 5, 8, 9, 14, 14, 15], .inl (27,6)),
  ([0, 3, 3, 4, 5, 8, 10, 13, 14, 15], .inl (27,7)),
  ([0, 3, 3, 4, 5, 8, 11, 13, 14, 14], .inl (28,0)),
  ([0, 3, 3, 4, 5, 9, 10, 12, 14, 15], .inl (28,1)),
  ([0, 3, 3, 4, 5, 9, 10, 13, 14, 14], .inl (28,2)),
  ([0, 3, 3, 4, 6, 8, 9, 13, 14, 15], .inl (28,3)),
  ([0, 3, 3, 4, 6, 8, 10, 13, 13, 15], .inl (28,4)),
  ([0, 3, 3, 4, 6, 8, 11, 13, 13, 14], .inl (28,5)),
  ([0, 3, 3, 4, 6, 9, 10, 12, 13, 15], .inl (28,6)),
  ([0, 3, 3, 4, 6, 9, 10, 13, 13, 14], .inl (28,7)),
  ([0, 3, 3, 4, 7, 8, 9, 13, 14, 14], .inl (29,0)),
  ([0, 3, 3, 4, 7, 8, 10, 13, 13, 14], .inl (29,1)),
  ([0, 3, 3, 4, 7, 9, 10, 12, 13, 14], .inl (29,2)),
  ([0, 3, 3, 5, 6, 8, 8, 13, 14, 15], .inl (29,3)),
  ([0, 3, 3, 5, 6, 8, 9, 12, 14, 15], .inl (29,4)),
  ([0, 3, 3, 5, 6, 8, 9, 13, 14, 14], .inl (29,5)),
  ([0, 3, 3, 5, 6, 8, 10, 12, 13, 15], .inl (29,6)),
  ([0, 3, 3, 5, 6, 8, 10, 13, 13, 14], .inl (29,7)),
  ([0, 3, 3, 5, 6, 8, 11, 12, 13, 14], .inl (30,0)),
  ([0, 3, 3, 5, 6, 9, 10, 12, 12, 15], .inr 28),
  ([0, 3, 3, 5, 6, 9, 10, 12, 13, 14], .inl (30,1))
]
theorem wideTags3_3_eq : wideTags3_3.map Prod.fst=legalWide3_3 := by decide
theorem wideTags3_3_ok : wideTags3_3.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags3_4 : List (List Nat × WideTag) := [
  ([0, 3, 4, 4, 4, 11, 11, 11, 13, 14], .inr 29),
  ([0, 3, 4, 4, 5, 10, 11, 11, 12, 15], .inl (30,2)),
  ([0, 3, 4, 4, 6, 9, 11, 11, 12, 15], .inl (30,3)),
  ([0, 3, 4, 4, 7, 9, 9, 10, 14, 15], .inl (30,4)),
  ([0, 3, 4, 4, 7, 9, 10, 10, 13, 15], .inl (30,5)),
  ([0, 3, 4, 4, 7, 9, 10, 11, 13, 14], .inl (30,6)),
  ([0, 3, 4, 5, 6, 8, 9, 10, 15, 15], .inl (30,7)),
  ([0, 3, 4, 5, 6, 8, 9, 11, 14, 15], .inl (31,0)),
  ([0, 3, 4, 5, 6, 8, 10, 11, 13, 15], .inl (31,1)),
  ([0, 3, 4, 5, 6, 8, 11, 11, 13, 14], .inl (31,2)),
  ([0, 3, 4, 5, 6, 9, 9, 10, 14, 15], .inl (31,3)),
  ([0, 3, 4, 5, 6, 9, 10, 10, 13, 15], .inl (31,4)),
  ([0, 3, 4, 5, 6, 9, 10, 11, 12, 15], .inl (31,5)),
  ([0, 3, 4, 5, 6, 9, 10, 11, 13, 14], .inl (31,6)),
  ([0, 3, 4, 5, 7, 8, 9, 10, 14, 15], .inl (31,7)),
  ([0, 3, 4, 5, 7, 8, 9, 11, 14, 14], .inl (32,0)),
  ([0, 3, 4, 5, 7, 8, 10, 11, 13, 14], .inl (32,1)),
  ([0, 3, 4, 5, 7, 9, 9, 10, 14, 14], .inl (32,2)),
  ([0, 3, 4, 5, 7, 9, 10, 10, 12, 15], .inl (32,3)),
  ([0, 3, 4, 5, 7, 9, 10, 10, 13, 14], .inl (32,4)),
  ([0, 3, 4, 5, 7, 9, 10, 11, 12, 14], .inl (32,5)),
  ([0, 3, 4, 6, 7, 8, 9, 10, 13, 15], .inl (32,6)),
  ([0, 3, 4, 6, 7, 8, 9, 11, 13, 14], .inl (32,7)),
  ([0, 3, 4, 6, 7, 8, 10, 11, 13, 13], .inl (33,0)),
  ([0, 3, 4, 6, 7, 9, 9, 10, 12, 15], .inl (33,1)),
  ([0, 3, 4, 6, 7, 9, 9, 10, 13, 14], .inl (33,2)),
  ([0, 3, 4, 6, 7, 9, 10, 10, 13, 13], .inl (33,3)),
  ([0, 3, 4, 6, 7, 9, 10, 11, 12, 13], .inl (33,4)),
  ([0, 3, 4, 7, 7, 8, 9, 10, 13, 14], .inl (33,5)),
  ([0, 3, 4, 7, 7, 9, 9, 10, 12, 14], .inl (33,6)),
  ([0, 3, 4, 7, 7, 9, 10, 10, 12, 13], .inl (33,7))
]
theorem wideTags3_4_eq : wideTags3_4.map Prod.fst=legalWide3_4 := by decide
theorem wideTags3_4_ok : wideTags3_4.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags3_5 : List (List Nat × WideTag) := [
  ([0, 3, 5, 5, 5, 10, 10, 10, 12, 15], .inr 30),
  ([0, 3, 5, 5, 5, 10, 10, 10, 13, 14], .inr 31),
  ([0, 3, 5, 5, 6, 8, 8, 11, 14, 15], .inl (34,0)),
  ([0, 3, 5, 5, 6, 8, 9, 10, 14, 15], .inl (34,1)),
  ([0, 3, 5, 5, 6, 8, 9, 11, 14, 14], .inl (34,2)),
  ([0, 3, 5, 5, 6, 8, 10, 11, 12, 15], .inl (34,3)),
  ([0, 3, 5, 5, 6, 8, 10, 11, 13, 14], .inl (34,4)),
  ([0, 3, 5, 5, 6, 8, 11, 11, 12, 14], .inl (34,5)),
  ([0, 3, 5, 5, 6, 9, 10, 10, 12, 15], .inr 32),
  ([0, 3, 5, 5, 6, 9, 10, 11, 12, 14], .inl (34,6)),
  ([0, 3, 5, 6, 6, 8, 8, 11, 13, 15], .inl (34,7)),
  ([0, 3, 5, 6, 6, 8, 9, 10, 13, 15], .inl (35,0)),
  ([0, 3, 5, 6, 6, 8, 9, 11, 12, 15], .inl (35,1)),
  ([0, 3, 5, 6, 6, 8, 9, 11, 13, 14], .inl (35,2)),
  ([0, 3, 5, 6, 6, 8, 10, 11, 13, 13], .inl (35,3)),
  ([0, 3, 5, 6, 6, 8, 11, 11, 12, 13], .inl (35,4)),
  ([0, 3, 5, 6, 6, 9, 9, 10, 12, 15], .inr 33),
  ([0, 3, 5, 6, 6, 9, 10, 11, 12, 13], .inl (35,5)),
  ([0, 3, 5, 6, 7, 8, 8, 11, 13, 14], .inl (35,6)),
  ([0, 3, 5, 6, 7, 8, 9, 10, 12, 15], .inl (35,7)),
  ([0, 3, 5, 6, 7, 8, 9, 10, 13, 14], .inl (36,0)),
  ([0, 3, 5, 6, 7, 8, 9, 11, 12, 14], .inl (36,1)),
  ([0, 3, 5, 6, 7, 8, 10, 11, 12, 13], .inl (36,2)),
  ([0, 3, 5, 6, 7, 9, 9, 10, 12, 14], .inl (36,3)),
  ([0, 3, 5, 6, 7, 9, 10, 10, 12, 13], .inl (36,4)),
  ([0, 3, 5, 6, 7, 9, 10, 11, 12, 12], .inl (36,5)),
  ([0, 3, 5, 7, 7, 8, 8, 10, 12, 15], .inl (36,6))
]
theorem wideTags3_5_eq : wideTags3_5.map Prod.fst=legalWide3_5 := by decide
theorem wideTags3_5_ok : wideTags3_5.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags3_6 : List (List Nat × WideTag) := [
  ([0, 3, 6, 6, 6, 9, 9, 9, 12, 15], .inr 34),
  ([0, 3, 6, 6, 6, 9, 9, 9, 13, 14], .inr 35),
  ([0, 3, 6, 7, 7, 8, 8, 9, 12, 15], .inl (36,7))
]
theorem wideTags3_6_eq : wideTags3_6.map Prod.fst=legalWide3_6 := by decide
theorem wideTags3_6_ok : wideTags3_6.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags3_7 : List (List Nat × WideTag) := [
  ([0, 3, 7, 7, 7, 8, 8, 8, 13, 14], .inr 36)
]
theorem wideTags3_7_eq : wideTags3_7.map Prod.fst=legalWide3_7 := by decide
theorem wideTags3_7_ok : wideTags3_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags4_4 : List (List Nat × WideTag) := [
  ([0, 4, 4, 4, 7, 9, 11, 11, 11, 14], .inr 37),
  ([0, 4, 4, 4, 7, 10, 11, 11, 11, 13], .inr 38),
  ([0, 4, 4, 5, 6, 9, 10, 11, 11, 15], .inl (37,0)),
  ([0, 4, 4, 5, 6, 11, 11, 11, 11, 12], .inl (37,1))
]
theorem wideTags4_4_eq : wideTags4_4.map Prod.fst=legalWide4_4 := by decide
theorem wideTags4_4_ok : wideTags4_4.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags4_5 : List (List Nat × WideTag) := [

]
theorem wideTags4_5_eq : wideTags4_5.map Prod.fst=legalWide4_5 := by decide
theorem wideTags4_5_ok : wideTags4_5.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags4_6 : List (List Nat × WideTag) := [

]
theorem wideTags4_6_eq : wideTags4_6.map Prod.fst=legalWide4_6 := by decide
theorem wideTags4_6_ok : wideTags4_6.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags4_7 : List (List Nat × WideTag) := [

]
theorem wideTags4_7_eq : wideTags4_7.map Prod.fst=legalWide4_7 := by decide
theorem wideTags4_7_ok : wideTags4_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags5_5 : List (List Nat × WideTag) := [
  ([0, 5, 5, 5, 6, 9, 10, 10, 10, 15], .inr 39),
  ([0, 5, 5, 5, 6, 10, 10, 10, 11, 13], .inr 40),
  ([0, 5, 5, 5, 7, 9, 10, 10, 10, 14], .inr 41),
  ([0, 5, 5, 5, 7, 10, 10, 10, 11, 12], .inr 42)
]
theorem wideTags5_5_eq : wideTags5_5.map Prod.fst=legalWide5_5 := by decide
theorem wideTags5_5_ok : wideTags5_5.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags5_6 : List (List Nat × WideTag) := [
  ([0, 5, 6, 6, 6, 9, 9, 9, 10, 15], .inr 43),
  ([0, 5, 6, 6, 6, 9, 9, 9, 11, 14], .inr 44),
  ([0, 5, 6, 7, 7, 8, 8, 9, 10, 15], .inl (37,2))
]
theorem wideTags5_6_eq : wideTags5_6.map Prod.fst=legalWide5_6 := by decide
theorem wideTags5_6_ok : wideTags5_6.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags5_7 : List (List Nat × WideTag) := [
  ([0, 5, 7, 7, 7, 8, 8, 8, 11, 14], .inr 45)
]
theorem wideTags5_7_eq : wideTags5_7.map Prod.fst=legalWide5_7 := by decide
theorem wideTags5_7_ok : wideTags5_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags6_6 : List (List Nat × WideTag) := [
  ([0, 6, 6, 6, 7, 9, 9, 9, 10, 13], .inr 46),
  ([0, 6, 6, 6, 7, 9, 9, 9, 11, 12], .inr 47)
]
theorem wideTags6_6_eq : wideTags6_6.map Prod.fst=legalWide6_6 := by decide
theorem wideTags6_6_ok : wideTags6_6.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags6_7 : List (List Nat × WideTag) := [
  ([0, 6, 7, 7, 7, 8, 8, 8, 11, 13], .inr 48)
]
theorem wideTags6_7_eq : wideTags6_7.map Prod.fst=legalWide6_7 := by decide
theorem wideTags6_7_ok : wideTags6_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
def wideTags7_7 : List (List Nat × WideTag) := [
  ([0, 7, 7, 7, 7, 8, 8, 9, 10, 12], .inl (37,3))
]
theorem wideTags7_7_eq : wideTags7_7.map Prod.fst=legalWide7_7 := by decide
theorem wideTags7_7_ok : wideTags7_7.all (fun p=>wideMatches p.1 p.2)=true := by decide
theorem wideLegal_covered (a b : Nat) (hab : a≤b) (hb : b<8) (l : List Nat)
    (hl : l∈wideLegal a b) :
    (∃ f,validMap 4 l f=true) ∨ (∃ k : Fin 49, fallback k=l) := by
  have ha : a<8 := by omega
  interval_cases a <;> interval_cases b
  · change l∈legalWide0_0 at hl
    have h : l∈wideTags0_0.map Prod.fst := by simpa only [wideTags0_0_eq] using hl
    exact wideTags_sound l wideTags0_0 wideTags0_0_ok h
  · change l∈legalWide0_1 at hl
    have h : l∈wideTags0_1.map Prod.fst := by simpa only [wideTags0_1_eq] using hl
    exact wideTags_sound l wideTags0_1 wideTags0_1_ok h
  · change l∈legalWide0_2 at hl
    have h : l∈wideTags0_2.map Prod.fst := by simpa only [wideTags0_2_eq] using hl
    exact wideTags_sound l wideTags0_2 wideTags0_2_ok h
  · change l∈legalWide0_3 at hl
    have h : l∈wideTags0_3.map Prod.fst := by simpa only [wideTags0_3_eq] using hl
    exact wideTags_sound l wideTags0_3 wideTags0_3_ok h
  · change l∈legalWide0_4 at hl
    have h : l∈wideTags0_4.map Prod.fst := by simpa only [wideTags0_4_eq] using hl
    exact wideTags_sound l wideTags0_4 wideTags0_4_ok h
  · change l∈legalWide0_5 at hl
    have h : l∈wideTags0_5.map Prod.fst := by simpa only [wideTags0_5_eq] using hl
    exact wideTags_sound l wideTags0_5 wideTags0_5_ok h
  · change l∈legalWide0_6 at hl
    have h : l∈wideTags0_6.map Prod.fst := by simpa only [wideTags0_6_eq] using hl
    exact wideTags_sound l wideTags0_6 wideTags0_6_ok h
  · change l∈legalWide0_7 at hl
    have h : l∈wideTags0_7.map Prod.fst := by simpa only [wideTags0_7_eq] using hl
    exact wideTags_sound l wideTags0_7 wideTags0_7_ok h
  · change l∈legalWide1_1 at hl
    have h : l∈wideTags1_1.map Prod.fst := by simpa only [wideTags1_1_eq] using hl
    exact wideTags_sound l wideTags1_1 wideTags1_1_ok h
  · change l∈legalWide1_2 at hl
    have h : l∈wideTags1_2.map Prod.fst := by simpa only [wideTags1_2_eq] using hl
    exact wideTags_sound l wideTags1_2 wideTags1_2_ok h
  · change l∈legalWide1_3 at hl
    have h : l∈wideTags1_3.map Prod.fst := by simpa only [wideTags1_3_eq] using hl
    exact wideTags_sound l wideTags1_3 wideTags1_3_ok h
  · change l∈legalWide1_4 at hl
    have h : l∈wideTags1_4.map Prod.fst := by simpa only [wideTags1_4_eq] using hl
    exact wideTags_sound l wideTags1_4 wideTags1_4_ok h
  · change l∈legalWide1_5 at hl
    have h : l∈wideTags1_5.map Prod.fst := by simpa only [wideTags1_5_eq] using hl
    exact wideTags_sound l wideTags1_5 wideTags1_5_ok h
  · change l∈legalWide1_6 at hl
    have h : l∈wideTags1_6.map Prod.fst := by simpa only [wideTags1_6_eq] using hl
    exact wideTags_sound l wideTags1_6 wideTags1_6_ok h
  · change l∈legalWide1_7 at hl
    have h : l∈wideTags1_7.map Prod.fst := by simpa only [wideTags1_7_eq] using hl
    exact wideTags_sound l wideTags1_7 wideTags1_7_ok h
  · change l∈legalWide2_2 at hl
    have h : l∈wideTags2_2.map Prod.fst := by simpa only [wideTags2_2_eq] using hl
    exact wideTags_sound l wideTags2_2 wideTags2_2_ok h
  · change l∈legalWide2_3 at hl
    have h : l∈wideTags2_3.map Prod.fst := by simpa only [wideTags2_3_eq] using hl
    exact wideTags_sound l wideTags2_3 wideTags2_3_ok h
  · change l∈legalWide2_4 at hl
    have h : l∈wideTags2_4.map Prod.fst := by simpa only [wideTags2_4_eq] using hl
    exact wideTags_sound l wideTags2_4 wideTags2_4_ok h
  · change l∈legalWide2_5 at hl
    have h : l∈wideTags2_5.map Prod.fst := by simpa only [wideTags2_5_eq] using hl
    exact wideTags_sound l wideTags2_5 wideTags2_5_ok h
  · change l∈legalWide2_6 at hl
    have h : l∈wideTags2_6.map Prod.fst := by simpa only [wideTags2_6_eq] using hl
    exact wideTags_sound l wideTags2_6 wideTags2_6_ok h
  · change l∈legalWide2_7 at hl
    have h : l∈wideTags2_7.map Prod.fst := by simpa only [wideTags2_7_eq] using hl
    exact wideTags_sound l wideTags2_7 wideTags2_7_ok h
  · change l∈legalWide3_3 at hl
    have h : l∈wideTags3_3.map Prod.fst := by simpa only [wideTags3_3_eq] using hl
    exact wideTags_sound l wideTags3_3 wideTags3_3_ok h
  · change l∈legalWide3_4 at hl
    have h : l∈wideTags3_4.map Prod.fst := by simpa only [wideTags3_4_eq] using hl
    exact wideTags_sound l wideTags3_4 wideTags3_4_ok h
  · change l∈legalWide3_5 at hl
    have h : l∈wideTags3_5.map Prod.fst := by simpa only [wideTags3_5_eq] using hl
    exact wideTags_sound l wideTags3_5 wideTags3_5_ok h
  · change l∈legalWide3_6 at hl
    have h : l∈wideTags3_6.map Prod.fst := by simpa only [wideTags3_6_eq] using hl
    exact wideTags_sound l wideTags3_6 wideTags3_6_ok h
  · change l∈legalWide3_7 at hl
    have h : l∈wideTags3_7.map Prod.fst := by simpa only [wideTags3_7_eq] using hl
    exact wideTags_sound l wideTags3_7 wideTags3_7_ok h
  · change l∈legalWide4_4 at hl
    have h : l∈wideTags4_4.map Prod.fst := by simpa only [wideTags4_4_eq] using hl
    exact wideTags_sound l wideTags4_4 wideTags4_4_ok h
  · change l∈legalWide4_5 at hl
    have h : l∈wideTags4_5.map Prod.fst := by simpa only [wideTags4_5_eq] using hl
    exact wideTags_sound l wideTags4_5 wideTags4_5_ok h
  · change l∈legalWide4_6 at hl
    have h : l∈wideTags4_6.map Prod.fst := by simpa only [wideTags4_6_eq] using hl
    exact wideTags_sound l wideTags4_6 wideTags4_6_ok h
  · change l∈legalWide4_7 at hl
    have h : l∈wideTags4_7.map Prod.fst := by simpa only [wideTags4_7_eq] using hl
    exact wideTags_sound l wideTags4_7 wideTags4_7_ok h
  · change l∈legalWide5_5 at hl
    have h : l∈wideTags5_5.map Prod.fst := by simpa only [wideTags5_5_eq] using hl
    exact wideTags_sound l wideTags5_5 wideTags5_5_ok h
  · change l∈legalWide5_6 at hl
    have h : l∈wideTags5_6.map Prod.fst := by simpa only [wideTags5_6_eq] using hl
    exact wideTags_sound l wideTags5_6 wideTags5_6_ok h
  · change l∈legalWide5_7 at hl
    have h : l∈wideTags5_7.map Prod.fst := by simpa only [wideTags5_7_eq] using hl
    exact wideTags_sound l wideTags5_7 wideTags5_7_ok h
  · change l∈legalWide6_6 at hl
    have h : l∈wideTags6_6.map Prod.fst := by simpa only [wideTags6_6_eq] using hl
    exact wideTags_sound l wideTags6_6 wideTags6_6_ok h
  · change l∈legalWide6_7 at hl
    have h : l∈wideTags6_7.map Prod.fst := by simpa only [wideTags6_7_eq] using hl
    exact wideTags_sound l wideTags6_7 wideTags6_7_ok h
  · change l∈legalWide7_7 at hl
    have h : l∈wideTags7_7.map Prod.fst := by simpa only [wideTags7_7_eq] using hl
    exact wideTags_sound l wideTags7_7 wideTags7_7_ok h
end FourFinite

namespace FourFinite
def highFiveList0 : List (List Nat) := [
  [0, 0, 0, 17, 6, 26, 13, 31, 31, 31],
  [0, 0, 0, 17, 22, 10, 13, 31, 31, 31],
  [16, 16, 16, 1, 6, 26, 29, 15, 15, 15],
  [16, 16, 16, 1, 22, 10, 29, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell0 : genFiveHigh [0, 0, 0, 1, 6, 10, 13, 15, 15, 15] = highFiveList0 := by decide
end FourFinite

namespace FourFinite
def highFiveList1 : List (List Nat) := [
  [0, 0, 0, 17, 6, 11, 28, 31, 31, 31],
  [0, 0, 0, 17, 22, 11, 12, 31, 31, 31],
  [16, 16, 16, 1, 6, 27, 28, 15, 15, 15],
  [16, 16, 16, 1, 22, 27, 12, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell1 : genFiveHigh [0, 0, 0, 1, 6, 11, 12, 15, 15, 15] = highFiveList1 := by decide
end FourFinite

namespace FourFinite
def highFiveList2 : List (List Nat) := [
  [0, 0, 0, 17, 7, 10, 28, 31, 31, 31],
  [0, 0, 0, 17, 7, 26, 12, 31, 31, 31],
  [16, 16, 16, 1, 23, 10, 28, 15, 15, 15],
  [16, 16, 16, 1, 23, 26, 12, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell2 : genFiveHigh [0, 0, 0, 1, 7, 10, 12, 15, 15, 15] = highFiveList2 := by decide
end FourFinite

namespace FourFinite
def highFiveList3 : List (List Nat) := [
  [0, 0, 0, 18, 5, 25, 14, 31, 31, 31],
  [0, 0, 0, 18, 21, 9, 14, 31, 31, 31],
  [16, 16, 16, 2, 5, 25, 30, 15, 15, 15],
  [16, 16, 16, 2, 21, 9, 30, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell3 : genFiveHigh [0, 0, 0, 2, 5, 9, 14, 15, 15, 15] = highFiveList3 := by decide
end FourFinite

namespace FourFinite
def highFiveList4 : List (List Nat) := [
  [0, 0, 0, 18, 5, 11, 28, 31, 31, 31],
  [0, 0, 0, 18, 21, 11, 12, 31, 31, 31],
  [16, 16, 16, 2, 5, 27, 28, 15, 15, 15],
  [16, 16, 16, 2, 21, 27, 12, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell4 : genFiveHigh [0, 0, 0, 2, 5, 11, 12, 15, 15, 15] = highFiveList4 := by decide
end FourFinite

namespace FourFinite
def highFiveList5 : List (List Nat) := [
  [0, 0, 0, 18, 7, 9, 28, 31, 31, 31],
  [0, 0, 0, 18, 7, 25, 12, 31, 31, 31],
  [16, 16, 16, 2, 23, 9, 28, 15, 15, 15],
  [16, 16, 16, 2, 23, 25, 12, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell5 : genFiveHigh [0, 0, 0, 2, 7, 9, 12, 15, 15, 15] = highFiveList5 := by decide
end FourFinite

namespace FourFinite
def highFiveList6 : List (List Nat) := [
  [0, 0, 0, 3, 20, 25, 14, 31, 31, 31],
  [0, 0, 0, 19, 20, 9, 14, 31, 31, 31],
  [16, 16, 16, 3, 4, 25, 30, 15, 15, 15],
  [16, 16, 16, 19, 4, 9, 30, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell6 : genFiveHigh [0, 0, 0, 3, 4, 9, 14, 15, 15, 15] = highFiveList6 := by decide
end FourFinite

namespace FourFinite
def highFiveList7 : List (List Nat) := [
  [0, 0, 0, 3, 20, 26, 13, 31, 31, 31],
  [0, 0, 0, 19, 20, 10, 13, 31, 31, 31],
  [16, 16, 16, 3, 4, 26, 29, 15, 15, 15],
  [16, 16, 16, 19, 4, 10, 29, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell7 : genFiveHigh [0, 0, 0, 3, 4, 10, 13, 15, 15, 15] = highFiveList7 := by decide
end FourFinite

namespace FourFinite
def highFiveList8 : List (List Nat) := [
  [0, 0, 0, 3, 21, 24, 14, 31, 31, 31],
  [0, 0, 0, 19, 5, 24, 14, 31, 31, 31],
  [16, 16, 16, 3, 21, 8, 30, 15, 15, 15],
  [16, 16, 16, 19, 5, 8, 30, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell8 : genFiveHigh [0, 0, 0, 3, 5, 8, 14, 15, 15, 15] = highFiveList8 := by decide
end FourFinite

namespace FourFinite
def highFiveList9 : List (List Nat) := [
  [0, 0, 0, 3, 21, 26, 12, 31, 31, 31],
  [0, 0, 0, 19, 5, 10, 28, 31, 31, 31],
  [16, 16, 16, 3, 21, 26, 12, 15, 15, 15],
  [16, 16, 16, 19, 5, 10, 28, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell9 : genFiveHigh [0, 0, 0, 3, 5, 10, 12, 15, 15, 15] = highFiveList9 := by decide
end FourFinite

namespace FourFinite
def highFiveList10 : List (List Nat) := [
  [0, 0, 0, 3, 22, 24, 13, 31, 31, 31],
  [0, 0, 0, 19, 6, 24, 13, 31, 31, 31],
  [16, 16, 16, 3, 22, 8, 29, 15, 15, 15],
  [16, 16, 16, 19, 6, 8, 29, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell10 : genFiveHigh [0, 0, 0, 3, 6, 8, 13, 15, 15, 15] = highFiveList10 := by decide
end FourFinite

namespace FourFinite
def highFiveList11 : List (List Nat) := [
  [0, 0, 0, 3, 22, 25, 12, 31, 31, 31],
  [0, 0, 0, 19, 6, 9, 28, 31, 31, 31],
  [16, 16, 16, 3, 22, 25, 12, 15, 15, 15],
  [16, 16, 16, 19, 6, 9, 28, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell11 : genFiveHigh [0, 0, 0, 3, 6, 9, 12, 15, 15, 15] = highFiveList11 := by decide
end FourFinite

namespace FourFinite
def highFiveList12 : List (List Nat) := [
  [0, 0, 0, 20, 7, 9, 26, 31, 31, 31],
  [0, 0, 0, 20, 7, 25, 10, 31, 31, 31],
  [16, 16, 16, 4, 23, 9, 26, 15, 15, 15],
  [16, 16, 16, 4, 23, 25, 10, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell12 : genFiveHigh [0, 0, 0, 4, 7, 9, 10, 15, 15, 15] = highFiveList12 := by decide
end FourFinite

namespace FourFinite
def highFiveList13 : List (List Nat) := [
  [0, 0, 0, 5, 22, 24, 11, 31, 31, 31],
  [0, 0, 0, 21, 6, 24, 11, 31, 31, 31],
  [16, 16, 16, 5, 22, 8, 27, 15, 15, 15],
  [16, 16, 16, 21, 6, 8, 27, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell13 : genFiveHigh [0, 0, 0, 5, 6, 8, 11, 15, 15, 15] = highFiveList13 := by decide
end FourFinite

namespace FourFinite
def highFiveList14 : List (List Nat) := [
  [0, 0, 0, 5, 22, 25, 10, 31, 31, 31],
  [0, 0, 0, 21, 6, 9, 26, 31, 31, 31],
  [16, 16, 16, 5, 22, 25, 10, 15, 15, 15],
  [16, 16, 16, 21, 6, 9, 26, 15, 15, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell14 : genFiveHigh [0, 0, 0, 5, 6, 9, 10, 15, 15, 15] = highFiveList14 := by decide
end FourFinite

namespace FourFinite
def highFiveList15 : List (List Nat) := [
  [0, 0, 3, 21, 22, 25, 26, 12, 15, 31],
  [0, 0, 3, 21, 22, 25, 26, 28, 15, 15],
  [0, 0, 19, 5, 22, 25, 10, 28, 15, 31],
  [0, 0, 19, 5, 22, 25, 26, 28, 15, 15],
  [0, 0, 19, 21, 6, 9, 26, 28, 15, 31],
  [0, 0, 19, 21, 6, 25, 26, 28, 15, 15],
  [0, 0, 19, 21, 22, 9, 26, 28, 15, 15],
  [0, 0, 19, 21, 22, 25, 10, 28, 15, 15],
  [0, 0, 19, 21, 22, 25, 26, 12, 15, 15],
  [0, 16, 3, 5, 22, 25, 10, 12, 31, 31],
  [0, 16, 3, 5, 22, 25, 10, 28, 15, 31],
  [0, 16, 3, 5, 22, 25, 26, 12, 15, 31],
  [0, 16, 3, 21, 6, 9, 26, 12, 31, 31],
  [0, 16, 3, 21, 6, 9, 26, 28, 15, 31],
  [0, 16, 3, 21, 6, 25, 26, 12, 15, 31],
  [0, 16, 3, 21, 22, 9, 26, 12, 15, 31],
  [0, 16, 3, 21, 22, 25, 10, 12, 15, 31],
  [0, 16, 3, 21, 22, 25, 26, 12, 15, 15],
  [0, 16, 19, 5, 6, 9, 10, 28, 31, 31],
  [0, 16, 19, 5, 6, 9, 26, 28, 15, 31],
  [0, 16, 19, 5, 6, 25, 10, 28, 15, 31],
  [0, 16, 19, 5, 22, 9, 10, 28, 15, 31],
  [0, 16, 19, 5, 22, 25, 10, 12, 15, 31],
  [0, 16, 19, 5, 22, 25, 10, 28, 15, 15],
  [0, 16, 19, 21, 6, 9, 10, 28, 15, 31],
  [0, 16, 19, 21, 6, 9, 26, 12, 15, 31],
  [0, 16, 19, 21, 6, 9, 26, 28, 15, 15],
  [16, 16, 3, 5, 6, 9, 10, 28, 31, 31],
  [16, 16, 3, 5, 6, 9, 26, 12, 31, 31],
  [16, 16, 3, 5, 6, 25, 10, 12, 31, 31],
  [16, 16, 3, 5, 22, 9, 10, 12, 31, 31],
  [16, 16, 3, 5, 22, 25, 10, 12, 15, 31],
  [16, 16, 3, 21, 6, 9, 10, 12, 31, 31],
  [16, 16, 3, 21, 6, 9, 26, 12, 15, 31],
  [16, 16, 19, 5, 6, 9, 10, 12, 31, 31],
  [16, 16, 19, 5, 6, 9, 10, 28, 15, 31]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell15 : genFiveHigh [0, 0, 3, 5, 6, 9, 10, 12, 15, 15] = highFiveList15 := by decide
end FourFinite

namespace FourFinite
def highFiveList16 : List (List Nat) := [
  [0, 17, 17, 17, 22, 11, 29, 14, 14, 14],
  [0, 17, 17, 17, 22, 27, 13, 14, 14, 14],
  [16, 1, 1, 1, 6, 11, 29, 30, 30, 30],
  [16, 1, 1, 1, 6, 27, 13, 30, 30, 30]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell16 : genFiveHigh [0, 1, 1, 1, 6, 11, 13, 14, 14, 14] = highFiveList16 := by decide
end FourFinite

namespace FourFinite
def highFiveList17 : List (List Nat) := [
  [0, 17, 17, 17, 7, 26, 29, 14, 14, 14],
  [0, 17, 17, 17, 23, 26, 13, 14, 14, 14],
  [16, 1, 1, 1, 7, 10, 29, 30, 30, 30],
  [16, 1, 1, 1, 23, 10, 13, 30, 30, 30]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell17 : genFiveHigh [0, 1, 1, 1, 7, 10, 13, 14, 14, 14] = highFiveList17 := by decide
end FourFinite

namespace FourFinite
def highFiveList18 : List (List Nat) := [
  [0, 17, 17, 17, 7, 27, 28, 14, 14, 14],
  [0, 17, 17, 17, 23, 11, 28, 14, 14, 14],
  [16, 1, 1, 1, 7, 27, 12, 30, 30, 30],
  [16, 1, 1, 1, 23, 11, 12, 30, 30, 30]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell18 : genFiveHigh [0, 1, 1, 1, 7, 11, 12, 14, 14, 14] = highFiveList18 := by decide
end FourFinite

namespace FourFinite
def highFiveList19 : List (List Nat) := [
  [0, 18, 18, 18, 21, 11, 13, 13, 13, 30],
  [0, 18, 18, 18, 21, 27, 13, 13, 13, 14],
  [16, 2, 2, 2, 5, 11, 29, 29, 29, 30],
  [16, 2, 2, 2, 5, 27, 29, 29, 29, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell19 : genFiveHigh [0, 2, 2, 2, 5, 11, 13, 13, 13, 14] = highFiveList19 := by decide
end FourFinite

namespace FourFinite
def highFiveList20 : List (List Nat) := [
  [0, 18, 18, 18, 7, 25, 13, 13, 13, 30],
  [0, 18, 18, 18, 23, 25, 13, 13, 13, 14],
  [16, 2, 2, 2, 7, 9, 29, 29, 29, 30],
  [16, 2, 2, 2, 23, 9, 29, 29, 29, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell20 : genFiveHigh [0, 2, 2, 2, 7, 9, 13, 13, 13, 14] = highFiveList20 := by decide
end FourFinite

namespace FourFinite
def highFiveList21 : List (List Nat) := [
  [0, 18, 18, 18, 7, 27, 28, 13, 13, 13],
  [0, 18, 18, 18, 23, 11, 28, 13, 13, 13],
  [16, 2, 2, 2, 7, 27, 12, 29, 29, 29],
  [16, 2, 2, 2, 23, 11, 12, 29, 29, 29]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell21 : genFiveHigh [0, 2, 2, 2, 7, 11, 12, 13, 13, 13] = highFiveList21 := by decide
end FourFinite

namespace FourFinite
def highFiveList22 : List (List Nat) := [
  [0, 3, 3, 3, 21, 26, 28, 28, 28, 15],
  [0, 19, 19, 19, 21, 26, 12, 12, 12, 15],
  [16, 3, 3, 3, 5, 10, 28, 28, 28, 31],
  [16, 19, 19, 19, 5, 10, 12, 12, 12, 31]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell22 : genFiveHigh [0, 3, 3, 3, 5, 10, 12, 12, 12, 15] = highFiveList22 := by decide
end FourFinite

namespace FourFinite
def highFiveList23 : List (List Nat) := [
  [0, 3, 3, 3, 21, 27, 28, 28, 28, 14],
  [0, 19, 19, 19, 21, 11, 12, 12, 12, 30],
  [16, 3, 3, 3, 5, 27, 28, 28, 28, 14],
  [16, 19, 19, 19, 5, 11, 12, 12, 12, 30]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell23 : genFiveHigh [0, 3, 3, 3, 5, 11, 12, 12, 12, 14] = highFiveList23 := by decide
end FourFinite

namespace FourFinite
def highFiveList24 : List (List Nat) := [
  [0, 3, 3, 3, 22, 25, 28, 28, 28, 15],
  [0, 19, 19, 19, 22, 25, 12, 12, 12, 15],
  [16, 3, 3, 3, 6, 9, 28, 28, 28, 31],
  [16, 19, 19, 19, 6, 9, 12, 12, 12, 31]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell24 : genFiveHigh [0, 3, 3, 3, 6, 9, 12, 12, 12, 15] = highFiveList24 := by decide
end FourFinite

namespace FourFinite
def highFiveList25 : List (List Nat) := [
  [0, 3, 3, 3, 22, 27, 28, 28, 28, 13],
  [0, 19, 19, 19, 22, 11, 12, 12, 12, 29],
  [16, 3, 3, 3, 6, 27, 28, 28, 28, 13],
  [16, 19, 19, 19, 6, 11, 12, 12, 12, 29]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell25 : genFiveHigh [0, 3, 3, 3, 6, 11, 12, 12, 12, 13] = highFiveList25 := by decide
end FourFinite

namespace FourFinite
def highFiveList26 : List (List Nat) := [
  [0, 3, 3, 3, 23, 25, 28, 28, 28, 14],
  [0, 19, 19, 19, 7, 25, 12, 12, 12, 30],
  [16, 3, 3, 3, 23, 9, 28, 28, 28, 14],
  [16, 19, 19, 19, 7, 9, 12, 12, 12, 30]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell26 : genFiveHigh [0, 3, 3, 3, 7, 9, 12, 12, 12, 14] = highFiveList26 := by decide
end FourFinite

namespace FourFinite
def highFiveList27 : List (List Nat) := [
  [0, 3, 3, 3, 23, 26, 28, 28, 28, 13],
  [0, 19, 19, 19, 7, 26, 12, 12, 12, 29],
  [16, 3, 3, 3, 23, 10, 28, 28, 28, 13],
  [16, 19, 19, 19, 7, 10, 12, 12, 12, 29]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell27 : genFiveHigh [0, 3, 3, 3, 7, 10, 12, 12, 12, 13] = highFiveList27 := by decide
end FourFinite

namespace FourFinite
def highFiveList28 : List (List Nat) := [
  [0, 3, 3, 21, 22, 25, 26, 12, 12, 31],
  [0, 3, 3, 21, 22, 25, 26, 12, 28, 15],
  [0, 3, 19, 5, 22, 25, 10, 12, 28, 31],
  [0, 3, 19, 5, 22, 25, 10, 28, 28, 15],
  [0, 3, 19, 5, 22, 25, 26, 12, 28, 15],
  [0, 3, 19, 21, 6, 9, 26, 12, 28, 31],
  [0, 3, 19, 21, 6, 9, 26, 28, 28, 15],
  [0, 3, 19, 21, 6, 25, 26, 12, 28, 15],
  [0, 3, 19, 21, 22, 9, 26, 12, 28, 15],
  [0, 3, 19, 21, 22, 25, 10, 12, 28, 15],
  [0, 3, 19, 21, 22, 25, 26, 12, 12, 15],
  [0, 19, 19, 5, 6, 9, 10, 28, 28, 31],
  [0, 19, 19, 5, 6, 9, 26, 28, 28, 15],
  [0, 19, 19, 5, 6, 25, 10, 28, 28, 15],
  [0, 19, 19, 5, 22, 9, 10, 28, 28, 15],
  [0, 19, 19, 5, 22, 25, 10, 12, 28, 15],
  [0, 19, 19, 21, 6, 9, 10, 28, 28, 15],
  [0, 19, 19, 21, 6, 9, 26, 12, 28, 15],
  [16, 3, 3, 5, 22, 25, 10, 12, 28, 31],
  [16, 3, 3, 5, 22, 25, 26, 12, 12, 31],
  [16, 3, 3, 21, 6, 9, 26, 12, 28, 31],
  [16, 3, 3, 21, 6, 25, 26, 12, 12, 31],
  [16, 3, 3, 21, 22, 9, 26, 12, 12, 31],
  [16, 3, 3, 21, 22, 25, 10, 12, 12, 31],
  [16, 3, 3, 21, 22, 25, 26, 12, 12, 15],
  [16, 3, 19, 5, 6, 9, 10, 28, 28, 31],
  [16, 3, 19, 5, 6, 9, 26, 12, 28, 31],
  [16, 3, 19, 5, 6, 25, 10, 12, 28, 31],
  [16, 3, 19, 5, 22, 9, 10, 12, 28, 31],
  [16, 3, 19, 5, 22, 25, 10, 12, 12, 31],
  [16, 3, 19, 5, 22, 25, 10, 12, 28, 15],
  [16, 3, 19, 21, 6, 9, 10, 12, 28, 31],
  [16, 3, 19, 21, 6, 9, 26, 12, 12, 31],
  [16, 3, 19, 21, 6, 9, 26, 12, 28, 15],
  [16, 19, 19, 5, 6, 9, 10, 12, 28, 31],
  [16, 19, 19, 5, 6, 9, 10, 28, 28, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell28 : genFiveHigh [0, 3, 3, 5, 6, 9, 10, 12, 12, 15] = highFiveList28 := by decide
end FourFinite

namespace FourFinite
def highFiveList29 : List (List Nat) := [
  [0, 19, 20, 20, 20, 11, 11, 11, 13, 30],
  [0, 19, 20, 20, 20, 11, 11, 11, 29, 14],
  [16, 3, 4, 4, 4, 27, 27, 27, 13, 30],
  [16, 3, 4, 4, 4, 27, 27, 27, 29, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell29 : genFiveHigh [0, 3, 4, 4, 4, 11, 11, 11, 13, 14] = highFiveList29 := by decide
end FourFinite

namespace FourFinite
def highFiveList30 : List (List Nat) := [
  [0, 19, 5, 5, 5, 26, 26, 26, 28, 15],
  [0, 19, 21, 21, 21, 10, 10, 10, 28, 15],
  [16, 3, 5, 5, 5, 26, 26, 26, 12, 31],
  [16, 3, 21, 21, 21, 10, 10, 10, 12, 31]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell30 : genFiveHigh [0, 3, 5, 5, 5, 10, 10, 10, 12, 15] = highFiveList30 := by decide
end FourFinite

namespace FourFinite
def highFiveList31 : List (List Nat) := [
  [0, 19, 5, 5, 5, 26, 26, 26, 29, 14],
  [0, 19, 21, 21, 21, 10, 10, 10, 13, 30],
  [16, 3, 5, 5, 5, 26, 26, 26, 29, 14],
  [16, 3, 21, 21, 21, 10, 10, 10, 13, 30]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell31 : genFiveHigh [0, 3, 5, 5, 5, 10, 10, 10, 13, 14] = highFiveList31 := by decide
end FourFinite

namespace FourFinite
def highFiveList32 : List (List Nat) := [
  [0, 3, 5, 21, 22, 25, 10, 26, 12, 31],
  [0, 3, 5, 21, 22, 25, 10, 26, 28, 15],
  [0, 3, 5, 21, 22, 25, 26, 26, 12, 15],
  [0, 3, 21, 21, 6, 9, 26, 26, 12, 31],
  [0, 3, 21, 21, 6, 9, 26, 26, 28, 15],
  [0, 3, 21, 21, 6, 25, 26, 26, 12, 15],
  [0, 3, 21, 21, 22, 9, 26, 26, 12, 15],
  [0, 3, 21, 21, 22, 25, 10, 26, 12, 15],
  [0, 19, 5, 5, 22, 25, 10, 10, 28, 31],
  [0, 19, 5, 5, 22, 25, 10, 26, 28, 15],
  [0, 19, 5, 21, 6, 9, 10, 26, 28, 31],
  [0, 19, 5, 21, 6, 9, 26, 26, 28, 15],
  [0, 19, 5, 21, 6, 25, 10, 26, 28, 15],
  [0, 19, 5, 21, 22, 9, 10, 26, 28, 15],
  [0, 19, 5, 21, 22, 25, 10, 10, 28, 15],
  [0, 19, 5, 21, 22, 25, 10, 26, 12, 15],
  [0, 19, 21, 21, 6, 9, 10, 26, 28, 15],
  [0, 19, 21, 21, 6, 9, 26, 26, 12, 15],
  [16, 3, 5, 5, 22, 25, 10, 10, 28, 31],
  [16, 3, 5, 5, 22, 25, 10, 26, 12, 31],
  [16, 3, 5, 21, 6, 9, 10, 26, 28, 31],
  [16, 3, 5, 21, 6, 9, 26, 26, 12, 31],
  [16, 3, 5, 21, 6, 25, 10, 26, 12, 31],
  [16, 3, 5, 21, 22, 9, 10, 26, 12, 31],
  [16, 3, 5, 21, 22, 25, 10, 10, 12, 31],
  [16, 3, 5, 21, 22, 25, 10, 26, 12, 15],
  [16, 3, 21, 21, 6, 9, 10, 26, 12, 31],
  [16, 3, 21, 21, 6, 9, 26, 26, 12, 15],
  [16, 19, 5, 5, 6, 9, 10, 26, 28, 31],
  [16, 19, 5, 5, 6, 25, 10, 10, 28, 31],
  [16, 19, 5, 5, 22, 9, 10, 10, 28, 31],
  [16, 19, 5, 5, 22, 25, 10, 10, 12, 31],
  [16, 19, 5, 5, 22, 25, 10, 10, 28, 15],
  [16, 19, 5, 21, 6, 9, 10, 10, 28, 31],
  [16, 19, 5, 21, 6, 9, 10, 26, 12, 31],
  [16, 19, 5, 21, 6, 9, 10, 26, 28, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell32 : genFiveHigh [0, 3, 5, 5, 6, 9, 10, 10, 12, 15] = highFiveList32 := by decide
end FourFinite

namespace FourFinite
def highFiveList33 : List (List Nat) := [
  [0, 3, 5, 22, 22, 25, 25, 10, 12, 31],
  [0, 3, 5, 22, 22, 25, 25, 10, 28, 15],
  [0, 3, 5, 22, 22, 25, 25, 26, 12, 15],
  [0, 3, 21, 6, 22, 9, 25, 26, 12, 31],
  [0, 3, 21, 6, 22, 9, 25, 26, 28, 15],
  [0, 3, 21, 6, 22, 25, 25, 26, 12, 15],
  [0, 3, 21, 22, 22, 9, 25, 26, 12, 15],
  [0, 3, 21, 22, 22, 25, 25, 10, 12, 15],
  [0, 19, 5, 6, 22, 9, 25, 10, 28, 31],
  [0, 19, 5, 6, 22, 9, 25, 26, 28, 15],
  [0, 19, 5, 6, 22, 25, 25, 10, 28, 15],
  [0, 19, 5, 22, 22, 9, 25, 10, 28, 15],
  [0, 19, 5, 22, 22, 25, 25, 10, 12, 15],
  [0, 19, 21, 6, 6, 9, 9, 26, 28, 31],
  [0, 19, 21, 6, 6, 9, 25, 26, 28, 15],
  [0, 19, 21, 6, 22, 9, 9, 26, 28, 15],
  [0, 19, 21, 6, 22, 9, 25, 10, 28, 15],
  [0, 19, 21, 6, 22, 9, 25, 26, 12, 15],
  [16, 3, 5, 6, 22, 9, 25, 10, 28, 31],
  [16, 3, 5, 6, 22, 9, 25, 26, 12, 31],
  [16, 3, 5, 6, 22, 25, 25, 10, 12, 31],
  [16, 3, 5, 22, 22, 9, 25, 10, 12, 31],
  [16, 3, 5, 22, 22, 25, 25, 10, 12, 15],
  [16, 3, 21, 6, 6, 9, 9, 26, 28, 31],
  [16, 3, 21, 6, 6, 9, 25, 26, 12, 31],
  [16, 3, 21, 6, 22, 9, 9, 26, 12, 31],
  [16, 3, 21, 6, 22, 9, 25, 10, 12, 31],
  [16, 3, 21, 6, 22, 9, 25, 26, 12, 15],
  [16, 19, 5, 6, 6, 9, 9, 26, 28, 31],
  [16, 19, 5, 6, 6, 9, 25, 10, 28, 31],
  [16, 19, 5, 6, 22, 9, 9, 10, 28, 31],
  [16, 19, 5, 6, 22, 9, 25, 10, 12, 31],
  [16, 19, 5, 6, 22, 9, 25, 10, 28, 15],
  [16, 19, 21, 6, 6, 9, 9, 10, 28, 31],
  [16, 19, 21, 6, 6, 9, 9, 26, 12, 31],
  [16, 19, 21, 6, 6, 9, 9, 26, 28, 15]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell33 : genFiveHigh [0, 3, 5, 6, 6, 9, 9, 10, 12, 15] = highFiveList33 := by decide
end FourFinite

namespace FourFinite
def highFiveList34 : List (List Nat) := [
  [0, 19, 6, 6, 6, 25, 25, 25, 28, 15],
  [0, 19, 22, 22, 22, 9, 9, 9, 28, 15],
  [16, 3, 6, 6, 6, 25, 25, 25, 12, 31],
  [16, 3, 22, 22, 22, 9, 9, 9, 12, 31]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell34 : genFiveHigh [0, 3, 6, 6, 6, 9, 9, 9, 12, 15] = highFiveList34 := by decide
end FourFinite

namespace FourFinite
def highFiveList35 : List (List Nat) := [
  [0, 19, 6, 6, 6, 25, 25, 25, 13, 30],
  [0, 19, 22, 22, 22, 9, 9, 9, 29, 14],
  [16, 3, 6, 6, 6, 25, 25, 25, 13, 30],
  [16, 3, 22, 22, 22, 9, 9, 9, 29, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell35 : genFiveHigh [0, 3, 6, 6, 6, 9, 9, 9, 13, 14] = highFiveList35 := by decide
end FourFinite

namespace FourFinite
def highFiveList36 : List (List Nat) := [
  [0, 19, 7, 7, 7, 24, 24, 24, 13, 30],
  [0, 19, 7, 7, 7, 24, 24, 24, 29, 14],
  [16, 3, 23, 23, 23, 8, 8, 8, 13, 30],
  [16, 3, 23, 23, 23, 8, 8, 8, 29, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell36 : genFiveHigh [0, 3, 7, 7, 7, 8, 8, 8, 13, 14] = highFiveList36 := by decide
end FourFinite

namespace FourFinite
def highFiveList37 : List (List Nat) := [
  [0, 20, 20, 20, 7, 25, 11, 11, 11, 30],
  [0, 20, 20, 20, 23, 25, 11, 11, 11, 14],
  [16, 4, 4, 4, 7, 9, 27, 27, 27, 30],
  [16, 4, 4, 4, 23, 9, 27, 27, 27, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell37 : genFiveHigh [0, 4, 4, 4, 7, 9, 11, 11, 11, 14] = highFiveList37 := by decide
end FourFinite

namespace FourFinite
def highFiveList38 : List (List Nat) := [
  [0, 20, 20, 20, 7, 26, 11, 11, 11, 29],
  [0, 20, 20, 20, 23, 26, 11, 11, 11, 13],
  [16, 4, 4, 4, 7, 10, 27, 27, 27, 29],
  [16, 4, 4, 4, 23, 10, 27, 27, 27, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell38 : genFiveHigh [0, 4, 4, 4, 7, 10, 11, 11, 11, 13] = highFiveList38 := by decide
end FourFinite

namespace FourFinite
def highFiveList39 : List (List Nat) := [
  [0, 5, 5, 5, 22, 25, 26, 26, 26, 15],
  [0, 21, 21, 21, 22, 25, 10, 10, 10, 15],
  [16, 5, 5, 5, 6, 9, 26, 26, 26, 31],
  [16, 21, 21, 21, 6, 9, 10, 10, 10, 31]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell39 : genFiveHigh [0, 5, 5, 5, 6, 9, 10, 10, 10, 15] = highFiveList39 := by decide
end FourFinite

namespace FourFinite
def highFiveList40 : List (List Nat) := [
  [0, 5, 5, 5, 22, 26, 26, 26, 11, 29],
  [0, 21, 21, 21, 22, 10, 10, 10, 27, 13],
  [16, 5, 5, 5, 6, 26, 26, 26, 11, 29],
  [16, 21, 21, 21, 6, 10, 10, 10, 27, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell40 : genFiveHigh [0, 5, 5, 5, 6, 10, 10, 10, 11, 13] = highFiveList40 := by decide
end FourFinite

namespace FourFinite
def highFiveList41 : List (List Nat) := [
  [0, 5, 5, 5, 23, 25, 26, 26, 26, 14],
  [0, 21, 21, 21, 7, 25, 10, 10, 10, 30],
  [16, 5, 5, 5, 23, 9, 26, 26, 26, 14],
  [16, 21, 21, 21, 7, 9, 10, 10, 10, 30]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell41 : genFiveHigh [0, 5, 5, 5, 7, 9, 10, 10, 10, 14] = highFiveList41 := by decide
end FourFinite

namespace FourFinite
def highFiveList42 : List (List Nat) := [
  [0, 5, 5, 5, 23, 26, 26, 26, 11, 28],
  [0, 21, 21, 21, 7, 10, 10, 10, 27, 28],
  [16, 5, 5, 5, 23, 26, 26, 26, 11, 12],
  [16, 21, 21, 21, 7, 10, 10, 10, 27, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell42 : genFiveHigh [0, 5, 5, 5, 7, 10, 10, 10, 11, 12] = highFiveList42 := by decide
end FourFinite

namespace FourFinite
def highFiveList43 : List (List Nat) := [
  [0, 21, 6, 6, 6, 25, 25, 25, 26, 15],
  [0, 21, 22, 22, 22, 9, 9, 9, 26, 15],
  [16, 5, 6, 6, 6, 25, 25, 25, 10, 31],
  [16, 5, 22, 22, 22, 9, 9, 9, 10, 31]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell43 : genFiveHigh [0, 5, 6, 6, 6, 9, 9, 9, 10, 15] = highFiveList43 := by decide
end FourFinite

namespace FourFinite
def highFiveList44 : List (List Nat) := [
  [0, 21, 6, 6, 6, 25, 25, 25, 11, 30],
  [0, 21, 22, 22, 22, 9, 9, 9, 27, 14],
  [16, 5, 6, 6, 6, 25, 25, 25, 11, 30],
  [16, 5, 22, 22, 22, 9, 9, 9, 27, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell44 : genFiveHigh [0, 5, 6, 6, 6, 9, 9, 9, 11, 14] = highFiveList44 := by decide
end FourFinite

namespace FourFinite
def highFiveList45 : List (List Nat) := [
  [0, 21, 7, 7, 7, 24, 24, 24, 11, 30],
  [0, 21, 7, 7, 7, 24, 24, 24, 27, 14],
  [16, 5, 23, 23, 23, 8, 8, 8, 11, 30],
  [16, 5, 23, 23, 23, 8, 8, 8, 27, 14]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell45 : genFiveHigh [0, 5, 7, 7, 7, 8, 8, 8, 11, 14] = highFiveList45 := by decide
end FourFinite

namespace FourFinite
def highFiveList46 : List (List Nat) := [
  [0, 6, 6, 6, 23, 25, 25, 25, 26, 13],
  [0, 22, 22, 22, 7, 9, 9, 9, 26, 29],
  [16, 6, 6, 6, 23, 25, 25, 25, 10, 13],
  [16, 22, 22, 22, 7, 9, 9, 9, 10, 29]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell46 : genFiveHigh [0, 6, 6, 6, 7, 9, 9, 9, 10, 13] = highFiveList46 := by decide
end FourFinite

namespace FourFinite
def highFiveList47 : List (List Nat) := [
  [0, 6, 6, 6, 23, 25, 25, 25, 11, 28],
  [0, 22, 22, 22, 7, 9, 9, 9, 27, 28],
  [16, 6, 6, 6, 23, 25, 25, 25, 11, 12],
  [16, 22, 22, 22, 7, 9, 9, 9, 27, 12]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell47 : genFiveHigh [0, 6, 6, 6, 7, 9, 9, 9, 11, 12] = highFiveList47 := by decide
end FourFinite

namespace FourFinite
def highFiveList48 : List (List Nat) := [
  [0, 22, 7, 7, 7, 24, 24, 24, 11, 29],
  [0, 22, 7, 7, 7, 24, 24, 24, 27, 13],
  [16, 6, 23, 23, 23, 8, 8, 8, 11, 29],
  [16, 6, 23, 23, 23, 8, 8, 8, 27, 13]
]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem highFiveCell48 : genFiveHigh [0, 6, 7, 7, 7, 8, 8, 8, 11, 13] = highFiveList48 := by decide
end FourFinite

namespace FourFinite
open DirectModel
def highLegal : Fin 49 → List (List Nat) := ![highFiveList0, highFiveList1, highFiveList2, highFiveList3, highFiveList4, highFiveList5, highFiveList6, highFiveList7, highFiveList8, highFiveList9, highFiveList10, highFiveList11, highFiveList12, highFiveList13, highFiveList14, highFiveList15, highFiveList16, highFiveList17, highFiveList18, highFiveList19, highFiveList20, highFiveList21, highFiveList22, highFiveList23, highFiveList24, highFiveList25, highFiveList26, highFiveList27, highFiveList28, highFiveList29, highFiveList30, highFiveList31, highFiveList32, highFiveList33, highFiveList34, highFiveList35, highFiveList36, highFiveList37, highFiveList38, highFiveList39, highFiveList40, highFiveList41, highFiveList42, highFiveList43, highFiveList44, highFiveList45, highFiveList46, highFiveList47, highFiveList48]
theorem highLegal_eq (k : Fin 49) : genFiveHigh (fallback k)=highLegal k := by
  fin_cases k
  · exact highFiveCell0
  · exact highFiveCell1
  · exact highFiveCell2
  · exact highFiveCell3
  · exact highFiveCell4
  · exact highFiveCell5
  · exact highFiveCell6
  · exact highFiveCell7
  · exact highFiveCell8
  · exact highFiveCell9
  · exact highFiveCell10
  · exact highFiveCell11
  · exact highFiveCell12
  · exact highFiveCell13
  · exact highFiveCell14
  · exact highFiveCell15
  · exact highFiveCell16
  · exact highFiveCell17
  · exact highFiveCell18
  · exact highFiveCell19
  · exact highFiveCell20
  · exact highFiveCell21
  · exact highFiveCell22
  · exact highFiveCell23
  · exact highFiveCell24
  · exact highFiveCell25
  · exact highFiveCell26
  · exact highFiveCell27
  · exact highFiveCell28
  · exact highFiveCell29
  · exact highFiveCell30
  · exact highFiveCell31
  · exact highFiveCell32
  · exact highFiveCell33
  · exact highFiveCell34
  · exact highFiveCell35
  · exact highFiveCell36
  · exact highFiveCell37
  · exact highFiveCell38
  · exact highFiveCell39
  · exact highFiveCell40
  · exact highFiveCell41
  · exact highFiveCell42
  · exact highFiveCell43
  · exact highFiveCell44
  · exact highFiveCell45
  · exact highFiveCell46
  · exact highFiveCell47
  · exact highFiveCell48
theorem highTags_sound (l : List Nat) (tags : List (List Nat × (Fin 65 × Nat)))
    (h : tags.all (fun p=>fiveMatches p.1 p.2)=true) (hl : l∈tags.map Prod.fst) :
    ∃ f,validMap 5 l f=true := by
  obtain ⟨⟨u,tag⟩,hu,rfl⟩:=List.mem_map.mp hl
  exact fiveMatches_sound u tag (List.all_eq_true.mp h (u,tag) hu)
def highTags0 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 17, 6, 26, 13, 31, 31, 31], (0,3)),
  ([0, 0, 0, 17, 22, 10, 13, 31, 31, 31], (0,2)),
  ([16, 16, 16, 1, 6, 26, 29, 15, 15, 15], (0,1)),
  ([16, 16, 16, 1, 22, 10, 29, 15, 15, 15], (0,0))
]
theorem highTags0_eq : highTags0.map Prod.fst=highFiveList0 := by decide
theorem highTags0_ok : highTags0.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags1 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 17, 6, 11, 28, 31, 31, 31], (0,7)),
  ([0, 0, 0, 17, 22, 11, 12, 31, 31, 31], (0,6)),
  ([16, 16, 16, 1, 6, 27, 28, 15, 15, 15], (0,5)),
  ([16, 16, 16, 1, 22, 27, 12, 15, 15, 15], (0,4))
]
theorem highTags1_eq : highTags1.map Prod.fst=highFiveList1 := by decide
theorem highTags1_ok : highTags1.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags2 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 17, 7, 10, 28, 31, 31, 31], (1,3)),
  ([0, 0, 0, 17, 7, 26, 12, 31, 31, 31], (1,2)),
  ([16, 16, 16, 1, 23, 10, 28, 15, 15, 15], (1,1)),
  ([16, 16, 16, 1, 23, 26, 12, 15, 15, 15], (1,0))
]
theorem highTags2_eq : highTags2.map Prod.fst=highFiveList2 := by decide
theorem highTags2_ok : highTags2.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags3 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 18, 5, 25, 14, 31, 31, 31], (1,7)),
  ([0, 0, 0, 18, 21, 9, 14, 31, 31, 31], (1,6)),
  ([16, 16, 16, 2, 5, 25, 30, 15, 15, 15], (1,5)),
  ([16, 16, 16, 2, 21, 9, 30, 15, 15, 15], (1,4))
]
theorem highTags3_eq : highTags3.map Prod.fst=highFiveList3 := by decide
theorem highTags3_ok : highTags3.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags4 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 18, 5, 11, 28, 31, 31, 31], (2,3)),
  ([0, 0, 0, 18, 21, 11, 12, 31, 31, 31], (2,2)),
  ([16, 16, 16, 2, 5, 27, 28, 15, 15, 15], (2,1)),
  ([16, 16, 16, 2, 21, 27, 12, 15, 15, 15], (2,0))
]
theorem highTags4_eq : highTags4.map Prod.fst=highFiveList4 := by decide
theorem highTags4_ok : highTags4.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags5 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 18, 7, 9, 28, 31, 31, 31], (2,7)),
  ([0, 0, 0, 18, 7, 25, 12, 31, 31, 31], (2,6)),
  ([16, 16, 16, 2, 23, 9, 28, 15, 15, 15], (2,5)),
  ([16, 16, 16, 2, 23, 25, 12, 15, 15, 15], (2,4))
]
theorem highTags5_eq : highTags5.map Prod.fst=highFiveList5 := by decide
theorem highTags5_ok : highTags5.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags6 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 3, 20, 25, 14, 31, 31, 31], (3,3)),
  ([0, 0, 0, 19, 20, 9, 14, 31, 31, 31], (3,2)),
  ([16, 16, 16, 3, 4, 25, 30, 15, 15, 15], (3,1)),
  ([16, 16, 16, 19, 4, 9, 30, 15, 15, 15], (3,0))
]
theorem highTags6_eq : highTags6.map Prod.fst=highFiveList6 := by decide
theorem highTags6_ok : highTags6.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags7 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 3, 20, 26, 13, 31, 31, 31], (3,7)),
  ([0, 0, 0, 19, 20, 10, 13, 31, 31, 31], (3,6)),
  ([16, 16, 16, 3, 4, 26, 29, 15, 15, 15], (3,5)),
  ([16, 16, 16, 19, 4, 10, 29, 15, 15, 15], (3,4))
]
theorem highTags7_eq : highTags7.map Prod.fst=highFiveList7 := by decide
theorem highTags7_ok : highTags7.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags8 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 3, 21, 24, 14, 31, 31, 31], (4,3)),
  ([0, 0, 0, 19, 5, 24, 14, 31, 31, 31], (4,2)),
  ([16, 16, 16, 3, 21, 8, 30, 15, 15, 15], (4,1)),
  ([16, 16, 16, 19, 5, 8, 30, 15, 15, 15], (4,0))
]
theorem highTags8_eq : highTags8.map Prod.fst=highFiveList8 := by decide
theorem highTags8_ok : highTags8.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags9 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 3, 21, 26, 12, 31, 31, 31], (4,7)),
  ([0, 0, 0, 19, 5, 10, 28, 31, 31, 31], (4,6)),
  ([16, 16, 16, 3, 21, 26, 12, 15, 15, 15], (4,5)),
  ([16, 16, 16, 19, 5, 10, 28, 15, 15, 15], (4,4))
]
theorem highTags9_eq : highTags9.map Prod.fst=highFiveList9 := by decide
theorem highTags9_ok : highTags9.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags10 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 3, 22, 24, 13, 31, 31, 31], (5,3)),
  ([0, 0, 0, 19, 6, 24, 13, 31, 31, 31], (5,2)),
  ([16, 16, 16, 3, 22, 8, 29, 15, 15, 15], (5,1)),
  ([16, 16, 16, 19, 6, 8, 29, 15, 15, 15], (5,0))
]
theorem highTags10_eq : highTags10.map Prod.fst=highFiveList10 := by decide
theorem highTags10_ok : highTags10.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags11 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 3, 22, 25, 12, 31, 31, 31], (5,7)),
  ([0, 0, 0, 19, 6, 9, 28, 31, 31, 31], (5,6)),
  ([16, 16, 16, 3, 22, 25, 12, 15, 15, 15], (5,5)),
  ([16, 16, 16, 19, 6, 9, 28, 15, 15, 15], (5,4))
]
theorem highTags11_eq : highTags11.map Prod.fst=highFiveList11 := by decide
theorem highTags11_ok : highTags11.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags12 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 20, 7, 9, 26, 31, 31, 31], (6,3)),
  ([0, 0, 0, 20, 7, 25, 10, 31, 31, 31], (6,2)),
  ([16, 16, 16, 4, 23, 9, 26, 15, 15, 15], (6,1)),
  ([16, 16, 16, 4, 23, 25, 10, 15, 15, 15], (6,0))
]
theorem highTags12_eq : highTags12.map Prod.fst=highFiveList12 := by decide
theorem highTags12_ok : highTags12.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags13 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 5, 22, 24, 11, 31, 31, 31], (6,7)),
  ([0, 0, 0, 21, 6, 24, 11, 31, 31, 31], (6,6)),
  ([16, 16, 16, 5, 22, 8, 27, 15, 15, 15], (6,5)),
  ([16, 16, 16, 21, 6, 8, 27, 15, 15, 15], (6,4))
]
theorem highTags13_eq : highTags13.map Prod.fst=highFiveList13 := by decide
theorem highTags13_ok : highTags13.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags14 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 0, 5, 22, 25, 10, 31, 31, 31], (7,3)),
  ([0, 0, 0, 21, 6, 9, 26, 31, 31, 31], (7,2)),
  ([16, 16, 16, 5, 22, 25, 10, 15, 15, 15], (7,1)),
  ([16, 16, 16, 21, 6, 9, 26, 15, 15, 15], (7,0))
]
theorem highTags14_eq : highTags14.map Prod.fst=highFiveList14 := by decide
theorem highTags14_ok : highTags14.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags15 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 0, 3, 21, 22, 25, 26, 12, 15, 31], (17,7)),
  ([0, 0, 3, 21, 22, 25, 26, 28, 15, 15], (17,5)),
  ([0, 0, 19, 5, 22, 25, 10, 28, 15, 31], (17,4)),
  ([0, 0, 19, 5, 22, 25, 26, 28, 15, 15], (17,2)),
  ([0, 0, 19, 21, 6, 9, 26, 28, 15, 31], (17,1)),
  ([0, 0, 19, 21, 6, 25, 26, 28, 15, 15], (16,7)),
  ([0, 0, 19, 21, 22, 9, 26, 28, 15, 15], (16,6)),
  ([0, 0, 19, 21, 22, 25, 10, 28, 15, 15], (16,5)),
  ([0, 0, 19, 21, 22, 25, 26, 12, 15, 15], (16,4)),
  ([0, 16, 3, 5, 22, 25, 10, 12, 31, 31], (16,3)),
  ([0, 16, 3, 5, 22, 25, 10, 28, 15, 31], (16,2)),
  ([0, 16, 3, 5, 22, 25, 26, 12, 15, 31], (16,0)),
  ([0, 16, 3, 21, 6, 9, 26, 12, 31, 31], (15,6)),
  ([0, 16, 3, 21, 6, 9, 26, 28, 15, 31], (15,5)),
  ([0, 16, 3, 21, 6, 25, 26, 12, 15, 31], (15,3)),
  ([0, 16, 3, 21, 22, 9, 26, 12, 15, 31], (15,1)),
  ([0, 16, 3, 21, 22, 25, 10, 12, 15, 31], (14,7)),
  ([0, 16, 3, 21, 22, 25, 26, 12, 15, 15], (14,5)),
  ([0, 16, 19, 5, 6, 9, 10, 28, 31, 31], (14,4)),
  ([0, 16, 19, 5, 6, 9, 26, 28, 15, 31], (14,3)),
  ([0, 16, 19, 5, 6, 25, 10, 28, 15, 31], (14,1)),
  ([0, 16, 19, 5, 22, 9, 10, 28, 15, 31], (13,7)),
  ([0, 16, 19, 5, 22, 25, 10, 12, 15, 31], (13,5)),
  ([0, 16, 19, 5, 22, 25, 10, 28, 15, 15], (13,3)),
  ([0, 16, 19, 21, 6, 9, 10, 28, 15, 31], (13,2)),
  ([0, 16, 19, 21, 6, 9, 26, 12, 15, 31], (13,0)),
  ([0, 16, 19, 21, 6, 9, 26, 28, 15, 15], (12,6)),
  ([16, 16, 3, 5, 6, 9, 10, 28, 31, 31], (8,7)),
  ([16, 16, 3, 5, 6, 9, 26, 12, 31, 31], (8,6)),
  ([16, 16, 3, 5, 6, 25, 10, 12, 31, 31], (8,5)),
  ([16, 16, 3, 5, 22, 9, 10, 12, 31, 31], (8,4)),
  ([16, 16, 3, 5, 22, 25, 10, 12, 15, 31], (8,3)),
  ([16, 16, 3, 21, 6, 9, 10, 12, 31, 31], (8,1)),
  ([16, 16, 3, 21, 6, 9, 26, 12, 15, 31], (8,0)),
  ([16, 16, 19, 5, 6, 9, 10, 12, 31, 31], (7,6)),
  ([16, 16, 19, 5, 6, 9, 10, 28, 15, 31], (7,5))
]
theorem highTags15_eq : highTags15.map Prod.fst=highFiveList15 := by decide
theorem highTags15_ok : highTags15.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags16 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 17, 17, 17, 22, 11, 29, 14, 14, 14], (18,3)),
  ([0, 17, 17, 17, 22, 27, 13, 14, 14, 14], (18,2)),
  ([16, 1, 1, 1, 6, 11, 29, 30, 30, 30], (18,1)),
  ([16, 1, 1, 1, 6, 27, 13, 30, 30, 30], (18,0))
]
theorem highTags16_eq : highTags16.map Prod.fst=highFiveList16 := by decide
theorem highTags16_ok : highTags16.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags17 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 17, 17, 17, 7, 26, 29, 14, 14, 14], (18,7)),
  ([0, 17, 17, 17, 23, 26, 13, 14, 14, 14], (18,6)),
  ([16, 1, 1, 1, 7, 10, 29, 30, 30, 30], (18,5)),
  ([16, 1, 1, 1, 23, 10, 13, 30, 30, 30], (18,4))
]
theorem highTags17_eq : highTags17.map Prod.fst=highFiveList17 := by decide
theorem highTags17_ok : highTags17.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags18 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 17, 17, 17, 7, 27, 28, 14, 14, 14], (19,3)),
  ([0, 17, 17, 17, 23, 11, 28, 14, 14, 14], (19,2)),
  ([16, 1, 1, 1, 7, 27, 12, 30, 30, 30], (19,1)),
  ([16, 1, 1, 1, 23, 11, 12, 30, 30, 30], (19,0))
]
theorem highTags18_eq : highTags18.map Prod.fst=highFiveList18 := by decide
theorem highTags18_ok : highTags18.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags19 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 18, 18, 18, 21, 11, 13, 13, 13, 30], (19,7)),
  ([0, 18, 18, 18, 21, 27, 13, 13, 13, 14], (19,6)),
  ([16, 2, 2, 2, 5, 11, 29, 29, 29, 30], (19,5)),
  ([16, 2, 2, 2, 5, 27, 29, 29, 29, 14], (19,4))
]
theorem highTags19_eq : highTags19.map Prod.fst=highFiveList19 := by decide
theorem highTags19_ok : highTags19.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags20 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 18, 18, 18, 7, 25, 13, 13, 13, 30], (20,3)),
  ([0, 18, 18, 18, 23, 25, 13, 13, 13, 14], (20,2)),
  ([16, 2, 2, 2, 7, 9, 29, 29, 29, 30], (20,1)),
  ([16, 2, 2, 2, 23, 9, 29, 29, 29, 14], (20,0))
]
theorem highTags20_eq : highTags20.map Prod.fst=highFiveList20 := by decide
theorem highTags20_ok : highTags20.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags21 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 18, 18, 18, 7, 27, 28, 13, 13, 13], (20,7)),
  ([0, 18, 18, 18, 23, 11, 28, 13, 13, 13], (20,6)),
  ([16, 2, 2, 2, 7, 27, 12, 29, 29, 29], (20,5)),
  ([16, 2, 2, 2, 23, 11, 12, 29, 29, 29], (20,4))
]
theorem highTags21_eq : highTags21.map Prod.fst=highFiveList21 := by decide
theorem highTags21_ok : highTags21.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags22 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 3, 3, 21, 26, 28, 28, 28, 15], (21,3)),
  ([0, 19, 19, 19, 21, 26, 12, 12, 12, 15], (21,2)),
  ([16, 3, 3, 3, 5, 10, 28, 28, 28, 31], (21,1)),
  ([16, 19, 19, 19, 5, 10, 12, 12, 12, 31], (21,0))
]
theorem highTags22_eq : highTags22.map Prod.fst=highFiveList22 := by decide
theorem highTags22_ok : highTags22.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags23 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 3, 3, 21, 27, 28, 28, 28, 14], (21,7)),
  ([0, 19, 19, 19, 21, 11, 12, 12, 12, 30], (21,6)),
  ([16, 3, 3, 3, 5, 27, 28, 28, 28, 14], (21,5)),
  ([16, 19, 19, 19, 5, 11, 12, 12, 12, 30], (21,4))
]
theorem highTags23_eq : highTags23.map Prod.fst=highFiveList23 := by decide
theorem highTags23_ok : highTags23.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags24 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 3, 3, 22, 25, 28, 28, 28, 15], (22,3)),
  ([0, 19, 19, 19, 22, 25, 12, 12, 12, 15], (22,2)),
  ([16, 3, 3, 3, 6, 9, 28, 28, 28, 31], (22,1)),
  ([16, 19, 19, 19, 6, 9, 12, 12, 12, 31], (22,0))
]
theorem highTags24_eq : highTags24.map Prod.fst=highFiveList24 := by decide
theorem highTags24_ok : highTags24.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags25 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 3, 3, 22, 27, 28, 28, 28, 13], (22,7)),
  ([0, 19, 19, 19, 22, 11, 12, 12, 12, 29], (22,6)),
  ([16, 3, 3, 3, 6, 27, 28, 28, 28, 13], (22,5)),
  ([16, 19, 19, 19, 6, 11, 12, 12, 12, 29], (22,4))
]
theorem highTags25_eq : highTags25.map Prod.fst=highFiveList25 := by decide
theorem highTags25_ok : highTags25.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags26 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 3, 3, 23, 25, 28, 28, 28, 14], (23,3)),
  ([0, 19, 19, 19, 7, 25, 12, 12, 12, 30], (23,2)),
  ([16, 3, 3, 3, 23, 9, 28, 28, 28, 14], (23,1)),
  ([16, 19, 19, 19, 7, 9, 12, 12, 12, 30], (23,0))
]
theorem highTags26_eq : highTags26.map Prod.fst=highFiveList26 := by decide
theorem highTags26_ok : highTags26.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags27 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 3, 3, 23, 26, 28, 28, 28, 13], (23,7)),
  ([0, 19, 19, 19, 7, 26, 12, 12, 12, 29], (23,6)),
  ([16, 3, 3, 3, 23, 10, 28, 28, 28, 13], (23,5)),
  ([16, 19, 19, 19, 7, 10, 12, 12, 12, 29], (23,4))
]
theorem highTags27_eq : highTags27.map Prod.fst=highFiveList27 := by decide
theorem highTags27_ok : highTags27.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags28 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 3, 21, 22, 25, 26, 12, 12, 31], (34,3)),
  ([0, 3, 3, 21, 22, 25, 26, 12, 28, 15], (34,2)),
  ([0, 3, 19, 5, 22, 25, 10, 12, 28, 31], (34,0)),
  ([0, 3, 19, 5, 22, 25, 10, 28, 28, 15], (33,6)),
  ([0, 3, 19, 5, 22, 25, 26, 12, 28, 15], (33,5)),
  ([0, 3, 19, 21, 6, 9, 26, 12, 28, 31], (33,3)),
  ([0, 3, 19, 21, 6, 9, 26, 28, 28, 15], (33,1)),
  ([0, 3, 19, 21, 6, 25, 26, 12, 28, 15], (33,0)),
  ([0, 3, 19, 21, 22, 9, 26, 12, 28, 15], (32,6)),
  ([0, 3, 19, 21, 22, 25, 10, 12, 28, 15], (32,4)),
  ([0, 3, 19, 21, 22, 25, 26, 12, 12, 15], (32,2)),
  ([0, 19, 19, 5, 6, 9, 10, 28, 28, 31], (30,2)),
  ([0, 19, 19, 5, 6, 9, 26, 28, 28, 15], (30,1)),
  ([0, 19, 19, 5, 6, 25, 10, 28, 28, 15], (30,0)),
  ([0, 19, 19, 5, 22, 9, 10, 28, 28, 15], (29,7)),
  ([0, 19, 19, 5, 22, 25, 10, 12, 28, 15], (29,6)),
  ([0, 19, 19, 21, 6, 9, 10, 28, 28, 15], (29,4)),
  ([0, 19, 19, 21, 6, 9, 26, 12, 28, 15], (29,3)),
  ([16, 3, 3, 5, 22, 25, 10, 12, 28, 31], (29,1)),
  ([16, 3, 3, 5, 22, 25, 26, 12, 12, 31], (28,7)),
  ([16, 3, 3, 21, 6, 9, 26, 12, 28, 31], (28,6)),
  ([16, 3, 3, 21, 6, 25, 26, 12, 12, 31], (28,4)),
  ([16, 3, 3, 21, 22, 9, 26, 12, 12, 31], (28,3)),
  ([16, 3, 3, 21, 22, 25, 10, 12, 12, 31], (28,2)),
  ([16, 3, 3, 21, 22, 25, 26, 12, 12, 15], (28,1)),
  ([16, 3, 19, 5, 6, 9, 10, 28, 28, 31], (28,0)),
  ([16, 3, 19, 5, 6, 9, 26, 12, 28, 31], (27,7)),
  ([16, 3, 19, 5, 6, 25, 10, 12, 28, 31], (27,5)),
  ([16, 3, 19, 5, 22, 9, 10, 12, 28, 31], (27,3)),
  ([16, 3, 19, 5, 22, 25, 10, 12, 12, 31], (27,1)),
  ([16, 3, 19, 5, 22, 25, 10, 12, 28, 15], (27,0)),
  ([16, 3, 19, 21, 6, 9, 10, 12, 28, 31], (26,6)),
  ([16, 3, 19, 21, 6, 9, 26, 12, 12, 31], (26,4)),
  ([16, 3, 19, 21, 6, 9, 26, 12, 28, 15], (26,3)),
  ([16, 19, 19, 5, 6, 9, 10, 12, 28, 31], (24,2)),
  ([16, 19, 19, 5, 6, 9, 10, 28, 28, 15], (24,0))
]
theorem highTags28_eq : highTags28.map Prod.fst=highFiveList28 := by decide
theorem highTags28_ok : highTags28.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags29 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 19, 20, 20, 20, 11, 11, 11, 13, 30], (34,7)),
  ([0, 19, 20, 20, 20, 11, 11, 11, 29, 14], (34,6)),
  ([16, 3, 4, 4, 4, 27, 27, 27, 13, 30], (34,5)),
  ([16, 3, 4, 4, 4, 27, 27, 27, 29, 14], (34,4))
]
theorem highTags29_eq : highTags29.map Prod.fst=highFiveList29 := by decide
theorem highTags29_ok : highTags29.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags30 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 19, 5, 5, 5, 26, 26, 26, 28, 15], (35,3)),
  ([0, 19, 21, 21, 21, 10, 10, 10, 28, 15], (35,2)),
  ([16, 3, 5, 5, 5, 26, 26, 26, 12, 31], (35,1)),
  ([16, 3, 21, 21, 21, 10, 10, 10, 12, 31], (35,0))
]
theorem highTags30_eq : highTags30.map Prod.fst=highFiveList30 := by decide
theorem highTags30_ok : highTags30.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags31 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 19, 5, 5, 5, 26, 26, 26, 29, 14], (35,7)),
  ([0, 19, 21, 21, 21, 10, 10, 10, 13, 30], (35,6)),
  ([16, 3, 5, 5, 5, 26, 26, 26, 29, 14], (35,5)),
  ([16, 3, 21, 21, 21, 10, 10, 10, 13, 30], (35,4))
]
theorem highTags31_eq : highTags31.map Prod.fst=highFiveList31 := by decide
theorem highTags31_ok : highTags31.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags32 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 5, 21, 22, 25, 10, 26, 12, 31], (46,3)),
  ([0, 3, 5, 21, 22, 25, 10, 26, 28, 15], (46,2)),
  ([0, 3, 5, 21, 22, 25, 26, 26, 12, 15], (45,7)),
  ([0, 3, 21, 21, 6, 9, 26, 26, 12, 31], (45,1)),
  ([0, 3, 21, 21, 6, 9, 26, 26, 28, 15], (45,0)),
  ([0, 3, 21, 21, 6, 25, 26, 26, 12, 15], (44,7)),
  ([0, 3, 21, 21, 22, 9, 26, 26, 12, 15], (44,6)),
  ([0, 3, 21, 21, 22, 25, 10, 26, 12, 15], (44,5)),
  ([0, 19, 5, 5, 22, 25, 10, 10, 28, 31], (44,3)),
  ([0, 19, 5, 5, 22, 25, 10, 26, 28, 15], (44,2)),
  ([0, 19, 5, 21, 6, 9, 10, 26, 28, 31], (44,0)),
  ([0, 19, 5, 21, 6, 9, 26, 26, 28, 15], (43,6)),
  ([0, 19, 5, 21, 6, 25, 10, 26, 28, 15], (43,5)),
  ([0, 19, 5, 21, 22, 9, 10, 26, 28, 15], (43,3)),
  ([0, 19, 5, 21, 22, 25, 10, 10, 28, 15], (43,1)),
  ([0, 19, 5, 21, 22, 25, 10, 26, 12, 15], (43,0)),
  ([0, 19, 21, 21, 6, 9, 10, 26, 28, 15], (41,4)),
  ([0, 19, 21, 21, 6, 9, 26, 26, 12, 15], (41,2)),
  ([16, 3, 5, 5, 22, 25, 10, 10, 28, 31], (41,1)),
  ([16, 3, 5, 5, 22, 25, 10, 26, 12, 31], (41,0)),
  ([16, 3, 5, 21, 6, 9, 10, 26, 28, 31], (40,6)),
  ([16, 3, 5, 21, 6, 9, 26, 26, 12, 31], (40,4)),
  ([16, 3, 5, 21, 6, 25, 10, 26, 12, 31], (40,3)),
  ([16, 3, 5, 21, 22, 9, 10, 26, 12, 31], (40,1)),
  ([16, 3, 5, 21, 22, 25, 10, 10, 12, 31], (39,7)),
  ([16, 3, 5, 21, 22, 25, 10, 26, 12, 15], (39,6)),
  ([16, 3, 21, 21, 6, 9, 10, 26, 12, 31], (38,2)),
  ([16, 3, 21, 21, 6, 9, 26, 26, 12, 15], (38,0)),
  ([16, 19, 5, 5, 6, 9, 10, 26, 28, 31], (37,7)),
  ([16, 19, 5, 5, 6, 25, 10, 10, 28, 31], (37,5)),
  ([16, 19, 5, 5, 22, 9, 10, 10, 28, 31], (37,4)),
  ([16, 19, 5, 5, 22, 25, 10, 10, 12, 31], (37,3)),
  ([16, 19, 5, 5, 22, 25, 10, 10, 28, 15], (37,2)),
  ([16, 19, 5, 21, 6, 9, 10, 10, 28, 31], (37,1)),
  ([16, 19, 5, 21, 6, 9, 10, 26, 12, 31], (37,0)),
  ([16, 19, 5, 21, 6, 9, 10, 26, 28, 15], (36,7))
]
theorem highTags32_eq : highTags32.map Prod.fst=highFiveList32 := by decide
theorem highTags32_ok : highTags32.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags33 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 3, 5, 22, 22, 25, 25, 10, 12, 31], (56,7)),
  ([0, 3, 5, 22, 22, 25, 25, 10, 28, 15], (56,6)),
  ([0, 3, 5, 22, 22, 25, 25, 26, 12, 15], (56,5)),
  ([0, 3, 21, 6, 22, 9, 25, 26, 12, 31], (56,4)),
  ([0, 3, 21, 6, 22, 9, 25, 26, 28, 15], (56,3)),
  ([0, 3, 21, 6, 22, 25, 25, 26, 12, 15], (56,0)),
  ([0, 3, 21, 22, 22, 9, 25, 26, 12, 15], (55,2)),
  ([0, 3, 21, 22, 22, 25, 25, 10, 12, 15], (55,0)),
  ([0, 19, 5, 6, 22, 9, 25, 10, 28, 31], (54,7)),
  ([0, 19, 5, 6, 22, 9, 25, 26, 28, 15], (54,6)),
  ([0, 19, 5, 6, 22, 25, 25, 10, 28, 15], (54,3)),
  ([0, 19, 5, 22, 22, 9, 25, 10, 28, 15], (53,5)),
  ([0, 19, 5, 22, 22, 25, 25, 10, 12, 15], (53,3)),
  ([0, 19, 21, 6, 6, 9, 9, 26, 28, 31], (53,2)),
  ([0, 19, 21, 6, 6, 9, 25, 26, 28, 15], (53,1)),
  ([0, 19, 21, 6, 22, 9, 9, 26, 28, 15], (52,7)),
  ([0, 19, 21, 6, 22, 9, 25, 10, 28, 15], (52,6)),
  ([0, 19, 21, 6, 22, 9, 25, 26, 12, 15], (52,5)),
  ([16, 3, 5, 6, 22, 9, 25, 10, 28, 31], (51,5)),
  ([16, 3, 5, 6, 22, 9, 25, 26, 12, 31], (51,4)),
  ([16, 3, 5, 6, 22, 25, 25, 10, 12, 31], (51,1)),
  ([16, 3, 5, 22, 22, 9, 25, 10, 12, 31], (50,3)),
  ([16, 3, 5, 22, 22, 25, 25, 10, 12, 15], (50,1)),
  ([16, 3, 21, 6, 6, 9, 9, 26, 28, 31], (50,0)),
  ([16, 3, 21, 6, 6, 9, 25, 26, 12, 31], (49,7)),
  ([16, 3, 21, 6, 22, 9, 9, 26, 12, 31], (49,5)),
  ([16, 3, 21, 6, 22, 9, 25, 10, 12, 31], (49,4)),
  ([16, 3, 21, 6, 22, 9, 25, 26, 12, 15], (49,3)),
  ([16, 19, 5, 6, 6, 9, 9, 26, 28, 31], (48,3)),
  ([16, 19, 5, 6, 6, 9, 25, 10, 28, 31], (48,2)),
  ([16, 19, 5, 6, 22, 9, 9, 10, 28, 31], (48,0)),
  ([16, 19, 5, 6, 22, 9, 25, 10, 12, 31], (47,7)),
  ([16, 19, 5, 6, 22, 9, 25, 10, 28, 15], (47,6)),
  ([16, 19, 21, 6, 6, 9, 9, 10, 28, 31], (46,6)),
  ([16, 19, 21, 6, 6, 9, 9, 26, 12, 31], (46,5)),
  ([16, 19, 21, 6, 6, 9, 9, 26, 28, 15], (46,4))
]
theorem highTags33_eq : highTags33.map Prod.fst=highFiveList33 := by decide
theorem highTags33_ok : highTags33.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags34 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 19, 6, 6, 6, 25, 25, 25, 28, 15], (57,3)),
  ([0, 19, 22, 22, 22, 9, 9, 9, 28, 15], (57,2)),
  ([16, 3, 6, 6, 6, 25, 25, 25, 12, 31], (57,1)),
  ([16, 3, 22, 22, 22, 9, 9, 9, 12, 31], (57,0))
]
theorem highTags34_eq : highTags34.map Prod.fst=highFiveList34 := by decide
theorem highTags34_ok : highTags34.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags35 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 19, 6, 6, 6, 25, 25, 25, 13, 30], (57,7)),
  ([0, 19, 22, 22, 22, 9, 9, 9, 29, 14], (57,6)),
  ([16, 3, 6, 6, 6, 25, 25, 25, 13, 30], (57,5)),
  ([16, 3, 22, 22, 22, 9, 9, 9, 29, 14], (57,4))
]
theorem highTags35_eq : highTags35.map Prod.fst=highFiveList35 := by decide
theorem highTags35_ok : highTags35.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags36 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 19, 7, 7, 7, 24, 24, 24, 13, 30], (58,3)),
  ([0, 19, 7, 7, 7, 24, 24, 24, 29, 14], (58,2)),
  ([16, 3, 23, 23, 23, 8, 8, 8, 13, 30], (58,1)),
  ([16, 3, 23, 23, 23, 8, 8, 8, 29, 14], (58,0))
]
theorem highTags36_eq : highTags36.map Prod.fst=highFiveList36 := by decide
theorem highTags36_ok : highTags36.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags37 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 20, 20, 20, 7, 25, 11, 11, 11, 30], (58,7)),
  ([0, 20, 20, 20, 23, 25, 11, 11, 11, 14], (58,6)),
  ([16, 4, 4, 4, 7, 9, 27, 27, 27, 30], (58,5)),
  ([16, 4, 4, 4, 23, 9, 27, 27, 27, 14], (58,4))
]
theorem highTags37_eq : highTags37.map Prod.fst=highFiveList37 := by decide
theorem highTags37_ok : highTags37.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags38 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 20, 20, 20, 7, 26, 11, 11, 11, 29], (59,3)),
  ([0, 20, 20, 20, 23, 26, 11, 11, 11, 13], (59,2)),
  ([16, 4, 4, 4, 7, 10, 27, 27, 27, 29], (59,1)),
  ([16, 4, 4, 4, 23, 10, 27, 27, 27, 13], (59,0))
]
theorem highTags38_eq : highTags38.map Prod.fst=highFiveList38 := by decide
theorem highTags38_ok : highTags38.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags39 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 5, 5, 5, 22, 25, 26, 26, 26, 15], (59,7)),
  ([0, 21, 21, 21, 22, 25, 10, 10, 10, 15], (59,6)),
  ([16, 5, 5, 5, 6, 9, 26, 26, 26, 31], (59,5)),
  ([16, 21, 21, 21, 6, 9, 10, 10, 10, 31], (59,4))
]
theorem highTags39_eq : highTags39.map Prod.fst=highFiveList39 := by decide
theorem highTags39_ok : highTags39.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags40 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 5, 5, 5, 22, 26, 26, 26, 11, 29], (60,3)),
  ([0, 21, 21, 21, 22, 10, 10, 10, 27, 13], (60,2)),
  ([16, 5, 5, 5, 6, 26, 26, 26, 11, 29], (60,1)),
  ([16, 21, 21, 21, 6, 10, 10, 10, 27, 13], (60,0))
]
theorem highTags40_eq : highTags40.map Prod.fst=highFiveList40 := by decide
theorem highTags40_ok : highTags40.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags41 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 5, 5, 5, 23, 25, 26, 26, 26, 14], (60,7)),
  ([0, 21, 21, 21, 7, 25, 10, 10, 10, 30], (60,6)),
  ([16, 5, 5, 5, 23, 9, 26, 26, 26, 14], (60,5)),
  ([16, 21, 21, 21, 7, 9, 10, 10, 10, 30], (60,4))
]
theorem highTags41_eq : highTags41.map Prod.fst=highFiveList41 := by decide
theorem highTags41_ok : highTags41.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags42 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 5, 5, 5, 23, 26, 26, 26, 11, 28], (61,3)),
  ([0, 21, 21, 21, 7, 10, 10, 10, 27, 28], (61,2)),
  ([16, 5, 5, 5, 23, 26, 26, 26, 11, 12], (61,1)),
  ([16, 21, 21, 21, 7, 10, 10, 10, 27, 12], (61,0))
]
theorem highTags42_eq : highTags42.map Prod.fst=highFiveList42 := by decide
theorem highTags42_ok : highTags42.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags43 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 21, 6, 6, 6, 25, 25, 25, 26, 15], (61,7)),
  ([0, 21, 22, 22, 22, 9, 9, 9, 26, 15], (61,6)),
  ([16, 5, 6, 6, 6, 25, 25, 25, 10, 31], (61,5)),
  ([16, 5, 22, 22, 22, 9, 9, 9, 10, 31], (61,4))
]
theorem highTags43_eq : highTags43.map Prod.fst=highFiveList43 := by decide
theorem highTags43_ok : highTags43.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags44 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 21, 6, 6, 6, 25, 25, 25, 11, 30], (62,3)),
  ([0, 21, 22, 22, 22, 9, 9, 9, 27, 14], (62,2)),
  ([16, 5, 6, 6, 6, 25, 25, 25, 11, 30], (62,1)),
  ([16, 5, 22, 22, 22, 9, 9, 9, 27, 14], (62,0))
]
theorem highTags44_eq : highTags44.map Prod.fst=highFiveList44 := by decide
theorem highTags44_ok : highTags44.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags45 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 21, 7, 7, 7, 24, 24, 24, 11, 30], (62,7)),
  ([0, 21, 7, 7, 7, 24, 24, 24, 27, 14], (62,6)),
  ([16, 5, 23, 23, 23, 8, 8, 8, 11, 30], (62,5)),
  ([16, 5, 23, 23, 23, 8, 8, 8, 27, 14], (62,4))
]
theorem highTags45_eq : highTags45.map Prod.fst=highFiveList45 := by decide
theorem highTags45_ok : highTags45.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags46 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 6, 6, 6, 23, 25, 25, 25, 26, 13], (63,3)),
  ([0, 22, 22, 22, 7, 9, 9, 9, 26, 29], (63,2)),
  ([16, 6, 6, 6, 23, 25, 25, 25, 10, 13], (63,1)),
  ([16, 22, 22, 22, 7, 9, 9, 9, 10, 29], (63,0))
]
theorem highTags46_eq : highTags46.map Prod.fst=highFiveList46 := by decide
theorem highTags46_ok : highTags46.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags47 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 6, 6, 6, 23, 25, 25, 25, 11, 28], (63,7)),
  ([0, 22, 22, 22, 7, 9, 9, 9, 27, 28], (63,6)),
  ([16, 6, 6, 6, 23, 25, 25, 25, 11, 12], (63,5)),
  ([16, 22, 22, 22, 7, 9, 9, 9, 27, 12], (63,4))
]
theorem highTags47_eq : highTags47.map Prod.fst=highFiveList47 := by decide
theorem highTags47_ok : highTags47.all (fun p=>fiveMatches p.1 p.2)=true := by decide
def highTags48 : List (List Nat × (Fin 65 × Nat)) := [
  ([0, 22, 7, 7, 7, 24, 24, 24, 11, 29], (64,3)),
  ([0, 22, 7, 7, 7, 24, 24, 24, 27, 13], (64,2)),
  ([16, 6, 23, 23, 23, 8, 8, 8, 11, 29], (64,1)),
  ([16, 6, 23, 23, 23, 8, 8, 8, 27, 13], (64,0))
]
theorem highTags48_eq : highTags48.map Prod.fst=highFiveList48 := by decide
theorem highTags48_ok : highTags48.all (fun p=>fiveMatches p.1 p.2)=true := by decide
theorem highLegal_covered (k : Fin 49) (l : List Nat) (hl : l∈genFiveHigh (fallback k)) :
    ∃ f,validMap 5 l f=true := by
  rw [highLegal_eq] at hl
  fin_cases k
  · change l∈highFiveList0 at hl
    exact highTags_sound l highTags0 highTags0_ok (by simpa only [highTags0_eq] using hl)
  · change l∈highFiveList1 at hl
    exact highTags_sound l highTags1 highTags1_ok (by simpa only [highTags1_eq] using hl)
  · change l∈highFiveList2 at hl
    exact highTags_sound l highTags2 highTags2_ok (by simpa only [highTags2_eq] using hl)
  · change l∈highFiveList3 at hl
    exact highTags_sound l highTags3 highTags3_ok (by simpa only [highTags3_eq] using hl)
  · change l∈highFiveList4 at hl
    exact highTags_sound l highTags4 highTags4_ok (by simpa only [highTags4_eq] using hl)
  · change l∈highFiveList5 at hl
    exact highTags_sound l highTags5 highTags5_ok (by simpa only [highTags5_eq] using hl)
  · change l∈highFiveList6 at hl
    exact highTags_sound l highTags6 highTags6_ok (by simpa only [highTags6_eq] using hl)
  · change l∈highFiveList7 at hl
    exact highTags_sound l highTags7 highTags7_ok (by simpa only [highTags7_eq] using hl)
  · change l∈highFiveList8 at hl
    exact highTags_sound l highTags8 highTags8_ok (by simpa only [highTags8_eq] using hl)
  · change l∈highFiveList9 at hl
    exact highTags_sound l highTags9 highTags9_ok (by simpa only [highTags9_eq] using hl)
  · change l∈highFiveList10 at hl
    exact highTags_sound l highTags10 highTags10_ok (by simpa only [highTags10_eq] using hl)
  · change l∈highFiveList11 at hl
    exact highTags_sound l highTags11 highTags11_ok (by simpa only [highTags11_eq] using hl)
  · change l∈highFiveList12 at hl
    exact highTags_sound l highTags12 highTags12_ok (by simpa only [highTags12_eq] using hl)
  · change l∈highFiveList13 at hl
    exact highTags_sound l highTags13 highTags13_ok (by simpa only [highTags13_eq] using hl)
  · change l∈highFiveList14 at hl
    exact highTags_sound l highTags14 highTags14_ok (by simpa only [highTags14_eq] using hl)
  · change l∈highFiveList15 at hl
    exact highTags_sound l highTags15 highTags15_ok (by simpa only [highTags15_eq] using hl)
  · change l∈highFiveList16 at hl
    exact highTags_sound l highTags16 highTags16_ok (by simpa only [highTags16_eq] using hl)
  · change l∈highFiveList17 at hl
    exact highTags_sound l highTags17 highTags17_ok (by simpa only [highTags17_eq] using hl)
  · change l∈highFiveList18 at hl
    exact highTags_sound l highTags18 highTags18_ok (by simpa only [highTags18_eq] using hl)
  · change l∈highFiveList19 at hl
    exact highTags_sound l highTags19 highTags19_ok (by simpa only [highTags19_eq] using hl)
  · change l∈highFiveList20 at hl
    exact highTags_sound l highTags20 highTags20_ok (by simpa only [highTags20_eq] using hl)
  · change l∈highFiveList21 at hl
    exact highTags_sound l highTags21 highTags21_ok (by simpa only [highTags21_eq] using hl)
  · change l∈highFiveList22 at hl
    exact highTags_sound l highTags22 highTags22_ok (by simpa only [highTags22_eq] using hl)
  · change l∈highFiveList23 at hl
    exact highTags_sound l highTags23 highTags23_ok (by simpa only [highTags23_eq] using hl)
  · change l∈highFiveList24 at hl
    exact highTags_sound l highTags24 highTags24_ok (by simpa only [highTags24_eq] using hl)
  · change l∈highFiveList25 at hl
    exact highTags_sound l highTags25 highTags25_ok (by simpa only [highTags25_eq] using hl)
  · change l∈highFiveList26 at hl
    exact highTags_sound l highTags26 highTags26_ok (by simpa only [highTags26_eq] using hl)
  · change l∈highFiveList27 at hl
    exact highTags_sound l highTags27 highTags27_ok (by simpa only [highTags27_eq] using hl)
  · change l∈highFiveList28 at hl
    exact highTags_sound l highTags28 highTags28_ok (by simpa only [highTags28_eq] using hl)
  · change l∈highFiveList29 at hl
    exact highTags_sound l highTags29 highTags29_ok (by simpa only [highTags29_eq] using hl)
  · change l∈highFiveList30 at hl
    exact highTags_sound l highTags30 highTags30_ok (by simpa only [highTags30_eq] using hl)
  · change l∈highFiveList31 at hl
    exact highTags_sound l highTags31 highTags31_ok (by simpa only [highTags31_eq] using hl)
  · change l∈highFiveList32 at hl
    exact highTags_sound l highTags32 highTags32_ok (by simpa only [highTags32_eq] using hl)
  · change l∈highFiveList33 at hl
    exact highTags_sound l highTags33 highTags33_ok (by simpa only [highTags33_eq] using hl)
  · change l∈highFiveList34 at hl
    exact highTags_sound l highTags34 highTags34_ok (by simpa only [highTags34_eq] using hl)
  · change l∈highFiveList35 at hl
    exact highTags_sound l highTags35 highTags35_ok (by simpa only [highTags35_eq] using hl)
  · change l∈highFiveList36 at hl
    exact highTags_sound l highTags36 highTags36_ok (by simpa only [highTags36_eq] using hl)
  · change l∈highFiveList37 at hl
    exact highTags_sound l highTags37 highTags37_ok (by simpa only [highTags37_eq] using hl)
  · change l∈highFiveList38 at hl
    exact highTags_sound l highTags38 highTags38_ok (by simpa only [highTags38_eq] using hl)
  · change l∈highFiveList39 at hl
    exact highTags_sound l highTags39 highTags39_ok (by simpa only [highTags39_eq] using hl)
  · change l∈highFiveList40 at hl
    exact highTags_sound l highTags40 highTags40_ok (by simpa only [highTags40_eq] using hl)
  · change l∈highFiveList41 at hl
    exact highTags_sound l highTags41 highTags41_ok (by simpa only [highTags41_eq] using hl)
  · change l∈highFiveList42 at hl
    exact highTags_sound l highTags42 highTags42_ok (by simpa only [highTags42_eq] using hl)
  · change l∈highFiveList43 at hl
    exact highTags_sound l highTags43 highTags43_ok (by simpa only [highTags43_eq] using hl)
  · change l∈highFiveList44 at hl
    exact highTags_sound l highTags44 highTags44_ok (by simpa only [highTags44_eq] using hl)
  · change l∈highFiveList45 at hl
    exact highTags_sound l highTags45 highTags45_ok (by simpa only [highTags45_eq] using hl)
  · change l∈highFiveList46 at hl
    exact highTags_sound l highTags46 highTags46_ok (by simpa only [highTags46_eq] using hl)
  · change l∈highFiveList47 at hl
    exact highTags_sound l highTags47 highTags47_ok (by simpa only [highTags47_eq] using hl)
  · change l∈highFiveList48 at hl
    exact highTags_sound l highTags48 highTags48_ok (by simpa only [highTags48_eq] using hl)
end FourFinite

namespace FourFinite
open DirectModel

theorem matching_five_solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  apply actualH2_of_normalized
  intro l hl hr hrow hpair hno hord hzero
  obtain ⟨a,b,hab,hb,hm⟩ := normalized_low_complete l hl hr hrow hpair hno hord hzero
  rcases wideLegal_covered a b hab hb (l.map (·%16)) hm with hd|hf
  · obtain ⟨f,hf⟩ := hd
    exact ⟨f,lift_four l f hf⟩
  · obtain ⟨k,hk⟩ := hf
    apply highLegal_covered k l
    rw [hk]
    apply genFiveHigh_complete l hr (hrow 4) _ hno hord
    intro i hi
    exact hpair ⟨i,by omega⟩ 4 (fun h=>by
      have he := congrArg Fin.val h
      simp at he
      omega)

end FourFinite

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 :=
  FourFinite.matching_five_solution
