import OMAReductions.R_mo_242171_R1_H2_R1

/-!
# Bounded integer line-score representation for six ordered labels
Credit: @mattdax
Source: https://mathoverflow.net/questions/242171
The exact reduction and its six-row finite problem are due to @GooDgRaF.
The construction checks an atlas of 234 representatives of Boolean families,
using label reversal and simultaneous complementation. The closure certificate
proves coverage by induction on insertion into an arbitrary compatible family;
there is no assumption about a maximal-family enumeration. A separate numeric
certificate checks every coordinate bound and every line sign using kernel
reduction. Thus the prior reduction's external computation is replaced by a
formal proof of the exact bounded statement.
-/

namespace Mo242171H2Atlas
namespace AtlasCoverage

abbrev V := Fin 64

def inside (M : Nat) (v : V) : Prop := M.testBit v.val = true

def add (R : Nat) (v : V) : Nat := R ||| (2^v.val)

lemma inside_add (R : Nat) (v w : V) : inside (add R v) w ↔ inside R w ∨ w = v := by
  simp only [inside,add,Nat.testBit_lor,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h|h); exact Or.inl h; exact Or.inr (Fin.ext h.symm)
  · rintro (h|h); exact Or.inl h; exact Or.inr (congrArg Fin.val h.symm)

lemma inside_and (a b : Nat) (v : V) : inside (a &&& b) v ↔ inside a v ∧ inside b v := by
  simp [inside,Bool.and_eq_true]

lemma inside_subset (a b : Nat) (h : a &&& b = a) (v : V) (hv : inside a v) : inside b v := by
  have hh : inside (a &&& b) v := by simpa [h] using hv
  exact (inside_and a b v).mp hh |>.2

def Clique (nb : V → Nat) (F : Finset V) : Prop :=
  ∀ v ∈ F, ∀ w ∈ F, v ≠ w → inside (nb v) w
end AtlasCoverage

namespace GeometryGraph
open AtlasCoverage

def pattern (r : V) : Fin 6 → Bool := fun i => r.val.testBit i.val

def before (r s : Fin 6 → Bool) : Prop :=
  ∀ i j, r i = true → s i = false → r j = false → s j = true → i < j

def beforeB (r s : V) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    if pattern r i && !(pattern s i) && !(pattern r j) && pattern s j then decide (i < j) else true

theorem beforeB_spec (r s : V) : beforeB r s = true ↔ before (pattern r) (pattern s) := by
  unfold beforeB before
  simp only [List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro h i j hi hj hk hl
    have hh := h i j
    simp [hi,hj,hk,hl] at hh
    exact hh
  · intro h i j
    split
    · rename_i hc
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc
      exact decide_eq_true (h i j hc.1.1.1 hc.1.1.2 hc.1.2 hc.2)
    · rfl

def adjB (r s : V) : Bool := decide (r ≠ s) && (beforeB r s || beforeB s r)

lemma uniform_implies_before (r s : Fin 6 → Bool)
    (h : ∀ i j k l : Fin 6, r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true → (i < j ↔ k < l)) :
    before r s ∨ before s r := by
  classical
  by_cases hp : before r s
  · exact Or.inl hp
  · right
    unfold before at hp ⊢
    push Not at hp
    obtain ⟨i,j,hi,hj,hk,hl,hij⟩ := hp
    intro a b ha hb hc hd
    have hne : a ≠ b := by
      intro he; subst b; rw [hb] at hd; contradiction
    have hiff := h i j b a hi hj hk hl hd hc hb ha
    have hn : ¬ b < a := fun hba => (not_lt_of_ge hij) (hiff.mpr hba)
    exact lt_of_le_of_ne (le_of_not_gt hn) hne

-- A compact encoding of the 64 Boolean patterns. Its inverse is verified
-- by finite kernel reduction, rather than relying on the external enumerator.
def maskNat (r : Fin 6 → Bool) : Nat :=
  (if r 0 then 1 else 0) + (if r 1 then 2 else 0) + (if r 2 then 4 else 0) +
  (if r 3 then 8 else 0) + (if r 4 then 16 else 0) + (if r 5 then 32 else 0)

lemma maskNat_lt (r : Fin 6 → Bool) : maskNat r < 64 := by
  unfold maskNat
  split <;> split <;> split <;> split <;> split <;> split <;> decide

def encode (r : Fin 6 → Bool) : V := ⟨maskNat r, maskNat_lt r⟩

lemma encode_pattern : ∀ r : Fin 6 → Bool, pattern (encode r) = r := by
  decide +kernel

def neighborsArray : Array Nat := #[18446744073709551614, 18446744073709551613, 15987178197214944731, 18446744073709551607, 17433981653976478191, 17578661999652631515, 15408456814510331327, 18446744073709551487, 18375248338686705407, 18375811297230192043, 15926378674518350799, 18379189048491112335, 17370930297105936383, 17524617979477875643, 15372427467727159295, 18446744073709518847, 18446462607322710015, 18446462615912557227, 15986934277432134863, 18446462667451762831, 17433715709601378559, 17578393993691766971, 15408222068776354047, 18446463698236047615, 18374969062733119487, 18375534220277427115, 15926141179986431951, 18378925165574590351, 17370684006483361791, 17524406872851594171, 15372286729880862719, 18446744071562067967, 18446744069414584319, 18446744063687961259, 15987178188338678991, 18446744037345495183, 17433981645369700607, 17578661895175446715, 15408456719667347711, 18446743521814675711, 18375248330096705535, 18375809818335161259, 15926377342792945615, 18379180800156405647, 17370929120267010047, 17524592173918501819, 15372404008257912831, 18446603334073778175, 18446462598732840959, 18446087303058926251, 15986596495148174543, 18444360948971964559, 17433417664625111295, 17571815098832101563, 15402241455317565695, 18410575636583121151, 18374686479671623679, 18278892266421201835, 15839106905937006543, 17838634495789469583, 17293822569102704639, 15833455329934031803, 13835058055282163711, 9223372036854775807]
def neighbors (v : V) : Nat := neighborsArray[v.val]?.getD 0

-- Independently checked exact adjacency table (64² entries).
theorem neighbors_exact (r : V) : ∀ s : V, (neighbors r).testBit s.val = adjB r s := by
  fin_cases r <;> decide +kernel

lemma neighbors_sym (r s : V) : inside (neighbors r) s ↔ inside (neighbors s) r := by
  simp only [inside,neighbors_exact,adjB,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  tauto

lemma neighbors_self (r : V) : ¬ inside (neighbors r) r := by
  simp [inside,neighbors_exact,adjB]

lemma neighbors_of_uniform (r s : V) (hne : r ≠ s)
    (h : ∀ i j k l : Fin 6, pattern r i = true → pattern s i = false →
      pattern r j = false → pattern s j = true → pattern r k = true → pattern s k = false →
      pattern r l = false → pattern s l = true → (i < j ↔ k < l)) : inside (neighbors r) s := by
  have hu := uniform_implies_before (pattern r) (pattern s) h
  rw [inside,neighbors_exact,adjB,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beforeB_spec,beforeB_spec]
  exact ⟨hne,hu⟩

end GeometryGraph


namespace GeometryPacked
open AtlasCoverage GeometryGraph

structure MaskAtlas where
  size : Nat
  get : Nat → Nat
end GeometryPacked

namespace GeometryWitness
def unionBits : List Nat → Nat
  | [] => 0
  | x::xs => (2^x) ||| unionBits xs

lemma unionBits_spec (xs : List Nat) (i : Nat) : (unionBits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih =>
    rw [unionBits,Nat.testBit_lor,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

end GeometryWitness

namespace GeometryClosure
open AtlasCoverage GeometryGraph GeometryPacked

def codeIndex (code : Nat) := code &&& 1023

def codeRest (code : Nat) := code >>> 10

def neighborsPlus (nb : V → Nat) (C : Nat) (v : V) : Nat := add (C &&& nb v) v

def checkEntries (nb : V → Nat) (atlas : MaskAtlas) (C : Nat) : List V → Nat → Bool
  | [],code => decide (code = 0)
  | v::vs,code =>
    let B := neighborsPlus nb C v
    let i := codeIndex code
    (decide (i < atlas.size) && decide (B &&& atlas.get i = B)) && checkEntries nb atlas C vs (codeRest code)

theorem checkEntries_sound (nb : V → Nat) (atlas : MaskAtlas) (C : Nat) (vs : List V) (code : Nat)
    (h : checkEntries nb atlas C vs code = true) (v : V) (hv : v ∈ vs) :
    ∃ i, i < atlas.size ∧ neighborsPlus nb C v &&& atlas.get i = neighborsPlus nb C v := by
  induction vs generalizing code with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [checkEntries,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hv with rfl|hm
    · exact ⟨codeIndex code,h.1.1,h.1.2⟩
    · exact ih _ h.2 hm

def outside (C : Nat) : List V := (List.finRange 64).filter fun v => !C.testBit v.val

def checkClosureRow (nb : V → Nat) (atlas : MaskAtlas) (i code : Nat) : Bool :=
  decide (i < atlas.size) && checkEntries nb atlas (atlas.get i) (outside (atlas.get i)) code

theorem checkClosureRow_sound (nb : V → Nat) (atlas : MaskAtlas) (i code : Nat)
    (h : checkClosureRow nb atlas i code = true) (v : V) (hnot : ¬ inside (atlas.get i) v) :
    ∃ j, j < atlas.size ∧ ∀ w, inside (neighborsPlus nb (atlas.get i) v) w → inside (atlas.get j) w := by
  simp only [checkClosureRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm : v ∈ outside (atlas.get i) := by simpa [outside,inside] using hnot
  obtain ⟨j,hj,he⟩ := checkEntries_sound nb atlas _ _ _ h.2 v hm
  exact ⟨j,hj,fun w hw => inside_subset _ _ he w hw⟩

end GeometryClosure

namespace GeometrySym
open AtlasCoverage GeometryGraph GeometryPacked GeometryClosure GeometryWitness

def moveMask (M p q r d : Nat) : Nat := ((M &&& p) <<< d) ||| ((M &&& q) >>> d) ||| (M &&& r)
def reverseLabelMask (M : Nat) : Nat :=
  moveMask (moveMask (moveMask M 0xaaaaaaaa 0x5555555500000000 0xaaaaaaaa55555555 31)
    0xcccc0000cccc 0x3333000033330000 0xcccc3333cccc3333 14)
    0xf000f000f000f0 0xf000f000f000f00 0xf00ff00ff00ff00f 4
def complementMask (M : Nat) : Nat :=
  moveMask (moveMask (moveMask (moveMask (moveMask (moveMask M
    0x5555555555555555 0xaaaaaaaaaaaaaaaa 0 1)
    0x3333333333333333 0xcccccccccccccccc 0 2)
    0xf0f0f0f0f0f0f0f 0xf0f0f0f0f0f0f0f0 0 4)
    0xff00ff00ff00ff 0xff00ff00ff00ff00 0 8)
    0xffff0000ffff 0xffff0000ffff0000 0 16)
    0xffffffff 0xffffffff00000000 0 32

def revV (v : V) : V := encode (fun i => pattern v ⟨5-i.val,by omega⟩)
def compV (v : V) : V := ⟨63-v.val,by omega⟩

-- Each fixed bit permutation is proved on symbolic M, not enumerating M.
-- Split sequentially into the 64 possible output bit indices.
def swap05 (v : V) : V := ⟨if v.val.testBit 0 = v.val.testBit 5 then v.val else v.val ^^^ 33,by
  have h : ∀ v : V, (if v.val.testBit 0 = v.val.testBit 5 then v.val else v.val ^^^ 33) < 64 := by decide +kernel
  exact h v⟩
def swap14 (v : V) : V := ⟨if v.val.testBit 1 = v.val.testBit 4 then v.val else v.val ^^^ 18,by
  have h : ∀ v : V, (if v.val.testBit 1 = v.val.testBit 4 then v.val else v.val ^^^ 18) < 64 := by decide +kernel
  exact h v⟩
def swap23 (v : V) : V := ⟨if v.val.testBit 2 = v.val.testBit 3 then v.val else v.val ^^^ 12,by
  have h : ∀ v : V, (if v.val.testBit 2 = v.val.testBit 3 then v.val else v.val ^^^ 12) < 64 := by decide +kernel
  exact h v⟩

set_option maxHeartbeats 10000000 in
theorem swap05_spec (M : Nat) (v : V) :
    inside (moveMask M 0xaaaaaaaa 0x5555555500000000 0xaaaaaaaa55555555 31) v ↔ inside M (swap05 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,swap05] <;> simp (config := { ground := true })


set_option maxHeartbeats 10000000 in
theorem swap14_spec (M : Nat) (v : V) :
    inside (moveMask M 0xcccc0000cccc 0x3333000033330000 0xcccc3333cccc3333 14) v ↔ inside M (swap14 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,swap14] <;> simp (config := { ground := true })

set_option maxHeartbeats 10000000 in
theorem swap23_spec (M : Nat) (v : V) :
    inside (moveMask M 0xf000f000f000f0 0xf000f000f000f00 0xf00ff00ff00ff00f 4) v ↔ inside M (swap23 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,swap23] <;> simp (config := { ground := true })

def flip0 (v : V) : V := ⟨v.val ^^^ 1,by
  have h : ∀ v : V, v.val ^^^ 1 < 64 := by decide +kernel
  exact h v⟩
set_option maxHeartbeats 10000000 in
theorem flip0_spec (M : Nat) (v : V) :
    inside (moveMask M 0x5555555555555555 0xaaaaaaaaaaaaaaaa 0 1) v ↔ inside M (flip0 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,flip0] <;> simp (config := { ground := true })

def flip1 (v : V) : V := ⟨v.val ^^^ 2,by
  have h : ∀ v : V, v.val ^^^ 2 < 64 := by decide +kernel
  exact h v⟩
set_option maxHeartbeats 10000000 in
theorem flip1_spec (M : Nat) (v : V) :
    inside (moveMask M 0x3333333333333333 0xcccccccccccccccc 0 2) v ↔ inside M (flip1 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,flip1] <;> simp (config := { ground := true })

def flip2 (v : V) : V := ⟨v.val ^^^ 4,by
  have h : ∀ v : V, v.val ^^^ 4 < 64 := by decide +kernel
  exact h v⟩
set_option maxHeartbeats 10000000 in
theorem flip2_spec (M : Nat) (v : V) :
    inside (moveMask M 0xf0f0f0f0f0f0f0f 0xf0f0f0f0f0f0f0f0 0 4) v ↔ inside M (flip2 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,flip2] <;> simp (config := { ground := true })

def flip3 (v : V) : V := ⟨v.val ^^^ 8,by
  have h : ∀ v : V, v.val ^^^ 8 < 64 := by decide +kernel
  exact h v⟩
set_option maxHeartbeats 10000000 in
theorem flip3_spec (M : Nat) (v : V) :
    inside (moveMask M 0xff00ff00ff00ff 0xff00ff00ff00ff00 0 8) v ↔ inside M (flip3 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,flip3] <;> simp (config := { ground := true })

def flip4 (v : V) : V := ⟨v.val ^^^ 16,by
  have h : ∀ v : V, v.val ^^^ 16 < 64 := by decide +kernel
  exact h v⟩
set_option maxHeartbeats 10000000 in
theorem flip4_spec (M : Nat) (v : V) :
    inside (moveMask M 0xffff0000ffff 0xffff0000ffff0000 0 16) v ↔ inside M (flip4 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,flip4] <;> simp (config := { ground := true })

def flip5 (v : V) : V := ⟨v.val ^^^ 32,by
  have h : ∀ v : V, v.val ^^^ 32 < 64 := by decide +kernel
  exact h v⟩
set_option maxHeartbeats 10000000 in
theorem flip5_spec (M : Nat) (v : V) :
    inside (moveMask M 0xffffffff 0xffffffff00000000 0 32) v ↔ inside M (flip5 v) := by
  fin_cases v <;> simp only [inside,moveMask,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,flip5] <;> simp (config := { ground := true })

theorem reverseLabel_spec (M : Nat) (v : V) :
    inside (reverseLabelMask M) v ↔ inside M (revV v) := by
  unfold reverseLabelMask
  rw [swap23_spec,swap14_spec,swap05_spec]
  have h : ∀ v : V, swap05 (swap14 (swap23 v)) = revV v := by decide +kernel
  rw [h]

theorem complement_spec (M : Nat) (v : V) :
    inside (complementMask M) v ↔ inside M (compV v) := by
  unfold complementMask
  rw [flip5_spec,flip4_spec,flip3_spec,flip2_spec,flip1_spec,flip0_spec]
  have h : ∀ v : V, flip0 (flip1 (flip2 (flip3 (flip4 (flip5 v))))) = compV v := by decide +kernel
  rw [h]

def symMask (g : Fin 4) (M : Nat) : Nat :=
  let M' := if g.val.testBit 0 then reverseLabelMask M else M
  if g.val.testBit 1 then complementMask M' else M'

def symV (g : Fin 4) (v : V) : V :=
  let v' := if g.val.testBit 1 then compV v else v
  if g.val.testBit 0 then revV v' else v'

theorem sym_spec (g : Fin 4) (M : Nat) (v : V) :
    inside (symMask g M) v ↔ inside M (symV g v) := by
  unfold symMask symV
  split <;> split <;> simp_all only [complement_spec,reverseLabel_spec]

def mul (g h : Fin 4) : Fin 4 := ⟨g.val ^^^ h.val,by
  have hb : ∀ g h : Fin 4, g.val ^^^ h.val < 4 := by decide +kernel
  exact hb g h⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem sym_mul (g h : Fin 4) (v : V) : symV (mul g h) v = symV g (symV h v) := by
  revert v
  fin_cases g <;> fin_cases h <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem rev_adj (v w : V) : inside (neighbors (revV v)) (revV w) ↔ inside (neighbors v) w := by
  unfold inside
  revert w
  fin_cases v <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem comp_adj (v w : V) : inside (neighbors (compV v)) (compV w) ↔ inside (neighbors v) w := by
  unfold inside
  revert w
  fin_cases v <;> decide +kernel

theorem sym_adj (g : Fin 4) (v w : V) : inside (neighbors (symV g v)) (symV g w) ↔ inside (neighbors v) w := by
  unfold symV
  split <;> split <;> simp_all only [rev_adj,comp_adj]

end GeometrySym

namespace GeometrySymCover
open AtlasCoverage GeometryGraph GeometryPacked GeometryClosure GeometryWitness GeometrySym

def expand (rep : MaskAtlas) : MaskAtlas :=
  ⟨rep.size * 4,fun i => symMask ⟨i%4, Nat.mod_lt _ (by decide)⟩ (rep.get (i/4))⟩

lemma expand_zero (rep : MaskAtlas) (i : Nat) : (expand rep).get (4*i) = rep.get i := by
  change symMask ⟨(4*i)%4,_⟩ (rep.get ((4*i)/4)) = rep.get i
  have h : (⟨(4*i)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := Fin.ext (by change (4*i)%4=0; omega)
  rw [h,show (4*i)/4=i by omega]
  rfl

theorem symmetric_atlas (rep : MaskAtlas) (h0 : 0 < rep.size)
    (hc : ∀ i, i < rep.size → ∃ code, checkClosureRow neighbors (expand rep) (4*i) code = true)
    (F : Finset V) (hF : Clique neighbors F) :
    ∃ i, i < rep.size ∧ ∃ g : Fin 4, ∀ w ∈ F, inside (rep.get i) (symV g w) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,h0,0,by simp⟩
  | @insert v F hv ih =>
    have hs : F ⊆ insert v F := Finset.subset_insert _ _
    have hF' : Clique neighbors F := fun x hx y hy hn => hF x (hs hx) y (hs hy) hn
    obtain ⟨i,hi,g,hcover⟩ := ih hF'
    by_cases hvc : inside (rep.get i) (symV g v)
    · exact ⟨i,hi,g,fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ hvc) (hcover w)⟩
    · obtain ⟨code,hcode⟩ := hc i hi
      have hn : ¬ inside ((expand rep).get (4*i)) (symV g v) := by rw [expand_zero]; exact hvc
      obtain ⟨j,hj,hjcover⟩ := checkClosureRow_sound neighbors (expand rep) (4*i) code hcode (symV g v) hn
      have hj' : j/4 < rep.size := by change j < rep.size*4 at hj; omega
      let g' : Fin 4 := ⟨j%4,Nat.mod_lt _ (by decide)⟩
      refine ⟨j/4,hj',mul g' g,?_⟩
      intro w hw
      have htarget : inside ((expand rep).get j) (symV g w) := by
        apply hjcover
        rw [expand_zero]
        rcases Finset.mem_insert.mp hw with rfl|hw
        · exact (inside_add _ _ _).mpr (Or.inr rfl)
        · apply (inside_add _ _ _).mpr
          exact Or.inl ((inside_and _ _ _).mpr ⟨hcover w hw,(sym_adj g v w).mpr (hF v (Finset.mem_insert_self _ _) w (hs hw) (fun e => hv (e ▸ hw)))⟩)
      change inside (symMask g' (rep.get (j/4))) (symV g w) at htarget
      rw [sym_mul]
      exact (sym_spec _ _ _).mp htarget

def coord (g : Fin 4) (i : Fin 6) : Fin 6 := if g.val.testBit 0 then ⟨5-i.val,by omega⟩ else i

theorem sym_pattern (g : Fin 4) (v : V) (i : Fin 6) :
    pattern (symV g v) (coord g i) = if g.val.testBit 1 then !pattern v i else pattern v i := by
  revert v i
  fin_cases g <;> decide +kernel

def pol (g : Fin 4) (n : ℤ) : ℤ := if g.val.testBit 1 then -n else n

lemma abs_pol (g : Fin 4) (n : ℤ) : |pol g n| = |n| := by
  unfold pol
  split <;> simp

def Realizes (F : Finset V) : Prop :=
  ∃ u a : Fin 6 → ℤ, (∀ i, |u i| ≤ 40 ∧ |a i| ≤ 62000) ∧
  ∀ p ∈ F, ∃ v b : ℤ, |v| ≤ 20000 ∧ |b| ≤ 400000 ∧
    ∀ i, (pattern p i = true → 0 < a i + b + u i*v) ∧
         (pattern p i = false → a i + b + u i*v < 0)

end GeometrySymCover

namespace GeometryDirect
open AtlasCoverage GeometryGraph GeometryPacked GeometryClosure GeometryWitness GeometrySym GeometrySymCover

structure Lines where
  slopes : List ℤ
  intercepts : List ℤ
  samples : List (Nat × ℤ × ℤ)

def U (w : Lines) (i : Fin 6) : ℤ := w.slopes[i.val]?.getD 0
def A (w : Lines) (i : Fin 6) : ℤ := w.intercepts[i.val]?.getD 0
def scoreD (w : Lines) (r : Nat × ℤ × ℤ) (i : Fin 6) : ℤ :=
  A w i + r.2.2 + U w i * r.2.1
def checkDRow (w : Lines) (r : Nat × ℤ × ℤ) : Bool :=
  decide (|r.2.1| ≤ 20000 ∧ |r.2.2| ≤ 400000) &&
  (List.finRange 6).all (fun i => if r.1.testBit i.val then decide (0 < scoreD w r i) else decide (scoreD w r i < 0))
def checkD (M : Nat) (w : Lines) : Bool :=
  ((List.finRange 6).all fun i => decide (|U w i| ≤ 40 ∧ |A w i| ≤ 62000)) &&
  decide (M = unionBits (w.samples.map Prod.fst)) && w.samples.all (checkDRow w)

theorem checkD_sound (M : Nat) (w : Lines) (h : checkD M w = true) :
    (∀ i, |U w i| ≤ 40 ∧ |A w i| ≤ 62000) ∧
    ∀ p : V, inside M p → ∃ v b : ℤ, |v| ≤ 20000 ∧ |b| ≤ 400000 ∧
      ∀ i : Fin 6, (pattern p i = true → 0 < A w i + b + U w i*v) ∧
        (pattern p i = false → A w i + b + U w i*v < 0) := by
  simp only [checkD,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨?_,?_⟩
  · intro i
    exact of_decide_eq_true (List.all_eq_true.mp h.1.1 i (by simp))
  · intro p hp
    have hpat : p.val ∈ w.samples.map Prod.fst := by
      apply (unionBits_spec _ _).mp
      rw [← h.1.2]
      exact hp
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hpat
    have hrow := List.all_eq_true.mp h.2 r hr
    have hh := Bool.and_eq_true_iff.mp hrow
    have hbd : |r.2.1| ≤ 20000 ∧ |r.2.2| ≤ 400000 := of_decide_eq_true hh.1
    refine ⟨r.2.1,r.2.2,hbd.1,hbd.2,?_⟩
    intro i
    have hi := List.all_eq_true.mp hh.2 i (by simp)
    rw [he] at hi
    constructor
    · intro hp'; have ht : p.val.testBit i.val = true := hp'
      simp only [ht,if_true] at hi
      exact of_decide_eq_true hi
    · intro hp'; have ht : p.val.testBit i.val = false := hp'
      simp only [ht,Bool.false_eq_true,if_false] at hi
      exact of_decide_eq_true hi

theorem direct_realizes (F : Finset V) (M : Nat) (w : Lines) (g : Fin 4)
    (hcode : checkD M w = true) (hcover : ∀ p ∈ F, inside M (symV g p)) : Realizes F := by
  obtain ⟨hbd,hrows⟩ := checkD_sound M w hcode
  refine ⟨fun i => pol g (U w (coord g i)),fun i => pol g (A w (coord g i)),?_ ,?_⟩
  · intro i
    simp only [abs_pol]
    exact hbd (coord g i)
  · intro p hp
    obtain ⟨v,b,hv,hb,hs⟩ := hrows (symV g p) (hcover p hp)
    refine ⟨v,pol g b,hv,by simpa only [abs_pol] using hb,?_⟩
    intro i
    have hh := hs (coord g i)
    rw [sym_pattern] at hh
    unfold pol
    by_cases h : g.val.testBit 1 = true
    · simp only [h,if_true] at hh ⊢
      constructor <;> intro hp'
      · have hn := hh.2 (by simp [hp'])
        rw [neg_mul,← neg_add,← neg_add]
        exact neg_pos.mpr hn
      · have hn := hh.1 (by simp [hp'])
        rw [neg_mul,← neg_add,← neg_add]
        exact neg_lt_zero.mpr hn
    · simp only [if_neg h] at hh ⊢
      exact hh

end GeometryDirect

namespace GeometrySymData
open AtlasCoverage GeometryGraph GeometryPacked GeometryClosure GeometryWitness GeometrySym GeometrySymCover

def maskChunks : Array Nat := #[0xd1010001dd0d888fd1010001dd058c8fd1010001dd018f8bd1010001dd018d8fd1010001d5cf808bd1010001d5cd808fd1010001d5c580cfd1010001d545c0cfd1010001d505cc8fd1010001d501cf8bd1010001d501cd8fd1010001d1fb808bd1010001d1f380abd1010001d1f180bbd1010001d1df808bd1010001d1dd808fd1010001d1d580cfd1010001d1d180fbd1010001d1d180dfd1010001d155c0cfd1010001d151c0fbd1010001d151c0dfd1010001d111f0bbd1010001d111d0fbd1010001d101fb8bd1010001d101f3abd1010001d101f1bbd1010001d101df8bd1010001d101dd8fd1010001d101d5cfd1010001d101d1fbd1010001d101d1df, 0xd1010101d100f3abd1010101d100f1bbd1010101d100df8bd1010101d100dd8fd1010101d100d1fbd1010001fb8b808bd1010001fb0b888bd1010001fb038a8bd1010001fb018b8bd1010001f3ab808bd1010001f3a380abd1010001f323a0abd1010001f303aa8bd1010001f303a2abd1010001f301ab8bd1010001f301a3abd1010001f1bb808bd1010001f1b380abd1010001f1b180bbd1010001f133a0abd1010001f131a0bbd1010001f111b0bbd1010001f101bb8bd1010001f101b3abd1010001f101b1bbd1010001df8b808bd1010001df0b888bd1010001df038a8bd1010001df018b8bd1010001dd8f808bd1010001dd8d808fd1010001dd0f888b, 0xd101d1018000df8bd101d1018000dd8fd101d1018000d5cfd101d1018000d1fbd101d1018000d1dfd1015505c000cc8fd1015501c000cf8bd1015501c000cd8fd1015101c000fb8bd1015101c000df8bd1015101c000dd8fd1011111f000b0bbd1011101f000bb8bd1011101f000b3abd1011101f000b1bbd1011101d000fb8bd1011101d000f3abd1011101d000f1bbd1011101d000df8bd1011101d000dd8fd1010101fb008b8bd1010101f300ab8bd1010101f300a3abd1010101f100bb8bd1010101f100b3abd1010101f100b1bbd1010101df008b8bd1010101dd008f8bd1010101dd008d8fd1010101d500cf8bd1010101d500cd8fd1010101d100fb8b, 0xd101df0b8000888bd101df0380008a8bd101df0180008b8bd101dd8d8000808fd101dd0f8000888bd101dd0d8000888fd101dd0580008c8fd101dd0180008f8bd101dd0180008d8fd101d5cd8000808fd101d5c5800080cfd101d5458000c0cfd101d5058000cc8fd101d5058000c4cfd101d5018000cf8bd101d5018000cd8fd101d5018000c5cfd101d1f3800080abd101d1f1800080bbd101d1dd8000808fd101d1d5800080cfd101d1d1800080fbd101d1d1800080dfd101d1558000c0cfd101d1518000c0fbd101d1518000c0dfd101d1118000f0bbd101d1118000d0fbd101d1118000d0dfd101d1018000fb8bd101d1018000f3abd101d1018000f1bb, 0xd111d0118000f0bbd111d0118000d0fbd111d0118000d0dfd1110011f0b080bbd1110011d0f080bbd1110011d0d080fbd1110011d0d080dfd1110001f0b380abd1110001f0b180bbd1110001d0f380abd1110001d0f180bbd1110001d0dd808fd1110001d0d580cfd1110001d0d180fbd1110001d0d180dfd101fb0b8000888bd101fb0380008a8bd101fb0180008b8bd101f3a3800080abd101f3238000a0abd101f3038000aa8bd101f3038000a2abd101f3018000ab8bd101f3018000a3abd101f1b3800080abd101f1b1800080bbd101f1338000a0abd101f1318000a0bbd101f1118000b0bbd101f1018000bb8bd101f1018000b3abd101f1018000b1bb, 0xd151c0d5800080cfd151c0d1800080fbd151c0d1800080dfd151c0558000c0cfd151c0518000c0fbd151c0518000c0dfd1510055c0c080cfd1510051c0c080fbd1510051c0c080dfd1510011c0f080bbd1510011c0d080fbd1510011c0d080dfd1510001c0f380abd1510001c0f180bbd1510001c0dd808fd1510001c0d580cfd1510001c0d180fbd1510001c0d180dfd111f0b3800080abd111f0b1800080bbd111f0338000a0abd111f0318000a0bbd111f0118000b0bbd111d0f3800080abd111d0f1800080bbd111d0dd8000808fd111d0d5800080cfd111d0d1800080fbd111d0d1800080dfd111d0558000c0cfd111d0518000c0fbd111d0518000c0df, 0xd501c5458000c0cfd501c5058000cc8fd501c5058000c4cfd501c5018000cd8fd501c5018000c5cfd5010001cd8d808fd5010001c5cd808fd5010001c5c580cfd1f3000180a380abd1f1001180b080bbd1f1000180b380abd1f1000180b180bbd1dd0001808d808fd1d5000180cd808fd1d5000180c580cfd1d180d1800080dfd1d100d1808080fbd1d100d1808080dfd1d1005180c080fbd1d1005180c080dfd1d1001180f080bbd1d1001180d080fbd1d1001180d080dfd1d1000180f380abd1d1000180f180bbd1d1000180dd808fd1d1000180d580cfd1d1000180d180fbd1d1000180d180dfd1550001c0cd808fd1550001c0c580cfd151c0f1800080bb, 0xdd8d0001808d808fdd018d0180008d8fd5cd0001808d808fd5c5000180cd808fd5c5000180c580cfd5050001cc8d808fd5050001c4cd808fd501cd0580008c8fd501cd0180008d8fd501c5c5800080cf]
def rep : MaskAtlas := ⟨234,fun i => ((maskChunks[i/32]?.getD 0) >>> (64*(i%32))) &&& (2^64-1)⟩
def cChunk0 : List (Nat × Nat) := [(0,0x5b70d0d5a5c30717740dd30415b96c27600055dc125b5015a4235b40456f11402270700a48c0d0281200910030110140300804004), (1,0x5b70d0d5a5c410d774f15b8416c570466003e5dc125b53b1a8455b43d40211437270700a4c00e02c1202010030130140300806000), (2,0x5b70d0d5a5c30715d80dd30415b9742a600095dc125b5085a42342b0456f11402270700a48c0d0281200910031110140301001000), (3,0x9d70d9168dc30715d80dd36519d978552084c1dc581f43c16f2342b0457b5a00f290701508c0d028120091f05c2001c0400801000), (4,0x9d7259968d5b8715d80d9da51a657c562084d1e0591f43d0022342b0440f5a073290741608c0d028120091f05c2401c020180000c), (5,0x5b70d0d5a5c410d775315b8416c580516004e1dc125b53e1a8455f54d40211443270700a4c00e02c2b024100302c01c0201801000), (6,0x63725995a5c410d775315b8416c584546044f1e0591b53f037454434d4021148728074160c00e02c2b024100303201c0400405000), (7,0x9d7259968d5b871775319da51a658857208501e05922440002234434d40f5a07f29074160c40d0282b0241f05c33010000180500c), (8,0x5d5a60d5a5c410d774f15b8416c570466003e40b124673b1a8455b43d402114372a0700a4c00e02c120400c04c0900c0201801009), (9,0x5d5a60d5a5c410d775315b8416c580516004e00b1246b3e1a8455f54d402114432a0700a4c00e02c2b0400c0b0070080601408009), (10,0x5d70d195a5c307177455d30695b96c27600055771242a015a4235b41656f1b4022a0701808c0d04810030110240240c020100002c), (11,0x5d5a6195a5c410d775055b8696c570466003e40b124673b1a8455b4424021b4372a070180c00e04810030130240800c0201801028), (12,0x5d715195a5c50797745dd30695b96c27432055771242a015a42342b1656f1b4022a0781808c0f048100440900917031040000b028), (13,0xdb795d81a6c32b8d4244d33045b96c27600055771242a01738b7313991736ec072d08419098120400f0440a0240240c0201000038), (14,0xdb5a6d8381c42bcd42485bb04d7170466003e40b124673b33cb83139a0076ec3b2d084190d4120400f04c0b0240800c0201801034), (15,0x7cb95d81a6c52c077a4cd33045b96c27432055771242a015ab6ec2f9917387c072d0841909812040110300900917031040000e034)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk0_ok : cChunk0.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk1 : List (Nat × Nat) := [(16,0x7cb95d91a6c62c477a50d33085b96c27432055771242a015736ec2f9918385c172f0841a098140440c0240247c0c4100003c0e034), (17,0x7ca1a8d9a68ea3e77a4280a2a5b802274320540b1242a014076ec2f9901785c9f2f0881b098140302c00920031240000f04c0d040), (18,0xdb5a68db81c72c8d42545ba2ad7170466003e40b124673b313b831f9b0076ec4b2d084190d41403c1302c2b02003008060040e034), (19,0xdd5a68db81c82ccd52585ba2ad70374643f3e40b124673b03bb804b9b0076ecb72e0881b0d4140440b0b008080020c80103812034), (20,0x7c9a68d9d67d9fa779fe5ba2a6f802274320540b1242a014076ec4b9b01785caf2f0881b0d8110282c00920008240000d04c12040), (21,0x9d70d9168dc30715d80dd36519d978552084c1dc955f44116f2342b0457b7fc0f2907023064180480247c170800700c1602901000), (22,0x9d7259968d5b8715d80d9da51a657c562084d1e09b5f4420022342b0440f7fc732907423064180480247c17090070100a41800054), (23,0x9d7159368dc50795d85dd36519d9785505f4c1dc7fc574116f2342b0457b90c0f2907823064180480c07c2001c030581503101000), (24,0x5b715195a5c50795d85dd30695b96c27432055771242a0b5a42342b1656f1b4022707823064120301a06c0500017031160290b028), (25,0x6cb95d81a6c52c05da4cd33655b96c27432055771242a0b5ab6ec2f991738dc072d084260480f0681b0600500017031160290e034), (26,0x6cb95d91a6c62c45da50d338c5b96c27432055771242a0b5736ec2f991838cc172f084260501006c180140007c0c4580a4640e034), (27,0x6ca1a8d9a688a2a5da4280a325b802274320540b1242a0b4076ec2f990178cc9f2f08826050110602c00020031240291904c0d068), (28,0xba70dae6f5c30715d80dd36c59d978552084c351b27014316f2342b0457f7ec133708c21060120091f078200540700c1d02901000), (29,0xba725b46f55b8715d80d9dac5ba97c562084d359b6701440022342b044137ec773708c21060120091f07824058070100a41800070), (30,0xa6b15b068ec50795d85dd36c59d9785505f4c1e37ec5b4316f2342b0457f8fc133708c21060120301f0801701c030741c03101000), (31,0xa6b45c168ec62c45da50d37099d9785505f4c17f7ec5b4316f2342b0458b8bc1f3909421068140402005c0700c1e0741c03101000)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk1_ok : cChunk1.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk2 : List (Nat × Nat) := [(32,0xa6ab2ada8e80a2a5da42a9aae9d80f5505f4c0137ec5b430022342b0441f8bca7390942206c14044170cc03078240700c44c0007c), (33,0x6cb95da1a6c62c45da50e77906396c274320557f7ec5b431736ec2f991878ac1b3a0981a050100880c4140007c1e0741c0640e034), (34,0x6ca1a879a680a2a5da4283a166380227432054137ec5b430076ec2f9901b8aca33a0981b050110312c00020078240701904c0d084), (35,0xba731b76f55b8715d80d9daaeba97c562084d326b6701450022342b044137ec8f37098180d0024941e090160c4040740a4c000070), (36,0xbc702b96f65b9fa5d9699daaeba8735607b4d077b648f450022342b044137ecdf380981b0d01109420058330101d08c0a4c800070), (37,0xa6a9ea8a8e5b9fa5d9ee9daaea080f5505f4c0137ec8f450022342b0441f8bcc7390981b0d811080150cc030702408c0a4c80007c), (38,0x6c9b66e9a65b9fa5d9ee63a166680227432054137ec8f450076ec2f9901b8acc33a06c360442202932000250702408c190d40d084), (39,0x5b70d0d5a5c410d775555b8416c58051601511dc125b5461a8455f5540021144737029300b40b0ac2a0bc0c0b0050a4020a001000), (40,0x63725995a5c410d775555b8416c5845460d521e0591b54703745447540021148b37058300b40b0ac2a0bc0c0c8060a40400427000), (41,0x9d7259968d5b871775559da51a6588572a5531e05929d48002234475400f5a08337058310b40a0ac2a0e4170cc07010000a02700c), (42,0x5d5a60d5a5c410d775555b8416c580516015100b1246f461a8455f5564021144737029300b40b0ac2f0302c024290082809c08009), (43,0x6f5a60d5d5c72c8775615b84176580516015100b1246f461a8455f5594021145337029340b4120bc0c0b0090a8290082809c08009), (44,0x725a66e9d5c82cc795695ba1676443514475100b1246f460374545359402114bf3806c340b8130bc110242a0cc020c8270202b009), (45,0xdb5a66eb81c72c8e165c5ba16dd970466015100b1246f46313b83239c0076ec4f3a064350482f03c2e0202b0a8290082809c0e034), (46,0xdd5a66eb81c82cce26605ba16dd837464475100b1246f4603bb804f9c0076ecbb3a06c3504c2f044080b02a0cc020c8270382d034), (47,0x7c9a66e9d6779fa799ee5ba1672802274475100b1246f460076ec4f9c01785cb33a06c36050110092c0a8390083209c0d0b82d040)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk2_ok : cChunk2.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk3 : List (Nat × Nat) := [(48,0x66731b75a5c410d775555b8416c5845460d521e0591b54903745447540021149b3708c3502c340a83603032018280c40400427000), (49,0xa0731b768d5b871775559da51a6588572a5531e05929d4a002234475400f5a0973708c35028340a83905c3301c29010000c02700c), (50,0x686f6b95adc82cc795695ba166c4875448b520735909b490374544754002114eb380903504c340b036044060a0330103000427000), (51,0xa26f6b96955b9fa795699daaea647f5708353073590974a002234475400f5a0e73809035044340b039080070a4040c4000c82700c), (52,0x745a66e9d5c82cc795695ba1676443514475100b1249b490374545359402114db380903504c2c0d811014270cc020c8300042b000), (53,0xdf5a66eb81c82ccdda605ba16df837464475100b1249b4903bb804f9c0076ecd73a098130b836044010d0270cc020c8300382d034), (54,0x769a66e9d66f9fa729ee5ba1674802274475100b12493490076ec4f9c01785cd33a098140bc110003409c39008320c00d0d42d040), (55,0xba731b76f55b871729559daaebc97c562a553326b67014b00223447540137ec93230e80a0d02a0e41e0e0040c429074000c027070), (56,0xbc6f6b96fd5b9fa729699daaebc8735608353077b64934b00223447540137ece3240e8110d02c0e420010330a41d0dc000c827070), (57,0xa6a8ea8a965b9fa729ee9daaea280f55083530137ec934b002234475401f8bccf250e8110d82f080030cc29070380dc000c82707c), (58,0x6c9a66e9ae5b9fa729ee63a166880227447510137ec934b0076ec4f9c01b8accb26044360bc220003209c39070380dc0d0d42d084), (59,0x5c7110e5a9c410d774f1008410dd70466003e5dc125b56a1256d0fd0d84d6e1184302d490380b048080400c04c010f83c0213f005), (60,0x9e711926915bc710280d5edef03d78552084c1dc581f4690c1198197a1687b12043104450340a0480247c17080031003d0213b005), (61,0x9e7299a691008710280d03def1cd7c562084d1e0591f40d8c1198197a1687e12044108450340a0480247c1709004100084fc014f0), (62,0x5c7110e5a9c3d0d775310084110d80516004e1dc125b56a1258413d0d84d6e5184302d490380b0ac090400c0b005100084fc3b005), (63,0x647299a5a90dd0d10d310084121d84546044f1e0591b56a1258413d0d84d6e51c44108490380b0ac090400c0c8061003d0ec3e005)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk3_ok : cChunk3.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk4 : List (Nat × Nat) := [(64,0x9e7299a6910087110d3103def1fd8857208501e0592240d8c18413d7a1688b120441084a0340a0ac0907c170cc070f4014fc3e0f0), (65,0x9e711926915bc710280d5edff03d78552084c1dc955f4690c1198197a2597b1204311419060120091f05c20054400f04202d3b005), (66,0x9e7299a691008710280d03dff1cd7c562084d1e09b5f40d8c1198197a2597e1204411419060120091f05c24058400f40b4fc01504), (67,0xbb711af6f95bc710280d5fdfb04d78552084c351b2701690c119819d76cd9992c45084180480247c1e0801c104400f04402d3b005), (68,0xbb729b56f9008710280d04dfb1dd7c562084d359b67010d8c11981999acdb492c45084180480247c1e0901d108400f40b4fc0150c), (69,0xbb735b86f9008710280d04dfb23d7c562084d326b67010d8c11981999acdb792c2606034009250782408c421283d1100b5240150c), (70,0x5c7110e5a9c3d0d775550084111d8051601511dc125b56a125885500d84d6e52c0b5242d02c2b0a82f0302c09c3e1200851c3b005), (71,0x647299a5a90dd0d11d550084122d845460d521e0591b56a125885500d84d6e52c421242d02c2b0a82f030320a03f1203d0ec46005), (72,0x9e7299a6910087111d5503def20d88572a5531e05929d0d8c1885507a168a852c421282d0282b0a83905c330a4400f40151c460f0), (73,0x67735b85a90dd0d11d550084126d845460d521e0591b56a125885500d84d6e52c450d40b0d02a0d80c0c8300fc471283d0ec46005), (74,0xa1735b86910087111d5503def25d88572a5531e05929d0d8c1885507a168a852c450d40a0d02a0e4170cc31100480f401524460f0), (75,0xbb735b86f90087111d5504dfb24d7c562a553326b67010d8c18855099acdb99143a028340a839078380dc3d12848110015244610c), (76,0x9f711926915bc710281d5edef03d7855208771607d1a43046a065e85a1ec5310c411143c0340a0480247c17080031404d0253e415), (77,0x9f7299a691008710281d03def1cd7c56208781647d0423046a065e85a1f853110421143d0340a0480247c17090041400953c05530), (78,0x6070e0e5a9c3d0d775410084110d8051600770ad845a8496104f4422c6145110c0b5243e0380b0ac090400c0b0051400953c3e415), (79,0x6570e9a5a90dd0d10d410084121d845460478164845a8496104f4422c61552110421243f0380b0ac090400c0c8061404d0f94e015)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk4_ok : cChunk4.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk5 : List (Nat × Nat) := [(80,0x9f70e9a6910087110d4103def1fd88572087816489042306104f5e85a22c5311042128400340a0ac0907c170cc071340553c4e130), (81,0x6070e0e5a9c3d0d7755d0084111d8051601770ad845a849621540422c6154b02d491182d02c2b0a82f0302c09c4e14c095483e415), (82,0x6570e9a5a90dd0d11d5d0084122d845460d78164845a849621540422c6154b1084911c2d02c2b0a82f030320a04f14c4d0f951015), (83,0x9f70e9a6910087111d5d03def20d88572a578164aa44230621541e85a2ad4b1084a1202d0282b0a83905c330a4501340554851130), (84,0x614360e5a9c3d117855d0084111d9452605108ad845a849621218c98a52c0b5244627042565564bc0c0b02713d53025521443f419), (85,0x9f711976915bcdd028a55edef03d78821dc581f4690c11b8a17a1687b14c4c10c411143c0340a0480247c170800315c560a94649d), (86,0x9f7299c691008dd028a503def1cd7c821e0591f4118c11b8a17a1687e14c4d110421143d0340a0480247c170900415c2a55127554), (87,0x9f70e9c691008dd10d4d03def1fd88821e059224118c1841497a1688b14c5011042128400340a0ac0907c170cc071582755151554), (88,0x9f71d976915bcdd028a55edef03dc0821dc7d1d43446e285e85a1ec53130b2655450f00d028120091f05c2000c57154590ad4649d), (89,0x9f72d9c691008dd028a503def1cdc4821e07d0523446e285e85a1f853134b666d450f40d028120091f05c24010571582b55127560), (90,0x94b21986465bce1028cd5edef03dcc821e47d1d43446e325e87b14c4c2cd965143c1bb1b4480262f90c800315c55164580b14649d), (91,0xe9ba0db30ed02e8c3e745bdb300a00771bc7d1a4661b4631b068046275440550c0b514014340a048024400c044001805e1745f170), (92,0xe9b0edb396ceeecc3e78009b30de00771bc881a8671b464046681b8465443e50c0b5243b0380b048080170c04c011805e1746116c), (93,0xd3ba0db30e69db302a745bdf300a00771bc7d1a46606e631b0720462a5440950c0b514084340a048024400c444021805e17c5c16c), (94,0xd3ba0dc30e5bdb302a745edeb03e08771c07d1a46606e631e8731ec5514c4c10c411143c0340a0480247c17080031885f1745c16c), (95,0xd3b52d7b0e009b302a7403deb1ce08781c47d0466606e631e8731f85614c4d110421143d0070a0480241f17090041885d1845b178)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk5_ok : cChunk5.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk6 : List (Nat × Nat) := [(96,0xe9b0ed7b96c3eecc6e7c009b310e00771bc881a8672106504668214515444e10c0b5243e0380b0ac090170c0b0051885d1845c16c), (97,0xe7b0ed7b960deec10e7c009b321e04781c4881a8672106504668228545484f110421243f0380b053090170c0c8061885f1706016c), (98,0xd3b0ed7b46009b310e7c03deb1fe08781c48904666210651e87322c5714c5011042128400070a0530901f170cc0717c5b18460178), (99,0xe7f6fdb036d02e8c3e745bdb300a0c771bc119a4661b46c1a0228a1540194302d4500599059594111003011000651785d17c5b190), (100,0xe7c36db362ceeecc3e78009b30de0c119bc881a8671b4229a06e11d540fd4302d490ec9a109594f505c3013004651785d1845c18c), (101,0xe7c36d7b67c3eecc6e7c009b310e0c119bc881a867210229a0851495413d4302d490f89a1095953505c302c01462174611806418c), (102,0xe5f6fdf036d02e8c3e805bdb300a0c771d0119a46d1b06809a305500650c0b514016dc23565044400c04400194631785d17c5b19c), (103,0xe5c36df362ceeecc3e84009b30de0c119d0881a86d09a681b8495503f50c0b5243b2e0455653d4170c04c01194641785d1845c198), (104,0x21b6fdf036bdef01ca885bdb30088a791d0119ac269b03a8c954019b344d45005b90915941160c45110006518c731c85f16c67198), (105,0xe5f6fe0036d02f4c3e8c5bdaf00a187c1d4119b46c1ac268c1540194302d45005ce08d59411100301100066194631785d17c5b1a8), (106,0xe5c36e0362ceef8c3e90009af0de18119d48d1b4269ac6e125540fd4302d490eccf115594f505c301300467194641785d1845c1a4), (107,0x21b6fe0036bdefc1ca945bdaf0088a7c1d41189a6c0ea32550066cd13514016fb245650458311444001a06518c731c85f16c6a1a4), (108,0x21b6fdfc36baef31ca985bda30088a7c1d81189a3a8c954019d744d45005bbc915941160c451100068194631e87217c5b1ac6a1a4), (109,0xe5c3635b62ccf00c3e9c008ca0de18118da8d09a3a9b8496213f50c0b5243b337455f53d4170c04c0119c841905e174611706a1a4), (110,0xda83635b62b7ee7aeea0008ca0de1c118da8d09a3a9258a4fd9982d6e4ecb8d157e4f505c302dc0467214641ec5d2285c1a86d1a4), (111,0xc6ba0db30e69db302a745bdf300a00771f4751d01b98c761c8148ad51025b2449450210d02812009100311100860174701c45c16c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk6_ok : cChunk6.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk7 : List (Nat × Nat) := [(112,0xc6ba0dc30e5bdb302a745edeb03e08771f4751d01b98c7a1cc7b16053130b2655450f00d028120091f05c2000c62178711bc5c16c), (113,0xc6b52d7b0e009b302a7403deb1ce08781f4149d01b98c7a1cc7e16453134b666d450f401c281200907c5c240106217c6f1845b1c0), (114,0x10b87dd03669db302a885bdf30084679052751d01b9a0760be2c544096cd13514085ab1b4480258311444021805d1cc711bc5c16c), (115,0x94b87de2465bdb302a885edeb03e08791f4751d01b9a07a1ec5a14c4c2cd965143c1731b4480258b90c80031885e1c4701c85c16c), (116,0x10b6fdf03669db302a885bddb00846790527509a681d8368d151015b344d450056ac911200960c45110006016c731c8711bc67198), (117,0x10b6fe003669daf02a945bdd7008467c052269ac760da34544056cd13514015ab244480258311444001d06016c731c8711bc6a1a4), (118,0x10b6fdfc3666da302a985bdd3008467c052269b0368d151015d744d4500567c911200960c4511000741805b1e8721c46f1d46a1a4), (119,0xc6ba0e130e5bda302a745ede703e387d1f07406e631e8791ec5814c4c351955143c0340a0480247c17080031c062178781bc5c16c), (120,0xc6b52d5b0e008920288203de71ce387d0523686e229e8791f85914c4d3599b5143d0070a0480241f17090041c46217c6f1845b1dc), (121,0x94b87e22465bda302a885ede703e387d1f07406e681e87b16853130d5659450f05cc6d1200962e3b2000c731885e1e0771c85c16c), (122,0x94b73dee465bda302a985edcf03e407f1f07606e6c1ec5a14c4c35d965143c1731b4480258b82c80031cc62178791e0771c85c16c), (123,0x94a5e98a46278ca028e655d6b03e407f0be3686e3a968ab5309ca59a84f04686d12c0957e0b29c0c7322c5e1e47e1dc721b85b1e8), (124,0x10b6fddc365bda302a985ddcb02c46149d81b9b02f8b151015d744d450055cc6d1200960c4511000721805b1e8791e0771d46a1a4), (125,0xc6b1ec8b0e008920288203d6b1ce38148da1b88a7f1e47e164aa534cba6da74f401c281200907c5c24010712245f1e06f2205b1dc), (126,0xb1acab3aba008920288203d6b1ce3c148da1b88a7f1ec592ad4d2da9b6a13d0070a04b0241f170df041c48b17c781f46f2285b1dc), (127,0x94a5696a46008920288203d6b15e40148da1b88a7b160ab5309ba55a84f001c2812c0907c5c29c0c7022c5e1dc7e1f46f2285b1e8)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk7_ok : cChunk7.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk8 : List (Nat × Nat) := [(128,0xe9b0ec8b96c3eecc6ea4008b210e386f2208619c8420c118be85145805384302d490f80e02c2b02405c302c014602085d2045c16c), (129,0xe7b0ec8b960dee710ea4008b221e38712208619c8420c118be8a1518353c44108490fc0e02c14c2405c3032018612085f1708016c), (130,0xd3b0ec8b460089210ea403d6b1fe38712241189a8420c901cc8b15ca9540441084a10001c2814c2407c5c3301c6217c5b20480178), (131,0xe7c3613b67c3eecc6ea4008b210c4614a208619c8408a3aa14526054f50c0b5243e268425654d4170c0b00519482174812006418c), (132,0xe6c3613b67c3f00c6ea8008b210c4614a30861b4228ea851498853d4302d490f8c4d097d53505c302c0146520c82174812006418c), (133,0xe483613b67aeee7b1eac008b210c4614a30871b8228ea526294f6660b5b93e2bf425f94d4170c0bf051948322c5d228801908418c), (134,0xe5c3613b62c3f00c5eb0008b20fc4614a346d08a3aa1c476213f50c0b5243b313425f53d4170c04c011908420c82174812006a1a4), (135,0xda83613b62aeee7b0eb4008b20fc4614a346e08a3a91d8a4fd9982d6e4ecafd097e4f505c302dc04642148322c5d228801a8861a4), (136,0xe6b0ec8b960dee710ea4008b221e387d23467230830462fa28546114f301421b53f0380b053090170c0c806184812245f1708016c), (137,0xd2b0ec8b460089210ea403d6b1fe387d04626a30832407322c572a9503014229d400070a0530901f170cc071888217c5b22080178), (138,0xe4ebab3b6b0dee710eac008b221e3c7e2346e230850462f9518553cb49086e4fc0ec2c14c2405c303ac18612048b17c881708016c), (139,0xc2abab3b060089210eac03d6b1fe3c7e04626a30852407b15cab540b4908a850001c2814c2407c5c39c1c622085f2245b22880178), (140,0xe383613b670dee710eac008b21ac4614a346e2141b8be516314e2660b5b93e03b0b053090170c0bf051808022c5d228881708416c), (141,0xd983613b620dee70feb4008b219c46149b88706e2f9198c4f99982d6e4ec0ec2c12c2005c302dc045c2308022c5d228881a8861a4), (142,0xc6b0ec8b16008920cc8203d6b1edf41189a1b88a901e48f158aa534c9908a74f401c281200907c5c240105f224821e05b220801dc), (143,0xb1abab3ac2008920cc8203d6b1edf81189a1b88a901ec562ad4d2d2422a13d0070a04b0241f170df0417c8b208782385b228801dc)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk8_ok : cChunk8.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk9 : List (Nat × Nat) := [(144,0x94a4696a4e008920cc8203d6b17dfc1189a1b88a7b154ab53099904a84f001c2812c0907c5c29c0c5e22c821dc8f2385b228801e8), (145,0xdc795d816ec32b8d434cc117a9d0a58241d5dc490a805ce2dcc4e649eea33ca5c210642603495250931fe155310340c0201000248), (146,0xdc56ed836ec42bcd417ac135c9e1218250102c4919ceccf2e0c4e683caa392e5c2106435038951fe93258415313c40c0201801244), (147,0x7ab95d816ec52c077b4cc117a9d0a51781d5dc490a805a4ea341a649eeb73c9ee210642603c7fa509085d4c40d170310400092244), (148,0x7ab95d916ec62c477b4cc217a9d0a51781d5dc490a8059eea341a649feaf4c9ee21068260407fa42175310347c0c4100024c92244), (149,0xdc56e8ab6ec72c8d417a8bb5c9e1218250102c4919cecc4ee0c7e6c3caa395e5c21064350487fa4296105584f1030080600492244), (150,0xde56e8ab6ec82ccd517a8bb5c91d218250102c4919cec92ee095e6c3caa397e602206c3504c7fa42415693c480020c80124895244), (151,0xdc56e6eb76c72c8e157a8bb7a9e1218255d02c491bd18c4ee0c8e703caa396ce8190d42d2547ba42980f158555290082809c92244), (152,0xde56e6eb76c82cce257a8bb7a91d218255d02c491bd1892ee096e703caa398ce81b0d42e2587ba423c569554cc020c82724897244), (153,0xd7d736ec07c92d0d4e7ba8cf29d0a58241d5dc490a819ce2dcc4eefb910e9c084190980d26c9424c7fa44165350440c0201000268), (154,0xd7c076ec3bca2d4d4cf2a8e4b9e1218250102c4919cfdcf2e0c4d0eb92bf9c084190d40e26c7fa4c96248425353d40c0201801264), (155,0xd7c076ec4bcb2d8d4cf28ba579e1218250102c4919cfdc4ee0c7d0eb92cb9c084190d4121fe90a5895109594f503008060049a264), (156,0xd7c076e84fcb2d8d5cf28ba5b9e1218255d02c491bd50c4ee0c8d0eb92cf3a064350b49b1ee90a60970f559559290082809c9a264), (157,0xd3d6f6cc02d02e8c3e77a6c0ea91dc6f0466328ca029ca6288208a55741d1c0292300099059594119405d5580d9f1785d17c5b278), (158,0xd3c026cc37ceeecc3c0ea6e47a90466f22064290a129c20a88a81215750104c2926c049a109594f54c85d5a4f19f1785d1845c274), (159,0xd3c026cc43c3eecc6c0ea6e53a90466f22065290a12a820a88ab14d5754104c2926c149a109595354c85d5a53162174611809e274)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk9_ok : cChunk9.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk10 : List (Nat × Nat) := [(160,0xd1d6f6cc02d02e8c3e77a6c0ea91dc740466628ca7298a20963155d074700a48c002dc2356504650175560367c9d1785d17c5b284), (161,0xd1c026cc37ceeecc3c0ea6e47a90467422067290a7096a22a04a55d404130a49b012e0455653d532175693c67c9e1785d1845c280), (162,0x1f96f6cc02bdef01ca77a6c0e209e4740466829425a98398cd5741d5fc4523000b9091594119fc815580d9f274731c85f16ca1280), (163,0xd1d6f6bc02d02f4c3e77a5c0eac1f0750466929ca6294258c55741d1c02923000ce08d594119405d5580da027c9d1785d17c5b290), (164,0xd1c026bc37ceef8c3c0ea5e47ac046752346a29c25a94a81295750104c2926c04cf115594f54c85d5a4f1a127c9e1785d1845c28c), (165,0x1f96f6bc02bdefc1ca77a5c0e209f0750466b096a60e63355d0757f1148c002fb245650467f20556036889f274731c85f16ca428c), (166,0x1f96f68c02baef31ca77a2c0e209f0760466c096398cd5741d5fc4523000bbc91594119fc815580da227c9d1e87217c5b294a428c), (167,0xd1c0232837ccf00c3c0e33a47ac04636a346d09639aa04a625404130a49b01337455f53d532175693c684aa2785e17461170a428c), (168,0xc1c0232837b7ee7aec0e33a47ad04636a346e096399298b50104c2926c04b8d157e4f54c85d7b4f1a12ac9e1ec5d2285c290a728c), (169,0xd3c0213843c3eecc6c0e33a53118528820cac284aa08239aac53609504130a49b05268425654d532175694c67c82174812009e274), (170,0xd2c0213843c3f00c6c0e33a53118528c210ac29c208e6ab14d8954104c2926c14c4d097d5354c85d5a5319f2a482174812009e274), (171,0xc2c0213843aeee7b1c0e33a53118528c214ad2a0208e65362d504130a49b052bf425f94d532175ed4c67ca922c5d22880278aa274), (172,0xd1c021383fc3f00c5c0e33a4f118528d218a708239ab448625404130a49b01313425f53d532175693c678aa2a48217481200a428c), (173,0xc1c021383faeee7b0c0e33a4f118528d21ca8082399218b50104c2926c04afd097e4f54c85d7b4f19e2aca922c5d22880290ac28c), (174,0xdc795da56ec3350d33045fae837609075771242a01738b732bb427ba8cf6972442106426034b22c4b01fa1c5310340c02010002bc), (175,0xdc56eda76ec43505fb04d72ec4b6094040b124673b33cb832bb50f6a8e6b972482106435038b21fab02cc435313c40c02018012b8)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk10_ok : cChunk10.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk11 : List (Nat × Nat) := [(176,0x77b95da56ec51e2d33045fa8f3745e075771242a01693a8d0ab427badcf67ba4c210642603c7eac48f8794c40d1703104000af2b8), (177,0x77b95e456ec61e2d33085fa773745e075771242a0167ba8d0ab427fabd367ba5021068260407ea3e1e5310347c0c410002c0af2b8), (178,0xdc56e8ab6ec73505fa2ed72ec4b6094040b124673b32bb832fb60f6a8e6f9725421064350487ea3eb310d584f10300806004af2b8), (179,0xde56e8ab6ec83545fa2ed72674b6094040b124673b26bb826fb60f6a8e73982582206c3504c7ea3e435693c480020c8012bcb22b8), (180,0xd4d736ec07c93589eea33dae837609075771242a06738b732bbbee444a7099084190980d2d8b12c07eab81d5350440c02010002d4), (181,0xd4c076ec3bca3583daa39aeec4b6094040b124673f73cb832b44ae4b5e709a084190d40e2d87eac0b32bc445353d40c02018012d0), (182,0xd4c076ec4bcb3583da2e9beec4b6094040b124673f72bb832f44ae4b6e709b084190d4121fa8faccb2111594f50300806004b52d0), (183,0xc4d736ec07cc32b9eea33dae837609315773442a30738cdeefb91169c2642106426034b62d0abeb77eab8235350440c02010002e0), (184,0xc4c076ec3bcd32b3daa39aeec4b6094a40b344674973ccdd16b92e39c2682106435038b62d47eab7b32bc455353d40c02018012dc), (185,0x439736ec07c0d129eea33daf03847a335773442a326fb45aef4ba709922b8dc980d2d8b42afaddfaae0914d4115a04504000b82dc), (186,0xc3d6f6cc02d03279de9b04aa4a01cb74046662f4c02f3bc09237559044700a48c002dc236d81d67f1e55a1c67c9d1785d17c5b2ec), (187,0xc3c026cc37cef2704a9b99ea4a104674220672f8c0092bc2e74b5593d4130a49b012e0456d8445361e6734367c9e1785d1845c2e8), (188,0x1c96f6cc02bdc769de9b04882a21cb74046682fc24af3388e1564115fc4523000b9091b60759fc81568719f274731c85f16cbb2e8), (189,0xc3d6f6bc02d03279de9704ab0a31cb7504669300bcefc248dd564111c02923000ce08db60759fc7956871ba27c9d1785d17c5b2f8), (190,0xc3c026bc37cef2704a9799eb0a4046752346a30024afcb9d2d564f504c2926c04cf115b61114d8799cd0dbb27c9e16b5d1845c2f4), (191,0x1c96f6bc02bdc769de9704882a51cb750466b092bcce2385590457f1148c002fb246d81d67f2055a1c6f09f274731c85f16cbe2f4)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk11_ok : cChunk11.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk12 : List (Nat × Nat) := [(192,0xc3c0232837ccf27048ce99eb0a704634a346d09238ae74b5f53d4130a49b013374572f445361e673436ecaa2785ad7461170be2f4), (193,0x5eb99da56ed117ed318aa3ce51781d5dc510a805a4ea342ad09eeb7409ee93390d94980f1fab03088b87d4c40d9444104000af2b8), (194,0x5eb99e456ed217ed318a9dce51781d5dc510a8059eea342ad09feaf509ee94390e3098101fab122e1f531037091041000304af2b8), (195,0xe87a4e516ed434cd117ed00dd8241d5dc490a805ce330caf249ee9f3dab8972442106426034c7318c51f61c5310340c0201000310), (196,0xe856ee536ed417ed135cced2d8250102c4919ceccf334caf283da9f9aebc972482106435038c71f6c5320435313c40c020180130c), (197,0x77ba4e516e78b4cd117ea3cdd1781d5dc490a805a4e9f42b249eeb33dac079a4c210642603c7db188e8794c40d1703104000c430c), (198,0x77ba4e616e78b4cd217e9dcdd1781d5dc490a8059ee9f42b249feab4dac479a5021068260407da3a1e5310347c0c41000314c430c), (199,0xe856e88b6ed417e89b5cc9d2d8250102c4919ceccaf34cbf2c3da9f9bec89725421064350487da3ac810d584f10300806004c430c), (200,0xe196e88b6ed517e89b5c99d2d8250102c4919cec9af349bf2c3da9f9cecc982582206c3504c7da3a435693c480020c801310c730c), (201,0xd4d736dc07d627ba7cf6d00dd8241d5dc490a819ce330caeefc0d12b427099084190980d32cc63147db0c1d5350440c0201000328), (202,0xd4c076dc3bd60f6a7e6bced2d8250102c4919cfdcf334cad12c0ed7b52709a01b190d40e32c7db14c8310445353d40c0201801324), (203,0xd4c076dc4bd60f689a6fc9d2d8250102c4919cfdcaf34cbd12c0edbb62709b01b190d4121f68eb20c7111594f50300806004ca324), (204,0xc4d736dc07cae7ba7cf6d00dd824c55dcd10a8c1ce337bbf0345adc9c2642106426034cb324aaeb37db0c235350440c0201000334), (205,0xc4c076dc3bcacf6a7e6bced2d8252902cd119d25cf33745b03b8ee09c26806c6435038cb3287dab3c8310455353d40c0201801330), (206,0xc4d736ac07cae7ba4cf6d02f4ac28c5ddd40a9a4cdeefbed16b727099084190980d330cb3249feb356b0c235350440c020100033c), (207,0xc4c076ac3bcacf6a4e6bceef8ac29002dd419da8cdd16beee3b82709a01b190d40e334cb3284dab39cf10455353d40c0201801338)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk12_ok : cChunk12.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk13 : List (Nat × Nat) := [(208,0xc3d6f69c02c9e77a3c12bd2b0a31777502a69333baef72388d564111c02923000ce330cb3249feb356b0cba27c9d1785d0735b33b), (209,0x5eba4e516e5fb4c62a8f3945e075771442a01693a7d0ac0e7bacd02c11ce93390d94980f1f6c53488987d4c40d9444104000c430c), (210,0x5eba4e616e5fb4c62a773945e075771442a0167ba7d0ac0e7faad42c21ce94390e3098101f6c62261f531037091041000344c430c), (211,0x5eba4e716e5f98a9dce51781d5dc510a8059ee8742aef9fea750b0873a50e778c26040d21c6c620a1f5310374d1041000344c430c), (212,0xe856e61b6e5f98ad73274b6394040b124673b32bcd32fd60f648a6fb238595084190d41231c78a3ad510d774f10300806004c430c), (213,0xe196e61b6e5f98ad72674b6394040b124673b26bb8e6fd60f648a73b3389960881b0d41332078a3a435e53c480020c801310d430c), (214,0xd4c073f84b3d9029bf274b6394040b124673f72bcd32f4492eb6ed8d5e6c06c6435048cb1e28eb54d4111784f50300806004ca324), (215,0xdc96e61b6e5f98a99d2d9050102c4919cec9aee39bedb3d9229ceccdea586386cdf84cc835471a0a435e93c676021b101310d430c), (216,0x69b956ab94da5769339cd957269cb50c8155dc490b8396adbb0be645ce373b8b4193686e8480f3648d865050009343d994350e034), (217,0x69b956ab98e45769439ce31725bcb50c8155dc490b8395cdbb0be6460e333ecbc1a3686e8501023619414003050f6650d7600e034), (218,0x69b956ab98e45769439de41925bcb50c8155fdfb42ebd5cdbb0be6461e2b3fce8211bad90501021e0f41400305b06d1ae7600e034), (219,0xc3ba0c49a76cc0a9d16f7cc06801bce1322e037c1b98cddf74138b546021b2449b84396ac651200960c3d46c3560174dc35e5c16c), (220,0xc3ba0c496f6cc0a9d17b7acf3821c0e1322ddf7c1b98cdef7896a5d480f0b2655b86495cc651200962e4348e4562178d7b6c5c16c), (221,0xdb870e9a76cc0aa216f7cc06119c8e204ee037c1b9a0ddcba2e518086cd136e10e5ab1b448025831151b0d5805d378d7b6c5c16c), (222,0x91b879296f6cc0aa217b7acf3821cce225addf7c1b9a0dee62985203c2cd966e1925731b4480258b90d23915885e35edc3745c16c), (223,0xdb6f0e9a76cc0aa216f76c06119d0ddc4ee009a6837f358d546005b344db84396ac991200960c4546c356016cde374d7b6c67198)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk13_ok : cChunk13.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunk14 : List (Nat × Nat) := [(224,0xdb6f0e9a76bc0aa516f75c06119d4ddc4e269acdfcd635518016cd136e10e5ab26448025831151b0d77c6016cde374b3b6c6a1a4), (225,0xc3ba0c496f68c0a9d17b79cf38e1dcc8b77df06e6337be225a975203c351956e192573194480258b8ed239177062178d5b6c5c16c), (226,0x91b879296f68c0aa217b79cf38e1e496b77df06e6837b98a61480f0d5659b86495cc6d1200962e3b48e45de1885e356e13745c16c), (227,0x5bb995cb98e4576c239c6096f2f432055771442e0e5736ec2f991838cd3a2f068e41bad9050102321a41400309106650d7650e034), (228,0x63b9964b98e4576c239d6596f2f4320557f7ed0baf5736ec2f991878ad3f3a0846eb68e3050102161041400309b16d1ae7650e034), (229,0x5bba45c97ed139c619a73a432055771442e0e5ab6dd0ac0d9386cfeda4b40f390d959ed81f6c539888885050009444199435c430c), (230,0x5bba45c97ed239c6198f3a432055771442e0e5936dd0ac0d9784d3ee44bc10390e319ed91f6c62222141400309106650d794c430c), (231,0x5bba45c97ed318663ce90c8155dc510b83964d9f42aef65e0f4fb912f040e778c67b64e61c6c6206214140034d106650d794c430c), (232,0xc3b125bd8f02a745eddf3cf848e1dcc7b6fdf06663373e1e56955203c351c7735c4573194480258b8ed23c377062178d4b6c5c16c), (233,0x5b972e7176d31825bcbd0c8155ddbf0bb115cd9f0beef60e034eb8c2f040e779967b95e61bec6202104140034dc66eec3794c430c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem cChunk14_ok : cChunk14.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2) = true := by decide +kernel
def cChunks : List (List (Nat × Nat)) := [cChunk0, cChunk1, cChunk2, cChunk3, cChunk4, cChunk5, cChunk6, cChunk7, cChunk8, cChunk9, cChunk10, cChunk11, cChunk12, cChunk13, cChunk14]
def cRows := cChunks.flatten
theorem cChunksChecked : cChunks.all (fun c => c.all (fun r => checkClosureRow neighbors (expand rep) (4*r.1) r.2)) = true := by
  simp only [cChunks,List.all_cons,List.all_nil,cChunk0_ok, cChunk1_ok, cChunk2_ok, cChunk3_ok, cChunk4_ok, cChunk5_ok, cChunk6_ok, cChunk7_ok, cChunk8_ok, cChunk9_ok, cChunk10_ok, cChunk11_ok, cChunk12_ok, cChunk13_ok, cChunk14_ok,Bool.and_true]
theorem cRowIndices : cRows.map Prod.fst = List.range 234 := by decide +kernel
theorem cAllRows (i : Nat) (hi : i < rep.size) : ∃ code, checkClosureRow neighbors (expand rep) (4*i) code = true := by
  have hm : i ∈ cRows.map Prod.fst := by rw [cRowIndices]; exact List.mem_range.mpr hi
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hcr⟩ := List.mem_flatten.mp hr
  have hr' := List.all_eq_true.mp (List.all_eq_true.mp cChunksChecked c hc) r hcr
  exact ⟨r.2,he ▸ hr'⟩
open GeometryDirect
def dChunk0 : List (Nat × Lines) := [(0,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 13950, -10300, -34950, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-3538,-17588), (4,12025,-1825), (6,11975,-1775), (7,-19000,-32850), (8,12225,-1825), (12,12125,-1525), (14,4369,21744), (15,4344,21819), (16,12425,-2225), (24,12325,-1725), (28,12225,-1225), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,12475,-2275), (56,19000,4950), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (1,⟨[-5, -3, -1, 1, 3, 5],[0, 15500, 31400, 45900, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (3,-8050,-39550), (4,-7800,-39100), (5,-7850,-39150), (6,-7650,-38350), (7,-19000,-50300), (8,-7150,-38650), (12,-7417,-37850), (14,-7500,-37600), (15,-19000,-3100), (16,18800,-116300), (24,1533,-29967), (28,-838,-18112), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,5975,-51975), (56,19000,-12500), (60,19000,41400), (62,19000,94900), (63,-19000,390000)]⟩),
 (2,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 40200, 60000, 22600, -15200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10100,-50400), (6,-10000,-50100), (7,-19000,-59100), (8,18600,-78500), (10,-1300,-41600), (12,2533,-30300), (14,-2825,-14225), (15,-19000,34300), (16,18800,-78900), (24,9233,-31067), (28,6625,-18025), (30,1520,7500), (31,-19000,110100), (32,19000,-79700), (48,19000,-79100), (56,19000,-21300), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (3,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 32933, 60000, 22600, -15200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10033,-50067), (7,-19000,-51833), (8,18600,-78500), (10,2333,-30700), (11,-8283,-41317), (12,2533,-30300), (14,-2825,-14225), (15,-19000,34300), (16,18800,-78900), (24,8022,-25011), (28,6625,-18025), (30,1520,7500), (31,-19000,110100), (32,19000,-79700), (48,19000,-79100), (56,19000,-14033), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (4,⟨[-5, -3, -1, 1, 3, 5],[0, -5100, -10600, -14700, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2050,12550), (7,-19000,-8300), (8,2483,12317), (9,2450,12350), (10,2650,13150), (11,2600,13100), (12,2850,13550), (14,2817,13650), (15,-19000,79100), (16,18800,-34100), (24,8233,18733), (28,6862,25588), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,11375,3225), (56,19000,29500), (60,19000,62000), (62,19000,94900), (63,-19000,390000)]⟩),
 (5,⟨[-5, -3, -1, 1, 3, 5],[0, 15200, 31000, 46200, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (3,-8000,-39100), (4,-7700,-38600), (5,-7733,-38567), (7,-19000,-49900), (8,-7500,-38600), (12,-7467,-37700), (13,-7700,-38400), (14,-7500,-37600), (15,-19000,-3100), (16,18800,-116300), (24,1467,-29633), (28,-875,-17925), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,6050,-52350), (56,19000,-12100), (60,19000,41700), (62,19000,94900), (63,-19000,390000)]⟩),
 (6,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, 9933, 15200, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-7742,-17775), (5,-5137,-10162), (7,-19000,-28833), (8,18600,-33700), (9,-2533,-12567), (12,2808,13675), (13,2575,12975), (14,2775,13775), (15,-19000,79100), (16,18800,-34100), (24,11656,1622), (28,6831,25744), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,18850,-34150), (56,19000,8967), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩),
 (7,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, -10300, -14850, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2325,12425), (7,-19000,-8600), (8,2508,12442), (9,2425,12525), (11,2375,12575), (12,2808,13675), (13,2575,12975), (14,2775,13775), (15,-19000,79100), (16,18800,-34100), (24,8283,18483), (28,6831,25744), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,11338,3412), (56,19000,29200), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk0_ok : dChunk0.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk1 : List (Nat × Lines) := [(8,⟨[-5, -3, -1, 1, 3, 5],[0, -5250, 5175, -16350, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-5312,-10588), (4,6794,1719), (5,2525,12725), (6,2725,13525), (7,-19000,-24075), (12,2825,13625), (14,2758,13692), (15,-19000,79100), (16,18800,-34100), (20,10662,5588), (24,10862,5588), (28,6844,25681), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10962,5288), (56,19000,13725), (60,19000,62150), (62,19000,94900), (63,-19000,390000)]⟩),
 (9,⟨[-5, -3, -1, 1, 3, 5],[0, 11933, 49733, 36400, 46933, 9133],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-68833), (4,650,-48983), (5,-6117,-30383), (7,-19000,-68633), (12,-5833,-29533), (13,-6067,-30233), (14,-5867,-29433), (15,-19000,9967), (16,18800,-103233), (20,6567,-43067), (24,6767,-43067), (28,350,-10983), (30,-913,-4667), (31,-19000,85767), (32,19000,-104033), (48,6867,-43367), (56,19000,-30833), (60,19000,44967), (62,19000,94900), (63,-19000,390000)]⟩),
 (10,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 45400, 52400, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-11400,-56900), (4,-3700,-49000), (6,-3733,-48900), (7,-19000,-64300), (14,-7500,-37600), (15,-19000,-3100), (16,18800,-116300), (20,-3600,-48900), (22,-3700,-48800), (24,3867,-41633), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,19000,-71500), (56,19000,-26500), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (11,⟨[-5, -3, -1, 1, 3, 5],[0, -4350, -8300, -16450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1875,10075), (4,3425,11825), (5,2075,10475), (6,2742,13608), (7,-19000,-10600), (14,2775,13775), (15,-19000,79100), (16,18800,-34100), (20,3975,12375), (22,2975,13375), (24,8617,16817), (28,6956,25119), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10938,5412), (56,19000,27200), (60,19000,61250), (62,19000,94900), (63,-19000,390000)]⟩),
 (12,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 41700, 45200, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10475,-52275), (6,-7400,-37900), (7,-19000,-60600), (14,-7500,-37600), (15,-19000,-3100), (16,18800,-116300), (18,-2050,-43850), (20,-1850,-43450), (22,-1900,-43400), (24,3250,-38550), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,5800,-51100), (56,19000,-22800), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (13,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 45400, 44800, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-11400,-56900), (4,-3700,-49000), (6,-3733,-48900), (7,-19000,-64300), (15,-7700,-37000), (16,18800,-116300), (20,200,-45100), (22,-1800,-43100), (23,-7500,-37400), (24,3867,-41633), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,19000,-63900), (56,19000,-26500), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (14,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, -10300, -26667, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2375,12575), (4,2925,13325), (5,2575,12975), (6,2775,13775), (7,-19000,-8600), (15,-19000,79100), (16,18800,-34100), (20,8083,18483), (22,5279,21288), (23,4411,22156), (24,8283,18483), (28,6831,25744), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,8383,18183), (56,19000,29200), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩),
 (15,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 34350, 30500, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-8638,-43088), (6,-7500,-37600), (7,-19000,-53250), (15,-19000,-3100), (16,18800,-116300), (18,1625,-32825), (20,1825,-32425), (22,1775,-32375), (23,-5117,-25483), (24,2025,-32425), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,2125,-32725), (56,19000,-15450), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk1_ok : dChunk1.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk2 : List (Nat × Lines) := [(16,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, -11300, -17650, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,2775,13775), (3,2725,13925), (7,-19000,-7600), (15,2175,15575), (16,18800,-34100), (18,2875,14075), (19,2775,13975), (20,3075,14475), (22,3025,14525), (23,2908,14642), (24,3275,14475), (28,8083,19483), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10638,6912), (56,19000,30200), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩),
 (17,⟨[-5, -3, -1, 1, 3, 5],[0, -5750, -11900, -18450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2575,14375), (7,-19000,-7000), (15,-19000,79100), (16,18800,-34100), (17,2775,13975), (18,2975,14775), (19,2925,14725), (20,3175,15175), (22,3125,15225), (23,3042,15308), (24,8017,19817), (28,6781,25994), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-650), (56,19000,30800), (60,19000,62650), (62,19000,94900), (63,-19000,390000)]⟩),
 (18,⟨[-5, -3, -1, 1, 3, 5],[0, -8822, -10900, -27067, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,939,11739), (4,2775,13775), (5,2230,15411), (7,-19000,-8000), (15,-19000,79100), (16,18800,-34100), (20,7983,18983), (21,4311,21656), (22,4511,22456), (23,4478,22489), (24,8183,18983), (28,6397,27914), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,8283,18683), (56,19000,29800), (60,19000,65722), (62,19000,94900), (63,-19000,390000)]⟩),
 (19,⟨[-5, -3, -1, 1, 3, 5],[0, -6150, -11300, -19050, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2475,13675), (5,2675,14075), (7,-19000,-7600), (15,-19000,79100), (16,18800,-34100), (17,2775,13975), (20,3775,15175), (21,2975,14975), (22,3175,15775), (23,3142,15808), (24,8117,19317), (28,6731,26244), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-50), (56,19000,30200), (60,19000,63050), (62,19000,94900), (63,-19000,390000)]⟩),
 (20,⟨[-5, -3, -1, 1, 3, 5],[0, -6000, -11600, -18600, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2650,14150), (7,-19000,-7300), (15,-19000,79100), (16,18800,-34100), (17,2850,14350), (19,2700,14200), (20,3400,15100), (21,2900,14600), (22,3100,15400), (23,3067,15433), (24,8067,19567), (28,6750,26150), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-500), (56,19000,30500), (60,19000,62900), (62,19000,94900), (63,-19000,390000)]⟩),
 (21,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 24750, 60000, 22600, -15200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10033,-50067), (7,-19000,-43650), (8,18600,-78500), (10,538,-24312), (11,-6238,-31088), (14,-2825,-14225), (15,-2850,-14150), (16,18800,-78900), (24,6658,-18192), (26,6425,-18425), (28,6625,-18025), (30,1520,7500), (31,-19000,110100), (32,19000,-79700), (48,19000,-79100), (56,19000,-5850), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (22,⟨[-5, -3, -1, 1, 3, 5],[0, -4950, -10900, -14250, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1675,12475), (7,-19000,-8000), (8,2408,11942), (9,2375,11975), (10,2825,13625), (11,2675,13475), (14,2775,13775), (15,-19000,79100), (16,18800,-34100), (24,8183,18983), (26,2875,13675), (28,6881,25494), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,11488,2662), (56,19000,29800), (60,19000,61850), (62,19000,94900), (63,-19000,390000)]⟩),
 (23,⟨[-5, -3, -1, 1, 3, 5],[0, 8716, -8263, -12095, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-4258,-21389), (3,1982,10012), (7,-19000,-10637), (10,3484,11647), (11,2016,10179), (14,2775,13775), (15,-19000,79100), (16,18800,-34100), (18,5153,6842), (24,8623,16786), (26,8389,16553), (28,8589,16953), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,12026,-32), (56,19000,27163), (60,19000,48184), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk2_ok : dChunk2.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk3 : List (Nat × Lines) := [(24,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 34100, 45200, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-8575,-42775), (6,-7400,-37900), (7,-19000,-53000), (14,-7500,-37600), (15,-19000,-3100), (16,18800,-116300), (18,-1900,-43400), (22,-5650,-39650), (24,1983,-32217), (26,1750,-32450), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,5800,-51100), (56,19000,-15200), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (25,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 34100, 30800, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-8575,-42775), (6,-7500,-37600), (7,-19000,-53000), (15,-19000,-3100), (16,18800,-116300), (18,1700,-32600), (22,1550,-32450), (23,-5167,-25733), (24,1983,-32217), (26,1750,-32450), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,2200,-33100), (56,19000,-15200), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (26,⟨[-5, -3, -1, 1, 3, 5],[0, 4667, -11300, -17250, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-2233,-11267), (3,2725,13925), (7,-19000,-7600), (15,2375,14975), (16,18800,-34100), (18,5429,11721), (19,2775,13975), (22,2875,14275), (23,2842,14308), (24,8117,19317), (26,7883,19083), (28,8083,19483), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10738,6412), (56,19000,30200), (60,19000,52233), (62,19000,94900), (63,-19000,390000)]⟩),
 (27,⟨[-5, -3, -1, 1, 3, 5],[0, -5750, -12900, -19650, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2325,15125), (7,-19000,-6000), (15,-19000,79100), (16,18800,-34100), (17,2775,13975), (18,3375,16175), (19,3175,15975), (22,3275,16275), (23,3242,16308), (24,7850,20650), (26,3475,16275), (28,6781,25994), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,550), (56,19000,31800), (60,19000,62650), (62,19000,94900), (63,-19000,390000)]⟩),
 (28,⟨[-5, -3, -1, 1, 3, 5],[0, 13400, 1800, 39600, 4000, -33800],[(0,-19000,-390000), (1,-19000,-94900), (2,-6600,-33100), (3,-6633,-33067), (7,-19000,-20700), (8,17700,-57200), (10,-500,-2600), (11,-550,-2450), (15,-19000,52900), (16,18800,-60300), (24,5933,4033), (26,5700,3800), (27,-500,-2400), (28,5900,4200), (30,3380,16800), (31,-19000,128700), (32,19000,-61100), (48,19000,-58700), (56,19000,17100), (60,19000,43500), (62,19000,94900), (63,-19000,390000)]⟩),
 (29,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, -18812, -15450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-1681,17031), (7,-19000,-88), (8,2608,12942), (9,2575,12975), (10,2775,13775), (11,847,19559), (15,-19000,79100), (16,18800,-34100), (24,6865,25577), (26,6631,25344), (27,897,19609), (28,6831,25744), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,11188,4162), (56,19000,37712), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩),
 (30,⟨[-5, -3, -1, 1, 3, 5],[0, 32067, 29800, 45200, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-15933,-79767), (3,-7567,-37733), (7,-19000,-48700), (10,-7500,-37600), (11,-7600,-37500), (15,-19000,-3100), (16,18800,-116300), (18,-3333,-41967), (24,1267,-28633), (26,1033,-28867), (27,-7500,-37400), (28,1233,-28467), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,5800,-51100), (56,19000,-10900), (60,19000,24833), (62,19000,94900), (63,-19000,390000)]⟩),
 (31,⟨[-5, -3, -1, 1, 3, 5],[0, 31267, 29200, 44800, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-15533,-77767), (3,-7525,-37525), (7,-19000,-48100), (11,-7700,-37000), (15,-19000,-3100), (16,18800,-116300), (18,-3433,-41467), (19,-7500,-37400), (24,1167,-28133), (26,933,-28367), (27,-7350,-36650), (28,1133,-27967), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,5700,-50600), (56,19000,-10300), (60,19000,25633), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk3_ok : dChunk3.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk4 : List (Nat × Lines) := [(32,⟨[-5, -3, -1, 1, 3, 5],[0, -6743, -19857, -20829, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2543,14471), (7,-19000,957), (11,586,20343), (15,-19000,79100), (16,18800,-34100), (17,3271,16457), (18,3471,17257), (19,786,19943), (24,6690,26448), (26,6457,26214), (27,4914,24671), (28,6657,26614), (30,6557,26514), (31,-19000,154900), (32,19000,-34900), (48,19000,1729), (56,19000,38757), (60,19000,63643), (62,19000,94900), (63,-19000,390000)]⟩),
 (33,⟨[-5, -3, -1, 1, 3, 5],[0, 4267, -11600, -17100, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-2033,-10267), (3,2750,13850), (7,-19000,-7300), (15,2450,14750), (16,18800,-34100), (18,5292,11708), (19,2817,14183), (23,2650,14350), (24,5392,11808), (26,7833,19333), (27,2850,14350), (28,8033,19733), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10775,6225), (56,19000,30500), (60,19000,52633), (62,19000,94900), (63,-19000,390000)]⟩),
 (34,⟨[-5, -3, -1, 1, 3, 5],[0, -6895, -19971, -21286, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,557,20429), (7,-19000,1071), (15,-19000,79100), (16,18800,-34100), (17,3348,16838), (18,3548,17638), (19,3514,17671), (23,557,20629), (24,6671,26543), (26,6438,26310), (27,4943,24814), (28,6638,26710), (30,6613,26835), (31,-19000,154900), (32,19000,-34900), (48,19000,2186), (56,19000,38871), (60,19000,63795), (62,19000,94900), (63,-19000,390000)]⟩),
 (35,⟨[-5, -3, -1, 1, 3, 5],[0, -5750, -11900, -16450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2275,14075), (7,-19000,-7000), (8,2775,13775), (9,2742,13875), (11,2575,14375), (15,-19000,79100), (16,18800,-34100), (24,8017,19817), (25,2775,13975), (26,2975,14775), (27,2925,14725), (28,6781,25994), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10938,5412), (56,19000,30800), (60,19000,62650), (62,19000,94900), (63,-19000,390000)]⟩),
 (36,⟨[-5, -3, -1, 1, 3, 5],[0, -11520, -23440, -18440, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-2500,20840), (7,-19000,4540), (9,1780,16760), (11,-310,23030), (15,-19000,79100), (16,18800,-34100), (17,3040,15300), (24,6093,29433), (25,5660,28400), (26,5860,29200), (27,5810,29150), (28,6060,29600), (30,6035,29725), (31,-19000,154900), (32,19000,-34900), (48,19000,-660), (56,19000,42340), (60,19000,68420), (62,19000,94900), (63,-19000,390000)]⟩),
 (37,⟨[-5, -3, -1, 1, 3, 5],[0, -11520, -23440, -18840, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1747,16860), (7,-19000,4540), (11,-310,23030), (15,-19000,79100), (16,18800,-34100), (17,3107,15633), (19,1780,16960), (24,6093,29433), (25,5660,28400), (26,5860,29200), (27,5810,29150), (28,6060,29600), (30,6035,29725), (31,-19000,154900), (32,19000,-34900), (48,19000,-260), (56,19000,42340), (60,19000,68420), (62,19000,94900), (63,-19000,390000)]⟩),
 (38,⟨[-5, -3, -1, 1, 3, 5],[0, -11520, -23440, -23020, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-310,23030), (7,-19000,4540), (15,-19000,79100), (16,18800,-34100), (17,3803,19117), (19,-210,23130), (23,-310,23230), (24,6093,29433), (25,5660,28400), (26,5860,29200), (27,5810,29150), (28,6060,29600), (30,6035,29725), (31,-19000,154900), (32,19000,-34900), (48,19000,3920), (56,19000,42340), (60,19000,68420), (62,19000,94900), (63,-19000,390000)]⟩),
 (39,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -10600, -16200, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-700,9800), (4,2700,13400), (5,2667,13433), (7,-19000,-8300), (8,2900,13400), (12,2775,13775), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (24,8233,18733), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,11000,5100), (56,19000,29500), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk4_ok : dChunk4.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk5 : List (Nat × Lines) := [(40,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, 9933, 15200, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-10967,-21000), (5,-6750,-8550), (7,-19000,-28833), (8,18600,-33700), (9,-2533,-12567), (12,2775,13775), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (24,11656,1622), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,18850,-34150), (56,19000,8967), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (41,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -10900, -9600, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-600,10100), (7,-19000,-8000), (8,1633,8067), (9,-500,10200), (11,-550,10250), (12,2775,13775), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (24,8183,18983), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,12650,-3150), (56,19000,29800), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (42,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -10300, -16450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-850,9350), (4,2925,13325), (5,1162,15188), (7,-19000,-8600), (12,2775,13775), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (20,2975,13375), (24,8283,18483), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10938,5412), (56,19000,29200), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (43,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -10900, -18533, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-550,10250), (4,2775,13775), (5,1683,16750), (7,-19000,-8000), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (20,3717,14717), (21,3056,15378), (24,8183,18983), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10417,8017), (56,19000,29800), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (44,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -11300, -17250, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-350,10850), (5,2475,14675), (7,-19000,-7600), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (17,2775,13975), (20,2875,14275), (21,2842,14308), (24,8117,19317), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-1850), (56,19000,30200), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (45,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -10900, -27067, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-550,10250), (4,2775,13775), (5,1733,16900), (7,-19000,-8000), (15,-19000,79100), (16,18800,-34100), (20,7983,18983), (21,4478,22489), (23,3767,23200), (24,8183,18983), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,8283,18683), (56,19000,29800), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (46,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -12422, -18933, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,211,12533), (5,1733,16900), (7,-19000,-6478), (15,-19000,79100), (16,18800,-34100), (17,3056,15378), (20,3156,15678), (21,3122,15711), (23,1733,17100), (24,7930,20252), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-167), (56,19000,31322), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (47,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15467, -23500, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1683,17050), (7,-19000,-3433), (15,-19000,79100), (16,18800,-34100), (17,3817,19183), (19,1733,17100), (20,3917,19483), (21,3883,19517), (23,2875,20525), (24,7422,22789), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,4400), (56,19000,34367), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk5_ok : dChunk5.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk6 : List (Nat × Lines) := [(48,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -13925, -16450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,962,14788), (5,1162,15188), (7,-19000,-4975), (8,2775,13775), (9,2069,15894), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (24,7679,21504), (25,2119,15944), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10938,5412), (56,19000,32825), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (49,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15067, -16450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1112,15238), (7,-19000,-3833), (8,2775,13775), (9,1783,16750), (11,1533,16500), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (24,7489,22456), (25,1833,16800), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10938,5412), (56,19000,33967), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (50,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -14125, -16850, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1062,15088), (5,1262,15488), (7,-19000,-4775), (9,2019,16044), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (17,2775,13975), (24,7646,21671), (25,3481,17506), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-2250), (56,19000,33025), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (51,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15067, -17933, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1433,16400), (7,-19000,-3833), (9,1583,16450), (11,1533,16500), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (17,2956,14878), (24,7489,22456), (25,3717,18683), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-1167), (56,19000,33967), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (52,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -14467, -18533, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1233,15600), (5,1683,16750), (7,-19000,-4433), (13,1733,16900), (15,-19000,79100), (16,18800,-34100), (17,3056,15378), (21,1933,16500), (24,7589,21956), (25,2133,16500), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-567), (56,19000,33367), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (53,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15067, -18933, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1533,16500), (5,1733,16900), (7,-19000,-3833), (15,-19000,79100), (16,18800,-34100), (17,3122,15711), (21,1833,17000), (23,1733,17100), (24,7489,22456), (25,3717,18683), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-167), (56,19000,33967), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (54,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15467, -19533, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1683,17050), (7,-19000,-3433), (15,-19000,79100), (16,18800,-34100), (17,3222,16211), (19,1733,17100), (21,1933,17500), (23,1883,17550), (24,7422,22789), (25,3817,19183), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,433), (56,19000,34367), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (55,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15467, -16450, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,492,15858), (7,-19000,-3433), (8,2775,13775), (9,1733,16900), (11,1683,17050), (15,-19000,79100), (16,18800,-34100), (24,7422,22789), (25,1767,17000), (27,1733,17100), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10938,5412), (56,19000,34367), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk6_ok : dChunk6.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk7 : List (Nat × Lines) := [(56,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15467, -18533, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1533,16900), (7,-19000,-3433), (9,1733,16900), (11,1683,17050), (15,-19000,79100), (16,18800,-34100), (17,3056,15378), (24,7422,22789), (25,3817,19183), (27,1733,17100), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-567), (56,19000,34367), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (57,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -23200, -18933, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1700,17000), (7,-19000,4300), (11,-250,22850), (15,-19000,79100), (16,18800,-34100), (17,3122,15711), (19,1733,17100), (24,6133,29233), (25,5750,28850), (27,5600,28700), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,-167), (56,19000,42100), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (58,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -23200, -22900, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-250,22850), (7,-19000,4300), (15,-19000,79100), (16,18800,-34100), (17,3783,19017), (19,-150,22950), (23,-250,23050), (24,6133,29233), (25,5750,28850), (27,5600,28700), (28,6100,29400), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,3800), (56,19000,42100), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (59,⟨[-5, -3, -1, 1, 3, 5],[0, -11000, -21600, -33600, -47000, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5200,26700), (4,5900,27600), (5,5400,27100), (6,5600,27900), (7,-19000,2700), (8,6100,27600), (12,6000,28900), (14,5875,29275), (15,-19000,103900), (24,6400,27900), (28,6125,29275), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6600,27100), (48,6800,26700), (56,19000,40500), (60,19000,67900), (62,19000,94900), (63,-19000,390000)]⟩),
 (60,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 25800, 39000, 1200, -11400],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-6533,-32567), (7,-19000,-44700), (8,12550,-51450), (10,-6450,-32350), (11,-6500,-32400), (12,6100,-19600), (14,-150,-850), (15,-19000,55700), (24,6200,-19700), (28,6150,-19450), (30,1140,5600), (31,-19000,106300), (32,19000,-83500), (40,6400,-20500), (48,19000,-58100), (56,19000,-6900), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (61,⟨[-5, -3, -1, 1, 3, 5],[0, -11440, -23280, -9760, -47560, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-470,10130), (7,-19000,4380), (8,12510,-2650), (9,5620,28200), (10,5820,29000), (11,5770,28950), (12,6020,29400), (14,5945,29625), (15,-19000,104460), (24,6120,29300), (28,6087,29467), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6320,28500), (48,19000,-9340), (56,19000,42180), (60,19000,68340), (62,19000,94900), (63,-19000,390000)]⟩),
 (62,⟨[-5, -3, -1, 1, 3, 5],[0, 14618, 52418, 55745, 57673, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-71518), (4,-1764,-54082), (5,-10282,-45564), (7,-19000,-71318), (8,-1114,-54532), (12,-7176,-36245), (13,-7409,-36945), (14,-7209,-36145), (15,-19000,-773), (24,-1264,-53782), (28,-5673,-31736), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (40,-1064,-54582), (48,-864,-54982), (56,19000,-33518), (60,19000,42282), (62,19000,94900), (63,-19000,390000)]⟩),
 (63,⟨[-5, -3, -1, 1, 3, 5],[0, 5750, 33075, 60000, 22200, 16462],[(0,-19000,-390000), (1,-19000,-94900), (3,-13762,-46938), (5,-13562,-46538), (7,-19000,-51975), (8,10834,-70734), (9,-13362,-46538), (12,-2742,-14075), (13,-2975,-14775), (14,-2775,-13975), (15,-19000,34700), (24,2769,-30406), (28,-1339,-9867), (30,-1646,-8331), (31,-19000,78438), (32,19000,-111362), (40,2969,-31206), (48,19000,-79100), (56,19000,-14175), (60,19000,51150), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk7_ok : dChunk7.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk8 : List (Nat × Lines) := [(64,⟨[-5, -3, -1, 1, 3, 5],[0, -11660, -22920, -9640, -47440, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-555,10095), (7,-19000,4020), (8,12540,-2800), (9,5680,28500), (11,5530,28350), (12,5963,29450), (13,5730,28750), (14,5930,29550), (15,-19000,104340), (24,6180,29000), (28,6042,29688), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6380,28200), (48,19000,-9460), (56,19000,41820), (60,19000,68560), (62,19000,94900), (63,-19000,390000)]⟩),
 (65,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 25000, 37800, 0, -14200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-6333,-31567), (7,-19000,-43900), (8,12950,-50650), (10,-6250,-31350), (11,-6300,-31400), (14,0,-100), (15,-19000,56900), (24,6533,-18567), (26,6300,-18800), (28,6500,-18400), (30,1420,7000), (31,-19000,109100), (32,19000,-80700), (40,7200,-21700), (48,19000,-56900), (56,19000,-6100), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (66,⟨[-5, -3, -1, 1, 3, 5],[0, -11040, -23080, -8760, -46560, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-620,9280), (7,-19000,4180), (8,12760,-3900), (9,5420,27200), (10,5870,28850), (11,5720,28700), (14,5820,29000), (15,-19000,103460), (24,6153,29133), (26,5920,28900), (28,6120,29300), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6820,26000), (48,19000,-10340), (56,19000,41980), (60,19000,67940), (62,19000,94900), (63,-19000,390000)]⟩),
 (67,⟨[-10, -6, -2, 1, 5, 10],[0, -1669, -16051, -5139, -29721, -60000],[(0,-19000,-390000), (1,-19000,-189900), (2,467,4571), (3,449,4590), (7,-19000,-21849), (8,6073,-835), (10,1981,19714), (11,1953,19857), (15,-19000,124621), (24,3662,23276), (26,3546,23043), (27,1981,19914), (28,3646,23443), (30,3000,29900), (31,-19000,249900), (32,19000,-129900), (40,6096,-857), (48,19000,-13961), (56,19000,53951), (60,19000,115569), (62,19000,189900), (63,-19000,390000)]⟩),
 (68,⟨[-5, -3, -1, 1, 3, 5],[0, -11360, -23320, -8440, -46240, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-780,9120), (7,-19000,4420), (8,12840,-4300), (9,5580,28000), (10,5780,28800), (11,5730,28950), (15,-19000,103140), (24,6113,29333), (26,5880,29100), (27,5780,29000), (28,6080,29500), (30,5980,29400), (31,-19000,154900), (32,19000,-34900), (40,6980,25200), (48,19000,-10660), (56,19000,42220), (60,19000,68260), (62,19000,94900), (63,-19000,390000)]⟩),
 (69,⟨[-5, -3, -1, 1, 3, 5],[0, -11520, -23440, -7480, -45280, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-1060,8440), (7,-19000,4540), (8,13080,-5500), (9,5627,28300), (11,5460,28800), (15,-19000,102180), (24,6093,29433), (25,5660,28400), (26,5860,29200), (27,5810,29150), (28,6060,29600), (30,5960,29500), (31,-19000,154900), (32,19000,-34900), (40,7460,22800), (48,19000,-11620), (56,19000,42340), (60,19000,68420), (62,19000,94900), (63,-19000,390000)]⟩),
 (70,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 28200, 39600, 49600, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-8100,-36400), (4,-7000,-35100), (5,-6850,-32850), (7,-19000,-47100), (8,-5600,-33900), (12,-6200,-31100), (13,-6233,-31000), (15,-19000,7300), (24,-5300,-33600), (28,-5975,-30225), (29,-6200,-30900), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (40,-5100,-34400), (48,-4900,-34800), (56,19000,-9300), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (71,⟨[-5, -3, -1, 1, 3, 5],[0, 5350, 32875, 60000, 22200, 16562],[(0,-19000,-390000), (1,-19000,-94900), (3,-13862,-46838), (5,-13662,-46438), (7,-19000,-51775), (8,10809,-70709), (9,-13462,-46438), (12,-2775,-13975), (13,-2808,-13875), (15,-19000,34700), (24,2719,-30256), (28,-1402,-9655), (29,-2775,-13775), (30,-1656,-8381), (31,-19000,78338), (32,19000,-111462), (40,2919,-31056), (48,19000,-79100), (56,19000,-13975), (60,19000,51550), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk8_ok : dChunk8.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk9 : List (Nat × Lines) := [(72,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -23000, -8600, -46400, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-850,9350), (7,-19000,4100), (8,12800,-4100), (9,5700,28600), (11,5500,28400), (12,5800,28900), (13,5775,28975), (15,-19000,103300), (24,5900,28800), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6900,25600), (48,19000,-10500), (56,19000,41900), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (73,⟨[-38, -10, -3, 1, 6, 34],[0, 23533, 39864, 48882, 50367, 60000],[(0,-10261,-390000), (1,-1259,-47724), (3,-2362,-47049), (5,-2304,-46678), (7,-19000,-96764), (8,-1248,-47534), (9,-1149,-43571), (13,-1189,-43332), (15,-1690,-40329), (24,-544,-41597), (25,-1145,-43398), (28,-829,-31921), (29,-848,-32110), (30,-833,-31767), (31,-13238,390000), (32,-297,-48685), (40,-337,-48445), (48,19000,-67982), (56,19000,17036), (60,19000,166367), (62,19000,390000), (63,10261,390000)]⟩),
 (74,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -22600, -7000, -44800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-1250,8150), (7,-19000,3700), (8,13200,-6100), (9,5550,28050), (11,5300,27800), (13,5500,28200), (15,-19000,101700), (24,6233,28733), (25,5600,28100), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,7700,21600), (48,19000,-12100), (56,19000,41500), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (75,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -23200, -7600, -45400, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-1100,8600), (7,-19000,4300), (8,13050,-5350), (9,5600,28500), (11,5550,28650), (15,-19000,102300), (24,6133,29233), (25,5750,28850), (27,5600,28700), (28,6100,29400), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,7400,23100), (48,19000,-11500), (56,19000,42100), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (76,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 27667, 41800, 4000, -7533],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-7000,-34900), (7,-19000,-46567), (8,12283,-53983), (10,4967,-22800), (11,-6967,-34733), (12,5633,-21000), (14,-500,-2600), (15,-19000,52900), (28,5667,-20900), (30,753,3667), (31,-19000,102433), (32,19000,-87367), (40,5900,-21867), (44,5867,-21700), (48,19000,-60900), (56,19000,-8767), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (77,⟨[-5, -3, -1, 1, 3, 5],[0, -10720, -21840, -9680, -47480, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6080,15660), (7,-19000,2940), (8,12530,-2750), (9,5260,26400), (10,5460,27200), (11,5410,27150), (12,6327,28267), (14,6093,29100), (15,-19000,104380), (28,6160,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6410,28150), (44,6360,28300), (48,19000,-9420), (56,19000,40740), (60,19000,67620), (62,19000,94900), (63,-19000,390000)]⟩),
 (78,⟨[-5, -3, -1, 1, 3, 5],[0, 12267, 50067, 53578, 48267, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69167), (4,-1856,-51822), (5,-10328,-43350), (7,-19000,-68967), (8,-1656,-51822), (12,-6000,-30367), (13,-6233,-31067), (14,-6033,-30267), (15,-19000,8633), (28,-5967,-30267), (30,-6008,-30142), (31,-19000,34900), (32,19000,-154900), (40,450,-49717), (44,-5767,-31067), (48,2756,-56433), (56,19000,-31167), (60,19000,44633), (62,19000,94900), (63,-19000,390000)]⟩),
 (79,⟨[-5, -3, -1, 1, 3, 5],[0, -11733, -10633, -9933, -47733, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-650,9883), (5,-450,10283), (7,-19000,-8267), (8,12467,-2433), (9,2608,13142), (12,6000,29633), (13,5767,28933), (14,5967,29733), (15,-19000,104633), (28,6033,29733), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,9275,19808), (44,6233,28933), (48,19000,-9167), (56,19000,29533), (60,19000,68633), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk9_ok : dChunk9.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk10 : List (Nat × Lines) := [(80,⟨[-5, -3, -1, 1, 3, 5],[0, -11360, -22320, -9840, -47640, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6240,15980), (7,-19000,3420), (8,12490,-2550), (9,5530,27750), (11,5380,27600), (12,6047,29400), (13,5580,28000), (14,6013,29500), (15,-19000,104540), (28,6080,29500), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6330,28550), (44,6280,28700), (48,19000,-9260), (56,19000,41220), (60,19000,68260), (62,19000,94900), (63,-19000,390000)]⟩),
 (81,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 50000, 53533, 49600, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69100), (4,-1867,-51767), (5,-10333,-43300), (7,-19000,-68900), (8,-1667,-51767), (12,-6200,-31100), (13,-6233,-31000), (15,-19000,7300), (28,-5975,-30225), (29,-6200,-30900), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (40,100,-50000), (44,-5100,-34400), (48,2067,-55700), (56,19000,-31100), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (82,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -10000, -8600, -46400, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-1000,8900), (5,-800,9300), (7,-19000,-8900), (8,12800,-4100), (9,2450,12350), (12,5800,28900), (13,5767,29000), (15,-19000,103300), (28,5825,29025), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,9100,19000), (44,6900,25600), (48,19000,-10500), (56,19000,28900), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (83,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -18600, -8600, -46400, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-5000,13500), (7,-19000,-300), (8,12800,-4100), (9,4600,23100), (11,3300,21800), (12,5800,28900), (13,5767,29000), (15,-19000,103300), (28,5825,29025), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6950,25450), (44,6900,25600), (48,19000,-10500), (56,19000,37500), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (84,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 31200, 40600, 49600, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-9600,-40900), (4,-7750,-38850), (5,-6800,-33900), (7,-19000,-50100), (12,-6200,-31100), (13,-6233,-31000), (15,-19000,7300), (28,-6175,-30975), (29,-6200,-30900), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (36,-4800,-35900), (40,-4600,-35900), (44,-5100,-34400), (48,19000,-59700), (56,19000,-12300), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (85,⟨[-5, -3, -1, 1, 3, 5],[0, -10400, -22600, -33600, -47800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5300,26400), (3,5567,27933), (7,-19000,3700), (8,6550,27150), (10,6000,28500), (11,5600,28100), (12,6200,28900), (14,5975,29775), (15,-19000,104700), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6300,28800), (44,6233,29000), (46,6200,29100), (48,7200,26300), (56,19000,41500), (60,19000,67300), (62,19000,94900), (63,-19000,390000)]⟩),
 (86,⟨[-5, -3, -1, 1, 3, 5],[0, -10400, -22600, -10000, -47800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6300,16200), (7,-19000,3700), (8,12450,-2350), (9,5100,25600), (10,6000,28500), (11,5600,28100), (12,6200,28900), (14,6175,29025), (15,-19000,104700), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6300,28800), (44,6233,29000), (46,6200,29100), (48,19000,-9100), (56,19000,41500), (60,19000,67300), (62,19000,94900), (63,-19000,390000)]⟩),
 (87,⟨[-5, -3, -1, 1, 3, 5],[0, -10400, -20400, -10000, -47800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-5200,15100), (7,-19000,1500), (8,12450,-2350), (9,5050,25350), (11,4900,25200), (12,6200,28900), (13,5100,25600), (14,6175,29025), (15,-19000,104700), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6850,27150), (44,6233,29000), (46,6200,29100), (48,19000,-9100), (56,19000,39300), (60,19000,67300), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk10_ok : dChunk10.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk11 : List (Nat × Lines) := [(88,⟨[-5, -3, -1, 1, 3, 5],[0, -6400, -20000, -29700, -47800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,3300,16400), (3,4917,24683), (7,-19000,1100), (8,7525,22275), (10,5000,24900), (11,4950,24850), (14,5975,29775), (15,-19000,104700), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6950,26850), (42,6700,26600), (44,6900,27000), (46,6200,29100), (48,9150,20450), (56,19000,38900), (60,19000,63300), (62,19000,94900), (63,-19000,390000)]⟩),
 (89,⟨[-5, -3, -1, 1, 3, 5],[0, -6400, -20000, -10000, -47800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-5000,14900), (7,-19000,1100), (8,12450,-2350), (9,3100,15600), (10,6667,26567), (11,4950,24850), (14,6633,26733), (15,-19000,104700), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (40,6950,26850), (42,6700,26600), (44,6900,27000), (46,6200,29100), (48,19000,-9100), (56,19000,38900), (60,19000,63300), (62,19000,94900), (63,-19000,390000)]⟩),
 (90,⟨[-38, -10, -3, 1, 6, 34],[0, 60000, 17996, 29800, -36467, -60000],[(0,-10261,-390000), (1,-2150,-81600), (2,-2136,-81257), (3,-769,-29131), (7,-19000,-74896), (10,2108,-11772), (11,-520,-19655), (14,829,31394), (15,824,31421), (30,833,31567), (31,-9709,390000), (32,13253,-43153), (34,2727,-32627), (40,6051,58), (42,5972,-180), (44,6029,192), (46,6017,267), (48,19000,-48900), (56,19000,38904), (60,19000,129900), (62,19000,390000), (63,10261,390000)]⟩),
 (91,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43800, 49400, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-11000,-54900), (4,-2900,-46600), (6,-2950,-46550), (7,-19000,-62700), (8,-2700,-46600), (12,-2775,-46225), (14,-6000,-30100), (15,-6100,-29600), (31,-19000,34900), (32,19000,-154900), (40,-1000,-44900), (44,-1667,-42900), (46,-5975,-29975), (47,-6000,-29900), (48,900,-50400), (56,19000,-24900), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (92,⟨[-5, -3, -1, 1, 3, 5],[0, 12640, 25680, 37320, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6620,-32400), (4,-6370,-31950), (5,-6420,-32000), (6,-6220,-31200), (7,-19000,-44580), (8,-5720,-31500), (12,-5920,-30500), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (40,-5530,-31310), (44,-5860,-30320), (46,-5975,-29975), (47,-6000,-29900), (48,-5140,-32280), (56,19000,-6780), (60,19000,44260), (62,19000,94900), (63,-19000,390000)]⟩),
 (93,⟨[-5, -3, -1, 1, 3, 5],[0, 33333, 40200, 60000, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-16567,-82933), (3,-10100,-50400), (6,-10000,-50100), (7,-19000,-59100), (8,-50,-59850), (10,-3533,-43833), (12,-3333,-43433), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (40,-1900,-42200), (44,-2411,-40667), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-79100), (56,19000,-21300), (60,19000,23567), (62,19000,94900), (63,-19000,390000)]⟩),
 (94,⟨[-5, -3, -1, 1, 3, 5],[0, 32800, 39800, 60000, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-16300,-81600), (3,-10033,-50067), (7,-19000,-58700), (8,-50,-59850), (10,-3600,-43500), (11,-10000,-49900), (12,-3400,-43100), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (40,-2000,-41900), (44,-2050,-41750), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-79100), (56,19000,-20900), (60,19000,24100), (62,19000,94900), (63,-19000,390000)]⟩),
 (95,⟨[-5, -3, -1, 1, 3, 5],[0, -11520, -23440, -33960, -48200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5260,28600), (7,-19000,4540), (8,5693,28367), (9,5660,28400), (10,5860,29200), (11,5360,28700), (12,6060,29600), (14,6035,29725), (15,-19000,105100), (31,-19000,154900), (32,19000,-34900), (40,6190,29530), (44,6113,29760), (46,6025,30025), (47,6000,30100), (48,7220,26640), (56,19000,42340), (60,19000,68420), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk11_ok : dChunk11.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk12 : List (Nat × Lines) := [(96,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 25000, 37200, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6500,-31600), (4,-6200,-31100), (5,-6250,-31050), (7,-19000,-43900), (8,-5750,-31350), (12,-5975,-30225), (13,-6200,-30900), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (40,-5700,-30800), (44,-5933,-30100), (46,-5967,-30000), (47,-6000,-29900), (48,-5200,-32100), (56,19000,-6100), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (97,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 25800, 39000, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6900,-32800), (5,-6700,-32400), (7,-19000,-44700), (8,-6467,-32433), (9,-6500,-32400), (12,-5975,-30225), (13,-6200,-30900), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (40,-5500,-31400), (44,-5933,-30100), (46,-5975,-29975), (47,-6000,-29900), (48,-4300,-34800), (56,19000,-6900), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (98,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -23200, -34200, -48200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5550,28550), (7,-19000,4300), (8,5733,28567), (9,5700,28800), (11,5600,28700), (12,6100,29400), (13,5800,29100), (14,6000,29900), (15,-19000,105100), (31,-19000,154900), (32,19000,-34900), (40,6250,29350), (44,6067,29900), (46,6025,30025), (47,6000,30100), (48,7100,27000), (56,19000,42100), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (99,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43950, 49100, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-11038,-55088), (4,-2708,-46558), (6,-2875,-46325), (7,-19000,-62850), (12,-2775,-46225), (14,-6000,-30100), (15,-6100,-29600), (31,-19000,34900), (32,19000,-154900), (36,-2675,-46525), (40,-962,-45012), (44,-1667,-42900), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-68200), (56,19000,-25050), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (100,⟨[-5, -3, -1, 1, 3, 5],[0, 12320, 50120, 36360, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69220), (4,-1680,-51700), (5,-6260,-31200), (6,-6060,-30400), (7,-19000,-69020), (12,-5960,-30300), (14,-6000,-30100), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (36,-5860,-30600), (40,6980,-43240), (44,-1647,-17360), (46,-2775,-13975), (47,-2800,-13900), (48,7180,-43640), (56,19000,-31220), (60,19000,44580), (62,19000,94900), (63,-19000,390000)]⟩),
 (101,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 50000, 49100, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69100), (4,-1700,-51600), (5,-9225,-39975), (7,-19000,-68900), (12,-5975,-30225), (13,-6200,-30900), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (36,-2675,-46525), (40,550,-49550), (44,-5933,-30100), (46,-5967,-30000), (47,-6000,-29900), (48,750,-49950), (56,19000,-31100), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (102,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43550, 48700, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10938,-54588), (4,-2775,-46225), (6,-2825,-45975), (7,-19000,-62450), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (36,-2675,-46125), (38,-2775,-46025), (40,-1062,-44712), (44,-1667,-42900), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-67800), (56,19000,-24650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (103,⟨[-5, -3, -1, 1, 3, 5],[0, 12800, 49800, 36200, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-68900), (4,-1733,-51433), (5,-6500,-32400), (6,-6033,-30267), (7,-19000,-68700), (14,-6000,-30100), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (36,-5850,-30450), (38,-5900,-30400), (40,6900,-43000), (44,-1567,-17600), (46,-2775,-13975), (47,-2800,-13900), (48,7100,-43400), (56,19000,-30900), (60,19000,44100), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk12_ok : dChunk12.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk13 : List (Nat × Lines) := [(104,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 5600, -27000, -60000, -45333],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-1450,-7150), (6,4583,22317), (7,-19000,-24500), (14,4533,22567), (15,-7333,81900), (31,-19000,140233), (32,19000,-49567), (34,16000,10300), (36,16200,10700), (38,16150,10750), (40,16400,10700), (44,16300,11000), (46,7500,37400), (47,7475,37475), (48,16600,10300), (56,19000,13300), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (105,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43550, 35800, 27650, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10938,-54588), (4,-2775,-46225), (6,-6000,-30100), (7,-19000,-62450), (15,-16175,20775), (31,-19000,34900), (32,19000,-154900), (36,3775,-39675), (38,450,-36350), (39,-6000,-29900), (40,3975,-39675), (44,1692,-32825), (46,-3456,-17381), (47,-3481,-17306), (48,19000,-54900), (56,19000,-24650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (106,⟨[-5, -3, -1, 1, 3, 5],[0, -4240, -8080, -33840, -60000, -22200],[(0,-19000,-390000), (1,-19000,-94900), (3,1820,9800), (4,2320,10500), (5,2020,10200), (6,2220,11000), (7,-19000,-10820), (15,-19000,116900), (31,-19000,117100), (32,19000,-72700), (36,7400,26340), (38,5640,28100), (39,5607,28133), (40,12980,20960), (44,9293,32020), (46,7500,37400), (47,7475,37475), (48,13180,20560), (56,19000,26980), (60,19000,61140), (62,19000,94900), (63,-19000,390000)]⟩),
 (107,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 5600, -27000, -60000, -44667],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-1450,-7150), (6,4467,22233), (7,-19000,-24500), (15,-19000,116900), (31,-19000,139567), (32,19000,-50233), (34,16000,10300), (36,16200,10700), (38,16150,10750), (39,4467,22433), (40,16400,10700), (44,16300,11000), (46,7500,37400), (47,7475,37475), (48,16600,10300), (56,19000,13300), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (108,⟨[-5, -3, -1, 1, 3, 5],[0, 15780, -9080, -34340, -60000, -22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-7790,-39050), (3,2187,11167), (7,-19000,-9820), (15,-18900,116600), (31,-19000,117100), (32,19000,-72700), (34,12330,21310), (35,2220,11200), (36,12530,21710), (38,12480,21760), (39,5690,28550), (40,12730,21710), (44,12630,22010), (46,7500,37400), (47,7475,37475), (48,12930,21310), (56,19000,27980), (60,19000,41120), (62,19000,94900), (63,-19000,390000)]⟩),
 (109,⟨[-5, -3, -1, 1, 3, 5],[0, -11180, -8680, -34140, -60000, -22200],[(0,-19000,-390000), (1,-19000,-94900), (3,-1350,7230), (4,2220,11000), (5,1378,15212), (7,-19000,-10220), (15,-19000,116900), (31,-19000,117100), (32,19000,-72700), (36,5740,28300), (37,5490,27550), (38,5690,28350), (39,5657,28383), (40,12830,21410), (44,8137,35490), (46,7500,37400), (47,7475,37475), (48,13030,21010), (56,19000,27580), (60,19000,68080), (62,19000,94900), (63,-19000,390000)]⟩),
 (110,⟨[-5, -3, -1, 1, 3, 5],[0, 11467, 23800, 33800, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6267,-30167), (5,-6067,-29767), (7,-19000,-42700), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (33,-6000,-29900), (36,-5100,-28800), (37,-5833,-29067), (38,-5633,-28267), (39,-5667,-28233), (40,400,-23500), (44,-1789,-16933), (46,-2775,-13975), (47,-2800,-13900), (48,19000,-52900), (56,19000,-4900), (60,19000,45433), (62,19000,94900), (63,-19000,390000)]⟩),
 (111,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 41333, 60000, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10383,-51817), (6,-9433,-50667), (7,-19000,-60233), (8,-50,-59850), (10,-3111,-44544), (14,-6000,-30100), (15,-6100,-29600), (31,-19000,34900), (32,19000,-154900), (40,-1617,-43050), (42,-1867,-43300), (44,-1667,-42900), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-79100), (56,19000,-22433), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk13_ok : dChunk13.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk14 : List (Nat × Lines) := [(112,⟨[-5, -3, -1, 1, 3, 5],[0, 35500, 39800, 60000, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-17650,-88350), (3,-10033,-50067), (7,-19000,-58700), (8,-50,-59850), (10,-3367,-43267), (11,-10000,-49900), (14,-6000,-30100), (15,-6100,-29600), (31,-19000,34900), (32,19000,-154900), (40,-2000,-41900), (42,-2250,-42150), (44,-2050,-41750), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-79100), (56,19000,-20900), (60,19000,21400), (62,19000,94900), (63,-19000,390000)]⟩),
 (113,⟨[-5, -3, -1, 1, 3, 5],[0, -11467, -23800, -33800, -49067, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5000,28700), (7,-19000,4900), (8,6500,27400), (9,5633,28267), (10,6033,29733), (11,5900,29600), (14,6000,29900), (15,-19000,105967), (31,-19000,154900), (32,19000,-34900), (40,6317,30017), (42,6067,29767), (44,6267,30167), (46,6133,30567), (47,6108,30642), (48,7733,25967), (56,19000,42700), (60,19000,68367), (62,19000,94900), (63,-19000,390000)]⟩),
 (114,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 9333, -13578, -48200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-2383,-11817), (6,11356,2122), (7,-19000,-28233), (10,11556,2122), (14,6000,29900), (15,-19000,105100), (31,-19000,154900), (32,19000,-34900), (34,12794,683), (40,12894,783), (42,14133,4700), (44,14333,5100), (46,6025,30025), (47,6000,30100), (48,17411,-3933), (56,19000,9567), (60,14383,5150), (62,19000,94900), (63,-19000,390000)]⟩),
 (115,⟨[-5, -3, -1, 1, 3, 5],[0, 36200, 23667, 35800, -2000, 35800],[(0,-19000,-390000), (1,-19000,-94900), (2,-18000,-90100), (3,-6000,-29900), (7,-19000,-42567), (10,-2022,-25789), (11,-5967,-29733), (14,-3580,-18000), (15,-18900,58600), (31,-19000,59100), (32,19000,-130700), (34,50,-35950), (40,6417,-17350), (42,6167,-17600), (44,6367,-17200), (46,250,1150), (47,225,1225), (48,19000,-54900), (56,19000,-4767), (60,19000,20700), (62,19000,94900), (63,-19000,390000)]⟩),
 (116,⟨[-5, -3, -1, 1, 3, 5],[0, -10600, -23400, -35800, -49600, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5400,26900), (3,5800,29100), (6,6050,29650), (7,-19000,4500), (14,6000,29900), (15,5200,33900), (31,-19000,154900), (32,19000,-34900), (34,6250,29450), (38,6100,29600), (40,6550,29850), (42,6300,29600), (44,6500,30000), (46,6200,30900), (47,6175,30975), (48,7000,28700), (56,19000,42300), (60,19000,42500), (62,19000,94900), (63,-19000,390000)]⟩),
 (117,⟨[-5, -3, -1, 1, 3, 5],[0, -11000, -23800, -36200, -50000, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5600,27900), (3,5900,29600), (6,6000,29900), (7,-19000,4900), (15,-19000,106900), (31,-19000,154900), (32,19000,-34900), (34,6250,29850), (38,6100,30000), (39,6000,30100), (40,6550,30250), (42,6300,30000), (44,6500,30400), (46,6250,31150), (47,6225,31225), (48,7000,29100), (56,19000,42700), (60,19000,42900), (62,19000,94900), (63,-19000,390000)]⟩),
 (118,⟨[-5, -3, -1, 1, 3, 5],[0, -11400, -24200, -36600, -50400, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5800,28900), (3,5967,30067), (7,-19000,5300), (15,4800,35900), (31,-19000,154900), (32,19000,-34900), (34,6250,30250), (35,6000,30100), (38,6100,30400), (39,6067,30433), (40,6550,30650), (42,6300,30400), (44,6500,30800), (46,6300,31400), (47,6275,31475), (48,7000,29500), (56,19000,43100), (60,19000,43300), (62,19000,94900), (63,-19000,390000)]⟩),
 (119,⟨[-5, -3, -1, 1, 3, 5],[0, 12320, 23800, 36360, 46160, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-6060,-30400), (3,-6093,-30367), (7,-19000,-42700), (8,-5960,-30300), (10,-6000,-30100), (11,-6033,-29933), (15,-19000,10740), (31,-19000,34900), (32,19000,-154900), (40,-5590,-29490), (42,-5840,-29740), (43,-6000,-29900), (44,-5640,-29340), (46,-5770,-28950), (47,-5795,-28875), (48,19000,-55460), (56,19000,-4900), (60,19000,44580), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk14_ok : dChunk14.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk15 : List (Nat × Lines) := [(120,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -24200, -34800, -49600, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5300,29400), (7,-19000,5300), (8,6250,28650), (9,5800,29100), (10,6000,29900), (11,5967,30067), (15,-19000,106500), (31,-19000,154900), (32,19000,-34900), (40,6350,30450), (42,6050,30150), (43,6000,30100), (44,6300,30600), (46,6200,30900), (47,6175,30975), (48,7500,27200), (56,19000,43100), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (121,⟨[-5, -3, -1, 1, 3, 5],[0, -11200, -24200, -35800, -50800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5700,28400), (3,5933,29767), (7,-19000,5300), (10,6000,29900), (11,5967,30067), (15,4600,36900), (31,-19000,154900), (32,19000,-34900), (34,6100,29600), (40,6650,30750), (42,6400,30500), (43,6000,30100), (44,6600,30900), (46,6350,31650), (47,6325,31725), (48,7600,28100), (56,19000,43100), (60,19000,43300), (62,19000,94900), (63,-19000,390000)]⟩),
 (122,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -24600, -36200, -50800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,6000,29900), (3,5980,30000), (7,-19000,5700), (11,5900,30400), (15,4600,36900), (31,-19000,154900), (32,19000,-34900), (34,6050,30050), (35,6000,30100), (40,6550,31050), (42,6300,30800), (43,5933,30433), (44,6500,31200), (46,6350,31650), (47,6325,31725), (48,7400,28700), (56,19000,43500), (60,19000,43700), (62,19000,94900), (63,-19000,390000)]⟩),
 (123,⟨[-5, -3, -1, 1, 3, 5],[0, -7748, -24965, -23843, -60000, -22200],[(0,-19000,-390000), (1,-19000,-94900), (3,-411,24154), (7,-19000,6065), (11,-461,24404), (15,-19000,116900), (31,-19000,117100), (32,19000,-72700), (33,3774,18970), (34,3974,19770), (35,3941,19803), (40,8759,33624), (42,8509,33374), (43,6191,31057), (44,8709,33774), (46,7500,37400), (47,7475,37475), (48,19000,4743), (56,19000,43865), (60,19000,64648), (62,19000,94900), (63,-19000,390000)]⟩),
 (124,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -24600, -36600, -50800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,6000,29900), (3,5980,30000), (7,-19000,5700), (15,4600,36900), (31,-19000,154900), (32,19000,-34900), (34,6150,30350), (35,6067,30433), (39,5900,30600), (40,6550,31050), (42,6300,30800), (43,6100,30600), (44,6500,31200), (46,6350,31650), (47,6325,31725), (48,7200,29300), (56,19000,43500), (60,19000,43700), (62,19000,94900), (63,-19000,390000)]⟩),
 (125,⟨[-5, -3, -1, 1, 3, 5],[0, -12200, -24800, -35800, -50600, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5500,30200), (7,-19000,5900), (8,6000,29900), (9,5975,30025), (11,5867,30567), (15,-19000,107500), (31,-19000,154900), (32,19000,-34900), (40,6450,31150), (41,6000,30100), (42,6200,30900), (43,6150,30850), (44,6400,31300), (46,6325,31525), (47,6300,31600), (48,7500,28200), (56,19000,43700), (60,19000,69100), (62,19000,94900), (63,-19000,390000)]⟩),
 (126,⟨[-5, -3, -1, 1, 3, 5],[0, -14550, -29500, -22200, -60000, -30250],[(0,-19000,-390000), (1,-19000,-94900), (3,1862,20238), (7,-19000,10600), (9,1962,20338), (11,125,29525), (15,-19000,116900), (31,-19000,125150), (32,19000,-64650), (33,2062,20038), (40,7625,37025), (41,7175,35975), (42,7375,36775), (43,7325,36725), (44,7575,37175), (46,7500,37400), (47,7475,37475), (48,19000,3100), (56,19000,48400), (60,19000,71450), (62,19000,94900), (63,-19000,390000)]⟩),
 (127,⟨[-5, -3, -1, 1, 3, 5],[0, -14550, -29500, -26867, -60000, -22200],[(0,-19000,-390000), (1,-19000,-94900), (3,-1167,27933), (7,-19000,10600), (11,-1217,28183), (15,-19000,116900), (31,-19000,117100), (32,19000,-72700), (33,3079,23688), (35,3029,23738), (40,7625,37025), (41,7175,35975), (42,7375,36775), (43,7325,36725), (44,7575,37175), (46,7500,37400), (47,7475,37475), (48,19000,7767), (56,19000,48400), (60,19000,71450), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk15_ok : dChunk15.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk16 : List (Nat × Lines) := [(128,⟨[-5, -3, -1, 1, 3, 5],[0, -12200, -23400, -35400, -49600, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5500,28800), (4,5900,29400), (5,5867,29433), (7,-19000,4500), (8,6100,29400), (12,6000,29900), (13,5975,30025), (15,-19000,106500), (31,-19000,154900), (32,19000,-34900), (40,6550,29850), (44,6233,30800), (45,6000,30100), (46,6200,30900), (47,6175,30975), (48,7200,28100), (56,19000,42300), (60,19000,69100), (62,19000,94900), (63,-19000,390000)]⟩),
 (129,⟨[-5, -3, -1, 1, 3, 5],[0, 11800, 25000, 37800, 46400, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6700,-31800), (5,-6500,-31400), (7,-19000,-43900), (8,-5600,-32100), (9,-6300,-31400), (12,-6000,-30100), (13,-6025,-29975), (15,-19000,10500), (31,-19000,34900), (32,19000,-154900), (40,-5350,-30450), (44,-5767,-29200), (45,-6000,-29900), (46,-5800,-29100), (47,-5825,-29025), (48,-4200,-33700), (56,19000,-6100), (60,19000,45100), (62,19000,94900), (63,-19000,390000)]⟩),
 (130,⟨[-5, -3, -1, 1, 3, 5],[0, -12200, -23800, -35000, -49600, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5600,29300), (7,-19000,4900), (8,5867,29233), (9,5900,29600), (11,5700,29400), (12,6000,29900), (13,5975,30025), (15,-19000,106500), (31,-19000,154900), (32,19000,-34900), (40,6450,30150), (44,6233,30800), (45,6000,30100), (46,6200,30900), (47,6175,30975), (48,7400,27500), (56,19000,42700), (60,19000,69100), (62,19000,94900), (63,-19000,390000)]⟩),
 (131,⟨[-5, -3, -1, 1, 3, 5],[0, 11800, 24600, 36200, 46400, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6500,-31200), (4,-5933,-30433), (5,-6100,-30200), (7,-19000,-43500), (12,-6000,-30100), (13,-6025,-29975), (15,-19000,10500), (31,-19000,34900), (32,19000,-154900), (36,-5900,-30400), (40,-5700,-30400), (44,-5767,-29200), (45,-6000,-29900), (46,-5800,-29100), (47,-5825,-29025), (48,-5000,-31300), (56,19000,-5700), (60,19000,45100), (62,19000,94900), (63,-19000,390000)]⟩),
 (132,⟨[-5, -3, -1, 1, 3, 5],[0, 11200, 27200, 35800, 44000, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-8100,-35400), (4,-5500,-32600), (5,-6150,-29750), (7,-19000,-46100), (13,-6100,-29600), (15,-19000,12900), (31,-19000,34900), (32,19000,-154900), (36,-4400,-31500), (37,-6000,-29900), (40,-4200,-31500), (44,-5467,-27700), (45,-5700,-28400), (46,-5500,-27600), (47,-5525,-27525), (48,-4000,-31900), (56,19000,-8300), (60,19000,45700), (62,19000,94900), (63,-19000,390000)]⟩),
 (133,⟨[-5, -3, -1, 1, 3, 5],[0, 5750, 22250, 33075, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-8350,-30700), (5,-6831,-26344), (7,-19000,-41150), (13,-6781,-26194), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (33,-5612,-27962), (36,-5512,-27662), (37,-5546,-27629), (40,12,-22338), (44,-2742,-14075), (45,-2975,-14775), (46,-2775,-13975), (47,-2800,-13900), (48,19000,-52175), (56,19000,-3350), (60,19000,51150), (62,19000,94900), (63,-19000,390000)]⟩),
 (134,⟨[-5, -3, -1, 1, 3, 5],[0, 11680, 24200, 35640, 45920, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6360,-30660), (4,-6000,-30100), (5,-6040,-29900), (7,-19000,-43100), (15,-19000,10980), (31,-19000,34900), (32,19000,-154900), (36,-5940,-29800), (37,-5990,-29750), (39,-6040,-29700), (40,-5620,-29920), (44,-5707,-28900), (45,-5940,-29600), (46,-5740,-28800), (47,-5765,-28725), (48,-5040,-30700), (56,19000,-5300), (60,19000,45220), (62,19000,94900), (63,-19000,390000)]⟩),
 (135,⟨[-5, -3, -1, 1, 3, 5],[0, 5750, 21983, 32675, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-8217,-30300), (5,-6781,-26194), (7,-19000,-40883), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (33,-5546,-27629), (36,-5446,-27329), (37,-5479,-27296), (39,-6781,-25994), (40,-54,-22138), (44,-2742,-14075), (45,-2975,-14775), (46,-2775,-13975), (47,-2800,-13900), (48,19000,-51775), (56,19000,-3083), (60,19000,51150), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk16_ok : dChunk16.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk17 : List (Nat × Lines) := [(136,⟨[-5, -3, -1, 1, 3, 5],[0, 11000, 23800, 36200, 43200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6500,-30400), (5,-6300,-30000), (7,-19000,-42700), (8,-6000,-30100), (9,-6033,-29933), (13,-6125,-29475), (15,-19000,13700), (31,-19000,34900), (32,19000,-154900), (40,-4850,-28750), (41,-6000,-29900), (44,-5367,-27200), (45,-5600,-27900), (46,-5400,-27100), (47,-5425,-27025), (48,-3400,-32900), (56,19000,-4900), (60,19000,45900), (62,19000,94900), (63,-19000,390000)]⟩),
 (137,⟨[-5, -3, -1, 1, 3, 5],[0, -12533, -24200, -35467, -50933, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5633,29733), (7,-19000,5300), (8,5944,29622), (9,5967,30067), (11,5733,29833), (13,5933,30233), (15,-19000,107833), (31,-19000,154900), (32,19000,-34900), (40,6683,30783), (41,6000,30100), (44,6400,31633), (45,6167,30933), (46,6367,31733), (47,6342,31808), (48,7833,27533), (56,19000,43100), (60,19000,69433), (62,19000,94900), (63,-19000,390000)]⟩),
 (138,⟨[-5, -3, -1, 1, 3, 5],[0, 10600, 23400, 35800, 41600, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6500,-30000), (5,-6300,-29600), (7,-19000,-42300), (9,-6100,-29600), (13,-6175,-29225), (15,-19000,15300), (31,-19000,34900), (32,19000,-154900), (33,-6000,-29900), (40,-4550,-28050), (41,-6067,-29567), (44,-5167,-26200), (45,-5400,-26900), (46,-5200,-26100), (47,-5225,-26025), (48,19000,-54900), (56,19000,-4500), (60,19000,46300), (62,19000,94900), (63,-19000,390000)]⟩),
 (139,⟨[-5, -3, -1, 1, 3, 5],[0, 5750, 19512, 33675, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-7081,-26694), (7,-19000,-38412), (9,-6931,-26644), (11,-6981,-26594), (13,-6781,-26194), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (33,-6531,-27244), (40,-672,-20284), (41,-4928,-24541), (44,-2742,-14075), (45,-2975,-14775), (46,-2775,-13975), (47,-2800,-13900), (48,19000,-52775), (56,19000,-612), (60,19000,51150), (62,19000,94900), (63,-19000,390000)]⟩),
 (140,⟨[-5, -3, -1, 1, 3, 5],[0, 5750, 19912, 33075, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-7181,-27194), (5,-6831,-26344), (7,-19000,-38812), (13,-6781,-26194), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (33,-6581,-26594), (37,-6681,-26494), (40,-572,-20584), (41,-5028,-25041), (44,-2742,-14075), (45,-2975,-14775), (46,-2775,-13975), (47,-2800,-13900), (48,19000,-52175), (56,19000,-1012), (60,19000,51150), (62,19000,94900), (63,-19000,390000)]⟩),
 (141,⟨[-5, -3, -1, 1, 3, 5],[0, 5750, 19512, 32675, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6981,-26594), (5,-6781,-26194), (7,-19000,-38412), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (33,-6581,-26194), (37,-6731,-26044), (39,-6781,-25994), (40,-672,-20284), (41,-4928,-24541), (44,-2742,-14075), (45,-2975,-14775), (46,-2775,-13975), (47,-2800,-13900), (48,19000,-51775), (56,19000,-612), (60,19000,51150), (62,19000,94900), (63,-19000,390000)]⟩),
 (142,⟨[-5, -3, -1, 1, 3, 5],[0, -12480, -24560, -35800, -50720, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,5620,30080), (7,-19000,5660), (8,6000,29900), (9,5940,30200), (11,5907,30367), (15,-19000,107620), (31,-19000,154900), (32,19000,-34900), (40,6540,31000), (41,6090,30550), (43,5940,30400), (44,6490,31150), (45,6140,30800), (46,6340,31600), (47,6315,31675), (48,7560,28140), (56,19000,43460), (60,19000,69380), (62,19000,94900), (63,-19000,390000)]⟩),
 (143,⟨[-5, -3, -1, 1, 3, 5],[0, -14800, -29200, -22200, -60000, -30000],[(0,-19000,-390000), (1,-19000,-94900), (3,1800,20300), (7,-19000,10300), (9,1900,20400), (11,133,29233), (15,-19000,116900), (31,-19000,124900), (32,19000,-64900), (33,2000,20100), (40,7700,36800), (41,7250,36350), (43,7100,36200), (44,7650,36950), (45,7300,36600), (46,7500,37400), (47,7475,37475), (48,19000,3100), (56,19000,48100), (60,19000,71700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk17_ok : dChunk17.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk18 : List (Nat × Lines) := [(144,⟨[-5, -3, -1, 1, 3, 5],[0, -14800, -29200, -26667, -60000, -22200],[(0,-19000,-390000), (1,-19000,-94900), (3,-1117,27683), (7,-19000,10300), (11,-1167,27933), (15,-19000,116900), (31,-19000,117100), (32,19000,-72700), (33,2967,23600), (35,2917,23650), (40,7700,36800), (41,7250,36350), (43,7100,36200), (44,7650,36950), (45,7300,36600), (46,7500,37400), (47,7475,37475), (48,19000,7567), (56,19000,48100), (60,19000,71700), (62,19000,94900), (63,-19000,390000)]⟩),
 (145,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 45400, 37467, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-11400,-56900), (4,-3700,-49000), (6,-3733,-48900), (7,-19000,-64300), (15,-11367,-26000), (16,18800,-116300), (20,3833,-41467), (22,33,-37600), (23,-6278,-31289), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,19000,-56567), (52,3867,-41433), (56,19000,-26500), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (146,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, 20950, -16850, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-13250,-34300), (4,10738,-10112), (5,2575,12975), (6,2775,13775), (7,-19000,-39850), (15,-19000,79100), (16,18800,-34100), (20,10788,5962), (22,2825,13925), (23,2775,13975), (28,6831,25744), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,18900,-2150), (52,18800,-2050), (56,19000,-2050), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩),
 (147,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 34500, 30200, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-8675,-43275), (6,-7500,-37600), (7,-19000,-53400), (15,-19000,-3100), (16,18800,-116300), (18,1550,-33050), (20,2000,-32300), (22,1850,-32150), (23,-5067,-25233), (28,1950,-32050), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,2150,-32450), (52,2050,-32350), (56,19000,-15600), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (148,⟨[-5, -3, -1, 1, 3, 5],[0, 4133, -11300, -27733, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-1967,-9933), (3,2725,13925), (7,-19000,-7600), (15,-2867,30700), (16,18800,-34100), (18,7617,18817), (19,2775,13975), (20,8067,19567), (22,7917,19717), (23,4589,23044), (28,8017,19817), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,8217,19417), (52,8117,19517), (56,19000,30200), (60,19000,52767), (62,19000,94900), (63,-19000,390000)]⟩),
 (149,⟨[-5, -3, -1, 1, 3, 5],[0, -5750, 19950, -17850, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-12950,-33000), (4,10488,-9362), (5,2750,13850), (7,-19000,-38850), (15,-19000,79100), (16,18800,-34100), (20,10538,7212), (21,2775,13975), (22,2975,14775), (23,2942,14808), (28,6781,25994), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,18900,-1150), (52,18800,-1050), (56,19000,-1050), (60,19000,62650), (62,19000,94900), (63,-19000,390000)]⟩),
 (150,⟨[-5, -3, -1, 1, 3, 5],[0, -9548, -13565, -29243, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1909,15374), (5,2109,15774), (7,-19000,-5335), (15,-19000,79100), (16,18800,-34100), (17,2209,15674), (20,7706,21371), (21,4674,23470), (22,4874,24270), (23,4841,24303), (28,6307,28367), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,7839,21304), (52,7739,21404), (56,19000,32465), (60,19000,66448), (62,19000,94900), (63,-19000,390000)]⟩),
 (151,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, 18867, -18933, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-15433,-34400), (4,10217,-8550), (5,2750,13850), (7,-19000,-37767), (15,-19000,79100), (16,18800,-34100), (20,10267,8567), (21,3122,15711), (23,1733,17100), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,18900,-67), (52,18800,33), (56,19000,33), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk18_ok : dChunk18.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk19 : List (Nat × Lines) := [(152,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -15067, -30244, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1533,16500), (5,1733,16900), (7,-19000,-3833), (15,-19000,79100), (16,18800,-34100), (17,3717,18683), (20,7456,22622), (21,5007,25137), (23,4561,25583), (28,6025,29775), (29,5800,29100), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,7589,22556), (52,7489,22656), (56,19000,33967), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩),
 (153,⟨[-10, -6, -2, 1, 5, 10],[0, 32218, 60000, 3200, 4636, -34566],[(0,-19000,-390000), (1,-19000,-189900), (2,-8005,-80145), (3,-7525,-75150), (4,7864,-44172), (6,2489,-17183), (7,-19000,-97900), (15,-19000,90264), (20,4196,-7496), (22,4117,-7417), (23,-309,-2991), (28,4174,-7274), (30,1728,17183), (31,-19000,224466), (32,19000,-155334), (36,7881,-44139), (48,19000,-22300), (52,18867,-22167), (56,19000,-22100), (60,19000,81682), (62,19000,189900), (63,-19000,390000)]⟩),
 (154,⟨[-5, -3, -1, 1, 3, 5],[0, 12400, 27000, 36400, 48800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-7400,-34500), (4,-6700,-33600), (5,-6300,-31400), (6,-6100,-30600), (7,-19000,-45900), (15,-19000,8100), (20,-5900,-30600), (22,-6050,-30450), (23,-6100,-30400), (28,-5950,-30350), (30,-5975,-30225), (31,-19000,34900), (32,19000,-154900), (36,-5500,-32400), (48,-4700,-31800), (52,-4800,-31700), (56,19000,-8100), (60,19000,44500), (62,19000,94900), (63,-19000,390000)]⟩),
 (155,⟨[-5, -3, -1, 1, 3, 5],[0, 12320, 30840, 36360, 50080, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-9360,-40300), (4,-7660,-38400), (5,-6293,-31300), (7,-19000,-49740), (15,-19000,6820), (20,-6010,-30450), (21,-6260,-31200), (22,-6060,-30400), (23,-6093,-30367), (28,-5960,-30300), (30,-5985,-30175), (31,-19000,34900), (32,19000,-154900), (36,-4860,-35600), (48,-2760,-33700), (52,-2860,-33600), (56,19000,-11940), (60,19000,44580), (62,19000,94900), (63,-19000,390000)]⟩),
 (156,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 30600, 37200, 50000, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-9300,-40000), (4,-7600,-38100), (5,-6300,-31200), (7,-19000,-49500), (15,-19000,6900), (20,-5100,-34600), (21,-6233,-31067), (23,-6300,-31000), (28,-5975,-30225), (29,-6200,-30900), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (36,-4900,-35400), (48,-3300,-34000), (52,-3400,-33900), (56,19000,-11700), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (157,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 50800, 49100, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-12750,-63650), (4,-1567,-52267), (6,-2875,-46325), (7,-19000,-69700), (12,-2775,-46225), (14,-6000,-30100), (15,-6100,-29600), (31,-19000,34900), (32,19000,-154900), (36,700,-50000), (44,-1667,-42900), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-68200), (52,750,-49950), (56,19000,-31900), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (158,⟨[-5, -3, -1, 1, 3, 5],[0, 17280, 55080, 51240, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-74180), (4,-853,-55833), (5,-8740,-43600), (6,-8540,-42800), (7,-19000,-73980), (12,-5340,-33400), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (36,1770,-53210), (44,-5087,-32640), (46,-5975,-29975), (47,-6000,-29900), (48,1920,-53260), (52,1820,-53160), (56,19000,-36180), (60,19000,39620), (62,19000,94900), (63,-19000,390000)]⟩),
 (159,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 50000, 48700, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69100), (4,-1700,-51600), (5,-8150,-40650), (7,-19000,-68900), (12,-5975,-30225), (13,-6200,-30900), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (36,500,-49400), (44,-5933,-30100), (46,-5967,-30000), (47,-6000,-29900), (48,650,-49450), (52,550,-49350), (56,19000,-31100), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk19_ok : dChunk19.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk20 : List (Nat × Lines) := [(160,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43550, 45475, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10938,-54588), (4,-2775,-46225), (6,-3631,-41944), (7,-19000,-62450), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (36,-1112,-44562), (38,-1969,-43606), (44,-1667,-42900), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-64575), (52,-1062,-44512), (56,19000,-24650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (161,⟨[-5, -3, -1, 1, 3, 5],[0, 12800, 50600, 36200, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69700), (4,-1600,-52100), (5,-6500,-32400), (6,-5950,-30350), (7,-19000,-69500), (14,-6000,-30100), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (36,7050,-43450), (38,-5900,-30400), (44,-1567,-17600), (46,-2775,-13975), (47,-2800,-13900), (48,7200,-43500), (52,7100,-43400), (56,19000,-31700), (60,19000,44100), (62,19000,94900), (63,-19000,390000)]⟩),
 (162,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 6000, -27200, -60000, -45667],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-1550,-7650), (6,4617,22483), (7,-19000,-24900), (14,4567,22733), (15,-19000,116900), (31,-19000,140567), (32,19000,-49233), (34,15800,9700), (36,16450,10550), (38,16200,10900), (44,16300,11000), (46,7500,37400), (47,7475,37475), (48,16600,10500), (52,16500,10600), (56,19000,12900), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (163,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43550, 35800, 34500, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10938,-54588), (4,-2775,-46225), (6,-6000,-30100), (7,-19000,-62450), (15,-12750,3650), (31,-19000,34900), (32,19000,-154900), (36,2212,-41238), (38,450,-36350), (39,-6000,-29900), (44,550,-36250), (46,-4312,-21662), (47,-4338,-21588), (48,19000,-54900), (52,3775,-39675), (56,19000,-24650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (164,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 50000, 35800, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69100), (4,-1700,-51600), (5,-6200,-30900), (6,-6000,-30100), (7,-19000,-68900), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (36,6800,-42700), (38,-5950,-29950), (39,-6000,-29900), (44,-1667,-17300), (46,-2775,-13975), (47,-2800,-13900), (48,7100,-43000), (52,7000,-42900), (56,19000,-31100), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (165,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 6000, -27200, -60000, -45000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-1550,-7650), (6,4500,22400), (7,-19000,-24900), (15,-19000,116900), (31,-19000,139900), (32,19000,-49900), (34,15800,9700), (36,16450,10550), (38,16200,10900), (39,4500,22600), (44,16300,11000), (46,7500,37400), (47,7475,37475), (48,16600,10500), (52,16500,10600), (56,19000,12900), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (166,⟨[-5, -3, -1, 1, 3, 5],[0, 15180, -9080, -34740, -60000, -22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-7490,-37550), (3,2187,11167), (7,-19000,-9820), (15,-18900,116600), (31,-19000,117100), (32,19000,-72700), (34,12030,21010), (35,2220,11200), (36,12480,22160), (38,12430,22210), (39,5757,28883), (44,12530,22310), (46,7500,37400), (47,7475,37475), (48,12830,21810), (52,12730,21910), (56,19000,27980), (60,19000,41720), (62,19000,94900), (63,-19000,390000)]⟩),
 (167,⟨[-5, -3, -1, 1, 3, 5],[0, 11800, 47800, 34800, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-66900), (4,-2067,-49767), (5,-6025,-29975), (7,-19000,-66700), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (36,6350,-41350), (37,-6000,-29900), (38,-5800,-29100), (39,-5833,-29067), (44,-1733,-17100), (46,-2775,-13975), (47,-2800,-13900), (48,6500,-41400), (52,6400,-41300), (56,19000,-28900), (60,19000,45100), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk20_ok : dChunk20.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk21 : List (Nat × Lines) := [(168,⟨[-5, -3, -1, 1, 3, 5],[0, 11467, 23800, 33800, 44200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6267,-30167), (5,-6067,-29767), (7,-19000,-42700), (15,-19000,12700), (31,-19000,34900), (32,19000,-154900), (33,-6000,-29900), (36,-5150,-28850), (37,-5833,-29067), (38,-5633,-28267), (39,-5667,-28233), (44,-5456,-27933), (46,-5600,-28100), (47,-5550,-27650), (48,19000,-52900), (52,-5100,-28800), (56,19000,-4900), (60,19000,45433), (62,19000,94900), (63,-19000,390000)]⟩),
 (169,⟨[-5, -3, -1, 1, 3, 5],[0, 7160, 44960, 36200, 27840, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-64060), (4,-2540,-47400), (5,-6067,-30233), (7,-19000,-63860), (12,-6000,-30100), (13,-6605,-27075), (15,-19000,29060), (31,-19000,34900), (32,19000,-154900), (36,4230,-40630), (44,-3447,-17600), (45,-3680,-18300), (46,-3480,-17500), (47,-3505,-17425), (48,4380,-40680), (52,4280,-40580), (56,19000,-26060), (60,19000,49740), (62,19000,94900), (63,-19000,390000)]⟩),
 (170,⟨[-5, -3, -1, 1, 3, 5],[0, 11200, 49000, 35800, 44000, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-68100), (4,-1867,-50767), (5,-6150,-29750), (7,-19000,-67900), (13,-6100,-29600), (15,-19000,12900), (31,-19000,34900), (32,19000,-154900), (36,-4100,-31800), (37,-6000,-29900), (44,-5467,-27700), (45,-5700,-28400), (46,-5500,-27600), (47,-5525,-27525), (48,6600,-42500), (52,6500,-42400), (56,19000,-30100), (60,19000,45700), (62,19000,94900), (63,-19000,390000)]⟩),
 (171,⟨[-38, -10, -3, 1, 6, 34],[0, 10718, 28967, 23238, 16528, 60000],[(0,-10261,-390000), (1,-839,-31583), (3,-2636,-36973), (5,-1114,-22224), (7,-19000,-85867), (13,-1120,-22018), (15,-1125,-21864), (31,-13238,390000), (32,1382,-24921), (33,-833,-31567), (36,-596,-22743), (37,-601,-22737), (44,-591,-22548), (45,-390,-14717), (46,-376,-14374), (47,-1545,-7356), (48,19000,-42338), (52,1382,-24721), (56,19000,27933), (60,19000,179182), (62,19000,390000), (63,10261,390000)]⟩),
 (172,⟨[-5, -3, -1, 1, 3, 5],[0, 5750, 43550, 32675, 22200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-62650), (4,-2775,-46225), (5,-6781,-26194), (7,-19000,-62450), (15,-19000,34700), (31,-19000,34900), (32,19000,-154900), (36,5288,-38162), (37,-5479,-27296), (39,-6781,-25994), (44,-2742,-14075), (45,-2975,-14775), (46,-2775,-13975), (47,-2800,-13900), (48,5438,-38212), (52,5338,-38112), (56,19000,-24650), (60,19000,51150), (62,19000,94900), (63,-19000,390000)]⟩),
 (173,⟨[-5, -3, -1, 1, 3, 5],[0, 10700, 23800, 32700, 42000, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6650,-30550), (5,-6162,-29288), (7,-19000,-42700), (15,-19000,14900), (31,-19000,34900), (32,19000,-154900), (33,-6000,-29900), (36,-4600,-28300), (37,-5483,-27317), (39,-5550,-27250), (44,-5217,-26450), (45,-5450,-27150), (46,-5250,-26350), (47,-5275,-26275), (48,19000,-51800), (52,-4550,-28250), (56,19000,-4900), (60,19000,46200), (62,19000,94900), (63,-19000,390000)]⟩),
 (174,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 45400, 29800, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-11400,-56900), (4,-3700,-49000), (6,-3733,-48900), (7,-19000,-64300), (15,-15200,-14500), (16,18800,-116300), (20,3833,-41467), (22,1900,-31800), (23,-5000,-24900), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,19000,-48900), (52,7700,-37600), (54,1950,-31850), (56,19000,-26500), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (175,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, 4925, -32875, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-5238,-10262), (4,6731,1906), (5,2575,12975), (6,2775,13775), (7,-19000,-23825), (15,-19000,79100), (16,18800,-34100), (20,6831,25744), (22,6806,25869), (23,5446,27329), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,18900,13875), (52,18800,13975), (54,6831,25944), (56,19000,13975), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk21_ok : dChunk21.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk22 : List (Nat × Lines) := [(176,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 34100, 29800, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-8575,-42775), (6,-7500,-37600), (7,-19000,-53000), (15,-19000,-3100), (16,18800,-116300), (18,1750,-32450), (20,1950,-32050), (22,1900,-31800), (23,-5000,-24900), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,19000,-48900), (52,1983,-32017), (54,1950,-31850), (56,19000,-15200), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (177,⟨[-5, -3, -1, 1, 3, 5],[0, 4667, -11300, -27867, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-2233,-11267), (3,2725,13925), (7,-19000,-7600), (15,-2933,30900), (16,18800,-34100), (18,7883,19083), (19,2775,13975), (20,8083,19483), (22,8033,19733), (23,4611,23156), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,8767), (52,8183,19583), (54,8083,19683), (56,19000,30200), (60,19000,52233), (62,19000,94900), (63,-19000,390000)]⟩),
 (178,⟨[-5, -3, -1, 1, 3, 5],[0, -11200, 2000, -35800, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6700,-8800), (4,6000,4100), (5,1833,16600), (7,-19000,-20900), (15,-19000,79100), (16,18800,-34100), (20,6100,29400), (21,5500,27600), (22,6075,29525), (23,5933,29767), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,18900,16800), (52,18800,16900), (54,6100,29600), (56,19000,16900), (60,19000,68100), (62,19000,94900), (63,-19000,390000)]⟩),
 (179,⟨[-5, -3, -1, 1, 3, 5],[0, -11200, -14667, -35800, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,1633,16200), (5,1833,16600), (7,-19000,-4233), (15,-19000,79100), (16,18800,-34100), (17,3617,18183), (20,7522,22289), (21,5500,27600), (22,6075,29525), (23,5933,29767), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10567,25133), (52,10467,25233), (54,6100,29600), (56,19000,33567), (60,19000,68100), (62,19000,94900), (63,-19000,390000)]⟩),
 (180,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 44550, 40788, 54650, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-11188,-55838), (4,-2608,-47058), (6,-6831,-34256), (7,-19000,-63450), (15,-7031,-33656), (20,-2775,-46225), (22,-4803,-36084), (23,-6831,-34056), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (36,-2575,-47025), (48,19000,-59888), (52,1781,-42669), (54,-797,-40091), (56,19000,-25650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (181,⟨[-5, -3, -1, 1, 3, 5],[0, 12800, 26200, 36200, 48533, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6800,-33100), (4,-5667,-31767), (5,-6500,-32400), (6,-6067,-30433), (7,-19000,-45100), (15,-19000,8367), (20,-5833,-30933), (22,-5925,-30475), (23,-6067,-30233), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (36,-5633,-31733), (48,-5000,-31300), (52,-5100,-31200), (54,-5900,-30400), (56,19000,-7300), (60,19000,44100), (62,19000,94900), (63,-19000,390000)]⟩),
 (182,⟨[-5, -3, -1, 1, 3, 5],[0, 12800, 36600, 36200, 52000, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-12000,-48700), (4,-3933,-40433), (5,-6533,-32500), (7,-19000,-55500), (15,-19000,4900), (20,-5900,-30600), (21,-6500,-32400), (22,-5925,-30475), (23,-6067,-30233), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (36,-3900,-40400), (48,200,-36500), (52,100,-36400), (54,-5900,-30400), (56,19000,-17700), (60,19000,44100), (62,19000,94900), (63,-19000,390000)]⟩),
 (183,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43550, 36200, 48533, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10938,-54588), (4,-2775,-46225), (6,-6067,-30433), (7,-19000,-62450), (15,-6267,-29833), (22,-5950,-30350), (23,-6067,-30233), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (36,-1296,-44746), (38,-1822,-43167), (48,19000,-55300), (52,3575,-39875), (54,350,-36650), (56,19000,-24650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk22_ok : dChunk22.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk23 : List (Nat × Lines) := [(184,⟨[-5, -3, -1, 1, 3, 5],[0, 14933, 30267, 36200, 48533, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-7767,-38133), (4,-4989,-35156), (5,-7567,-37733), (6,-6067,-30433), (7,-19000,-49167), (15,-19000,8367), (22,-5833,-30933), (23,-6067,-30233), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (36,-4617,-34783), (38,-5633,-31733), (48,-2967,-33333), (52,-3067,-33233), (54,-5367,-30933), (56,19000,-11367), (60,19000,41967), (62,19000,94900), (63,-19000,390000)]⟩),
 (185,⟨[-5, -3, -1, 1, 3, 5],[0, 18933, 29000, 36200, 48533, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-9367,-46933), (3,-7300,-36400), (6,-6067,-30433), (7,-19000,-47900), (15,-6267,-29833), (22,-6033,-30267), (23,-6067,-30233), (30,-6000,-30100), (31,-19000,34900), (32,19000,-154900), (34,-5133,-34233), (36,-4933,-33833), (38,-5633,-31733), (48,19000,-55300), (52,-4317,-31983), (54,-5900,-30400), (56,19000,-10100), (60,19000,37967), (62,19000,94900), (63,-19000,390000)]⟩),
 (186,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43550, 44267, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10938,-54588), (4,-2775,-46225), (6,-3933,-40433), (7,-19000,-62450), (14,-6000,-30100), (15,-19000,9100), (31,-19000,34900), (32,19000,-154900), (36,-1112,-44562), (38,-1700,-42800), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-63367), (52,-458,-43908), (54,-1667,-42700), (56,19000,-24650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (187,⟨[-5, -3, -1, 1, 3, 5],[0, 2300, 40100, 2300, 2600, 3500],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-59200), (4,6067,-33933), (5,-1250,-6150), (6,-300,-2100), (7,-19000,-59000), (14,-350,-1850), (15,-19000,54300), (31,-19000,91400), (32,19000,-98400), (36,-50,-2550), (38,-83,-2450), (46,-300,-1900), (47,-350,-1650), (48,18900,-21300), (52,18800,-21200), (54,-50,-2350), (56,19000,-21200), (60,19000,54600), (62,19000,94900), (63,-19000,390000)]⟩),
 (188,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 5400, -27600, -60000, -46333],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-1400,-6900), (6,4683,22817), (7,-19000,-24300), (14,4633,23067), (15,-19000,116900), (31,-19000,141233), (32,19000,-48567), (34,16100,10600), (36,16300,11000), (38,16267,11100), (46,7500,37400), (47,7475,37475), (48,19000,8500), (52,16400,11100), (54,16300,11200), (56,19000,13500), (60,19000,13700), (62,19000,94900), (63,-19000,390000)]⟩),
 (189,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 43550, 35800, 47467, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10938,-54588), (4,-2775,-46225), (6,-6000,-30100), (7,-19000,-62450), (15,-6267,-28767), (31,-19000,34900), (32,19000,-154900), (36,-1029,-44479), (38,-1644,-42633), (39,-6000,-29900), (46,-5933,-29767), (47,-5958,-29692), (48,19000,-54900), (52,3775,-39675), (54,450,-36350), (56,19000,-24650), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (190,⟨[-5, -3, -1, 1, 3, 5],[0, 13067, 50867, 35800, 47467, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69967), (4,-1556,-52322), (5,-6633,-33067), (6,-6000,-30100), (7,-19000,-69767), (15,-19000,9433), (31,-19000,34900), (32,19000,-154900), (36,-5733,-30367), (38,-5767,-30267), (39,-6000,-29900), (46,-5933,-29767), (47,-5958,-29692), (48,7533,-43433), (52,7433,-43333), (54,-5733,-30167), (56,19000,-31967), (60,19000,43833), (62,19000,94900), (63,-19000,390000)]⟩),
 (191,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 5400, -27600, -60000, -45667],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-1400,-6900), (6,4567,22733), (7,-19000,-24300), (15,-19000,116900), (31,-19000,140567), (32,19000,-49233), (34,16100,10600), (36,16300,11000), (38,16267,11100), (39,4567,22933), (46,7500,37400), (47,7475,37475), (48,19000,8500), (52,16400,11100), (54,16300,11200), (56,19000,13500), (60,19000,13700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk23_ok : dChunk23.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk24 : List (Nat × Lines) := [(192,⟨[-5, -3, -1, 1, 3, 5],[0, 1700, 39500, 1700, 2000, 9500],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-58600), (4,4967,-34433), (5,-975,-4725), (7,-19000,-58400), (15,-19000,54900), (31,-19000,85400), (32,19000,-104400), (36,-50,-1950), (37,-950,-4650), (38,-83,-1850), (39,-317,-1483), (46,-250,-1350), (47,-275,-1275), (48,18900,-20700), (52,18800,-20600), (54,-50,-1750), (56,19000,-20600), (60,19000,55200), (62,19000,94900), (63,-19000,390000)]⟩),
 (193,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 33700, 29200, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-8475,-42275), (6,-7500,-37600), (7,-19000,-52600), (15,-19000,-3100), (16,18800,-116300), (18,1917,-31883), (22,1750,-31050), (23,-4900,-24400), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,19000,-48300), (50,1950,-31850), (52,2150,-31450), (54,2100,-31400), (56,19000,-14800), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (194,⟨[-5, -3, -1, 1, 3, 5],[0, 5200, -11300, -28200, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-2500,-12600), (3,2725,13925), (7,-19000,-7600), (15,-3100,31400), (16,18800,-34100), (18,8117,19317), (19,2775,13975), (22,7950,20150), (23,4667,23433), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,9100), (50,8150,19350), (52,8350,19750), (54,8300,19800), (56,19000,30200), (60,19000,30400), (62,19000,94900), (63,-19000,390000)]⟩),
 (195,⟨[-5, -3, -1, 1, 3, 5],[0, 9775, 19150, -500, 37300, -500],[(0,-19000,-390000), (1,-19000,-94900), (2,-4788,-24038), (3,-4838,-24088), (4,-4588,-23638), (6,-4662,-23412), (7,-19000,-38050), (15,-19000,19600), (16,18800,-93600), (20,1284,-6022), (22,50,150), (23,30,250), (31,-19000,95400), (32,19000,-94400), (48,9825,-9425), (52,9725,-9325), (54,2519,-2119), (55,50,350), (56,19000,-250), (60,19000,47125), (62,19000,94900), (63,-19000,390000)]⟩),
 (196,⟨[-5, -3, -1, 1, 3, 5],[0, -5350, -10300, -36200, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,2375,12575), (4,2925,13325), (5,2575,12975), (6,2775,13775), (7,-19000,-8600), (15,-19000,79100), (16,18800,-34100), (20,6831,25744), (22,6806,25869), (23,5950,30150), (31,-19000,154900), (32,19000,-34900), (48,19000,17100), (52,12850,23250), (54,7662,28438), (55,6000,30100), (56,19000,29200), (60,19000,62250), (62,19000,94900), (63,-19000,390000)]⟩),
 (197,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 28425, -500, 37300, -500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-7156,-35681), (6,-2269,-30594), (7,-19000,-47325), (15,-19000,19600), (16,18800,-93600), (18,4588,-23938), (20,4788,-23538), (22,4762,-23412), (23,30,250), (31,-19000,95400), (32,19000,-94400), (48,19000,-18600), (52,14362,-13962), (54,9525,-9125), (55,50,350), (56,19000,-9525), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (198,⟨[-5, -3, -1, 1, 3, 5],[0, 24500, 18450, -500, 37300, -500],[(0,-19000,-390000), (1,-19000,-94900), (2,-12150,-60850), (3,-4688,-23338), (7,-19000,-37350), (15,-19000,19600), (16,18800,-93600), (18,2925,-15625), (19,-4662,-23212), (20,3125,-15225), (22,3100,-15100), (23,30,250), (31,-19000,95400), (32,19000,-94400), (48,19000,-18600), (52,9375,-8975), (54,6200,-5800), (55,50,350), (56,19000,450), (60,19000,32400), (62,19000,94900), (63,-19000,390000)]⟩),
 (199,⟨[-5, -3, -1, 1, 3, 5],[0, -11800, -10900, -36200, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-550,10250), (4,2775,13775), (5,2750,13850), (7,-19000,-8000), (15,-19000,79100), (16,18800,-34100), (20,6025,29775), (21,5800,29100), (22,6000,29900), (23,5950,30150), (31,-19000,154900), (32,19000,-34900), (48,19000,17100), (52,12550,23550), (54,6050,30050), (55,6000,30100), (56,19000,29800), (60,19000,68700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk24_ok : dChunk24.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk25 : List (Nat × Lines) := [(200,⟨[-5, -3, -1, 1, 3, 5],[0, 100, 12700, -500, 37300, -500],[(0,-19000,-390000), (1,-19000,-94900), (3,-6400,-19200), (5,-6200,-18800), (7,-19000,-31600), (15,-19000,19600), (16,18800,-93600), (17,-3225,-16025), (20,75,25), (21,-150,-650), (22,50,150), (23,0,400), (31,-19000,95400), (32,19000,-94400), (48,6600,-6200), (52,6500,-6100), (54,100,300), (55,50,350), (56,19000,6200), (60,19000,56800), (62,19000,94900), (63,-19000,390000)]⟩),
 (201,⟨[-5, -3, -1, 1, 3, 5],[0, -10720, -21840, -36200, -47480, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5460,27200), (3,5410,27150), (4,6327,28267), (6,5935,29575), (7,-19000,2940), (15,5540,30760), (20,6160,29100), (22,6000,29900), (23,5980,30000), (31,-19000,154900), (32,19000,-34900), (36,6360,28300), (48,19000,17100), (52,7080,29020), (54,6320,29780), (55,6000,30100), (56,19000,40740), (60,19000,67620), (62,19000,94900), (63,-19000,390000)]⟩),
 (202,⟨[-5, -3, -1, 1, 3, 5],[0, 12267, 50067, 35800, 48267, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69167), (4,-1689,-51656), (5,-6233,-31067), (6,-6033,-30267), (7,-19000,-68967), (15,-19000,8633), (20,-5967,-30267), (22,-6000,-30100), (23,-6050,-29850), (31,-19000,34900), (32,19000,-154900), (36,-5767,-31067), (48,7133,-43033), (52,7033,-42933), (54,-5933,-29967), (55,-6000,-29900), (56,19000,-31167), (60,19000,44633), (62,19000,94900), (63,-19000,390000)]⟩),
 (203,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 50000, 35800, 49600, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69100), (4,-1700,-51600), (5,-6233,-31000), (7,-19000,-68900), (15,-19000,7300), (20,-5975,-30225), (21,-6200,-30900), (22,-6000,-30100), (23,-6050,-29850), (31,-19000,34900), (32,19000,-154900), (36,-5100,-34400), (48,7100,-43000), (52,7000,-42900), (54,-5950,-29950), (55,-6000,-29900), (56,19000,-31100), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩),
 (204,⟨[-5, -3, -1, 1, 3, 5],[0, -10400, -22600, -36200, -47800, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5300,26400), (3,5600,28100), (4,6200,28900), (6,5975,29775), (7,-19000,3700), (15,5700,30600), (22,6000,29900), (23,5980,30000), (31,-19000,154900), (32,19000,-34900), (36,6250,28950), (38,6200,29100), (48,19000,17100), (52,6700,29400), (54,6400,29700), (55,6000,30100), (56,19000,41500), (60,19000,67300), (62,19000,94900), (63,-19000,390000)]⟩),
 (205,⟨[-5, -3, -1, 1, 3, 5],[0, 13600, 51400, 35800, 48200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-70500), (4,-1467,-52767), (5,-6900,-34400), (6,-6025,-30225), (7,-19000,-70300), (15,-19000,8700), (22,-6000,-30100), (23,-6050,-29850), (31,-19000,34900), (32,19000,-154900), (36,-5767,-31000), (38,-5800,-30900), (48,7800,-43700), (52,7700,-43600), (54,-5600,-30300), (55,-6000,-29900), (56,19000,-32500), (60,19000,43300), (62,19000,94900), (63,-19000,390000)]⟩),
 (206,⟨[-5, -3, -1, 1, 3, 5],[0, -11520, -23440, -36800, -48200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,5860,29200), (3,5810,29150), (4,6060,29600), (6,6000,29900), (7,-19000,4540), (15,5600,31300), (23,5800,30900), (31,-19000,154900), (32,19000,-34900), (36,6140,29680), (38,6080,29860), (39,6000,30100), (48,19000,17700), (52,6580,30120), (54,6270,30430), (55,6100,30600), (56,19000,42340), (60,19000,68420), (62,19000,94900), (63,-19000,390000)]⟩),
 (207,⟨[-5, -3, -1, 1, 3, 5],[0, 12200, 50000, 35200, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-69100), (4,-1700,-51600), (5,-6200,-30900), (6,-6000,-30100), (7,-19000,-68900), (15,-19000,9100), (23,-6200,-29100), (31,-19000,34900), (32,19000,-154900), (36,-5933,-30100), (38,-5967,-30000), (39,-6000,-29900), (48,7400,-42700), (52,7300,-42600), (54,-5800,-29500), (55,-5900,-29400), (56,19000,-31100), (60,19000,44700), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk25_ok : dChunk25.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk26 : List (Nat × Lines) := [(208,⟨[-5, -3, -1, 1, 3, 5],[0, 12480, 24560, 35440, 47520, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-6140,-30800), (3,-6190,-30850), (4,-5940,-30400), (6,-6000,-30100), (7,-19000,-43460), (15,-19000,9380), (31,-19000,34900), (32,19000,-154900), (36,-5790,-30250), (38,-5873,-30000), (39,-5965,-29725), (47,-6140,-29200), (48,19000,-54540), (52,-5540,-30000), (54,-5790,-29750), (55,-5940,-29600), (56,19000,-5660), (60,19000,44420), (62,19000,94900), (63,-19000,390000)]⟩),
 (209,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 18850, -500, 37300, -500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-4762,-23712), (6,-4662,-23412), (7,-19000,-37750), (15,-19000,19600), (16,18800,-93600), (18,4763,-23412), (22,3192,-15558), (23,30,250), (31,-19000,95400), (32,19000,-94400), (48,19000,-18600), (50,9375,-9575), (52,9575,-9175), (54,9525,-9125), (55,50,350), (56,19000,50), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (210,⟨[-5, -3, -1, 1, 3, 5],[0, 37000, 18450, -500, 37300, -500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18400,-92100), (3,-4688,-23338), (7,-19000,-37350), (15,-19000,19600), (16,18800,-93600), (18,4662,-22912), (19,-4662,-23212), (22,3125,-15225), (23,30,250), (31,-19000,95400), (32,19000,-94400), (48,19000,-18600), (50,9175,-9375), (52,9375,-8975), (54,9325,-8925), (55,50,350), (56,19000,450), (60,19000,19900), (62,19000,94900), (63,-19000,390000)]⟩),
 (211,⟨[-5, -3, -1, 1, 3, 5],[0, 3844, -9489, -23222, 14578, -23222],[(0,-19000,-390000), (1,-19000,-94900), (2,-1822,-9211), (3,-1847,-9136), (7,-19000,-9411), (15,-19000,42322), (16,18800,-70878), (18,3358,6331), (19,2289,11678), (23,2256,11844), (31,-19000,118122), (32,19000,-71678), (48,19000,4122), (50,6567,15956), (51,2322,11711), (52,6767,16356), (54,6717,16406), (55,3837,19285), (56,19000,28389), (60,19000,53056), (62,19000,94900), (63,-19000,390000)]⟩),
 (212,⟨[-5, -3, -1, 1, 3, 5],[0, -12200, -10900, -37200, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-750,10050), (4,2775,13775), (5,2750,13850), (7,-19000,-8000), (15,-19000,79100), (16,18800,-34100), (20,6000,29900), (21,5975,30025), (23,5700,31400), (31,-19000,154900), (32,19000,-34900), (48,19000,18100), (52,13050,24050), (53,6000,30100), (54,6200,30900), (55,6167,30933), (56,19000,29800), (60,19000,69100), (62,19000,94900), (63,-19000,390000)]⟩),
 (213,⟨[-5, -3, -1, 1, 3, 5],[0, -800, 11267, -3000, 34800, -3000],[(0,-19000,-390000), (1,-19000,-94900), (3,-6133,-17500), (5,-5933,-17100), (7,-19000,-30167), (15,-19000,22100), (16,18800,-91100), (17,-2867,-14233), (20,300,1400), (21,275,1525), (23,0,2900), (31,-19000,97900), (32,19000,-91900), (48,7133,-4233), (52,7033,-4133), (53,300,1600), (54,500,2400), (55,467,2433), (56,19000,7633), (60,19000,57700), (62,19000,94900), (63,-19000,390000)]⟩),
 (214,⟨[-5, -3, -1, 1, 3, 5],[0, 11800, 49600, 34800, 48200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (3,-19000,-68700), (4,-1767,-51267), (5,-6067,-30100), (7,-19000,-68500), (15,-19000,8700), (20,-6000,-30100), (21,-6025,-29975), (23,-6300,-28600), (31,-19000,34900), (32,19000,-154900), (36,-5800,-30900), (48,7400,-42300), (52,7300,-42200), (53,-6000,-29900), (54,-5800,-29100), (55,-5833,-29067), (56,19000,-30700), (60,19000,45100), (62,19000,94900), (63,-19000,390000)]⟩),
 (215,⟨[-5, -3, -1, 1, 3, 5],[0, -18450, -18150, -55950, -18150, -44875],[(0,-19000,-390000), (1,-19000,-94900), (3,-250,17800), (5,-50,18200), (7,-19000,-750), (15,-19000,75050), (16,13262,-21538), (17,4454,22504), (21,3303,28259), (23,-2769,58619), (31,-19000,139775), (32,19000,-50025), (48,18900,36950), (49,4488,22538), (52,18800,37050), (53,9125,45725), (54,9325,46525), (55,9292,46558), (56,19000,37050), (60,19000,75350), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk26_ok : dChunk26.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk27 : List (Nat × Lines) := [(216,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 33700, 30200, 60000, 22200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-8475,-42275), (6,-6625,-40225), (7,-19000,-52600), (15,-19000,-3100), (16,18800,-116300), (18,1850,-32150), (22,1650,-31950), (23,-5067,-25233), (24,1950,-32050), (26,1917,-31883), (30,-2220,-11200), (31,-19000,72700), (32,19000,-117100), (48,2050,-32350), (56,19000,-14800), (58,1950,-31850), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (217,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 1400, 1800, 3200, -34600],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-425,-2025), (7,-19000,-20300), (15,-800,-900), (16,18800,-59500), (18,8950,-10850), (19,-400,-1900), (22,-300,-1600), (23,-333,-1567), (24,9050,-10750), (26,6000,4500), (30,3460,17200), (31,-19000,129500), (32,19000,-60300), (48,9150,-11050), (56,19000,17500), (58,18100,16600), (60,19000,17700), (62,19000,94900), (63,-19000,390000)]⟩),
 (218,⟨[-5, -3, -1, 1, 3, 5],[0, 25400, -11600, -17100, -22200, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-12600,-63100), (3,2750,13850), (7,-19000,-7300), (15,2450,14750), (16,18800,-34100), (18,10575,6425), (19,2817,14183), (23,2650,14350), (24,10675,6525), (26,8067,19567), (27,2850,14350), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,10775,6225), (56,19000,30500), (58,18400,29900), (60,19000,30700), (62,19000,94900), (63,-19000,390000)]⟩),
 (219,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 40200, 60000, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10100,-50400), (6,-10000,-50100), (7,-19000,-59100), (8,-50,-59850), (10,-3300,-43600), (14,-6000,-30100), (15,-6100,-29600), (31,-19000,34900), (32,19000,-154900), (40,-1667,-42900), (42,-1900,-42200), (46,-5975,-29975), (47,-6000,-29900), (48,19000,-79100), (56,19000,-21300), (58,-1300,-41600), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (220,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 24200, 60000, 47800, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10033,-50067), (7,-19000,-43100), (8,-50,-59850), (10,-5967,-30267), (11,-6100,-30400), (14,-6000,-30100), (15,-6100,-29600), (31,-19000,34900), (32,19000,-154900), (40,-1667,-42900), (42,-5900,-30200), (46,-5950,-30050), (47,-6000,-29900), (48,19000,-79100), (56,19000,-5300), (58,6700,-17600), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (221,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, -19800, -48900, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-50,-150), (6,9800,9900), (7,-19000,-18900), (10,10000,9900), (14,6000,29900), (15,-19000,105800), (31,-19000,154900), (32,19000,-34900), (34,10100,9600), (40,14450,5450), (42,12225,12125), (46,6112,30462), (47,6088,30538), (48,14650,5050), (56,19000,18900), (58,18800,18700), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (222,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, 300, -18750, -500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-83,-317), (7,-19000,-18900), (10,83,-17), (11,-50,-150), (14,50,150), (15,-19000,75650), (31,-19000,95400), (32,19000,-94400), (34,250,-650), (40,9425,-9625), (42,4688,4588), (46,2344,11619), (47,2319,11694), (48,9625,-10025), (56,19000,18900), (58,18800,18700), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (223,⟨[-5, -3, -1, 1, 3, 5],[0, 15086, -22714, -34771, -60000, -58286],[(0,-19000,-390000), (1,-19000,-94900), (2,-7443,-37314), (3,5629,28243), (6,5879,28793), (7,-19000,3814), (14,5829,29043), (15,-857,62471), (31,-19000,153186), (32,19000,-36614), (34,6029,28643), (38,5929,28743), (40,12514,22357), (42,9321,31936), (46,7500,37400), (47,7475,37475), (48,12714,21957), (56,19000,41614), (58,18800,41414), (60,19000,41814), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk27_ok : dChunk27.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk28 : List (Nat × Lines) := [(224,⟨[-5, -3, -1, 1, 3, 5],[0, 14914, -22886, -34829, -60000, -57714],[(0,-19000,-390000), (1,-19000,-94900), (2,-7357,-36886), (3,5671,28457), (6,5771,28757), (7,-19000,3986), (15,-19000,116900), (31,-19000,152614), (32,19000,-37186), (34,5971,28757), (38,5805,28924), (39,5771,28957), (40,12486,22443), (42,9279,32064), (46,7500,37400), (47,7475,37475), (48,12686,22043), (56,19000,41786), (58,18800,41586), (60,19000,41986), (62,19000,94900), (63,-19000,390000)]⟩),
 (225,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 23800, 60000, 47200, 60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-10033,-50067), (7,-19000,-42700), (8,-50,-59850), (10,-6000,-30100), (11,-6033,-29933), (15,-19000,9700), (31,-19000,34900), (32,19000,-154900), (40,-1567,-42600), (42,-5850,-29750), (43,-6000,-29900), (46,-5900,-29600), (47,-5925,-29525), (48,19000,-79100), (56,19000,-4900), (58,6900,-17000), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (226,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, 500, -18450, 500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-117,-483), (7,-19000,-18900), (10,-50,-350), (11,-83,-183), (15,-19000,75350), (31,-19000,94400), (32,19000,-95400), (34,50,-650), (40,9375,-9775), (42,4612,4512), (43,-50,-150), (46,2306,11431), (47,2281,11506), (48,9575,-10175), (56,19000,18900), (58,18800,18700), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (227,⟨[-5, -3, -1, 1, 3, 5],[0, 17371, -20429, -30943, -40457, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-8586,-43029), (3,5007,25336), (7,-19000,1529), (15,4657,26386), (16,9671,11543), (18,7264,23579), (19,5057,25386), (22,5157,25686), (23,5124,25719), (26,6595,26924), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,11843), (50,7314,23529), (56,19000,39329), (58,18800,39129), (60,19000,39529), (62,19000,94900), (63,-19000,390000)]⟩),
 (228,⟨[-5, -3, -1, 1, 3, 5],[0, 14000, -23800, -32750, -41300, -60000],[(0,-19000,-390000), (1,-19000,-94900), (2,-6900,-34600), (3,4375,28075), (7,-19000,4900), (15,4175,28675), (16,9250,13650), (18,6812,25838), (19,5425,27225), (23,4375,28275), (26,6033,29733), (27,5900,29600), (30,6000,29900), (31,-19000,154900), (32,19000,-34900), (48,19000,13650), (50,6862,25788), (56,19000,42700), (58,18800,42500), (60,19000,42900), (62,19000,94900), (63,-19000,390000)]⟩),
 (229,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, -23120, -400, -38200],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-50,-150), (6,50,150), (7,-19000,-18900), (15,-11460,34680), (16,18800,-55900), (18,9475,-9275), (22,6333,6433), (23,3800,19100), (31,-19000,133100), (32,19000,-56700), (48,19000,4020), (50,15180,7840), (54,11460,11560), (55,3820,19200), (56,19000,18900), (58,18800,18700), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (230,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, -500, 37300, -500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-4688,-23338), (7,-19000,-18900), (15,-19000,19600), (16,18800,-93600), (18,4762,-23412), (19,-50,-150), (22,50,150), (23,30,250), (31,-19000,95400), (32,19000,-94400), (48,19000,-18600), (50,9525,-9125), (54,150,250), (55,50,350), (56,19000,18900), (58,18800,18700), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (231,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, -300, 37500, 500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-4712,-23462), (7,-19000,-18900), (15,-19000,19400), (16,18400,-92600), (18,4638,-23788), (19,-83,-183), (23,-117,-17), (31,-19000,94400), (32,19000,-95400), (48,19000,-18800), (50,9475,-9275), (51,-50,-150), (54,50,150), (55,17,183), (56,19000,18900), (58,18800,18700), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk28_ok : dChunk28.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunk29 : List (Nat × Lines) := [(232,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, 37800, 24733, 37400],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-6333,-31567), (7,-19000,-18900), (8,50,-37750), (10,-3740,-18800), (11,-6233,-6333), (15,-19000,32167), (31,-19000,57500), (32,19000,-132300), (40,2178,-31367), (42,-3092,-15558), (43,-6183,-6283), (47,-6233,-6133), (48,6633,-44533), (56,19000,18900), (58,18800,18700), (59,-50,-150), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩),
 (233,⟨[-5, -3, -1, 1, 3, 5],[0, 37800, 0, 300, 38100, 1500],[(0,-19000,-390000), (1,-19000,-94900), (2,-18800,-94100), (3,-9525,-9625), (7,-19000,-18900), (15,-19000,18800), (16,18200,-92600), (18,-150,-850), (19,-250,-350), (23,-300,-100), (31,-19000,93400), (32,19000,-96400), (48,9375,-9775), (50,9325,-9725), (51,-83,-317), (55,-250,-150), (56,19000,18900), (58,18800,18700), (59,-50,-150), (60,19000,19100), (62,19000,94900), (63,-19000,390000)]⟩)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem dChunk29_ok : dChunk29.all (fun r => checkD (rep.get r.1) r.2) = true := by decide +kernel
def dChunks : List (List (Nat × Lines)) := [dChunk0, dChunk1, dChunk2, dChunk3, dChunk4, dChunk5, dChunk6, dChunk7, dChunk8, dChunk9, dChunk10, dChunk11, dChunk12, dChunk13, dChunk14, dChunk15, dChunk16, dChunk17, dChunk18, dChunk19, dChunk20, dChunk21, dChunk22, dChunk23, dChunk24, dChunk25, dChunk26, dChunk27, dChunk28, dChunk29]
def dRows := dChunks.flatten
theorem dChunksChecked : dChunks.all (fun c => c.all (fun r => checkD (rep.get r.1) r.2)) = true := by
  simp only [dChunks,List.all_cons,List.all_nil,dChunk0_ok, dChunk1_ok, dChunk2_ok, dChunk3_ok, dChunk4_ok, dChunk5_ok, dChunk6_ok, dChunk7_ok, dChunk8_ok, dChunk9_ok, dChunk10_ok, dChunk11_ok, dChunk12_ok, dChunk13_ok, dChunk14_ok, dChunk15_ok, dChunk16_ok, dChunk17_ok, dChunk18_ok, dChunk19_ok, dChunk20_ok, dChunk21_ok, dChunk22_ok, dChunk23_ok, dChunk24_ok, dChunk25_ok, dChunk26_ok, dChunk27_ok, dChunk28_ok, dChunk29_ok,Bool.and_true]
theorem dRowIndices : dRows.map Prod.fst = List.range 234 := by decide +kernel
theorem dAllRows (i : Nat) (hi : i < rep.size) : ∃ w, checkD (rep.get i) w = true := by
  have hm : i ∈ dRows.map Prod.fst := by rw [dRowIndices]; exact List.mem_range.mpr hi
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hcr⟩ := List.mem_flatten.mp hr
  have hr' := List.all_eq_true.mp (List.all_eq_true.mp dChunksChecked c hc) r hcr
  exact ⟨r.2,he ▸ hr'⟩

theorem allCliques (B : Finset V) (hB : Clique neighbors B) : Realizes B := by
  obtain ⟨i,hi,g,hg⟩ := symmetric_atlas rep (by decide) cAllRows B hB
  obtain ⟨w,hw⟩ := dAllRows i hi
  exact direct_realizes B (rep.get i) w g hw hg
end GeometrySymData

namespace GeometryTransport
open AtlasCoverage GeometryGraph GeometrySymCover

/-- Transport a checked atlas of the standard label order to every order e.
Arbitrary Set families need no finite enumeration beyond encoding their image
as a subset of the 64 exact Boolean masks. -/
theorem transport
    (atlas : ∀ B : Finset V, Clique neighbors B → Realizes B) :
    ∀ (F : Set (Fin 6 → Bool)) (e : Fin 6 ≃ Fin 6),
      (∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
        r i = true → s i = false → r j = false → s j = true →
        r k = true → s k = false → r l = false → s l = true →
        (e i < e j ↔ e k < e l)) →
      ∃ u a : Fin 6 → ℤ, (∀ i, |u i| ≤ 40 ∧ |a i| ≤ 62000) ∧
        ∀ r ∈ F, ∃ v b : ℤ, |v| ≤ 20000 ∧ |b| ≤ 400000 ∧
          ∀ i, (r i = true → 0 < a i + b + u i*v) ∧
               (r i = false → a i + b + u i*v < 0) := by
  classical
  intro F e h
  let B : Finset V := Finset.univ.filter fun v =>
    ∃ r ∈ F, pattern v = fun i => r (e.symm i)
  have hClique : Clique neighbors B := by
    intro v hv w hw hne
    obtain ⟨r,hr,hev⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨s,hs,hew⟩ := (Finset.mem_filter.mp hw).2
    apply neighbors_of_uniform v w hne
    intro i j k l hi hs_i hr_j hs_j hr_k hs_k hr_l hs_l
    rw [hev] at hi hr_j hr_k hr_l
    rw [hew] at hs_i hs_j hs_k hs_l
    have hh := h r hr s hs (e.symm i) (e.symm j) (e.symm k) (e.symm l)
      hi hs_i hr_j hs_j hr_k hs_k hr_l hs_l
    simpa using hh
  obtain ⟨u,a,hbd,hrows⟩ := atlas B hClique
  refine ⟨fun i => u (e i),fun i => a (e i),fun i => hbd (e i),?_⟩
  intro r hr
  let p := encode (fun j => r (e.symm j))
  have hp : pattern p = fun j => r (e.symm j) := encode_pattern _
  have hpB : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,hr,hp⟩⟩
  obtain ⟨v,b,hv,hb,hs⟩ := hrows p hpB
  refine ⟨v,b,hv,hb,?_⟩
  intro i
  have he : pattern p (e i) = r i := by rw [hp]; simp
  exact ⟨fun hi => (hs (e i)).1 (he.trans hi),fun hi => (hs (e i)).2 (he.trans hi)⟩

end GeometryTransport

end Mo242171H2Atlas

theorem OMA.solution : OMA.R_mo_242171_R1_H2_R1.H2 :=
  Mo242171H2Atlas.GeometryTransport.transport Mo242171H2Atlas.GeometrySymData.allCliques
