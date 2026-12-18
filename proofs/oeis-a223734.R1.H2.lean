import OMAReductions.R_oeis_a223734_R1
import Mathlib

/-!
# The 185 primitive three-square counts through 4075

Kingwarthur's accepted proof supplies the reduction from the stated set of
representations to bounded triples. Here a certified interval determines
the possible third coordinate from integer square roots. A short array
counts primitive sorted triples by their sum within that interval, and
adjacent counts add. Every numerical block is checked in the Lean kernel.
The boundary numbers are included.

Source: https://oeis.org/A223734 .
Original enumeration: @kingwarthur . Shorter certificate: @i-qedaudit .
-/

namespace TripleCertificate

abbrev Triple := ℕ × ℕ × ℕ
def weight (t : Triple) := t.1^2+t.2.1^2+t.2.2^2
def valid (B : ℕ) (t : Triple) : Bool := decide (0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)
def triples (B R : ℕ) : List Triple := ((List.range (R+1)) ×ˢ ((List.range (R+1)) ×ˢ (List.range (R+1)))).filter (valid B)
lemma triples_nodup (B R : ℕ) : (triples B R).Nodup :=
  (List.nodup_range.product (List.nodup_range.product List.nodup_range)).filter _
lemma mem_triples (B R : ℕ) (t : Triple) : t ∈ triples B R ↔
  t.1≤R ∧ t.2.1≤R ∧ t.2.2≤R ∧ 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1 := by
  rcases t with ⟨x,y,z⟩
  simp [triples,valid,List.mem_product, Nat.lt_succ_iff, and_assoc]
def weights (B R : ℕ) := (triples B R).map weight
def reps (n : ℕ) : Set Triple := {t | 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1}
lemma reps_eq (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    reps n = ↑(((triples B R).filter (fun t => weight t == n)).toFinset) := by
  ext t
  simp only [reps,Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,beq_iff_eq,mem_triples]
  constructor
  · rintro ⟨hx,hxy,hyz,hw,hg⟩
    have hz : t.2.2≤R := by
      by_contra! h
      have hp := Nat.pow_le_pow_left (show R+1≤t.2.2 by omega) 2
      unfold weight at hw
      omega
    exact ⟨⟨by omega,by omega,hz,hx,hxy,hyz,by omega,hg⟩,hw⟩
  · rintro ⟨⟨_,_,_,hx,hxy,hyz,_,hg⟩,hw⟩
    exact ⟨hx,hxy,hyz,hw,hg⟩
lemma reps_count (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    (reps n).encard = ((weights B R).count n : ℕ∞) := by
  rw [reps_eq B R n hn hB, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup ((triples_nodup B R).filter _)]
  simp [weights,List.count_eq_length_filter,List.filter_map,Function.comp_def]

def addWeights (a : Array ℕ) (xs : List ℕ) : Array ℕ :=
  xs.foldl (fun t i ↦ t.modify i Nat.succ) a

@[simp] theorem size_addWeights (a : Array ℕ) (xs : List ℕ) : (addWeights a xs).size=a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simpa [addWeights,List.foldl_cons] using ih (a.modify x Nat.succ)

theorem get_addWeights (xs : List ℕ) (a : Array ℕ) (i : ℕ) (hi : i<a.size) :
    (addWeights a xs)[i]'(by simpa using hi)=a[i]+xs.count i := by
  induction xs generalizing a with
  | nil => simp [addWeights]
  | cons x xs ih =>
    have him : i < (a.modify x Nat.succ).size := by simpa using hi
    change (addWeights (a.modify x Nat.succ) xs)[i]'(by simpa using him)=_
    rw [ih _ him,Array.getElem_modify]
    by_cases eq : x=i
    · subst x; simp [Nat.add_assoc,Nat.add_comm]
    · simp [eq]

def line (B x y : ℕ) (zs : List ℕ) : List ℕ :=
  if 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ B then
    let base := x^2+y^2
    let g := Nat.gcd x y
    zs.filterMap fun z ↦ if y ≤ z ∧ base+z^2 ≤ B ∧ Nat.gcd g z=1
      then some (base+z^2) else none
  else []

theorem line_eq (B x y : ℕ) (zs : List ℕ) :
    ((zs.map (fun z ↦ (x,y,z))).filter (valid B)).map weight = line B x y zs := by
  by_cases h : 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ B
  · induction zs with
    | nil => simp [line,h]
    | cons z zs ih =>
      have hy := h.2.1
      have hx := h.1
      by_cases accept : y ≤ z ∧ x^2+y^2+z^2≤B ∧ Nat.gcd (Nat.gcd x y) z=1
      · have gv : valid B (x,y,z)=true := by
          simp [valid,weight,hx,hy,accept.1,accept.2.1,←Nat.gcd_assoc,accept.2.2]
        simp only [List.map_cons,List.filter_cons_of_pos gv,List.map_cons,ih]
        simp [line,h,accept,weight]
      · have gv : valid B (x,y,z)=false := by
          simpa only [valid,weight,decide_eq_false_iff_not,←Nat.gcd_assoc,
            and_iff_right hx,and_iff_right hy] using accept
        have ng : ¬valid B (x,y,z)=true := by simp [gv]
        simp only [List.map_cons,List.filter_cons_of_neg ng,ih]
        simp [line,h,accept]
  · rw [line,if_neg h,List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro t ht hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    have good := of_decide_eq_true hv
    change 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x^2+y^2+z^2 ≤ B ∧ _ at good
    have yz := Nat.pow_le_pow_left good.2.2.1 2
    exact h ⟨good.1,good.2.1,by omega⟩

def fastWeights (B R : ℕ) : List ℕ :=
  (List.range (R+1)).flatMap fun x ↦
    (List.range (R+1)).flatMap fun y ↦ line B x y (List.range (R+1))

theorem fast_eq (B R : ℕ) : weights B R=fastWeights B R := by
  let zs := List.range (R+1)
  have ys (x : ℕ) (ys : List ℕ) :
      ((((ys ×ˢ zs).map fun yz ↦ (x,yz)).filter (valid B)).map weight) =
        ys.flatMap fun y ↦ line B x y zs := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.product_cons,List.map_append,List.filter_append,List.map_append,ih,List.flatMap_cons]
      congr 1
      simpa [List.map_map,Function.comp_def] using line_eq B x y zs
  have xs (xs : List ℕ) :
      (((xs ×ˢ (zs ×ˢ zs)).filter (valid B)).map weight) =
        xs.flatMap fun x ↦ zs.flatMap (fun y ↦ line B x y zs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.product_cons,List.filter_append,List.map_append,ih,List.flatMap_cons,ys]
  exact xs _

theorem restrict_range {α : Type*} (f : ℕ → Option α) (R lo hi : ℕ) (hhi : hi ≤ R)
    (supported : ∀ z ≤ R, f z ≠ none → lo ≤ z ∧ z ≤ hi) :
    (List.range (R+1)).filterMap f =
      (List.range' (min lo (hi+1)) (hi+1-min lo (hi+1))).filterMap f := by
  let a := min lo (hi+1)
  have al : a ≤ lo := min_le_left _ _
  have ah : a ≤ hi+1 := min_le_right _ _
  have first : (List.range' 0 a).filterMap f=[] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro z hz
    have lz := (List.mem_range'_1.mp hz).2
    by_contra e
    have := (supported z (by omega) e).1
    omega
  have last : (List.range' (hi+1) (R-hi)).filterMap f=[] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro z hz
    obtain ⟨lb,ub⟩ := List.mem_range'_1.mp hz
    by_contra e
    have := (supported z (by omega) e).2
    omega
  have join : List.range' 0 a ++ List.range' a (hi+1-a) = List.range' 0 (hi+1) := by
    simpa only [Nat.zero_add,show a+(hi+1-a)=hi+1 by omega] using
      (List.range'_append_1 (s:=0) (m:=a) (n:=hi+1-a))
  have total : List.range' 0 (hi+1) ++ List.range' (hi+1) (R-hi) = List.range (R+1) := by
    simpa only [List.range_eq_range',Nat.zero_add,show hi+1+(R-hi)=R+1 by omega] using
      (List.range'_append_1 (s:=0) (m:=hi+1) (n:=R-hi))
  rw [←total,←join,List.filterMap_append,List.filterMap_append,first,last,List.nil_append,List.append_nil]

def shifted (L : ℕ) (ws : List ℕ) : List ℕ :=
  ws.filterMap fun t ↦ if L ≤ t then some (t-L) else none

theorem count_shifted (L n : ℕ) (hn : L ≤ n) (ws : List ℕ) :
    (shifted L ws).count (n-L)=ws.count n := by
  induction ws with
  | nil => rfl
  | cons t ws ih =>
    by_cases ht : L ≤ t
    · by_cases eq : t=n
      · subst t; simp [shifted,ht,shifted] at ih ⊢; omega
      · have ne : t-L ≠ n-L := by omega
        simp [shifted,ht,ne,eq] at ih ⊢; exact ih
    · have ne : t≠n := by omega
      simpa [shifted,ht,ne] using ih

def hit (L U x y z : ℕ) : Option ℕ :=
  let v := x^2+y^2+z^2
  if y ≤ z ∧ L ≤ v ∧ v ≤ U ∧ Nat.gcd (Nat.gcd x y) z=1 then some (v-L) else none

def windowLine (L U R x y : ℕ) : List ℕ :=
  if 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ U then
    let base := x^2+y^2
    let hi := min R (Nat.sqrt (U-base))
    let lo := min (max y (Nat.sqrt (L-base))) (hi+1)
    (List.range' lo (hi+1-lo)).filterMap (hit L U x y)
  else []

theorem shifted_line (L U R x y : ℕ) :
    shifted L (line U x y (List.range (R+1)))=windowLine L U R x y := by
  by_cases core : 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ U
  · rw [windowLine,if_pos core]
    have e (zs : List ℕ) : shifted L (line U x y zs) = zs.filterMap (hit L U x y) := by
      unfold line shifted
      rw [if_pos core,List.filterMap_filterMap]
      apply List.filterMap_congr
      intro z hz
      by_cases ok : y ≤ z ∧ x^2+y^2+z^2 ≤ U ∧ Nat.gcd (Nat.gcd x y) z=1
      · by_cases low : L ≤ x^2+y^2+z^2 <;> simp [hit,ok,low]
      · by_cases low : L ≤ x^2+y^2+z^2 <;> simp [hit,ok,low]
    rw [e]
    apply restrict_range _ R _ _ (min_le_left _ _)
    intro z hz h
    by_cases hitp : y ≤ z ∧ L ≤ x^2+y^2+z^2 ∧ x^2+y^2+z^2 ≤ U ∧ Nat.gcd (Nat.gcd x y) z=1
    · obtain ⟨hy,low,high,_⟩ := hitp
      have lower := Nat.sqrt_le_sqrt (show L-(x^2+y^2) ≤ z^2 by omega)
      rw [Nat.sqrt_eq'] at lower
      have upper : z ≤ Nat.sqrt (U-(x^2+y^2)) := Nat.le_sqrt.mpr (by rw [←sq]; omega)
      exact ⟨max_le hy lower,le_min hz upper⟩
    · simp [hit,hitp] at h
  · simp [line,windowLine,core,shifted]

def windowWeights (L U R : ℕ) : List ℕ :=
  (List.range (R+1)).flatMap fun x ↦ (List.range (R+1)).flatMap (windowLine L U R x)

theorem windowWeights_eq (L U R : ℕ) :
    shifted L (weights U R)=windowWeights L U R := by
  rw [fast_eq]
  simp only [shifted,fastWeights,windowWeights,List.filterMap_flatMap]
  refine List.flatMap_congr fun x _ ↦ List.flatMap_congr fun y _ ↦ ?_
  exact shifted_line L U R x y

open OMA.S_oeis_a223734

noncomputable def census (L U : ℕ) : ℕ := {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n}.ncard

def windowArray (L U R : ℕ) : Array ℕ :=
  addWeights (Array.replicate (U+1-L) 0) (windowWeights L U R)

def windowMatches (L U R : ℕ) : List ℕ :=
  let a := windowArray L U R
  (List.range' L (U+1-L)).filter fun n ↦ a[n-L]?.getD 0 == 3

theorem window_at (L U R n : ℕ) (lo : L≤n) (hi : n≤U) :
    (windowArray L U R)[n-L]?.getD 0 = (weights U R).count n := by
  have bound : n-L < (Array.replicate (U+1-L) (0:ℕ)).size := by simp; omega
  have atn : n-L < (windowArray L U R).size := by simpa [windowArray] using bound
  rw [Array.getElem?_eq_getElem atn,Option.getD_some]
  have h := get_addWeights (windowWeights L U R) (Array.replicate (U+1-L) 0) (n-L) bound
  simpa [windowArray,←windowWeights_eq,count_shifted L n lo] using h

theorem census_eq (L U R : ℕ) (large : 0<L) (order : L≤U) (cap : U<(R+1)^2) :
    census L U=(windowMatches L U R).length := by
  have s : {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n} = ↑(windowMatches L U R).toFinset := by
    ext n
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,windowMatches,
      List.mem_filter,List.mem_range'_1,beq_iff_eq]
    by_cases inside : L≤n ∧ n≤U
    · obtain ⟨lo,hi⟩ := inside
      have hn : 0<n := by omega
      have h' : n<L+(U+1-L) := by omega
      have count := reps_count U R n hi cap
      change ((OMA.S_oeis_a223734.reps n).encard) = _ at count
      simp [lo,hi,h',IsTerm,hn,count,window_at L U R n lo hi]
      exact ENat.natCast_inj (a:=(weights U R).count n) (b:=3)
    · constructor
      · rintro ⟨a,b,_⟩; exact (inside ⟨a,b⟩).elim
      · rintro ⟨⟨a,b⟩,_⟩; exact (inside ⟨a,by omega⟩).elim
  unfold census
  rw [s,Set.ncard_coe_finset]
  unfold windowMatches
  exact List.toFinset_card_of_nodup ((List.nodup_range' 1).filter _)

theorem join_census (L M U : ℕ) (h₁ : L≤M+1) (h₂ : M≤U) :
    census L U=census L M+census (M+1) U := by
  let a := {n : ℕ | L≤n ∧ n≤M ∧ IsTerm n}
  let b := {n : ℕ | M+1≤n ∧ n≤U ∧ IsTerm n}
  have eq : {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n}=a∪b := by
    ext n
    change (L≤n ∧ n≤U ∧ IsTerm n) ↔ (L≤n ∧ n≤M ∧ IsTerm n) ∨ (M+1≤n ∧ n≤U ∧ IsTerm n)
    by_cases t : IsTerm n
    · simp only [t,and_true]; omega
    · simp [t]
  have dis : Disjoint a b := Set.disjoint_left.mpr fun n ha hb ↦ by
    change L≤n ∧ n≤M ∧ IsTerm n at ha
    change M+1≤n ∧ n≤U ∧ IsTerm n at hb
    omega
  have fa : a.Finite := (Set.finite_le_nat M).subset fun _ h ↦ h.2.1
  have fb : b.Finite := (Set.finite_le_nat U).subset fun _ h ↦ h.2.1
  unfold census
  rw [eq]
  exact Set.ncard_union_eq dis fa fb

/-- Check a small interval using its computed count. -/
private theorem certify (L U R v : ℕ) (hl : 0 < L) (ho : L ≤ U) (hr : U < (R+1)^2)
    (checked : (windowMatches L U R).length=v) : census L U=v :=
  (census_eq L U R hl ho hr).trans checked

private theorem combine (L M U a b : ℕ) (hl : L ≤ M+1) (hu : M ≤ U)
    (left : census L M=a) (right : census (M+1) U=b) : census L U=a+b :=
  (join_census L M U hl hu).trans (congrArg₂ Nat.add left right)

set_option maxHeartbeats 4000000 in
section
set_option maxRecDepth 30000 in
section
private theorem block_1_64 : census 1 64=0 :=
  certify 1 64 8 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_65_128 : census 65 128=6 :=
  certify 65 128 11 6 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_129_192 : census 129 192=12 :=
  certify 129 192 13 12 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_193_256 : census 193 256=11 :=
  certify 193 256 16 11 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_257_320 : census 257 320=11 :=
  certify 257 320 17 11 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_321_384 : census 321 384=10 :=
  certify 321 384 19 10 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_385_448 : census 385 448=9 :=
  certify 385 448 21 9 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_449_512 : census 449 512=6 :=
  certify 449 512 22 6 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_513_576 : census 513 576=7 :=
  certify 513 576 24 7 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_577_640 : census 577 640=9 :=
  certify 577 640 25 9 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_641_704 : census 641 704=10 :=
  certify 641 704 26 10 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_705_768 : census 705 768=7 :=
  certify 705 768 27 7 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_769_832 : census 769 832=7 :=
  certify 769 832 28 7 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_833_896 : census 833 896=5 :=
  certify 833 896 29 5 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_897_960 : census 897 960=4 :=
  certify 897 960 30 4 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_961_1024 : census 961 1024=4 :=
  certify 961 1024 32 4 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1025_1088 : census 1025 1088=6 :=
  certify 1025 1088 32 6 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1089_1152 : census 1089 1152=5 :=
  certify 1089 1152 33 5 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1153_1216 : census 1153 1216=2 :=
  certify 1153 1216 34 2 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1217_1280 : census 1217 1280=6 :=
  certify 1217 1280 35 6 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1281_1344 : census 1281 1344=5 :=
  certify 1281 1344 36 5 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1345_1408 : census 1345 1408=4 :=
  certify 1345 1408 37 4 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1409_1472 : census 1409 1472=5 :=
  certify 1409 1472 38 5 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1473_1536 : census 1473 1536=1 :=
  certify 1473 1536 39 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1537_1600 : census 1537 1600=2 :=
  certify 1537 1600 40 2 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1601_1664 : census 1601 1664=3 :=
  certify 1601 1664 40 3 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1665_1728 : census 1665 1728=3 :=
  certify 1665 1728 41 3 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1729_1792 : census 1729 1792=1 :=
  certify 1729 1792 42 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1793_1856 : census 1793 1856=0 :=
  certify 1793 1856 43 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1857_1920 : census 1857 1920=3 :=
  certify 1857 1920 43 3 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1921_1984 : census 1921 1984=3 :=
  certify 1921 1984 44 3 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_1985_2048 : census 1985 2048=1 :=
  certify 1985 2048 45 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2049_2112 : census 2049 2112=1 :=
  certify 2049 2112 45 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2113_2176 : census 2113 2176=0 :=
  certify 2113 2176 46 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2177_2240 : census 2177 2240=1 :=
  certify 2177 2240 47 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2241_2304 : census 2241 2304=1 :=
  certify 2241 2304 48 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2305_2368 : census 2305 2368=2 :=
  certify 2305 2368 48 2 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2369_2432 : census 2369 2432=1 :=
  certify 2369 2432 49 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2433_2496 : census 2433 2496=1 :=
  certify 2433 2496 49 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2497_2560 : census 2497 2560=2 :=
  certify 2497 2560 50 2 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2561_2624 : census 2561 2624=1 :=
  certify 2561 2624 51 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2625_2688 : census 2625 2688=1 :=
  certify 2625 2688 51 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2689_2752 : census 2689 2752=0 :=
  certify 2689 2752 52 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2753_2816 : census 2753 2816=0 :=
  certify 2753 2816 53 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2817_2880 : census 2817 2880=0 :=
  certify 2817 2880 53 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2881_2944 : census 2881 2944=1 :=
  certify 2881 2944 54 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_2945_3008 : census 2945 3008=0 :=
  certify 2945 3008 54 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3009_3072 : census 3009 3072=0 :=
  certify 3009 3072 55 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3073_3136 : census 3073 3136=0 :=
  certify 3073 3136 56 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3137_3200 : census 3137 3200=0 :=
  certify 3137 3200 56 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3201_3264 : census 3201 3264=1 :=
  certify 3201 3264 57 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3265_3328 : census 3265 3328=0 :=
  certify 3265 3328 57 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3329_3392 : census 3329 3392=0 :=
  certify 3329 3392 58 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3393_3456 : census 3393 3456=1 :=
  certify 3393 3456 58 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3457_3520 : census 3457 3520=0 :=
  certify 3457 3520 59 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3521_3584 : census 3521 3584=1 :=
  certify 3521 3584 59 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3585_3648 : census 3585 3648=0 :=
  certify 3585 3648 60 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3649_3712 : census 3649 3712=0 :=
  certify 3649 3712 60 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3713_3776 : census 3713 3776=1 :=
  certify 3713 3776 61 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3777_3840 : census 3777 3840=0 :=
  certify 3777 3840 61 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3841_3904 : census 3841 3904=0 :=
  certify 3841 3904 62 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3905_3968 : census 3905 3968=0 :=
  certify 3905 3968 62 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_3969_4032 : census 3969 4032=0 :=
  certify 3969 4032 63 0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem block_4033_4075 : census 4033 4075=1 :=
  certify 4033 4075 63 1 (by decide) (by decide) (by decide) (by decide +kernel)
end
end


private theorem joined_1_128 : census 1 128=6 :=
  combine 1 64 128 0 6 (by decide) (by decide) block_1_64 block_65_128

private theorem joined_129_256 : census 129 256=23 :=
  combine 129 192 256 12 11 (by decide) (by decide) block_129_192 block_193_256

private theorem joined_257_384 : census 257 384=21 :=
  combine 257 320 384 11 10 (by decide) (by decide) block_257_320 block_321_384

private theorem joined_385_512 : census 385 512=15 :=
  combine 385 448 512 9 6 (by decide) (by decide) block_385_448 block_449_512

private theorem joined_513_640 : census 513 640=16 :=
  combine 513 576 640 7 9 (by decide) (by decide) block_513_576 block_577_640

private theorem joined_641_768 : census 641 768=17 :=
  combine 641 704 768 10 7 (by decide) (by decide) block_641_704 block_705_768

private theorem joined_769_896 : census 769 896=12 :=
  combine 769 832 896 7 5 (by decide) (by decide) block_769_832 block_833_896

private theorem joined_897_1024 : census 897 1024=8 :=
  combine 897 960 1024 4 4 (by decide) (by decide) block_897_960 block_961_1024

private theorem joined_1025_1152 : census 1025 1152=11 :=
  combine 1025 1088 1152 6 5 (by decide) (by decide) block_1025_1088 block_1089_1152

private theorem joined_1153_1280 : census 1153 1280=8 :=
  combine 1153 1216 1280 2 6 (by decide) (by decide) block_1153_1216 block_1217_1280

private theorem joined_1281_1408 : census 1281 1408=9 :=
  combine 1281 1344 1408 5 4 (by decide) (by decide) block_1281_1344 block_1345_1408

private theorem joined_1409_1536 : census 1409 1536=6 :=
  combine 1409 1472 1536 5 1 (by decide) (by decide) block_1409_1472 block_1473_1536

private theorem joined_1537_1664 : census 1537 1664=5 :=
  combine 1537 1600 1664 2 3 (by decide) (by decide) block_1537_1600 block_1601_1664

private theorem joined_1665_1792 : census 1665 1792=4 :=
  combine 1665 1728 1792 3 1 (by decide) (by decide) block_1665_1728 block_1729_1792

private theorem joined_1793_1920 : census 1793 1920=3 :=
  combine 1793 1856 1920 0 3 (by decide) (by decide) block_1793_1856 block_1857_1920

private theorem joined_1921_2048 : census 1921 2048=4 :=
  combine 1921 1984 2048 3 1 (by decide) (by decide) block_1921_1984 block_1985_2048

private theorem joined_2049_2176 : census 2049 2176=1 :=
  combine 2049 2112 2176 1 0 (by decide) (by decide) block_2049_2112 block_2113_2176

private theorem joined_2177_2304 : census 2177 2304=2 :=
  combine 2177 2240 2304 1 1 (by decide) (by decide) block_2177_2240 block_2241_2304

private theorem joined_2305_2432 : census 2305 2432=3 :=
  combine 2305 2368 2432 2 1 (by decide) (by decide) block_2305_2368 block_2369_2432

private theorem joined_2433_2560 : census 2433 2560=3 :=
  combine 2433 2496 2560 1 2 (by decide) (by decide) block_2433_2496 block_2497_2560

private theorem joined_2561_2688 : census 2561 2688=2 :=
  combine 2561 2624 2688 1 1 (by decide) (by decide) block_2561_2624 block_2625_2688

private theorem joined_2689_2816 : census 2689 2816=0 :=
  combine 2689 2752 2816 0 0 (by decide) (by decide) block_2689_2752 block_2753_2816

private theorem joined_2817_2944 : census 2817 2944=1 :=
  combine 2817 2880 2944 0 1 (by decide) (by decide) block_2817_2880 block_2881_2944

private theorem joined_2945_3072 : census 2945 3072=0 :=
  combine 2945 3008 3072 0 0 (by decide) (by decide) block_2945_3008 block_3009_3072

private theorem joined_3073_3200 : census 3073 3200=0 :=
  combine 3073 3136 3200 0 0 (by decide) (by decide) block_3073_3136 block_3137_3200

private theorem joined_3201_3328 : census 3201 3328=1 :=
  combine 3201 3264 3328 1 0 (by decide) (by decide) block_3201_3264 block_3265_3328

private theorem joined_3329_3456 : census 3329 3456=1 :=
  combine 3329 3392 3456 0 1 (by decide) (by decide) block_3329_3392 block_3393_3456

private theorem joined_3457_3584 : census 3457 3584=1 :=
  combine 3457 3520 3584 0 1 (by decide) (by decide) block_3457_3520 block_3521_3584

private theorem joined_3585_3712 : census 3585 3712=0 :=
  combine 3585 3648 3712 0 0 (by decide) (by decide) block_3585_3648 block_3649_3712

private theorem joined_3713_3840 : census 3713 3840=1 :=
  combine 3713 3776 3840 1 0 (by decide) (by decide) block_3713_3776 block_3777_3840

private theorem joined_3841_3968 : census 3841 3968=0 :=
  combine 3841 3904 3968 0 0 (by decide) (by decide) block_3841_3904 block_3905_3968

private theorem joined_3969_4075 : census 3969 4075=1 :=
  combine 3969 4032 4075 0 1 (by decide) (by decide) block_3969_4032 block_4033_4075

private theorem joined_1_256 : census 1 256=29 :=
  combine 1 128 256 6 23 (by decide) (by decide) joined_1_128 joined_129_256

private theorem joined_257_512 : census 257 512=36 :=
  combine 257 384 512 21 15 (by decide) (by decide) joined_257_384 joined_385_512

private theorem joined_513_768 : census 513 768=33 :=
  combine 513 640 768 16 17 (by decide) (by decide) joined_513_640 joined_641_768

private theorem joined_769_1024 : census 769 1024=20 :=
  combine 769 896 1024 12 8 (by decide) (by decide) joined_769_896 joined_897_1024

private theorem joined_1025_1280 : census 1025 1280=19 :=
  combine 1025 1152 1280 11 8 (by decide) (by decide) joined_1025_1152 joined_1153_1280

private theorem joined_1281_1536 : census 1281 1536=15 :=
  combine 1281 1408 1536 9 6 (by decide) (by decide) joined_1281_1408 joined_1409_1536

private theorem joined_1537_1792 : census 1537 1792=9 :=
  combine 1537 1664 1792 5 4 (by decide) (by decide) joined_1537_1664 joined_1665_1792

private theorem joined_1793_2048 : census 1793 2048=7 :=
  combine 1793 1920 2048 3 4 (by decide) (by decide) joined_1793_1920 joined_1921_2048

private theorem joined_2049_2304 : census 2049 2304=3 :=
  combine 2049 2176 2304 1 2 (by decide) (by decide) joined_2049_2176 joined_2177_2304

private theorem joined_2305_2560 : census 2305 2560=6 :=
  combine 2305 2432 2560 3 3 (by decide) (by decide) joined_2305_2432 joined_2433_2560

private theorem joined_2561_2816 : census 2561 2816=2 :=
  combine 2561 2688 2816 2 0 (by decide) (by decide) joined_2561_2688 joined_2689_2816

private theorem joined_2817_3072 : census 2817 3072=1 :=
  combine 2817 2944 3072 1 0 (by decide) (by decide) joined_2817_2944 joined_2945_3072

private theorem joined_3073_3328 : census 3073 3328=1 :=
  combine 3073 3200 3328 0 1 (by decide) (by decide) joined_3073_3200 joined_3201_3328

private theorem joined_3329_3584 : census 3329 3584=2 :=
  combine 3329 3456 3584 1 1 (by decide) (by decide) joined_3329_3456 joined_3457_3584

private theorem joined_3585_3840 : census 3585 3840=1 :=
  combine 3585 3712 3840 0 1 (by decide) (by decide) joined_3585_3712 joined_3713_3840

private theorem joined_3841_4075 : census 3841 4075=1 :=
  combine 3841 3968 4075 0 1 (by decide) (by decide) joined_3841_3968 joined_3969_4075

private theorem joined_1_512 : census 1 512=65 :=
  combine 1 256 512 29 36 (by decide) (by decide) joined_1_256 joined_257_512

private theorem joined_513_1024 : census 513 1024=53 :=
  combine 513 768 1024 33 20 (by decide) (by decide) joined_513_768 joined_769_1024

private theorem joined_1025_1536 : census 1025 1536=34 :=
  combine 1025 1280 1536 19 15 (by decide) (by decide) joined_1025_1280 joined_1281_1536

private theorem joined_1537_2048 : census 1537 2048=16 :=
  combine 1537 1792 2048 9 7 (by decide) (by decide) joined_1537_1792 joined_1793_2048

private theorem joined_2049_2560 : census 2049 2560=9 :=
  combine 2049 2304 2560 3 6 (by decide) (by decide) joined_2049_2304 joined_2305_2560

private theorem joined_2561_3072 : census 2561 3072=3 :=
  combine 2561 2816 3072 2 1 (by decide) (by decide) joined_2561_2816 joined_2817_3072

private theorem joined_3073_3584 : census 3073 3584=3 :=
  combine 3073 3328 3584 1 2 (by decide) (by decide) joined_3073_3328 joined_3329_3584

private theorem joined_3585_4075 : census 3585 4075=2 :=
  combine 3585 3840 4075 1 1 (by decide) (by decide) joined_3585_3840 joined_3841_4075

private theorem joined_1_1024 : census 1 1024=118 :=
  combine 1 512 1024 65 53 (by decide) (by decide) joined_1_512 joined_513_1024

private theorem joined_1025_2048 : census 1025 2048=50 :=
  combine 1025 1536 2048 34 16 (by decide) (by decide) joined_1025_1536 joined_1537_2048

private theorem joined_2049_3072 : census 2049 3072=12 :=
  combine 2049 2560 3072 9 3 (by decide) (by decide) joined_2049_2560 joined_2561_3072

private theorem joined_3073_4075 : census 3073 4075=5 :=
  combine 3073 3584 4075 3 2 (by decide) (by decide) joined_3073_3584 joined_3585_4075

private theorem joined_1_2048 : census 1 2048=168 :=
  combine 1 1024 2048 118 50 (by decide) (by decide) joined_1_1024 joined_1025_2048

private theorem joined_2049_4075 : census 2049 4075=17 :=
  combine 2049 3072 4075 12 5 (by decide) (by decide) joined_2049_3072 joined_3073_4075

theorem certified_count : census 1 4075=185 :=
  combine 1 2048 4075 168 17 (by decide) (by decide) joined_1_2048 joined_2049_4075

end TripleCertificate

theorem OMA.solution : OMA.R_oeis_a223734_R1.H2 := by
  have e : {n : ℕ | n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n} =
      {n : ℕ | 1 ≤ n ∧ n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n} := by
    ext n
    constructor
    · rintro ⟨hn,h⟩
      exact ⟨h.1,hn,h⟩
    · rintro ⟨_,hn,h⟩
      exact ⟨hn,h⟩
  change {n : ℕ | n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n}.ncard = 185
  rw [e]
  exact TripleCertificate.certified_count
