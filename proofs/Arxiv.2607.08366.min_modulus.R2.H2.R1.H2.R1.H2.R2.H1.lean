import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Projected centered subset sums modulo 330

Earlier numerical investigations by @manolosake and other contributors are
recorded in parent-board notes 596467, 610354 and 617306. This proof starts
from an arbitrary nine-point set satisfying the registered hypotheses. Affine
normalization and projection to modulus 110 rule out all normalized gcds
except three. The remaining three-outsider search enumerates bounded sectors
and tests their signed differences in the Lean kernel.
-/

-- SuffixScan
section
universe u v
variable {α : Type u} {σ : Type v}
namespace Mod330.SuffixScan

/-- Inspect a candidate together with every candidate following it. -/
def scan (visit : α → List α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => visit x xs + scan visit xs

theorem scan_ge_split (visit : α → List α → Nat) (pre : List α) (x : α) (post : List α) :
    visit x post ≤ scan visit (pre ++ x :: post) := by
  induction pre with
  | nil => exact Nat.le_add_right _ _
  | cons y ys ih =>
    exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- A typed transition computes both the new search state and the remaining
candidate suffix. The enclosing scan and the remaining depth decrease on
separate structural arguments. -/
def count (step : σ → α → List α → σ × List α) : Nat → σ → List α → Nat
  | 0, _, _ => 1
  | k+1, s, xs =>
    scan (fun x tail =>
      let (s', ys) := step s x tail
      if k ≤ ys.length then count step k s' ys else 0) xs

/-- One path that survives the typed transition and the suffix-size cut. -/
inductive Witness (step : σ → α → List α → σ × List α) : Nat → σ → List α → Prop
  | leaf (s : σ) (xs : List α) : Witness step 0 s xs
  | branch {k : Nat} {s t : σ} {pre post ys : List α} {x : α}
      (transition : step s x post = (t, ys)) (enough : k ≤ ys.length)
      (rest : Witness step k t ys) : Witness step (k+1) s (pre ++ x :: post)

theorem positive_of_witness {step : σ → α → List α → σ × List α} {k s xs}
    (h : Witness step k s xs) : 0 < count step k s xs := by
  induction h with
  | leaf => exact Nat.zero_lt_succ 0
  | @branch k s t pre post ys x transition enough rest ih =>
    simp only [count]
    apply Nat.lt_of_lt_of_le _ (scan_ge_split _ pre x post)
    simpa only [transition, if_pos enough] using ih

theorem no_witness_of_zero {step : σ → α → List α → σ × List α} {k s xs}
    (h : count step k s xs = 0) : ¬Witness step k s xs := by
  intro hw
  exact Nat.ne_of_gt (positive_of_witness hw) h


end Mod330.SuffixScan
end

-- OutsideScan
section
universe u v
variable {α : Type u} {σ : Type v}
namespace Mod330.OutsideScan

/-- Choose the required outsiders in order. The other pool is carried through
each choice and is available to the unrestricted continuation. -/
def count (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) : Nat → σ → List Nat → List Nat → Nat
  | 0, s, outside, inside => finish s (outside ++ inside)
  | k+1, s, outside, inside =>
    SuffixScan.scan (fun x tail =>
      let t := advance s x
      let rest := trim t x tail
      if k ≤ rest.length then count advance trim finish k t rest (trim t x inside)
      else 0) outside

/-- A successful path through the outsider-only prefix. The final continuation
receives every admissible later outsider and every admissible inside point. -/
inductive Witness (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) : Nat → σ → List Nat → List Nat → Prop
  | endPhase {s outside inside} (success : 0 < finish s (outside ++ inside)) :
    Witness advance trim finish 0 s outside inside
  | choose {k s x pre tail inside}
      (enough : k ≤ (trim (advance s x) x tail).length)
      (rest : Witness advance trim finish k (advance s x) (trim (advance s x) x tail)
        (trim (advance s x) x inside)) :
    Witness advance trim finish (k+1) s (pre ++ x :: tail) inside

theorem positive_of_witness {advance : σ → Nat → σ} {trim : σ → Nat → List Nat → List Nat}
    {finish : σ → List Nat → Nat} {k s outside inside}
    (h : Witness advance trim finish k s outside inside) :
    0 < count advance trim finish k s outside inside := by
  induction h with
  | endPhase h => exact h
  | @choose k s x pre tail inside enough rest ih =>
    simp only [count]
    apply Nat.lt_of_lt_of_le _ (SuffixScan.scan_ge_split _ pre x tail)
    simpa only [if_pos enough] using ih


end Mod330.OutsideScan
end

-- CliqueKernel
section
namespace Mod330.Clique

/-- List the set bits in descending order, stopping as soon as the mask is empty. -/
def members : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, p =>
      if p = 0 then [] else
      let hi := p.log2
      hi :: members k (p % (2^hi))

/-- Keep current candidates strictly above the selected vertex with a forward
edge from it. -/
def neighborsAfter (pool row x : Nat) : Nat :=
  pool &&& (row ^^^ (row % 2^(x+1)))

/-- Search common forward neighborhoods. Only surviving fourth vertices are
passed to the leaf test, in increasing order with the preceding three. -/
def four (pool : Nat) (adj : Nat → Nat) (leaf : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (members 330 pool).any fun a =>
    let pa := neighborsAfter pool (adj a) a
    (members 330 pa).any fun b =>
      let pab := neighborsAfter pa (adj b) b
      (members 330 pab).any fun c =>
        let pabc := neighborsAfter pab (adj c) c
        (members 330 pabc).any (leaf a b c)

end Mod330.Clique
end

-- CliqueGraph
section
namespace Mod330.CliqueGraph

def full : Nat := 2^330-1
def rot (s d : Nat) : Nat := ((s <<< d) &&& full) ||| (s >>> (330-d))
def step (x a : Nat) : Nat := (x+330-a)%330

/-- This bit is set precisely on the nonzero nonunits modulo 330. -/
def nonunitMask : Nat :=
  1076249342625878665041335358052517101491762199432878171806120147946402433370152378244264936661704572

def rowAux (a : Nat) : Nat → List Nat → Option Nat
  | m, [] => some m
  | m, x::tail =>
    if x == a then rowAux a m tail else
    let d := step x a
    if m.testBit d then none else
    rowAux a (m ||| rot m d ||| rot m (step a x)) tail

def signedRow (a : Nat) (xs : List Nat) : Option Nat := rowAux a 1 xs

structure Masks where
  coordinate : Nat
  difference : Nat
  pairSum : Nat
  deriving Inhabited

def addBounds (m : Masks) (a row : Nat) : Masks :=
  ⟨m.coordinate ||| rot row a, m.difference ||| row, m.pairSum ||| rot row ((2*a)%330)⟩

def boundsAux (xs : List Nat) : Masks → List Nat → Option Masks
  | m, [] => some m
  | m, a::tail => do
    let row ← signedRow a xs
    boundsAux xs (addBounds m a row) tail

def coreBounds (xs : List Nat) : Option Masks := boundsAux xs ⟨0,0,0⟩ xs

def oldAdj (m : Masks) (b : Nat) : Nat :=
  rot nonunitMask b &&& (full ^^^ (rot m.difference b ||| rot m.pairSum (step 0 b)))

def allowedPool (m : Masks) (pool : Nat) : Nat := pool &&& (full ^^^ m.coordinate)

/-- An outgoing edge also checks the candidate b as center against all five
points in the core. The mutual test below enforces the check at both ends. -/
def outgoing (m : Masks) (xs : List Nat) (b : Nat) : Option Nat := do
  let row ← signedRow b xs
  return oldAdj m b &&& (full ^^^ rot row b)

abbrev Rows := List (Nat × Nat)

def buildRows (m : Masks) (xs : List Nat) : List Nat → Rows
  | [] => []
  | b::tail =>
    match outgoing m xs b with
    | none => buildRows m xs tail
    | some row => (b,row) :: buildRows m xs tail

def poolOf : Rows → Nat
  | [] => 0
  | (b,_)::tail => (1 <<< b) ||| poolOf tail

def lookup (v : Nat) : Rows → Nat
  | [] => 0
  | (b,r)::tail => if v == b then r else lookup v tail

def reverseMask (v : Nat) : Rows → Nat
  | [] => 0
  | (b,r)::tail =>
    if r.testBit v then (1 <<< b) ||| reverseMask v tail else reverseMask v tail

def mutualAdj (rows : Rows) (v : Nat) : Nat := lookup v rows &&& reverseMask v rows

/-- Recheck centered subset-sum injectivity on the complete nine points. -/
def legalNine (xs : List Nat) : Bool := xs.all fun a => (signedRow a xs).isSome

/-- Enumerate candidate four-cliques and accept precisely the ones whose nine
points pass every center. A false result excludes any continuation of this core
once coverage of its starting pool has been proved. -/
def board (xs : List Nat) (pool : Nat) : Bool := Id.run do
  let some m := coreBounds xs | return false
  let rows := buildRows m xs (Clique.members 330 (allowedPool m pool))
  return Clique.four (allowedPool m pool &&& poolOf rows) (mutualAdj rows) fun a b c d =>
    legalNine (xs ++ [a,b,c,d])

end Mod330.CliqueGraph
end

-- OutsideModel
section
namespace Mod330.OutsideModel

structure Frame where
  points : List Nat
  zeroMask : Nat
  threeMask : Nat
  banned : Nat

def limits : List (Nat × Nat) :=
  [(110,1),(30,2),(55,2),(15,3),(22,3),(11,4),(3,6),(5,7),(6,5),(10,6),(33,4),(66,3)]

def classMask (d a : Nat) : Nat := (CliqueGraph.full / (2^d-1)) <<< a

def cap (xs : List Nat) (b : Nat) : Nat :=
  let count (d : Nat) := (xs.filter (fun x => x % d == b % d)).length
  let ini := if b%2 == 0 && 4 ≤ count 2 then classMask 2 0 else 0
  limits.foldl (fun acc p =>
    if p.2 ≤ count p.1 then acc ||| classMask p.1 (b%p.1) else acc) ini

def shift (m d : Nat) : Nat :=
  m ||| CliqueGraph.rot m d ||| CliqueGraph.rot m ((330-d)%330)

def advance (s : Frame) (b : Nat) : Frame :=
  let xs := b :: s.points
  ⟨xs,shift s.zeroMask b,shift s.threeMask ((b+327)%330),cap xs b⟩

def trim (s : Frame) (b : Nat) (tail : List Nat) : List Nat :=
  let ban := s.zeroMask ||| s.threeMask ||| s.banned
  tail.filter fun y => Nat.gcd (y+330-b) 330 != 1 && !ban.testBit y

def start : Frame :=
  let m := shift 1 3
  ⟨[0,3],m,CliqueGraph.rot m 3,cap [0,3] 0 ||| cap [0,3] 3⟩

def pool : List Nat := trim start 0 (trim start 3 (List.range 330))
def outs : List Nat := pool.filter fun n => n%3 != 0
def ins : List Nat := pool.filter fun n => n%3 == 0

def mask : List Nat → Nat
  | [] => 0
  | n::ns => (1 <<< n) ||| mask ns

def finish (s : Frame) (xs : List Nat) : Nat :=
  if CliqueGraph.board s.points (mask xs) then 1 else 0

def count : Nat := OutsideScan.count advance trim finish 3 start outs ins

end Mod330.OutsideModel
end

-- OutsideAffineModel
section
namespace Mod330.OutsideAffineModel

/-- The two units mapping each admissible difference 3*i to 3 are stored
in 9-bit fields indexed by i. A zero field contributes no constraint. -/
def tableLo : Nat :=
  2227682811153655575899785635133663251765841228222178035755221891181319657585615473500313571338051222587800020532357805522962334905910844006897877704872682781609508648777838776747491186122290240758126879355245572279818766819354871061537150263715694491443036744798476710802632074727133134385460544000
def tableHi : Nat :=
  6723929012226132556394020982135335178394885950680159117812135339658184360649335466839313361820512084083244199682099360783509288405838771061358985836782738343446909271656736360796470014087220134641923005705482199973584267490598630529061000815975069091880223327876183855886564255960075547616475200000

def code (table d : Nat) : Nat := (table >>> (9*(d/3)))%512

def lower : List Nat → Nat
  | [] => 330
  | y::ys => if y%3 == 0 then lower ys else min y (lower ys)

def testUnit (bound t u : Nat) (xs : List Nat) : Bool :=
  u == 0 || xs.all (fun y =>
    let z := (u*((y+330-t)%330))%330
    z%3 == 0 || decide (bound ≤ z))

def testPair (bound t s : Nat) (xs : List Nat) : Bool :=
  let d := (s+330-t)%330
  d%3 != 0 || (testUnit bound t (code tableLo d) xs && testUnit bound t (code tableHi d) xs)

/-- With the child flag, only changes of origin by a multiple of three are
used. They preserve the outsider count distinguishing the two registered cases. -/
def good (child : Bool) (bound : Nat) (xs : List Nat) : Bool :=
  xs.all fun t => t%2 != 0 || (child && t%3 != 0) ||
    xs.all fun s => testPair bound t s xs

/-- True missing points are in the supplied pool. Its extra elements can only
weaken the affine minimum test. On the ordered three-outsider frontier its
minimum over the core and remaining pool is the first selected outsider. -/
def finish (child : Bool) (board : List Nat → Nat → Bool)
    (s : OutsideModel.Frame) (pool : List Nat) : Nat :=
  let k := min (lower s.points) (lower pool)
  if good child k s.points then
    if board s.points (OutsideModel.mask pool) then 1 else 0
  else 0

def count (child : Bool) (board : List Nat → Nat → Bool) : Nat :=
  OutsideScan.count OutsideModel.advance OutsideModel.trim (finish child board) 3
    OutsideModel.start OutsideModel.outs OutsideModel.ins

end Mod330.OutsideAffineModel
end

-- OutsideUnits
section
namespace Mod330.OutsideAffineModel

private def validCode (table d : ℕ) : Prop :=
  let u := code table d
  u = 0 ∨ Nat.Coprime u 330 ∧ (u*d)%330 = 3

private instance (table d : ℕ) : Decidable (validCode table d) := by
  unfold validCode
  infer_instance

set_option maxRecDepth 4096 in
private theorem tables_valid : ∀ d : Fin 330, d.val%3 = 0 →
    validCode tableLo d.val ∧ validCode tableHi d.val := by decide +kernel

/-- Every nonzero entry is a unit taking its indexed residue to three. -/
theorem code_sound {d : ℕ} (hd : d < 330) (h3 : d%3 = 0) {table : ℕ}
    (ht : table = tableLo ∨ table = tableHi) :
    code table d = 0 ∨ Nat.Coprime (code table d) 330 ∧ (code table d*d)%330 = 3 := by
  have both := tables_valid ⟨d,hd⟩ h3
  rcases ht with rfl | rfl
  · exact both.1
  · exact both.2

end Mod330.OutsideAffineModel
end

-- Basic
section
/-!
The finite problem and its earlier numerical evidence are described in parent-board
notes 596467 and 610354. The present definitions isolate the centered collision
needed by the registered modulus-330 child.
-/

namespace Mod330

abbrev V := ZMod 330

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def Bad (A : Finset V) : Prop :=
  A.card = 9 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) ∧ ¬ Collision A

def CapacityViolation (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
    330 / d < ((A.erase a).powerset.filter fun S => (centeredSum a S).val % d = r).card

theorem collision_violation {A : Finset V} (h : Collision A) : CapacityViolation A := by
  rcases h with ⟨a, ha, s, hs, t, ht, hne, heq⟩
  refine ⟨a, ha, 330, by decide, by decide, (centeredSum a s).val, (centeredSum a s).val_lt, ?_⟩
  have hs' : s ∈ (A.erase a).powerset.filter
      (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,
      Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
  have ht' : t ∈ (A.erase a).powerset.filter
      (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,
      by rw [← heq]; exact Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
  exact Finset.one_lt_card.mpr ⟨s, hs', t, ht', hne⟩

end Mod330
end

-- Coverage
section
namespace Mod330

/-- Every proper partial witness extends by its lowest-valued missing residue.
All subsequent missing residues lie strictly above this choice. -/
theorem exists_next_by_val {A W : Finset V} (hin : W ⊆ A) (hcard : W.card < A.card) :
    ∃ x ∈ A, x ∉ W ∧ insert x W ⊆ A ∧ (insert x W).card = W.card + 1 ∧
      ∀ y ∈ A, y ∉ insert x W → x.val < y.val := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (A \ W) ZMod.val
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x,hxA,hxW,Finset.insert_subset hxA hin,Finset.card_insert_of_notMem hxW,?_⟩
  intro y hy hyout
  have hnot : y ∉ W := fun h => hyout (Finset.mem_insert_of_mem h)
  have hne : x.val ≠ y.val := fun h => hyout ((ZMod.val_injective 330 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy,hnot⟩)) hne

/-- The ordered-residue kernel and the cyclic bit masks use this natural representative. -/
theorem raw_sub_val (x w : V) :
    (x.val + 330 - w.val) % 330 = (x-w).val := by
  have bound : w.val ≤ x.val + 330 := by have := w.val_lt; omega
  have h : ((x.val + 330 - w.val : ℕ) : V) = x-w := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [show ((330 : ℕ) : V) = 0 by decide, add_zero]
  rw [← h, ZMod.val_natCast]

theorem raw_gcd_ne_one {x w : V} (h : ¬ IsUnit (x-w)) :
    ((x.val + 330 - w.val) % 330).gcd 330 ≠ 1 := by
  rw [raw_sub_val]
  intro hc
  apply h
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (x-w).val 330).2 hc

theorem eligible_insert_of_bad {A W : Finset V} {x : V} (hA : Bad A) (hin : W ⊆ A)
    (hx : x ∈ A) (heven : (A.filter fun w => w.val % 2 = 0).card ≤ 4) :
    (∀ w ∈ W, ((x.val + 330 - w.val) % 330).gcd 330 ≠ 1) ∧
    ((insert x W).filter fun w => w.val % 2 = 0).card ≤ 4 := by
  refine ⟨fun w hw => raw_gcd_ne_one (hA.2.2.2.1 w (hin hw) x hx),?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.insert_subset hx hin))).trans heven

theorem room_for_even_insert {A W : Finset V} {x : V} (hA : Bad A) (hin : W ⊆ A)
    (hx : x ∈ A) (hfresh : x ∉ W) (hxe : x.val % 2 = 0)
    (heven : (A.filter fun w => w.val % 2 = 0).card ≤ 4) :
    (W.filter fun w => w.val % 2 = 0).card < 4 := by
  have bound := (eligible_insert_of_bad hA hin hx heven).2
  have hnot : x ∉ W.filter fun w => w.val % 2 = 0 := fun h => hfresh (Finset.mem_filter.mp h).1
  simp only [Finset.filter_insert, hxe, if_true, Finset.card_insert_of_notMem hnot] at bound
  omega

end Mod330
end

-- OutsideAffineGuard
section
namespace Mod330.OutsideAffineModel

private theorem val_action (u y t : ℕ) (hy : y < 330) (ht : t < 330) :
    ((u : V)*((y : V)-(t : V))).val = (u*((y+330-t)%330))%330 := by
  rw [ZMod.val_mul, ZMod.val_natCast, ← raw_sub_val,
    ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt ht, Nat.mod_mul_mod]

/-- Each table entry either skips an unavailable normalization or carries an
actual unit sending the selected difference to three. -/
private theorem testUnit_of_min {A : Finset V} (b : V) {child : Bool} {bound t s u : ℕ}
    {xs : List ℕ} (hle : bound ≤ b.val) (bounds : ∀ n ∈ xs, n < 330)
    (mem : ∀ n ∈ xs, (n : V) ∈ A) (ht : t ∈ xs) (hs : s ∈ xs)
    (ht2 : t%2 = 0) (hco : child = true → t%3 = 0)
    (hu : u = 0 ∨ Nat.Coprime u 330 ∧ (u*((s+330-t)%330))%330 = 3)
    (canonical : ∀ (t s y : V) (u : Vˣ), t ∈ A → t.val%2 = 0 →
      (child = true → t.val%3 = 0) → s ∈ A → (u : V)*(s-t) = 3 →
      y ∈ A → ((u : V)*(y-t)).val%3 ≠ 0 → b.val ≤ ((u : V)*(y-t)).val) :
    testUnit bound t u xs = true := by
  rcases hu with rfl | ⟨hcop,hthree⟩
  · simp [testUnit]
  obtain ⟨unit,hunit⟩ := (ZMod.isUnit_iff_coprime u 330).2 hcop
  have hg : (unit : V)*((s : V)-(t : V)) = 3 := by
    apply ZMod.val_injective 330
    rw [hunit,val_action u s t (bounds s hs) (bounds t ht),hthree]
    rfl
  rw [testUnit,Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro y hy
  let z := (u*((y+330-t)%330))%330
  change (z%3 == 0 || decide (bound ≤ z)) = true
  by_cases hz : z%3 = 0
  · simp [hz]
  have eqz : ((unit : V)*((y : V)-(t : V))).val = z := by
    rw [hunit]
    exact val_action u y t (bounds y hy) (bounds t ht)
  have le := canonical (t:V) (s:V) (y:V) unit (mem t ht)
    (by simpa only [ZMod.val_natCast_of_lt (bounds t ht)] using ht2)
    (by simpa only [ZMod.val_natCast_of_lt (bounds t ht)] using hco)
    (mem s hs) hg (mem y hy) (by simpa only [eqz] using hz)
  have hb := hle.trans (eqz ▸ le)
  simp [hb]

/-- Any covered prefix of a canonically chosen bad set passes the actual
affine-minimum guard in both the unrestricted and child-preserving modes. -/
theorem good_of_min {A : Finset V} (b : V) {child : Bool} {bound : ℕ} {xs : List ℕ}
    (hle : bound ≤ b.val) (bounds : ∀ n ∈ xs, n < 330)
    (mem : ∀ n ∈ xs, (n : V) ∈ A)
    (canonical : ∀ (t s y : V) (u : Vˣ), t ∈ A → t.val%2 = 0 →
      (child = true → t.val%3 = 0) → s ∈ A → (u : V)*(s-t) = 3 →
      y ∈ A → ((u : V)*(y-t)).val%3 ≠ 0 → b.val ≤ ((u : V)*(y-t)).val) :
    good child bound xs = true := by
  apply List.all_eq_true.mpr
  intro t ht
  by_cases ht2 : t%2 = 0
  · by_cases hco : child = true → t%3 = 0
    · rw [Bool.or_eq_true]
      right
      apply List.all_eq_true.mpr
      intro s hs
      let d := (s+330-t)%330
      by_cases hd : d%3 = 0
      · rw [testPair,Bool.or_eq_true]
        right
        rw [Bool.and_eq_true]
        have ok (table : ℕ) (h : table = tableLo ∨ table = tableHi) :
            testUnit bound t (code table d) xs = true :=
          testUnit_of_min b hle bounds mem ht hs ht2 hco
            (code_sound (Nat.mod_lt _ (by decide : 0 < 330)) hd h) canonical
        exact ⟨ok _ (Or.inl rfl),ok _ (Or.inr rfl)⟩
      · change (d%3 != 0 || _) = true
        simp [hd]
    · push Not at hco
      simp [hco.1,hco.2]
  · have hodd : t%2 = 1 := by omega
    simp [hodd]

end Mod330.OutsideAffineModel
end

-- AxisEncoding
section
namespace Mod330.AxisProfiles

abbrev R := ZMod 110

def entries : List (ℕ × R) :=
  [(1,0), (2,5), (4,11), (8,15), (16,25), (32,33), (64,35), (128,45),
   (256,55), (512,65), (1024,75), (2048,77), (4096,85), (8192,95),
   (16384,99), (32768,105)]

def decode (mask : ℕ) : Finset R :=
  ((entries.filter fun p => (mask &&& p.1) == p.1).map Prod.snd).toFinset

def pool : List ℕ := (entries.drop 2).map Prod.fst

def profile (l : List ℕ) : ℕ := l.foldr (· ||| ·) 3

private theorem mem_decode {m : ℕ} {x : R} :
    x ∈ decode m ↔ ∃ p ∈ entries, (m &&& p.1) = p.1 ∧ p.2 = x := by
  simp only [decode, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  grind

theorem decode_mono {m s : ℕ} (h : (m &&& s) = s) : decode s ⊆ decode m := by
  intro x hx
  obtain ⟨p,hp,hb,rfl⟩ := mem_decode.mp hx
  apply mem_decode.mpr
  refine ⟨p,hp,?_,rfl⟩
  calc m &&& p.1 = m &&& (s &&& p.1) := by rw [hb]
       _ = p.1 := by rw [← Nat.land_assoc,h,hb]

private theorem single_bit (m n i : ℕ) :
    ((m ||| n) &&& 2^i) = 2^i ↔ (m &&& 2^i) = 2^i ∨ (n &&& 2^i) = 2^i := by
  simp only [Nat.and_two_pow, Nat.testBit_or]
  cases m.testBit i <;> cases n.testBit i <;> simp

private theorem decode_union (m n : ℕ) : decode (m ||| n) = decode m ∪ decode n := by
  have powers : entries.all (fun p => p.1 == 2 ^ p.1.log2) = true := by decide
  ext x
  simp only [Finset.mem_union, mem_decode]
  constructor
  · rintro ⟨p, hp, hb, rfl⟩
    have eqp := beq_iff_eq.mp (List.all_eq_true.mp powers p hp)
    have sep : ((m ||| n) &&& p.1) = p.1 ↔ (m &&& p.1) = p.1 ∨ (n &&& p.1) = p.1 := by
      conv => lhs; rw [eqp]
      conv => rhs; rw [eqp]
      exact single_bit _ _ _
    rcases sep.mp hb with h | h
    · exact Or.inl ⟨p,hp,h,rfl⟩
    · exact Or.inr ⟨p,hp,h,rfl⟩
  · rintro (⟨p,hp,hb,rfl⟩ | ⟨p,hp,hb,rfl⟩)
    all_goals
      refine ⟨p, hp, ?_, rfl⟩
      have eqp := beq_iff_eq.mp (List.all_eq_true.mp powers p hp)
      rw [eqp] at hb ⊢
      exact (single_bit _ _ _).mpr (by first | exact Or.inl hb | exact Or.inr hb)

private theorem profile_subset {A : Finset R} (h0 : (0:R) ∈ A) (h5 : (5:R) ∈ A)
    (l : List (ℕ × R)) (hv : ∀ p ∈ l, p ∈ entries ∧ p.2 ∈ A) :
    decode (profile (l.map Prod.fst)) ⊆ A := by
  have single : entries.all (fun p => decide (decode p.1 = {p.2})) = true := by decide
  induction l with
  | nil =>
    have h : decode (profile []) = {(0:R), 5} := by decide
    change decode (profile []) ⊆ A
    rw [h]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h5)
  | cons p ps ih =>
    change decode (p.1 ||| profile (ps.map Prod.fst)) ⊆ A
    rw [decode_union, of_decide_eq_true (List.all_eq_true.mp single p (hv p (by simp)).1)]
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr (hv p (by simp)).2)
      (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)))

theorem exists_profile {A : Finset R} (hsub : A ⊆ (entries.map Prod.snd).toFinset)
    (h0 : 0 ∈ A) (h5 : 5 ∈ A) (hc : A.card = 9) :
    ∃ l ∈ pool.sublistsLen 7, decode (profile l) ⊆ A := by
  let t := entries.drop 2
  let keep := t.filter (fun p => decide (p.2 ∈ A))
  have below : keep.Sublist t := List.filter_sublist
  have rest : entries = (1,0) :: (2,5) :: t := rfl
  have exclude : (0:R) ∉ t.map Prod.snd ∧ (5:R) ∉ t.map Prod.snd := by decide
  have nodup : (t.map Prod.snd).Nodup := by decide
  have same : (keep.map Prod.snd).toFinset = (A.erase 0).erase 5 := by
    ext x
    simp only [keep, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨hp,hx⟩, rfl⟩
      have hm : p.2 ∈ t.map Prod.snd := List.mem_map.mpr ⟨p,hp,rfl⟩
      exact ⟨fun he => exclude.2 (he ▸ hm), fun he => exclude.1 (he ▸ hm), hx⟩
    · rintro ⟨h5',h0',hx⟩
      have hm := hsub hx
      rw [rest] at hm
      simp only [List.map_cons, List.mem_toFinset, List.mem_cons] at hm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((hm.resolve_left h0').resolve_left h5')
      exact ⟨p,⟨hp,hx⟩,rfl⟩
  have len := List.toFinset_card_of_nodup ((below.map Prod.snd).nodup nodup)
  rw [same, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide,h5⟩),
    Finset.card_erase_of_mem h0, hc] at len
  refine ⟨keep.map Prod.fst, List.mem_sublistsLen.mpr ⟨below.map _, by simpa using len.symm⟩,
    profile_subset h0 h5 keep ?_⟩
  intro p hp
  obtain ⟨hm, ha⟩ := List.mem_filter.mp hp
  exact ⟨by rw [rest]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm),
    of_decide_eq_true ha⟩

end Mod330.AxisProfiles
end

-- AxisData
section
namespace Mod330.AxisProfiles

def subsetSum (a : R) (S : Finset R) : R := ∑ x ∈ S, (x-a)

structure Witness where
  support : ℕ
  center : R
  residue : R
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

def Witness.parts (w : Witness) : Finset (Finset R) :=
  {decode w.p, decode w.q, decode w.r, decode w.s}

def Witness.Valid (w : Witness) : Prop :=
  w.center ∈ decode w.support ∧ w.parts.card = 4 ∧
    ∀ S ∈ w.parts, S ⊆ (decode w.support).erase w.center ∧ subsetSum w.center S = w.residue

instance (w : Witness) : Decidable w.Valid := by unfold Witness.Valid; infer_instance

-- Each row specifies four distinct subsets with the same centered sum.
def witnesses : List Witness := [
  ⟨218, 25, 0, 0, 72, 130, 202⟩,
  ⟨722, 35, 0, 0, 144, 514, 658⟩,
  ⟨842, 35, 0, 0, 264, 514, 778⟩,
  ⟨922, 5, 60, 144, 264, 512, 912⟩,
  ⟨1114, 75, 0, 0, 24, 66, 90⟩,
  ⟨1434, 5, 70, 152, 272, 1024, 1424⟩,
  ⟨1480, 45, 0, 0, 320, 1032, 1352⟩,
  ⟨1490, 5, 70, 192, 272, 1024, 1424⟩,
  ⟨1562, 15, 0, 0, 18, 1536, 1554⟩,
  ⟨1729, 0, 0, 0, 640, 1088, 1728⟩,
  ⟨1802, 65, 0, 0, 10, 1280, 1290⟩,
  ⟨1874, 5, 70, 272, 1024, 1616, 1792⟩,
  ⟨1922, 5, 0, 0, 768, 1152, 1920⟩,
  ⟨2234, 15, 0, 0, 18, 2208, 2226⟩,
  ⟨2418, 55, 60, 2, 80, 2082, 2160⟩,
  ⟨2474, 55, 60, 2, 136, 2082, 2216⟩,
  ⟨2675, 0, 65, 82, 512, 2162, 2592⟩,
  ⟨2721, 0, 0, 0, 640, 2080, 2720⟩,
  ⟨2858, 5, 0, 0, 768, 2088, 2856⟩,
  ⟨3169, 0, 0, 0, 1088, 2080, 3168⟩,
  ⟨3378, 55, 80, 16, 1026, 2096, 3106⟩,
  ⟨4378, 15, 0, 0, 18, 4352, 4370⟩,
  ⟨4490, 85, 0, 0, 136, 258, 394⟩,
  ⟨4546, 45, 0, 0, 320, 4098, 4418⟩,
  ⟨4698, 5, 90, 536, 576, 4104, 4696⟩,
  ⟨4746, 65, 0, 0, 10, 4224, 4234⟩,
  ⟨4753, 0, 0, 0, 640, 4112, 4752⟩,
  ⟨4930, 5, 0, 0, 768, 4160, 4928⟩,
  ⟨5201, 0, 0, 0, 1088, 4112, 5200⟩,
  ⟨5258, 45, 0, 0, 1032, 4098, 5130⟩,
  ⟨5266, 25, 0, 0, 130, 5120, 5250⟩,
  ⟨5450, 5, 80, 320, 1032, 4096, 5192⟩,
  ⟨5698, 75, 0, 0, 66, 4608, 4674⟩,
  ⟨5906, 5, 20, 16, 784, 1536, 4352⟩,
  ⟨6193, 0, 0, 0, 2080, 4112, 6192⟩,
  ⟨6250, 5, 0, 0, 2088, 4160, 6248⟩,
  ⟨6498, 55, 90, 64, 2144, 4098, 6178⟩,
  ⟨7331, 0, 50, 130, 2210, 5120, 7200⟩,
  ⟨7458, 55, 0, 0, 2080, 5122, 7202⟩,
  ⟨7714, 75, 0, 0, 2082, 4608, 6690⟩,
  ⟨8346, 15, 0, 0, 18, 8320, 8338⟩,
  ⟨8538, 5, 30, 24, 64, 8272, 8448⟩,
  ⟨8650, 15, 20, 64, 130, 8384, 8514⟩,
  ⟨8656, 95, 0, 0, 192, 272, 464⟩,
  ⟨8778, 65, 0, 0, 10, 8256, 8266⟩,
  ⟨8841, 0, 0, 0, 640, 8200, 8840⟩,
  ⟨8978, 5, 0, 0, 768, 8208, 8976⟩,
  ⟨9154, 5, 90, 384, 576, 8192, 8960⟩,
  ⟨9289, 0, 0, 0, 1088, 8200, 9288⟩,
  ⟨9362, 5, 0, 0, 1152, 8208, 9360⟩,
  ⟨9410, 95, 0, 0, 192, 1026, 1218⟩,
  ⟨9490, 95, 0, 0, 272, 1026, 1298⟩,
  ⟨9538, 75, 0, 0, 66, 8448, 8514⟩,
  ⟨9610, 5, 100, 392, 8200, 9352, 9472⟩,
  ⟨9738, 95, 0, 0, 520, 1026, 1546⟩,
  ⟨9810, 5, 90, 576, 1040, 8192, 8784⟩,
  ⟨10281, 0, 0, 0, 2080, 8200, 10280⟩,
  ⟨10467, 0, 35, 64, 2144, 8322, 10402⟩,
  ⟨10658, 55, 100, 128, 2208, 8194, 10274⟩,
  ⟨11042, 55, 0, 0, 2080, 8706, 10786⟩,
  ⟨11810, 95, 0, 0, 1026, 2592, 3618⟩,
  ⟨12313, 0, 0, 0, 4112, 8200, 12312⟩,
  ⟨12370, 5, 0, 0, 4160, 8208, 12368⟩,
  ⟨12490, 5, 10, 8, 4168, 4224, 8256⟩,
  ⟨12616, 35, 0, 0, 264, 12288, 12552⟩,
  ⟨12690, 5, 0, 0, 400, 8208, 12544⟩,
  ⟨12866, 35, 0, 0, 514, 12288, 12802⟩,
  ⟨13066, 5, 90, 4104, 4872, 8192, 8960⟩,
  ⟨13186, 5, 40, 128, 896, 8704, 12672⟩,
  ⟨13570, 85, 0, 0, 258, 9216, 9474⟩,
  ⟨13840, 25, 0, 0, 5120, 8704, 13824⟩,
  ⟨13954, 5, 40, 128, 5120, 8704, 9856⟩,
  ⟨16542, 15, 0, 0, 18, 16516, 16534⟩,
  ⟨16726, 55, 60, 2, 80, 16390, 16468⟩,
  ⟨16782, 55, 60, 2, 136, 16390, 16524⟩,
  ⟨16983, 0, 65, 82, 512, 16470, 16900⟩,
  ⟨17029, 0, 0, 0, 640, 16388, 17028⟩,
  ⟨17166, 5, 0, 0, 768, 16396, 17164⟩,
  ⟨17477, 0, 0, 0, 1088, 16388, 17476⟩,
  ⟨17686, 55, 80, 16, 1026, 16404, 17414⟩,
  ⟨18469, 0, 0, 0, 2080, 16388, 18468⟩,
  ⟨20501, 0, 0, 0, 4112, 16388, 20500⟩,
  ⟨20558, 5, 0, 0, 4160, 16396, 20556⟩,
  ⟨20806, 55, 90, 64, 4098, 16452, 20486⟩,
  ⟨21639, 0, 50, 130, 5120, 16518, 21508⟩,
  ⟨21766, 55, 0, 0, 5122, 16388, 21510⟩,
  ⟨22022, 75, 0, 0, 4608, 16390, 20998⟩,
  ⟨24589, 0, 0, 0, 8200, 16388, 24588⟩,
  ⟨24775, 0, 35, 64, 8322, 16452, 24710⟩,
  ⟨24966, 55, 100, 128, 8194, 16516, 24582⟩,
  ⟨25350, 55, 0, 0, 8706, 16388, 25094⟩,
  ⟨26118, 95, 0, 0, 1026, 16900, 17926⟩,
  ⟨32858, 15, 0, 0, 18, 32832, 32850⟩,
  ⟨33170, 25, 0, 0, 130, 33024, 33154⟩,
  ⟨33226, 5, 40, 72, 128, 32904, 33024⟩,
  ⟨33306, 65, 0, 0, 10, 32784, 32794⟩,
  ⟨33411, 0, 0, 0, 640, 32770, 33410⟩,
  ⟨33618, 5, 100, 336, 32768, 33360, 33536⟩,
  ⟨33859, 0, 0, 0, 1088, 32770, 33858⟩,
  ⟨33930, 5, 0, 0, 1152, 32776, 33928⟩,
  ⟨34074, 5, 10, 8, 1280, 32784, 34056⟩,
  ⟨34576, 65, 0, 0, 1280, 32784, 34064⟩,
  ⟨34851, 0, 0, 0, 2080, 32770, 34850⟩,
  ⟨36883, 0, 0, 0, 4112, 32770, 36882⟩,
  ⟨36938, 5, 0, 0, 4160, 32776, 36936⟩,
  ⟨37634, 85, 0, 0, 258, 33280, 33538⟩,
  ⟨38154, 5, 10, 8, 1280, 34056, 37120⟩,
  ⟨38274, 5, 40, 128, 5120, 33024, 34176⟩,
  ⟨38410, 5, 70, 520, 1024, 33800, 36864⟩,
  ⟨40971, 0, 0, 0, 8200, 32770, 40970⟩,
  ⟨41170, 5, 20, 16, 8320, 32832, 41040⟩,
  ⟨41298, 5, 20, 16, 32832, 41040, 41216⟩,
  ⟨41346, 105, 0, 0, 384, 8194, 8578⟩,
  ⟨41538, 105, 0, 0, 576, 8194, 8770⟩,
  ⟨42002, 105, 0, 0, 1040, 8194, 9234⟩,
  ⟨42754, 5, 100, 9472, 32768, 33536, 42496⟩,
  ⟨45186, 45, 0, 0, 4098, 40960, 45058⟩,
  ⟨45378, 5, 20, 4352, 32832, 41216, 45376⟩,
  ⟨46082, 95, 0, 0, 1026, 36864, 37890⟩,
  ⟨49159, 0, 0, 0, 16388, 32770, 49158⟩
]

end Mod330.AxisProfiles
end

-- AxisRows
section
namespace Mod330.AxisProfiles

def rowTest (w : Witness) : Bool :=
  decide (w.center ∈ decode w.support) && decide (w.parts.card = 4) &&
  [w.p,w.q,w.r,w.s].all (fun m =>
    decide (decode m ⊆ (decode w.support).erase w.center) &&
    decide (subsetSum w.center (decode m) = w.residue))

theorem rowTest_sound {w : Witness} (h : rowTest w = true) : w.Valid := by
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro S hs
  have good (m) (hm : m ∈ [w.p,w.q,w.r,w.s]) := List.all_eq_true.mp h.2 m hm
  simp only [Witness.parts, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  all_goals
    first
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.p (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.q (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.r (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.s (by simp)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verified_rows : witnesses.all rowTest = true := by decide +kernel


end Mod330.AxisProfiles
end

-- AxisCover
section
namespace Mod330.AxisProfiles

def covered (l : List ℕ) : Bool :=
  let m := profile l
  witnesses.any fun w => (m &&& w.support) == w.support

def checkAlignment : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l :: ls, j :: js =>
      (match witnesses[j]? with
       | some w => (profile l &&& w.support) == w.support
       | none => false) && checkAlignment ls js
  | _, _ => false

private theorem matches_sound {ls : List (List ℕ)} {js : List ℕ} (h : checkAlignment ls js = true) :
    ls.all covered = true := by
  induction ls generalizing js with
  | nil => simp
  | cons l ls ih =>
    cases js with
    | nil => simp [checkAlignment] at h
    | cons j js =>
      simp only [checkAlignment, Bool.and_eq_true] at h
      obtain ⟨hj, hs⟩ := h
      simp only [List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih hs⟩
      cases eqj : witnesses[j]? with
      | none => simp [eqj] at hj
      | some w =>
        apply List.any_eq_true.mpr
        exact ⟨w,List.mem_of_getElem? eqj,by simpa only [eqj] using hj⟩

-- One witness index per seven-element sublist, in Mathlib's sublist order.
def selectors : List ℕ := List.flatten [
  [118, 69, 105, 69, 115, 105, 69, 69, 116, 96, 71, 96, 96, 71, 71, 112, 69, 112, 107, 69, 69, 68, 96, 96, 68, 68, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 98, 66, 32, 98, 32, 32, 32, 117, 52, 52, 98, 52, 52, 27, 113, 27, 27, 27, 52, 27, 27, 27, 98, 52, 52, 27, 27, 27, 116, 50, 50, 98, 50, 50],
  [66, 96, 96, 66, 66, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 23, 112, 23, 23, 23, 50, 23, 23, 23, 98, 50, 50, 23, 23, 23, 47, 23, 23, 23, 96],
  [47, 47, 23, 23, 23, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 102, 102, 118, 60, 39, 39, 39, 102, 69, 102, 38, 38, 38, 105, 59, 102, 59, 59, 115, 105],
  [69, 69, 102, 59, 59, 38, 38, 38, 102, 116, 102, 37, 37, 37, 96, 17, 17, 17, 17, 96, 96, 71, 71, 17, 17, 17, 17, 17, 17, 112, 58, 102, 58, 58, 112],
  [107, 69, 69, 102, 58, 58, 37, 37, 37, 96, 96, 68, 68, 17, 17, 17, 17, 17, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 102, 98, 19, 19, 19, 19],
  [66, 102, 102, 66, 66, 98, 32, 32, 32, 19, 19, 19, 19, 19, 19, 117, 102, 36, 36, 36, 52, 98, 52, 52, 19, 19, 19, 19, 19, 19, 113, 27, 27, 27, 102],
  [59, 59, 27, 27, 27, 98, 52, 52, 27, 27, 27, 19, 19, 19, 19, 116, 57, 102, 57, 57, 50, 98, 50, 50, 19, 19, 19, 19, 19, 19, 96, 96, 66, 66, 17],
  [17, 17, 17, 17, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 112, 23, 23, 23, 102, 57, 57, 23, 23, 23, 98, 50, 50, 23, 23, 23, 19, 19, 19, 19],
  [96, 47, 47, 23, 23, 23, 17, 17, 17, 17, 9, 9, 9, 9, 9, 103, 103, 70, 114, 103, 70, 70, 103, 51, 51, 103, 51, 51, 46, 46, 103, 46, 46, 46, 33],
  [33, 33, 101, 46, 46, 33, 33, 33, 103, 30, 49, 30, 30, 30, 26, 96, 26, 26, 26, 49, 26, 26, 26, 96, 49, 49, 26, 26, 26, 65, 93, 93, 65, 65, 49],
  [30, 30, 30, 93, 49, 49, 30, 30, 30, 46, 26, 26, 26, 93, 46, 46, 26, 26, 26, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 62, 28, 98, 28, 28, 28],
  [62, 113, 103, 62, 62, 55, 28, 28, 28, 98, 55, 55, 28, 28, 28, 62, 111, 103, 62, 62, 51, 28, 28, 28, 98, 51, 51, 28, 28, 28, 46, 27, 27, 27, 97],
  [46, 46, 27, 27, 27, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 62, 110, 103, 62, 62, 49, 28, 28, 28, 98, 49, 49, 28, 28, 28, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 43, 23, 23, 23, 93, 43, 43, 23, 23, 23, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 34, 103, 102, 34, 34, 34, 103, 102, 34, 34, 34, 114, 103, 70, 70, 102, 60, 60, 34, 34],
  [34, 103, 102, 34, 34, 34, 51, 103, 51, 51, 20, 20, 20, 20, 20, 20, 46, 103, 46, 46, 102, 46, 46, 34, 34, 34, 101, 46, 46, 33, 33, 33, 20, 20, 20],
  [20, 103, 102, 34, 34, 34, 49, 30, 30, 30, 102, 49, 49, 30, 30, 30, 96, 26, 26, 26, 17, 17, 17, 17, 17, 17, 96, 49, 49, 26, 26, 26, 17, 17, 17],
  [17, 93, 93, 65, 65, 93, 58, 58, 34, 34, 34, 93, 49, 49, 30, 30, 30, 20, 20, 20, 20, 93, 46, 46, 26, 26, 26, 17, 17, 17, 17, 12, 12, 12, 12],
  [12, 62, 102, 34, 34, 34, 98, 28, 28, 28, 19, 19, 19, 19, 19, 19, 113, 103, 62, 62, 16, 16, 16, 16, 16, 16, 98, 55, 55, 28, 28, 28, 16, 16, 16],
  [16, 111, 103, 62, 62, 14, 14, 14, 14, 14, 14, 98, 51, 51, 28, 28, 28, 14, 14, 14, 14, 97, 46, 46, 27, 27, 27, 14, 14, 14, 14, 11, 11, 11, 11],
  [11, 110, 103, 62, 62, 102, 57, 57, 34, 34, 34, 98, 49, 49, 28, 28, 28, 19, 19, 19, 19, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 93, 43, 43, 23, 23, 23, 14, 14, 14, 14, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 109, 109, 54, 54, 108, 54, 54, 109, 69, 109, 106, 69, 69],
  [67, 109, 105, 67, 67, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 109, 29, 99, 29, 29, 29, 25, 45, 25, 25, 25, 45, 25, 25, 25, 96, 45, 45, 25, 25],
  [25, 22, 109, 22, 22, 22, 53, 22, 22, 22, 99, 53, 53, 22, 22, 22, 45, 22, 22, 22, 96, 45, 45, 22, 22, 22, 10, 10, 10, 10, 10, 10, 10, 10, 10],
  [10, 104, 48, 48, 98, 48, 48, 44, 44, 104, 44, 44, 44, 32, 32, 32, 98, 44, 44, 32, 32, 32, 64, 109, 104, 64, 64, 48, 31, 31, 31, 98, 48, 48, 31],
  [31, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 63, 109, 104, 63, 63, 48, 29, 29, 29, 98, 48, 48, 29],
  [29, 29, 44, 25, 25, 25, 96, 44, 44, 25, 25, 25, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 42, 22, 22, 22, 94, 42, 42, 22, 22, 22, 6, 6, 6],
  [6, 6, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 56, 109, 56, 102, 56, 56, 109, 56, 102, 56, 56, 54, 108],
  [54, 54, 102, 54, 54, 39, 39, 39, 109, 56, 102, 56, 56, 109, 106, 69, 69, 102, 56, 56, 38, 38, 38, 109, 105, 67, 67, 18, 18, 18, 18, 18, 18, 10, 10],
  [10, 10, 10, 10, 10, 10, 10, 10, 109, 56, 102, 56, 56, 99, 29, 29, 29, 99, 56, 56, 29, 29, 29, 45, 25, 25, 25, 17, 17, 17, 17, 17, 17, 96, 45],
  [45, 25, 25, 25, 17, 17, 17, 17, 109, 22, 22, 22, 15, 15, 15, 15, 15, 15, 99, 53, 53, 22, 22, 22, 15, 15, 15, 15, 96, 45, 45, 22, 22, 22, 15],
  [15, 15, 15, 10, 10, 10, 10, 10, 104, 56, 35, 35, 35, 48, 98, 48, 48, 19, 19, 19, 19, 19, 19, 44, 104, 44, 44, 102, 44, 44, 35, 35, 35, 98, 44],
  [44, 32, 32, 32, 19, 19, 19, 19, 109, 104, 64, 64, 102, 56, 56, 35, 35, 35, 98, 48, 48, 31, 31, 31, 19, 19, 19, 19, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 2, 2, 2, 2, 109, 104, 63, 63, 102, 56, 56, 35, 35, 35, 98, 48, 48, 29, 29, 29, 19, 19, 19, 19, 96, 44, 44, 25, 25, 25, 17],
  [17, 17, 17, 9, 9, 9, 9, 9, 94, 42, 42, 22, 22, 22, 15, 15, 15, 15, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 61, 61, 109, 103, 61, 61],
  [61, 95, 95, 61, 61, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 109, 21, 21, 21, 51, 21, 21, 21, 100, 51, 51, 21, 21, 21, 46, 21, 21, 21, 95],
  [46, 46, 21, 21, 21, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 103, 40, 40, 40, 29, 29, 29, 99, 40, 40, 29, 29, 29, 40, 25, 25, 25, 95],
  [40, 40, 25, 25, 25, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 21, 21, 21, 93, 40, 40, 21, 21, 21, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 61, 92, 92, 61, 61, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 44, 24, 24, 24, 92],
  [44, 44, 24, 24, 24, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 41, 21, 21, 21, 92, 41, 41, 21, 21, 21, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 61, 56, 34, 34, 34, 109, 103, 61, 61, 102, 56, 56, 34, 34, 34, 95, 95, 61, 61, 95, 56, 56, 34, 34, 34, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [8, 109, 21, 21, 21, 102, 56, 56, 21, 21, 21, 100, 51, 51, 21, 21, 21, 20, 20, 20, 20, 95, 46, 46, 21, 21, 21, 18, 18, 18, 18, 8, 8, 8, 8],
  [8, 40, 103, 40, 40, 13, 13, 13, 13, 13, 13, 99, 40, 40, 29, 29, 29, 13, 13, 13, 13, 95, 40, 40, 25, 25, 25, 13, 13, 13, 13, 8, 8, 8, 8],
  [8, 93, 40, 40, 21, 21, 21, 13, 13, 13, 13, 5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 92, 92, 61, 61, 92, 56, 56, 34, 34, 34, 4, 4, 4],
  [4, 4, 4, 4, 4, 4, 4, 92, 44, 44, 24, 24, 24, 16, 16, 16, 16, 4, 4, 4, 4, 4, 92, 41, 41, 21, 21, 21, 14, 14, 14, 14, 4, 4, 4],
  [4, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 118, 119, 86, 91, 86, 118, 86, 119, 69, 119, 85, 69, 69, 90, 90, 105, 105, 90, 90, 85, 69, 69, 119, 115, 90, 105, 85, 69, 116, 84, 119, 84, 116, 84],
  [76, 76, 76, 96, 76, 76, 76, 71, 71, 76, 96, 76, 96, 76, 71, 89, 89, 119, 112, 89, 89, 84, 69, 69, 119, 112, 89, 107, 84, 69, 76, 76, 68, 68, 76],
  [96, 76, 96, 76, 68, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 119, 78, 78, 78, 98, 78, 66, 113, 119, 66, 66, 78, 32, 32, 32, 78, 98, 78, 32, 32],
  [32, 83, 119, 83, 117, 83, 52, 78, 52, 52, 78, 52, 52, 98, 78, 52, 90, 27, 27, 27, 119, 113, 90, 27, 27, 27, 78, 52, 52, 27, 27, 27, 98, 78, 52],
  [27, 88, 88, 119, 116, 88, 50, 78, 50, 50, 78, 50, 50, 98, 78, 50, 76, 76, 66, 66, 76, 96, 76, 96, 76, 66, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  [9, 88, 23, 23, 23, 119, 112, 88, 23, 23, 23, 78, 50, 50, 23, 23, 23, 98, 78, 50, 23, 76, 47, 47, 23, 23, 23, 96, 76, 47, 23, 9, 9, 9, 9],
  [9, 80, 118, 80, 80, 102, 80, 119, 80, 80, 102, 80, 91, 86, 118, 86, 80, 60, 60, 39, 39, 39, 119, 80, 80, 102, 80, 119, 85, 69, 69, 80, 102, 80, 38],
  [38, 38, 90, 105, 105, 90, 80, 59, 59, 102, 80, 59, 119, 115, 90, 105, 85, 69, 102, 80, 59, 38, 116, 80, 80, 102, 80, 119, 84, 116, 84, 80, 102, 80, 37],
  [37, 37, 76, 76, 96, 76, 17, 17, 17, 17, 17, 17, 76, 96, 76, 96, 76, 71, 17, 17, 17, 17, 89, 119, 112, 89, 80, 58, 58, 102, 80, 58, 119, 112, 89],
  [107, 84, 69, 102, 80, 58, 37, 76, 96, 76, 96, 76, 68, 17, 17, 17, 17, 12, 12, 12, 12, 12, 119, 80, 80, 102, 80, 78, 78, 98, 78, 19, 19, 19, 19],
  [19, 19, 113, 119, 66, 66, 80, 102, 80, 102, 80, 66, 78, 98, 78, 32, 32, 32, 19, 19, 19, 19, 119, 83, 117, 83, 80, 102, 80, 36, 36, 36, 78, 52, 52],
  [98, 78, 52, 19, 19, 19, 19, 119, 113, 90, 27, 27, 27, 102, 80, 59, 27, 98, 78, 52, 27, 19, 88, 119, 116, 88, 80, 57, 57, 102, 80, 57, 78, 50, 50],
  [98, 78, 50, 19, 19, 19, 19, 76, 96, 76, 96, 76, 66, 17, 17, 17, 17, 9, 9, 9, 9, 9, 119, 112, 88, 23, 23, 23, 102, 80, 57, 23, 98, 78, 50],
  [23, 19, 96, 76, 47, 23, 17, 9, 81, 81, 114, 81, 103, 81, 81, 119, 81, 103, 81, 91, 81, 70, 70, 119, 114, 91, 103, 81, 70, 81, 119, 81, 103, 81, 51],
  [79, 51, 51, 79, 51, 51, 103, 79, 51, 46, 81, 46, 46, 119, 46, 46, 103, 81, 46, 79, 46, 46, 33, 33, 33, 101, 79, 46, 33, 81, 119, 81, 103, 81, 49],
  [30, 30, 30, 119, 49, 49, 30, 30, 30, 76, 26, 26, 26, 76, 96, 76, 26, 26, 26, 76, 49, 49, 26, 26, 26, 96, 76, 49, 26, 89, 81, 65, 65, 93, 93],
  [89, 93, 81, 65, 79, 49, 49, 30, 30, 30, 93, 79, 49, 30, 76, 46, 46, 26, 26, 26, 93, 76, 46, 26, 12, 12, 12, 12, 12, 62, 119, 81, 62, 62, 78],
  [28, 28, 28, 78, 98, 78, 28, 28, 28, 75, 75, 62, 62, 75, 113, 75, 103, 75, 62, 75, 55, 55, 28, 28, 28, 98, 75, 55, 28, 73, 73, 62, 62, 73, 111],
  [73, 103, 73, 62, 73, 51, 51, 28, 28, 28, 98, 73, 51, 28, 73, 46, 46, 27, 27, 27, 97, 73, 46, 27, 11, 11, 11, 11, 11, 88, 81, 62, 62, 119, 110],
  [88, 103, 81, 62, 78, 49, 49, 28, 28, 28, 98, 78, 49, 28, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 73, 43, 43, 23, 23, 23],
  [93, 73, 43, 23, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 81, 80, 34, 34, 34, 114, 81, 103, 81, 80, 102, 80, 34, 34, 34, 119, 81, 103, 81, 80],
  [102, 80, 34, 34, 34, 119, 114, 91, 103, 81, 70, 102, 80, 60, 34, 119, 81, 103, 81, 80, 102, 80, 34, 34, 34, 79, 51, 51, 103, 79, 51, 20, 20, 20, 20],
  [119, 46, 46, 103, 81, 46, 102, 80, 46, 34, 101, 79, 46, 33, 20, 119, 81, 103, 81, 80, 102, 80, 34, 34, 34, 119, 49, 49, 30, 30, 30, 102, 80, 49, 30],
  [76, 96, 76, 26, 26, 26, 17, 17, 17, 17, 96, 76, 49, 26, 17, 93, 93, 89, 93, 81, 65, 93, 80, 58, 34, 93, 79, 49, 30, 20, 93, 76, 46, 26, 17],
  [12, 119, 81, 62, 62, 80, 102, 80, 34, 34, 34, 78, 98, 78, 28, 28, 28, 19, 19, 19, 19, 75, 113, 75, 103, 75, 62, 16, 16, 16, 16, 98, 75, 55, 28],
  [16, 73, 111, 73, 103, 73, 62, 14, 14, 14, 14, 98, 73, 51, 28, 14, 97, 73, 46, 27, 14, 11, 119, 110, 88, 103, 81, 62, 102, 80, 57, 34, 98, 78, 49],
  [28, 19, 1, 1, 1, 1, 1, 1, 93, 73, 43, 23, 14, 7, 1, 87, 87, 87, 119, 109, 87, 87, 87, 119, 109, 87, 54, 86, 54, 54, 119, 54, 54, 108, 86],
  [54, 87, 87, 119, 109, 87, 87, 85, 69, 69, 119, 109, 87, 106, 85, 69, 77, 77, 67, 67, 77, 109, 77, 105, 77, 67, 10, 10, 10, 10, 10, 10, 10, 10, 10],
  [10, 87, 87, 119, 109, 87, 87, 29, 29, 29, 99, 99, 87, 29, 29, 29, 45, 25, 25, 25, 76, 45, 45, 25, 25, 25, 76, 45, 45, 25, 25, 25, 96, 76, 45],
  [25, 74, 22, 22, 22, 74, 109, 74, 22, 22, 22, 74, 53, 53, 22, 22, 22, 99, 74, 53, 22, 74, 45, 45, 22, 22, 22, 96, 74, 45, 22, 10, 10, 10, 10],
  [10, 82, 87, 82, 104, 82, 48, 78, 48, 48, 78, 48, 48, 98, 78, 48, 44, 82, 44, 44, 119, 44, 44, 104, 82, 44, 78, 44, 44, 32, 32, 32, 98, 78, 44],
  [32, 87, 82, 64, 64, 119, 109, 87, 104, 82, 64, 78, 48, 48, 31, 31, 31, 98, 78, 48, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 87, 82, 63, 63, 119, 109, 87, 104, 82, 63, 78, 48, 48, 29, 29, 29, 98, 78, 48, 29, 76, 44, 44, 25, 25, 25, 96, 76, 44, 25, 9, 9, 9, 9],
  [9, 74, 42, 42, 22, 22, 22, 94, 74, 42, 22, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 87, 56, 80, 56, 56, 87, 119, 109, 87, 80, 56, 56, 102],
  [80, 56, 87, 119, 109, 87, 80, 56, 56, 102, 80, 56, 119, 54, 54, 108, 86, 54, 102, 80, 54, 39, 87, 119, 109, 87, 80, 56, 56, 102, 80, 56, 119, 109, 87],
  [106, 85, 69, 102, 80, 56, 38, 77, 109, 77, 105, 77, 67, 18, 18, 18, 18, 10, 10, 10, 10, 10, 87, 119, 109, 87, 80, 56, 56, 102, 80, 56, 99, 99, 87],
  [29, 29, 29, 99, 80, 56, 29, 76, 45, 45, 25, 25, 25, 17, 17, 17, 17, 96, 76, 45, 25, 17, 74, 109, 74, 22, 22, 22, 15, 15, 15, 15, 99, 74, 53],
  [22, 15, 96, 74, 45, 22, 15, 10, 87, 82, 104, 82, 80, 56, 56, 35, 35, 35, 78, 48, 48, 98, 78, 48, 19, 19, 19, 19, 119, 44, 44, 104, 82, 44, 102],
  [80, 44, 35, 98, 78, 44, 32, 19, 119, 109, 87, 104, 82, 64, 102, 80, 56, 35, 98, 78, 48, 31, 19, 2, 2, 2, 2, 2, 2, 119, 109, 87, 104, 82, 63],
  [102, 80, 56, 35, 98, 78, 48, 29, 19, 96, 76, 44, 25, 17, 9, 94, 74, 42, 22, 15, 6, 2, 61, 87, 81, 61, 61, 87, 81, 61, 61, 119, 109, 87, 103],
  [81, 61, 87, 81, 61, 61, 95, 95, 87, 95, 81, 61, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 87, 21, 21, 21, 119, 109, 87, 21, 21, 21, 79, 51, 51],
  [21, 21, 21, 100, 79, 51, 21, 77, 46, 46, 21, 21, 21, 95, 77, 46, 21, 8, 8, 8, 8, 8, 40, 72, 40, 40, 72, 40, 40, 103, 72, 40, 72, 40, 40],
  [29, 29, 29, 99, 72, 40, 29, 72, 40, 40, 25, 25, 25, 95, 72, 40, 25, 8, 8, 8, 8, 8, 72, 40, 40, 21, 21, 21, 93, 72, 40, 21, 5, 5, 5],
  [5, 5, 3, 3, 3, 3, 3, 3, 87, 81, 61, 61, 92, 92, 87, 92, 81, 61, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 75, 44, 44, 24, 24, 24, 92],
  [75, 44, 24, 4, 4, 4, 4, 4, 73, 41, 41, 21, 21, 21, 92, 73, 41, 21, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 87, 81, 61, 61, 80, 56, 56, 34, 34, 34, 119, 109, 87],
  [103, 81, 61, 102, 80, 56, 34, 95, 95, 87, 95, 81, 61, 95, 80, 56, 34, 8, 8, 8, 8, 8, 119, 109, 87, 21, 21, 21, 102, 80, 56, 21, 100, 79, 51],
  [21, 20, 95, 77, 46, 21, 18, 8, 72, 40, 40, 103, 72, 40, 13, 13, 13, 13, 99, 72, 40, 29, 13, 95, 72, 40, 25, 13, 8, 93, 72, 40, 21, 13, 5],
  [3, 92, 92, 87, 92, 81, 61, 92, 80, 56, 34, 4, 4, 4, 4, 4, 92, 75, 44, 24, 16, 4, 92, 73, 41, 21, 14, 4, 2, 0, 0, 0, 0, 0, 0],
  [0, 0]
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verified_cover : (pool.sublistsLen 7).all covered = true :=
  matches_sound (js := selectors) (by decide +kernel)


end Mod330.AxisProfiles
end

-- AxisProfiles
section
namespace Mod330.AxisProfiles

theorem exists_witness {l : List ℕ} (hl : l ∈ pool.sublistsLen 7) :
    ∃ w : Witness, w.Valid ∧ (profile l &&& w.support) = w.support := by
  have h := List.all_eq_true.mp verified_cover l hl
  obtain ⟨w, hw, test⟩ := List.any_eq_true.mp h
  exact ⟨w, rowTest_sound (List.all_eq_true.mp verified_rows w hw), beq_iff_eq.mp test⟩

end Mod330.AxisProfiles
end

-- CapacityIff
section
namespace Mod330

/-- Overfilling a residue class modulo a divisor forces two distinct centered
subset sums to agree modulo 330. The quotient of the representative by the
divisor distinguishes all different representatives in one residue class. -/
theorem violation_collision {A : Finset V} (h : CapacityViolation A) : Collision A := by
  rcases h with ⟨a, ha, d, hd, hdvd, r, _, hcount⟩
  let bucket := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
  let quotient := fun S : Finset V => (centeredSum a S).val / d
  have hlarge : (Finset.range (330 / d)).card < bucket.card := by
    simpa only [Finset.card_range] using hcount
  have hmaps : Set.MapsTo quotient (bucket : Set (Finset V))
      (Finset.range (330 / d) : Set ℕ) := by
    intro S _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.div_mul_cancel hdvd]
    exact (centeredSum a S).val_lt
  obtain ⟨S, hS, T, hT, hne, hq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlarge hmaps
  obtain ⟨hsubS, hresS⟩ := Finset.mem_filter.mp hS
  obtain ⟨hsubT, hresT⟩ := Finset.mem_filter.mp hT
  refine ⟨a, ha, S, Finset.mem_powerset.mp hsubS, T, Finset.mem_powerset.mp hsubT, hne, ?_⟩
  apply ZMod.val_injective 330
  change (centeredSum a S).val / d = (centeredSum a T).val / d at hq
  calc
    (centeredSum a S).val = (centeredSum a S).val % d + d * ((centeredSum a S).val / d) :=
      (Nat.mod_add_div _ _).symm
    _ = (centeredSum a T).val % d + d * ((centeredSum a T).val / d) := by rw [hresS, hresT, hq]
    _ = (centeredSum a T).val := Nat.mod_add_div _ _

theorem capacityViolation_iff_collision {A : Finset V} : CapacityViolation A ↔ Collision A :=
  ⟨violation_collision, collision_violation⟩


end Mod330
end

-- AxisLift
section
namespace Mod330

/-- Projection from the original group to the quotient of order 110. -/
def axisProj : V →+* ZMod 110 := ZMod.castHom (by decide : 110 ∣ 330) (ZMod 110)

theorem axisProj_val (z : V) : (axisProj z).val = z.val % 110 := by
  rw [show axisProj z = (z.val : ZMod 110) by rw [axisProj, ZMod.castHom_apply, ZMod.cast_eq_val]]
  exact ZMod.val_natCast _ _

def axisCentered (a : ZMod 110) (S : Finset (ZMod 110)) : ZMod 110 :=
  ∑ x ∈ S, (x-a)

/-- Every projected fiber has at most three subsets. Choose one preimage of
each point in the projected set so that this also works for noninjective projections. -/
theorem axis_fiber_le_three {A : Finset V} (hA : Bad A) {a : ZMod 110}
    (ha : a ∈ A.image axisProj) (r : ZMod 110) :
    (((A.image axisProj).erase a).powerset.filter fun S => axisCentered a S = r).card ≤ 3 := by
  classical
  let pick (y : ZMod 110) : V :=
    if hy : y ∈ A.image axisProj then Classical.choose (Finset.mem_image.mp hy) else 0
  have hp {y : ZMod 110} (hy : y ∈ A.image axisProj) :
      pick y ∈ A ∧ axisProj (pick y) = y := by
    simp only [pick, dif_pos hy]
    exact Classical.choose_spec (Finset.mem_image.mp hy)
  let bucket := (A.erase (pick a)).powerset.filter fun T =>
    (centeredSum (pick a) T).val % 110 = r.val
  have bound : bucket.card ≤ 3 := by
    by_contra! hb
    exact hA.2.2.2.2 (violation_collision ⟨pick a, (hp ha).1, 110, by decide,
      by decide, r.val, r.val_lt, hb⟩)
  apply le_trans _ bound
  apply Finset.card_le_card_of_surjOn (fun T : Finset V => T.image axisProj)
  intro S hS
  obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hs
  have hm {x : ZMod 110} (hx : x ∈ S) : x ∈ A.image axisProj :=
    (Finset.mem_erase.mp (hsub hx)).2
  let T := S.image pick
  have recover : T.image axisProj = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rwa [(hp (hm hx)).2]
    · intro hy
      exact Finset.mem_image.mpr ⟨pick y, Finset.mem_image_of_mem _ hy, (hp (hm hy)).2⟩
  refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, recover⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_erase.mpr ⟨?_, (hp (hm hx)).1⟩
    intro he
    exact (Finset.mem_erase.mp (hsub hx)).1
      (((hp (hm hx)).2.symm.trans (congrArg axisProj he)).trans (hp ha).2)
  · have hsum : axisProj (centeredSum (pick a) T) = axisCentered a S := by
      unfold centeredSum axisCentered
      rw [map_sum]
      change (∑ x ∈ S.image pick, axisProj (x-pick a)) = _
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        rw [map_sub, (hp (hm hx)).2, (hp ha).2]
      · intro x hx y hy heq
        exact ((hp (hm hx)).2.symm.trans (congrArg axisProj heq)).trans (hp (hm hy)).2
    rw [← axisProj_val, hsum, hr]

/-- Four distinct projected subsets with the same centered sum exclude a
collision-free lift. The subsets may lie in any part of the projected profile. -/
theorem axis_four_subsets {A : Finset V} (hA : Bad A) {a : ZMod 110}
    (ha : a ∈ A.image axisProj) (S : Fin 4 → Finset (ZMod 110))
    (hi : Function.Injective S) (hsub : ∀ i, S i ⊆ (A.image axisProj).erase a)
    (heq : ∀ i, axisCentered a (S i) = axisCentered a (S 0)) : False := by
  let r := axisCentered a (S 0)
  let bucket := ((A.image axisProj).erase a).powerset.filter fun T => axisCentered a T = r
  have four : (Finset.univ : Finset (Fin 4)).card ≤ bucket.card := by
    apply Finset.card_le_card_of_injOn S
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub i), heq i⟩
    · exact hi.injOn
  have cap : bucket.card ≤ 3 := axis_fiber_le_three hA ha r
  simp only [Finset.card_univ, Fintype.card_fin] at four
  omega

end Mod330
end

-- CrossGridCore
section
namespace Mod330

/-- If five points each meet every handle in a row or a column, and at most two
points occupy each cell, two handles in different cells force a common axis. -/
theorem cross_grid_axis_of_pair {α : Type*} {E O : Finset α} (row col : α → ℕ)
    (hmany : 4 < O.card)
    (hcap : ∀ i j, (O.filter fun y => row y = i ∧ col y = j).card ≤ 2)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, row x = row y ∨ col x = col y)
    {a b : α} (ha : a ∈ E) (hb : b ∈ E) (hdiff : row a ≠ row b ∨ col a ≠ col b) :
    ((∀ x ∈ E, row x = row a) ∧ ∀ y ∈ O, row y = row a) ∨
    ((∀ x ∈ E, col x = col a) ∧ ∀ y ∈ O, col y = col a) := by
  classical
  let cell (i j : ℕ) := O.filter fun y => row y = i ∧ col y = j
  have single (i j : ℕ) (hall : ∀ y ∈ O, row y = i ∧ col y = j) : False := by
    have sub : O ⊆ cell i j := fun y hy => Finset.mem_filter.mpr ⟨hy, hall y hy⟩
    exact (not_le_of_gt hmany) ((Finset.card_le_card sub).trans ((hcap i j).trans (by decide)))
  by_cases hr : row a = row b
  · have hc : col a ≠ col b := hdiff.resolve_left (by simpa using hr)
    have hrow (y) (hy : y ∈ O) : row y = row a := by
      have := hcross a ha y hy
      have := hcross b hb y hy
      grind
    refine Or.inl ⟨?_, hrow⟩
    intro x hx
    by_contra off
    apply single (row a) (col x)
    intro y hy
    have := hcross x hx y hy
    have := hrow y hy
    grind
  · by_cases hc : col a = col b
    · have hcol (y) (hy : y ∈ O) : col y = col a := by
        have := hcross a ha y hy
        have := hcross b hb y hy
        grind
      refine Or.inr ⟨?_, hcol⟩
      intro x hx
      by_contra off
      apply single (row x) (col a)
      intro y hy
      have := hcross x hx y hy
      have := hcol y hy
      grind
    · have sub : O ⊆ cell (row a) (col b) ∪ cell (row b) (col a) := by
        intro y hy
        simp only [cell, Finset.mem_union, Finset.mem_filter, hy, true_and]
        have := hcross a ha y hy
        have := hcross b hb y hy
        grind
      have hsum := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have hone : (cell (row a) (col b)).card ≤ 2 := hcap _ _
      have htwo : (cell (row b) (col a)).card ≤ 2 := hcap _ _
      omega


end Mod330
end

-- GridArithmetic
section
namespace Mod330

/-- Reading a difference modulo a divisor of 330 tests equality of the two coordinates. -/
theorem grid_sub_mod_iff (x y : V) {d : ℕ} [NeZero d] (hd : d ∣ 330) :
    (y-x).val % d = 0 ↔ x.val % d = y.val % d := by
  let f := ZMod.castHom hd (ZMod d)
  have v (a : V) : (f a).val = a.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  rw [← v, ← v, ← v, map_sub]
  rw [← ZMod.val_zero (n := d)]
  rw [(ZMod.val_injective d).eq_iff, (ZMod.val_injective d).eq_iff, sub_eq_zero, eq_comm]

private theorem odd_gcd_5_or_11 : ∀ k : Fin 330, k.val % 2 = 1 →
    5 ≤ k.val.gcd 330 → k.val % 5 = 0 ∨ k.val % 11 = 0 := by
  decide +kernel

/-- Opposite parity and a gcd of at least five force agreement in one grid coordinate. -/
theorem grid_cross_agree (x y : V) (hpar : x.val % 2 ≠ y.val % 2)
    (hmin : 5 ≤ (y-x).val.gcd 330) :
    x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
  have hodd : (y-x).val % 2 ≠ 0 := fun h => hpar ((grid_sub_mod_iff x y (by decide)).mp h)
  exact (odd_gcd_5_or_11 ⟨_, (y-x).val_lt⟩ (by change (y-x).val % 2 = 1; omega) hmin).imp
    (grid_sub_mod_iff x y (by decide)).mp (grid_sub_mod_iff x y (by decide)).mp

/-- One common grid cell fixes the residue modulo 55. -/
theorem grid_same_55 (x y : V) (h5 : x.val % 5 = y.val % 5)
    (h11 : x.val % 11 = y.val % 11) : x.val % 55 = y.val % 55 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 11)).mp ⟨h5, h11⟩

/-- Adding agreement of parity fixes the residue modulo 110. -/
theorem grid_same_110 (x y : V) (h2 : x.val % 2 = y.val % 2)
    (h5 : x.val % 5 = y.val % 5) (h11 : x.val % 11 = y.val % 11) :
    x.val % 110 = y.val % 110 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 55)).mp
    ⟨h2, grid_same_55 x y h5 h11⟩

end Mod330
end

-- Capacity
section
open Finset

namespace Mod330Capacity

private theorem recover_left {α : Type*} [DecidableEq α] {U V B C : Finset α}
    (hu : U ⊆ B) (hv : V ⊆ C) (hd : Disjoint B C) : (U ∪ V) ∩ B = U := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact (disjoint_left.mp hd hx (hv h)).elim
  · exact fun h => ⟨Or.inl h, hu h⟩

/-- Adding any subset of zero-weight elements preserves the fiber. -/
theorem zero_block_fiber {α G : Type*} [DecidableEq α] [AddCommMonoid G] [DecidableEq G]
    (B C : Finset α) (hd : Disjoint B C) (w : α → G) (hz : ∀ x ∈ B, w x = 0) (r : G) :
    2 ^ B.card * (C.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card ≤
      ((B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let F := C.powerset.filter (fun S => ∑ x ∈ S, w x = r)
  have h := card_le_card_of_injOn (s := B.powerset ×ˢ F)
    (t := (B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r))
    (fun uv : Finset α × Finset α => uv.1 ∪ uv.2) (by
      rintro ⟨U, V⟩ huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      have subU := mem_powerset.mp hu
      obtain ⟨hvC, hev⟩ := mem_filter.mp hv
      have subV := mem_powerset.mp hvC
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union subU subV), ?_⟩
      rw [sum_union (hd.mono subU subV), sum_eq_zero (fun x hx => hz x (subU hx)), zero_add]
      exact hev) (by
      rintro ⟨U, V⟩ huv ⟨U', V'⟩ hu'v' he
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨hu', hv'⟩ := mem_product.mp hu'v'
      have hU := mem_powerset.mp hu
      have hV := mem_powerset.mp (mem_filter.mp hv).1
      have hU' := mem_powerset.mp hu'
      have hV' := mem_powerset.mp (mem_filter.mp hv').1
      change U ∪ V = U' ∪ V' at he
      have he' : V ∪ U = V' ∪ U' := by simpa only [union_comm V U, union_comm V' U'] using he
      exact Prod.ext
        ((recover_left hU hV hd).symm.trans ((congrArg (· ∩ B) he).trans (recover_left hU' hV' hd)))
        ((recover_left hV hU hd.symm).symm.trans ((congrArg (· ∩ C) he').trans (recover_left hV' hU' hd.symm))))
  simpa only [card_product, card_powerset, F] using h

/-- If the remaining subsets outnumber the rounded-down capacities,
some projected sum exceeds its prescribed capacity. -/
theorem overflow_of_zero_block {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    [DecidableEq G] [Fintype G] (X B : Finset α) (hB : B ⊆ X)
    (w : α → G) (hz : ∀ x ∈ B, w x = 0) (cap : ℕ)
    (hsize : Fintype.card G * (cap / (2 ^ B.card)) < 2 ^ (X.card - B.card)) :
    ∃ r : G, cap < (X.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let C := X \ B
  have size : (univ : Finset G).card * (cap / 2 ^ B.card) < C.powerset.card := by
    simpa [C, card_sdiff_of_subset hB] using hsize
  obtain ⟨r, _, hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun S : Finset α => ∑ x ∈ S, w x) (fun _ _ => mem_univ _) size
  have hd : Disjoint B C := disjoint_sdiff_self_right
  have hfill : B ∪ C = X := union_sdiff_of_subset hB
  have hb := zero_block_fiber B C hd w hz r
  rw [hfill] at hb
  refine ⟨r, lt_of_lt_of_le ?_ hb⟩
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hr

/-- A partial coset block certifies the exact overflow in the registered 330-residue leaf.
Only the anchor and the indicated elements of the full nine-point set are needed. -/
theorem overflow_330 (A B : Finset (ZMod 330)) (a : ZMod 330) (d : ℕ)
    (hA : A.card = 9) (ha : a ∈ A) (hd : 0 < d) (hdiv : d ∣ 330)
    (hB : B ⊆ A.erase a) (hsame : ∀ x ∈ B, x.val % d = a.val % d)
    (hnum : d * ((330 / d) / 2 ^ B.card) < 2 ^ (8 - B.card)) :
    ∃ r < d, 330 / d < ((A.erase a).powerset.filter
      (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let π := ZMod.castHom hdiv (ZMod d)
  have project (z : ZMod 330) : (π z).val = z.val % d := by
    rw [show π z = (z.val : ZMod d) by rw [ZMod.castHom_apply, ZMod.cast_eq_val]]
    exact ZMod.val_natCast _ _
  have hz (x : ZMod 330) (hx : x ∈ B) : π (x - a) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact ZMod.val_injective d (by simpa only [project] using hsame x hx)
  obtain ⟨r, hr⟩ := overflow_of_zero_block (A.erase a) B hB (fun x => π (x - a))
    hz (330 / d) (by simpa only [ZMod.card, card_erase_of_mem ha, hA] using hnum)
  refine ⟨r.val, r.val_lt, hr.trans_le (card_le_card ?_)⟩
  intro S hS
  obtain ⟨hS, he⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨hS, ?_⟩
  rw [← project, map_sum, he]

/-- A residue-class count on any prefix rules out every nine-element extension
as soon as the numerical capacity test succeeds. -/
theorem prefix_overflow_330 (A U : Finset (ZMod 330)) (d b t : ℕ)
    (hA : A.card = 9) (hU : U ⊆ A) (hd : 0 < d) (hdiv : d ∣ 330)
    (hmany : t < (U.filter (fun x => x.val % d = b)).card)
    (hnum : d * ((330 / d) / 2 ^ t) < 2 ^ (8 - t)) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
      330 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card := by
  obtain ⟨V, hV, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hmany)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < V.card by omega)
  have sub : V ⊆ A := hV.trans ((filter_subset _ U).trans hU)
  have hclass : ∀ x ∈ V, x.val % d = b := fun x hx => (mem_filter.mp (hV hx)).2
  refine ⟨a, sub ha, d, hd, hdiv, ?_⟩
  exact overflow_330 A (V.erase a) a d hA (sub ha) hd hdiv (erase_subset_erase a sub)
    (fun x hx => (hclass x (mem_erase.mp hx).2).trans (hclass a ha).symm)
    (by simpa only [card_erase_of_mem ha, hcard, Nat.succ_sub_one] using hnum)


end Mod330Capacity
end

-- RowCount
section
namespace Mod330

private theorem filtered_row_card (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ))
    (hn : (rows.map fun z => (z.1 : V)).Nodup) (hb : ∀ z ∈ rows, z.1 < 330) :
    (rows.filter fun z => decide (P z.1)).length =
      ((rows.map fun z => (z.1 : V)).toFinset.filter fun x => P x.val).card := by
  rw [hn.card_eq_countP, List.countP_map, List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro z hz
  simp only [Function.comp_apply, ZMod.val_natCast_of_lt (hb z hz)]

theorem row_count_le (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ)) (A : Finset V)
    (hn : (rows.map fun z => (z.1 : V)).Nodup)
    (hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A) :
    (rows.filter fun z => decide (P z.1)).length ≤ (A.filter fun x => P x.val).card := by
  rw [filtered_row_card P rows hn (fun z hz => (hmem z hz).1)]
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact (hmem z hz).2

/-- A fresh point satisfying the predicate leaves one slot beyond every qualifying row. -/
theorem row_count_lt_of_fresh (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ))
    (A : Finset V) {b : V} (hn : (rows.map fun z => (z.1 : V)).Nodup)
    (hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A)
    (hb : b ∈ A) (hfresh : b ∉ (rows.map fun z => (z.1 : V)).toFinset) (hPb : P b.val) :
    (rows.filter fun z => decide (P z.1)).length < (A.filter fun x => P x.val).card := by
  have bound := row_count_le P rows (A.erase b) hn (by
    intro z hz
    refine ⟨(hmem z hz).1, Finset.mem_erase.mpr ⟨?_, (hmem z hz).2⟩⟩
    exact fun he => hfresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, he⟩)))
  have erased : ((A.erase b).filter fun x => P x.val) = (A.filter fun x => P x.val).erase b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [erased] at bound
  have mem : b ∈ A.filter (fun x => P x.val) := Finset.mem_filter.mpr ⟨hb, hPb⟩
  exact lt_of_le_of_lt bound (Finset.card_erase_lt_of_mem mem)

namespace Pruning

theorem row_count_eq (rows : List (ℕ × ℕ)) (d r : ℕ)
    (hn : (rows.map fun z => (z.1 : V)).Nodup) (hb : ∀ z ∈ rows, z.1 < 330) :
    (rows.filter fun z => z.1 % d == r).length =
      ((rows.map fun z => (z.1 : V)).toFinset.filter fun x => x.val % d = r).card := by
  rw [← filtered_row_card (fun n => n % d = r) rows hn hb]
  apply congrArg List.length
  apply List.filter_congr
  intro z _
  by_cases h : z.1 % d = r <;> simp [h]

end Pruning
end Mod330
end

-- Pruning
section
namespace Mod330.Pruning

def residueCount (rows : List (ℕ × ℕ)) (d r : ℕ) : ℕ :=
  (rows.filter fun z => decide (z.1 % d = r)).length

def limits : List (ℕ × ℕ) := [(110,1), (30,2), (55,2), (15,3), (22,3), (11,4)]

/-- Test the parity normalization and the six residue bounds before adding a row. -/
def eligible (g : ℕ) (rows : List (ℕ × ℕ)) (b : ℕ) : Bool :=
  (if b % 2 = 0 then decide (residueCount rows 2 0 < 4)
   else decide (g ≤ b.gcd 330)) &&
  limits.all (fun p => decide (residueCount rows p.1 (b % p.1) < p.2))

private theorem valid_limits (p : ℕ × ℕ) (hp : p ∈ limits) :
    0 < p.1 ∧ p.1 ∣ 330 ∧ p.1 * ((330 / p.1) / 2 ^ p.2) < 2 ^ (8 - p.2) := by
  simp only [limits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The six residue classes each admit at most the indicated number of points. -/
theorem bad_residue_bound {A : Finset V} (hA : Bad A) (p : ℕ × ℕ)
    (hp : p ∈ limits) (r : ℕ) : (A.filter fun x => x.val % p.1 = r).card ≤ p.2 := by
  by_contra! hcount
  obtain ⟨hd, hdiv, hnum⟩ := valid_limits p hp
  have h := Mod330Capacity.prefix_overflow_330 A A p.1 r p.2 hA.1
    (fun _ hx => hx) hd hdiv hcount hnum
  exact hA.2.2.2.2 (violation_collision h)

/-- Every fresh member of a normalized bad set passes the Boolean pruning tests. -/
theorem eligible_of_bad {A : Finset V} {b : V} {g : ℕ} {rows : List (ℕ × ℕ)}
    (hA : Bad A) (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330)
    (hnodup : (rows.map (fun z => (z.1 : V))).Nodup)
    (hbound : ∀ z ∈ rows, z.1 < 330)
    (hrows : (rows.map (fun z => (z.1 : V))).toFinset ⊆ A)
    (hb : b ∈ A) (hfresh : b ∉ (rows.map (fun z => (z.1 : V))).toFinset) :
    eligible g rows b.val = true := by
  have hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A := by
    intro z hz
    exact ⟨hbound z hz, hrows (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))⟩
  unfold eligible
  apply Bool.and_eq_true_iff.mpr
  constructor
  · split
    next he =>
      apply decide_eq_true
      exact lt_of_lt_of_le
        (row_count_lt_of_fresh (P := fun n => n % 2 = 0) (rows := rows)
          (A := A) (b := b) hnodup hmem hb hfresh he) heven
    next ho =>
      exact decide_eq_true (hmin b hb (by omega))
  · apply List.all_eq_true.mpr
    intro p hp
    apply decide_eq_true
    exact lt_of_lt_of_le
      (row_count_lt_of_fresh (P := fun n => n % p.1 = b.val % p.1) (rows := rows)
        (A := A) (b := b) hnodup hmem hb hfresh rfl)
      (bad_residue_bound hA p hp _)


end Mod330.Pruning
end

-- GridCapacity
section
namespace Mod330

/-- The projected subset-sum capacity allows at most two points per class mod 55. -/
theorem grid_mod55_le_two {B : Finset V} (hB : Bad B) (r : ℕ) :
    (B.filter fun x => x.val % 55 = r).card ≤ 2 :=
  Pruning.bad_residue_bound hB (55, 2) (by decide) r

/-- At modulus 110, the same capacity allows just one point in each class. -/
theorem grid_mod110_le_one {B : Finset V} (hB : Bad B) (r : ℕ) :
    (B.filter fun x => x.val % 110 = r).card ≤ 1 :=
  Pruning.bad_residue_bound hB (110, 1) (by decide) r

theorem grid_same_mod110_eq {B : Finset V} (hB : Bad B) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (h : x.val % 110 = y.val % 110) : x = y :=
  Finset.card_le_one.mp (grid_mod110_le_one hB (y.val % 110)) x
    (Finset.mem_filter.mpr ⟨hx, h⟩) y (Finset.mem_filter.mpr ⟨hy, rfl⟩)

/-- Coordinates modulo 5 and 11 determine a single class modulo 55, so every
grid cell inherits the capacity bound even after restricting to a subset. -/
theorem grid_cell_le_two {B O : Finset V} (hB : Bad B) (hO : O ⊆ B) (r c : ℕ) :
    (O.filter fun x => x.val % 5 = r ∧ x.val % 11 = c).card ≤ 2 := by
  let cell := O.filter fun x => x.val % 5 = r ∧ x.val % 11 = c
  change cell.card ≤ 2
  obtain he | ⟨a, ha⟩ := cell.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨_, ha5, ha11⟩ := Finset.mem_filter.mp ha
  apply le_trans (Finset.card_le_card ?_) (grid_mod55_le_two hB (a.val % 55))
  intro x hx
  obtain ⟨hxO, hx5, hx11⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hO hxO, ?_⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (m := 5) (n := 11) (by decide)).mp
    ⟨hx5.trans ha5.symm, hx11.trans ha11.symm⟩


end Mod330
end

-- GridClosure
section
namespace Mod330

/-- A generating set containing zero cannot occupy only one residue class
modulo a nontrivial divisor of 330. -/
theorem not_all_same_mod_of_generation {B : Finset V} {d c : ℕ}
    (hd : 1 < d) (hdvd : d ∣ 330) (h0 : 0 ∈ B)
    (htop : AddSubgroup.closure (B : Set V) = ⊤) :
    ¬ (∀ x ∈ B, x.val % d = c) := by
  intro hB
  have hc : 0 = c := by simpa using hB 0 h0
  let φ := ZMod.castHom hdvd (ZMod d)
  have hker : AddSubgroup.closure (B : Set V) ≤ φ.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom hdvd (ZMod d) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr ((hB x hx).trans hc.symm)
  rw [htop] at hker
  have h1 := hker (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change φ 1 = 0 at h1
  rw [map_one] at h1
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hd, ZMod.val_zero] at hv
  omega

end Mod330
end

-- Generation
section
namespace Mod330

/-- Translating a generating set containing zero preserves generation after
scaling by a unit. Subtracting the image of zero recovers every scaled generator. -/
theorem affine_generation (A : Finset V) (u : Vˣ) (t : V)
    (hzero : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set V) = ⊤) :
    AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V) = ⊤ := by
  let K := AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V)
  let scale : V →+ V := {
    toFun := fun x => (u : V) * x
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ x y }
  have image_mem (x : V) (hx : x ∈ A) : (u : V) * (x-t) ∈ K :=
    AddSubgroup.subset_closure (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have cover : AddSubgroup.closure (A : Set V) ≤ K.comap scale := by
    apply (AddSubgroup.closure_le (K.comap scale)).mpr
    intro x hx
    change (u : V) * x ∈ K
    have h := K.sub_mem (image_mem x hx) (image_mem 0 hzero)
    convert h using 1
    ring
  rw [hgen] at cover
  apply top_unique
  intro y _
  have h := cover (show ((u⁻¹ : Vˣ) : V) * y ∈ (⊤ : AddSubgroup V) from trivial)
  change (u : V) * (((u⁻¹ : Vˣ) : V) * y) ∈ K at h
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using h

end Mod330
end

-- Minority
section
namespace Mod330

private def parityMap : V →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 330) (ZMod 2)

private theorem val_parityMap (x : V) : (parityMap x).val = x.val % 2 := by
  rw [parityMap, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]

/-- Multiplying by a unit preserves the two parity classes after recentering. -/
theorem unit_center_even_iff (u : Vˣ) (x t : V) :
    ((u : V) * (x-t)).val % 2 = 0 ↔ x.val % 2 = t.val % 2 := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hu : parityMap (u : V) = 1 :=
    (h01 _).resolve_left (u.isUnit.map parityMap).ne_zero
  rw [← val_parityMap, ← val_parityMap, ← val_parityMap, map_mul, map_sub, hu, one_mul]
  change (parityMap x - parityMap t).val = (0 : ZMod 2).val ↔ _
  rw [(ZMod.val_injective 2).eq_iff, (ZMod.val_injective 2).eq_iff, sub_eq_zero]

/-- A generating nine-set containing zero meets both parity classes, and a pivot can
be chosen from a class of at most four elements. -/
theorem exists_minority_pivot {A : Finset V} (hA : Bad A) :
    ∃ t ∈ A, ∃ s ∈ A, t.val % 2 ≠ s.val % 2 ∧
      (A.filter fun x => x.val % 2 = t.val % 2).card ≤ 4 := by
  obtain ⟨hcard, hz, hgen, _, _⟩ := hA
  obtain ⟨b, hb, hodd⟩ : ∃ b ∈ A, b.val % 2 ≠ 0 := by
    by_contra! hall
    have hsub : AddSubgroup.closure (A : Set V) ≤ parityMap.toAddMonoidHom.ker := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      change parityMap x = 0
      apply ZMod.val_injective 2
      rw [val_parityMap, hall x hx]
      rfl
    rw [hgen] at hsub
    have hone := hsub (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
    change parityMap 1 = 0 at hone
    simp at hone
  have hzero : (0 : V).val % 2 = 0 := by decide
  by_cases hsmall : (A.filter fun x => x.val % 2 = 0).card ≤ 4
  · exact ⟨0, hz, b, hb, by omega, by simpa only [hzero] using hsmall⟩
  · have hsplit := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    have heq : (A.filter fun x => x.val % 2 = b.val % 2) =
        A.filter fun x => ¬ x.val % 2 = 0 := by
      ext x
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro _
      omega
    exact ⟨b, hb, 0, hz, by omega, by rw [heq]; omega⟩


end Mod330
end

-- NormalizeUnit
section
namespace Mod330

private lemma gcd_mod_value (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

/-- The gcd stratum of a residue is invariant under every unit. -/
theorem gcd_val_unit_mul {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (z : ZMod n) :
    ((u : ZMod n) * z).val.gcd n = z.val.gcd n := by
  rw [ZMod.val_mul, gcd_mod_value]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

/-- Mathlib's unit-times-divisor decomposition has a unique divisor: the gcd. -/
theorem exists_unit_mul_gcd {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) * z = (z.val.gcd n : ZMod n) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd n = d := by
    rw [hz, gcd_val_unit_mul, ZMod.val_natCast, gcd_mod_value, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

theorem exists_unit_mul_gcd330 (z : ZMod 330) :
    ∃ u : (ZMod 330)ˣ, (u : ZMod 330) * z = (z.val.gcd 330 : ZMod 330) :=
  exists_unit_mul_gcd z

theorem odd_nonunit_gcd330 {z : ZMod 330} (hodd : Odd z.val) (hunit : ¬ IsUnit z) :
    z.val.gcd 330 ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ) := by
  have hd := Nat.gcd_dvd_right z.val 330
  have ho := Odd.of_dvd_nat hodd (Nat.gcd_dvd_left z.val 330)
  have hn : z.val.gcd 330 ≠ 1 := by
    intro h
    apply hunit
    simpa using (ZMod.isUnit_iff_coprime z.val 330).2 h
  have cases' : ∀ k : Fin 331, k.val ∣ 330 → k.val % 2 = 1 → k.val ≠ 1 →
      k.val ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ) := by decide +kernel
  exact cases' ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (Nat.odd_iff.mp ho) hn

end Mod330
end

-- Affine
section
namespace Mod330

def affineEquiv (u : Vˣ) (t : V) : V ≃ V where
  toFun x := (u : V) * (x - t)
  invFun y := (↑u⁻¹ : V) * y + t
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

private theorem collision_map_of_difference (e : V ≃ V) (m : V)
    (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset V} (h : Collision A) :
    Collision (A.map e.toEmbedding) := by
  obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
  have center (X : Finset V) :
      centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
    simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
  refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
    T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · rw [center, center, hs]

theorem affine_collision_iff (u : Vˣ) (t : V) (A : Finset V) :
    Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
  let e := affineEquiv u t
  constructor
  · intro h
    have he (x a : V) : e.symm x - e.symm a = (↑u⁻¹ : V) * (x-a) := by
      change _ * x + t - (_ * a + t) = _; ring
    have back := collision_map_of_difference e.symm _ he h
    have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
      ext x
      simp
    rwa [restore] at back
  · apply collision_map_of_difference e (u : V)
    intro x a
    change _ * (x-t) - _ * (a-t) = _; ring

theorem bad_affine {A : Finset V} (hA : Bad A) (u : Vˣ) {t : V} (ht : t ∈ A) :
    Bad (A.map (affineEquiv u t).toEmbedding) := by
  obtain ⟨hcard, hzero, hgen, hnon, hdis⟩ := hA
  let e := affineEquiv u t
  refine ⟨by rwa [Finset.card_map], ?_, ?_, ?_, fun h => hdis ((affine_collision_iff u t A).mp h)⟩
  · exact Finset.mem_map.mpr ⟨t, ht, by simp [affineEquiv]⟩
  · have same : A.map (affineEquiv u t).toEmbedding =
        A.image (fun x : V => (u : V) * (x-t)) := by
      ext z
      rw [Finset.mem_map, Finset.mem_image]
      constructor <;> rintro ⟨x, hx, eq⟩ <;> exact ⟨x, hx, eq⟩
    rw [same]
    exact affine_generation A u t hzero hgen
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    change IsUnit ((u : V) * (y-t) - u * (x-t)) at hab
    rw [show (u : V) * (y-t) - u * (x-t) = u*(y-x) by ring] at hab
    exact hnon x hx y hy (isUnit_of_mul_isUnit_right hab)

theorem exists_normalized_bad {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B := by
  obtain ⟨t, ht, s, hs, hpar, hmin⟩ := exists_minority_pivot hA
  have hodd : Odd (s-t).val := by
    have hn : (s-t).val % 2 ≠ 0 := by
      intro h
      exact hpar ((unit_center_even_iff 1 s t).mp (by simpa using h)).symm
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  let e := affineEquiv u t
  refine ⟨A.map e.toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), ?_⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert hmin using 1
    congr 1
    ext x
    simp [e, affineEquiv, unit_center_even_iff]
  · exact Finset.mem_map.mpr ⟨s, hs, hu⟩

end Mod330
end

-- AffineMin
section
namespace Mod330

/-- The odd anchor may be chosen with the least gcd among all odd residues
in the translated, scaled set. -/
theorem exists_normalized_bad_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B ∧
        ∀ x ∈ B, x.val % 2 = 1 → g ≤ x.val.gcd 330 := by
  obtain ⟨t, ht, s₀, hs₀, hop, hcount⟩ := exists_minority_pivot hA
  let other := A.filter fun y => y.val % 2 ≠ t.val % 2
  have hother : other.Nonempty :=
    ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, Ne.symm hop⟩⟩
  obtain ⟨s, hso, hleast⟩ :=
    Finset.exists_min_image other (fun y : V => (y-t).val.gcd 330) hother
  obtain ⟨hs, hpar⟩ := Finset.mem_filter.mp hso
  have hodd : Odd (s-t).val := by
    have hn : (s-t).val % 2 ≠ 0 := fun h =>
      hpar ((unit_center_even_iff 1 s t).mp (by simpa using h))
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  let e := affineEquiv u t
  refine ⟨A.map e.toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), Finset.mem_map.mpr ⟨s, hs, hu⟩, ?_⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert hcount using 1
    congr 1
    ext x
    simp [e, affineEquiv, unit_center_even_iff]
  · intro x hx hoddx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change ((u : V) * (y-t)).val % 2 = 1 at hoddx
    have hyo : y ∈ other := Finset.mem_filter.mpr ⟨hy, fun hp => by
      have hev := (unit_center_even_iff u y t).mpr hp
      omega⟩
    change (s-t).val.gcd 330 ≤ ((u : V) * (y-t)).val.gcd 330
    rw [gcd_val_unit_mul]
    exact hleast y hyo

end Mod330
end

-- GlobalPivot
section
namespace Mod330

/-- A lower bound for the gcd of every difference from an even to an odd point. -/
def CrossGcdMin (A : Finset V) (g : ℕ) : Prop :=
  ∀ x ∈ A, x.val % 2 = 0 → ∀ y ∈ A, y.val % 2 = 1 → g ≤ (y-x).val.gcd 330

theorem CrossGcdMin.at_zero {A : Finset V} {g : ℕ} (h : CrossGcdMin A g) (h0 : 0 ∈ A)
    {y : V} (hy : y ∈ A) (ho : y.val % 2 = 1) : g ≤ y.val.gcd 330 := by
  simpa using h 0 h0 (by decide) y hy ho

private theorem affine_same_parity_count (A : Finset V) (u : Vˣ) (t : V) :
    ((A.map (affineEquiv u t).toEmbedding).filter fun x => x.val % 2 = 0).card =
      (A.filter fun x => x.val % 2 = t.val % 2).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
  exact and_congr_right fun _ => unit_center_even_iff u x t

private theorem affine_cross_from_pivot {A : Finset V} {g : ℕ} (u : Vˣ) (t : V)
    (least : ∀ x ∈ A, x.val % 2 = t.val % 2 →
      ∀ y ∈ A, y.val % 2 ≠ t.val % 2 → g ≤ (y-x).val.gcd 330) :
    CrossGcdMin (A.map (affineEquiv u t).toEmbedding) g := by
  intro a ha hea b hb hob
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  change ((u : V) * (x-t)).val % 2 = 0 at hea
  change ((u : V) * (y-t)).val % 2 = 1 at hob
  have hxp := (unit_center_even_iff u x t).mp hea
  have hyp : y.val % 2 ≠ t.val % 2 := fun h => by
    have := (unit_center_even_iff u y t).mpr h
    omega
  change g ≤ ((u : V) * (y-t) - u * (x-t)).val.gcd 330
  rw [show (u : V) * (y-t) - u * (x-t) = u * (y-x) by ring, gcd_val_unit_mul]
  exact least x hx hxp y hy hyp

/-- Centering at any even residue and scaling by any unit preserve the bound. -/
theorem crossGcdMin_recenter {B : Finset V} {g : ℕ} (h : CrossGcdMin B g)
    (u : Vˣ) {t : V} (ht : t.val % 2 = 0) :
    CrossGcdMin (B.map (affineEquiv u t).toEmbedding) g := by
  apply affine_cross_from_pivot
  intro x hx he y hy ho
  rw [ht] at he ho
  exact h x hx he y hy (by omega)

/-- Any even pivot whose selected opposite point maps to the same anchor gives
another normalized candidate with the original all-pairs bound. -/
theorem normalized_recenter_even {B : Finset V} {g : ℕ} {s t : V} {u : Vˣ}
    (hB : Bad B) (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (ht : t ∈ B) (htEven : t.val % 2 = 0)
    (hs : s ∈ B) (hu : (u : V) * (s-t) = (g : V)) :
    let B' := B.map (affineEquiv u t).toEmbedding
    Bad B' ∧ (B'.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (g : V) ∈ B' ∧
      CrossGcdMin B' g := by
  dsimp only
  refine ⟨bad_affine hB u ht, ?_, Finset.mem_map.mpr ⟨s, hs, hu⟩,
    crossGcdMin_recenter hmin u htEven⟩
  rwa [affine_same_parity_count, htEven]

/-- A single choice of normalization puts a globally least opposite-parity
difference at `g`, counting every pivot in the smaller parity class. -/
theorem exists_normalized_bad_global_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B ∧
        CrossGcdMin B g := by
  obtain ⟨p, hp, q, hq, hop, hsmall⟩ := exists_minority_pivot hA
  let small := A.filter fun x => x.val % 2 = p.val % 2
  let other := A.filter fun y => y.val % 2 ≠ p.val % 2
  let pairs := small ×ˢ other
  have hne : pairs.Nonempty := ⟨(p,q), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hp, rfl⟩, Finset.mem_filter.mpr ⟨hq, hop.symm⟩⟩⟩
  obtain ⟨⟨t,s⟩, hpair, hleast⟩ :=
    Finset.exists_min_image pairs (fun z : V × V => (z.2-z.1).val.gcd 330) hne
  obtain ⟨htSmall, hsOther⟩ := Finset.mem_product.mp hpair
  obtain ⟨ht, htp⟩ := Finset.mem_filter.mp htSmall
  obtain ⟨hs, hsp⟩ := Finset.mem_filter.mp hsOther
  have hodd : Odd (s-t).val := by
    have hneven : (s-t).val % 2 ≠ 0 := fun he => by
      have hst := (unit_center_even_iff 1 s t).mp (by simpa using he)
      exact hsp (hst.trans htp)
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  refine ⟨A.map (affineEquiv u t).toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), Finset.mem_map.mpr ⟨s, hs, hu⟩, ?_⟩
  · rwa [affine_same_parity_count, htp]
  · apply affine_cross_from_pivot
    intro x hx hxp y hy hyp
    apply hleast (x,y)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxp.trans htp⟩,
      Finset.mem_filter.mpr ⟨hy, fun h => hyp (h.trans htp.symm)⟩⟩

end Mod330
end

-- CrossGrid
section
namespace Mod330

private theorem parity_split (B : Finset V) :
    (B.filter fun x => x.val % 2 = 0).card + (B.filter fun x => x.val % 2 = 1).card = B.card := by
  have eq : (B.filter fun x => ¬ x.val % 2 = 0) = B.filter fun x => x.val % 2 = 1 := by
    ext x
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  simpa only [← eq] using B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)

/-- With opposite-parity gcds at least five, zero is the only possible even
residue. Two even residues would force a constant coordinate modulo 5 or 11
for the whole set, contrary to generation. -/
theorem cross_grid_even_singleton {B : Finset V} {g : ℕ} (hB : Bad B)
    (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
    B.filter (fun x => x.val % 2 = 0) = {0} := by
  classical
  let E := B.filter fun x => x.val % 2 = 0
  let O := B.filter fun x => x.val % 2 = 1
  have e0 : (0 : V) ∈ E := Finset.mem_filter.mpr ⟨hB.2.1, by decide⟩
  have hmany : 4 < O.card := by
    have := parity_split B
    have := hB.1
    dsimp [O]
    omega
  have hcross (x) (hx : x ∈ E) (y) (hy : y ∈ O) :
      x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, ho⟩ := Finset.mem_filter.mp hy
    exact grid_cross_agree x y (by omega) (hg.trans (hmin x hx he y hy ho))
  have parts (x : V) (hx : x ∈ B) : x ∈ E ∨ x ∈ O := by
    by_cases he : x.val % 2 = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, he⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  change E = {0}
  ext b
  rw [Finset.mem_singleton]
  constructor
  · intro hb
    by_contra hn
    obtain ⟨hbB, hbe⟩ := Finset.mem_filter.mp hb
    have diff : (0 : V).val % 5 ≠ b.val % 5 ∨ (0 : V).val % 11 ≠ b.val % 11 := by
      by_contra! heq
      apply hn
      exact grid_same_mod110_eq hB hbB hB.2.1 (grid_same_110 b 0 (by simpa using hbe)
        heq.1.symm heq.2.symm)
    obtain row | column := cross_grid_axis_of_pair (fun x : V => x.val % 5)
      (fun x : V => x.val % 11) hmany
      (grid_cell_le_two hB (Finset.filter_subset _ B)) hcross e0 hb diff
    · apply not_all_same_mod_of_generation (B := B) (d := 5) (c := (0 : V).val % 5)
        (by decide) (by decide) hB.2.1 hB.2.2.1
      intro x hx
      exact (parts x hx).elim (row.1 x) (row.2 x)
    · apply not_all_same_mod_of_generation (B := B) (d := 11) (c := (0 : V).val % 11)
        (by decide) (by decide) hB.2.1 hB.2.2.1
      intro x hx
      exact (parts x hx).elim (column.1 x) (column.2 x)
  · rintro rfl
    exact e0

theorem cross_grid_eight_odds {B : Finset V} {g : ℕ} (hB : Bad B)
    (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
    (B.filter fun x => x.val % 2 = 1).card = 8 := by
  have hsplit := parity_split B
  rw [cross_grid_even_singleton hB hEven hmin hg, Finset.card_singleton, hB.1] at hsplit
  omega


end Mod330
end

-- AxisEndpoint
section
namespace Mod330

open AxisProfiles

private theorem covered_axis_values : ∀ z : R,
    z.val % 2 = 1 → (z.val % 5 = 0 ∨ z.val % 11 = 0) →
      z ∈ (entries.map Prod.snd).toFinset := by decide +kernel

/-- The true normalized candidate projects to a nine-point profile containing
both anchors, with all eight nonzero points on the two admissible axes. -/
theorem projected_axis_profile {B : Finset V} (hB : Bad B)
    (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (h5 : (5 : V) ∈ B) (hmin : CrossGcdMin B 5) :
    let P := B.image axisProj
    P ⊆ (entries.map Prod.snd).toFinset ∧ (0 : R) ∈ P ∧ (5 : R) ∈ P ∧ P.card = 9 := by
  dsimp only
  have he := cross_grid_even_singleton hB heven hmin (by decide)
  refine ⟨?_, Finset.mem_image.mpr ⟨0, hB.2.1, map_zero _⟩,
    Finset.mem_image.mpr ⟨5, h5, by
      apply ZMod.val_injective 110
      exact (axisProj_val (5 : V)).trans (by decide)⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    by_cases hxe : x.val % 2 = 0
    · have hz : x ∈ B.filter fun y => y.val % 2 = 0 := Finset.mem_filter.mpr ⟨hx, hxe⟩
      rw [he, Finset.mem_singleton] at hz
      rw [hz, map_zero]
      decide
    · have hxodd : x.val % 2 = 1 := by omega
      have hcoord := grid_cross_agree 0 x (by change 0 % 2 ≠ x.val % 2; omega)
        (hmin 0 hB.2.1 (by decide) x hx hxodd)
      apply covered_axis_values
      · rwa [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 110)]
      · rw [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 110),
          Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 110)]
        rcases hcoord with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  · rw [Finset.card_image_of_injOn]
    · exact hB.1
    · intro x hx y hy eq
      apply grid_same_mod110_eq hB hx hy
      simpa only [axisProj_val] using congrArg ZMod.val eq

private theorem axis_witness_impossible {B : Finset V} (hB : Bad B) (w : Witness)
    (hw : w.Valid) (hsub : decode w.support ⊆ B.image axisProj) : False := by
  obtain ⟨ha, hfour, hparts⟩ := hw
  have hcap := axis_fiber_le_three hB (hsub ha) w.residue
  have hle : w.parts.card ≤ (((B.image axisProj).erase w.center).powerset.filter
      fun S => axisCentered w.center S = w.residue).card := by
    apply Finset.card_le_card
    intro S hS
    obtain ⟨hs, hr⟩ := hparts S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hs.trans (Finset.erase_subset_erase w.center hsub)), hr⟩
  omega

/-- The normalized least opposite-parity gcd cannot be five. -/
theorem exclude_global_five {B : Finset V} (hB : Bad B)
    (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (h5 : (5 : V) ∈ B) (hmin : CrossGcdMin B 5) : False := by
  obtain ⟨hsub, hzero, hf, hc⟩ := projected_axis_profile hB heven h5 hmin
  obtain ⟨l, hl, hprofile⟩ := exists_profile hsub hzero hf hc
  obtain ⟨w, hw, hmask⟩ := exists_witness hl
  exact axis_witness_impossible hB w hw ((decode_mono hmask).trans hprofile)

end Mod330
end

-- LargeRootArithmetic
section
namespace Mod330

private theorem odd_gcd_cases : ∀ k : Fin 330, k.val % 2 = 1 →
    (33 ≤ k.val.gcd 330 → k.val % 11 = 0) ∧
    (11 ≤ k.val.gcd 330 → k.val % 11 = 0 ∨ k.val % 15 = 0) := by
  decide +kernel

theorem odd_large_val_eleven {x : V} (ho : x.val % 2 = 1) (h : 33 ≤ x.val.gcd 330) :
    x.val % 11 = 0 :=
  (odd_gcd_cases ⟨x.val, x.val_lt⟩ ho).1 h

theorem odd_mid_val_classes {x : V} (ho : x.val % 2 = 1) (h : 11 ≤ x.val.gcd 330) :
    x.val % 11 = 0 ∨ x.val % 15 = 0 :=
  (odd_gcd_cases ⟨x.val, x.val_lt⟩ ho).2 h

end Mod330
end

-- MidRoots
section
namespace Mod330

/-- Odd representatives in the zero class modulo `d`. -/
def midOddMultiples (A : Finset V) (d : ℕ) : Finset V :=
  A.filter fun x => x.val % 2 = 1 ∧ x.val % d = 0

/-- Exact counts and occupied zero classes in a normalized middle-root candidate. -/
structure MidRootConstraints (A : Finset V) : Prop where
  odd_card : (A.filter fun x => x.val % 2 = 1).card = 5
  even_card : (A.filter fun x => x.val % 2 = 0).card = 4
  odd_eleven_card : (midOddMultiples A 11).card = 3
  odd_fifteen_card : (midOddMultiples A 15).card = 2
  odd_disjoint : Disjoint (midOddMultiples A 11) (midOddMultiples A 15)
  eleven_class : (A.filter fun x => x.val % 11 = 0) = insert 0 (midOddMultiples A 11)
  fifteen_class : (A.filter fun x => x.val % 15 = 0) = insert 0 (midOddMultiples A 15)
  even_in_classes :
    (A.filter fun x => x.val % 2 = 0 ∧ (x.val % 11 = 0 ∨ x.val % 15 = 0)) = {0}

private theorem insert_zero_subset_class {A : Finset V} (h0 : 0 ∈ A) (d : ℕ) :
    insert 0 (midOddMultiples A d) ⊆ A.filter fun x => x.val % d = 0 := by
  refine Finset.insert_subset (by simp [h0]) ?_
  intro x hx
  obtain ⟨hxA, _, hxd⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxA, hxd⟩

private theorem card_insert_zero_odd (A : Finset V) (d : ℕ) :
    (insert 0 (midOddMultiples A d)).card = (midOddMultiples A d).card + 1 :=
  Finset.card_insert_of_notMem (by simp [midOddMultiples])

private theorem even_in_saturated_class {A : Finset V} {d : ℕ} {x : V}
    (hclass : (A.filter fun z => z.val % d = 0) = insert 0 (midOddMultiples A d))
    (hx : x ∈ A) (he : x.val % 2 = 0) (hd : x.val % d = 0) : x = 0 := by
  have hmem : x ∈ A.filter fun z => z.val % d = 0 := Finset.mem_filter.mpr ⟨hx, hd⟩
  rw [hclass, Finset.mem_insert] at hmem
  rcases hmem with hz | ho
  · exact hz
  · have := (Finset.mem_filter.mp ho).2.1
    omega

/-- Zero uses one place in each class. The other five available places must
cover all five or more odd representatives, forcing equality in both bounds. -/
theorem mid_root_constraints {A : Finset V} (hA : A.card = 9) (h0 : 0 ∈ A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hc : ∀ x ∈ A, x.val % 2 = 1 → x.val % 11 = 0 ∨ x.val % 15 = 0)
    (h11 : (A.filter fun x => x.val % 11 = 0).card ≤ 4)
    (h15 : (A.filter fun x => x.val % 15 = 0).card ≤ 3) : MidRootConstraints A := by
  let odds := A.filter fun x => x.val % 2 = 1
  have hpar (x : V) : (¬ x.val % 2 = 0) ↔ x.val % 2 = 1 := by omega
  have hsum : (A.filter fun x => x.val % 2 = 0).card + odds.card = 9 := by
    simpa only [odds, hpar, hA] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun x => x.val % 2 = 0))
  have hu : midOddMultiples A 11 ∪ midOddMultiples A 15 = odds := by
    ext x
    simp only [midOddMultiples, odds, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, ho, _⟩ | ⟨hx, ho, _⟩) <;> exact ⟨hx, ho⟩
    · rintro ⟨hx, ho⟩
      rcases hc x hx ho with h | h
      · exact Or.inl ⟨hx, ho, h⟩
      · exact Or.inr ⟨hx, ho, h⟩
  have hcount := Finset.card_union_add_card_inter (midOddMultiples A 11) (midOddMultiples A 15)
  rw [hu] at hcount
  have b11 := Finset.card_le_card (insert_zero_subset_class h0 11)
  have b15 := Finset.card_le_card (insert_zero_subset_class h0 15)
  rw [card_insert_zero_odd] at b11 b15
  have n11 : (midOddMultiples A 11).card = 3 := by omega
  have n15 : (midOddMultiples A 15).card = 2 := by omega
  have sat11 := (Finset.eq_of_subset_of_card_le (insert_zero_subset_class h0 11)
    (by rw [card_insert_zero_odd, n11]; exact h11)).symm
  have sat15 := (Finset.eq_of_subset_of_card_le (insert_zero_subset_class h0 15)
    (by rw [card_insert_zero_odd, n15]; exact h15)).symm
  refine ⟨(show odds.card = 5 by omega), by omega, n11, n15, ?_, sat11, sat15, ?_⟩
  · apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, heven, hd | hd⟩
      · exact even_in_saturated_class sat11 hx heven hd
      · exact even_in_saturated_class sat15 hx heven hd
    · rintro rfl
      simp [h0]


end Mod330
end

-- LargeRoots
section
namespace Mod330

/-- A normalized counterexample has an odd anchor of gcd strictly smaller than 33. -/
theorem normalized_gcd_lt_33 {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) : g < 33 := by
  by_contra! hg
  have hsub : (A.filter fun x => ¬ x.val % 2 = 0) ⊆ A.filter (fun x => x.val % 11 = 0) := by
    intro x hx
    obtain ⟨hx, hodd⟩ := Finset.mem_filter.mp hx
    have ho : x.val % 2 = 1 := by omega
    exact Finset.mem_filter.mpr ⟨hx, odd_large_val_eleven ho (hg.trans (hmin x hx ho))⟩
  have hcard := Finset.card_le_card hsub
  have hcap : (A.filter fun x => x.val % 11 = 0).card ≤ 4 :=
    Pruning.bad_residue_bound hA (11,4) (by decide) 0
  have hsplit := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
  have hsize := hA.1
  omega

/-- At middle roots all five available odd residue-class slots are occupied. -/
theorem normalized_mid_root {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) (hg : 11 ≤ g) :
    MidRootConstraints A := by
  apply mid_root_constraints hA.1 hA.2.1 heven
  · intro x hx ho
    exact odd_mid_val_classes ho (hg.trans (hmin x hx ho))
  · exact Pruning.bad_residue_bound hA (11,4) (by decide) 0
  · exact Pruning.bad_residue_bound hA (15,3) (by decide) 0

end Mod330
end

-- ExcludeMid
section
namespace Mod330

private theorem difference_mod_zero {d : ℕ} [NeZero d] (hd : d ∣ 330) (x t : V) :
    (x - t).val % d = 0 ↔ x.val % d = t.val % d := by
  let f : V →+* ZMod d := ZMod.castHom hd _
  have value (y : V) : (f y).val = y.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  calc
    (x - t).val % d = 0 ↔ (f x - f t).val = (0 : ZMod d).val := by
      rw [← map_sub, value, ZMod.val_zero]
    _ ↔ f x = f t := (ZMod.val_injective d).eq_iff.trans sub_eq_zero
    _ ↔ x.val % d = t.val % d := by rw [← (ZMod.val_injective d).eq_iff, value, value]

/-- A common lower gcd bound for every even-to-odd pair must be below eleven.
Choose a nonzero even residue. It lies outside the zero class modulo eleven,
so all three odd multiples of eleven share its class modulo fifteen. This would
put four points in a class with capacity three. -/
theorem global_cross_gcd_lt_eleven {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hcross : ∀ t ∈ A, t.val % 2 = 0 → ∀ x ∈ A, x.val % 2 = 1 → g ≤ (x-t).val.gcd 330) :
    g < 11 := by
  by_contra! hg
  have hmin (x : V) (hx : x ∈ A) (ho : x.val % 2 = 1) : g ≤ x.val.gcd 330 := by
    simpa using hcross 0 hA.2.1 (by decide) x hx ho
  have mid := normalized_mid_root hA heven hmin hg
  obtain ⟨t, ht, he, ht0⟩ : ∃ t ∈ A, t.val % 2 = 0 ∧ t ≠ 0 := by
    by_contra! hall
    have hsub : (A.filter fun t => t.val % 2 = 0) ⊆ ({0} : Finset V) := by
      intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_singleton.mpr (hall t ht he)
    simpa [mid.even_card] using Finset.card_le_card hsub
  have ht11 : t.val % 11 ≠ 0 := by
    intro h
    have hm : t ∈ A.filter fun z => z.val % 2 = 0 ∧ (z.val % 11 = 0 ∨ z.val % 15 = 0) :=
      Finset.mem_filter.mpr ⟨ht, he, Or.inl h⟩
    rw [mid.even_in_classes, Finset.mem_singleton] at hm
    exact ht0 hm
  have tnot : t ∉ midOddMultiples A 11 := by
    intro hm
    have := (Finset.mem_filter.mp hm).2.1
    omega
  have subset : insert t (midOddMultiples A 11) ⊆ A.filter (fun x => x.val % 15 = t.val % 15) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxo
    · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
    obtain ⟨hx, hpar, hx11⟩ := Finset.mem_filter.mp hxo
    have hdpar : (x-t).val % 2 = 1 := by
      have hn : (x-t).val % 2 ≠ 0 := fun h =>
        (by omega : x.val % 2 ≠ t.val % 2) ((difference_mod_zero (d := 2) (by decide) x t).mp h)
      omega
    have hc := odd_mid_val_classes hdpar (hg.trans (hcross t ht he x hx hpar))
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    rcases hc with h11 | h15
    · have heq := (difference_mod_zero (d := 11) (by decide) x t).mp h11
      exact (ht11 (heq.symm.trans hx11)).elim
    · exact (difference_mod_zero (d := 15) (by decide) x t).mp h15
  have lower := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem tnot, mid.odd_eleven_card] at lower
  have upper := Pruning.bad_residue_bound hA (15,3) (by decide) (t.val % 15)
  change (A.filter fun x => x.val % 15 = t.val % 15).card ≤ 3 at upper
  omega

end Mod330
end

-- OneRoot
section
namespace Mod330

/-- The global opposite-parity gcd normalization can always be realized at
three. The projected mod-110 certificate rules out the sole smaller alternative
left by the structural bound. -/
theorem exists_bad_three {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
        (3 : V) ∈ B ∧ CrossGcdMin B 3 := by
  obtain ⟨B,hB,heven,g,hg,hgB,hmin⟩ := exists_normalized_bad_global_min hA
  have small := global_cross_gcd_lt_eleven hB heven hmin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  have cases : g = 3 ∨ g = 5 := by omega
  rcases cases with rfl | rfl
  · exact ⟨B,hB,heven,hgB,hmin⟩
  · exact (exclude_global_five hB heven hgB hmin).elim

theorem registered_of_normalized_three
    (exclude : ∀ B : Finset V, Bad B → (B.filter fun x => x.val % 2 = 0).card ≤ 4 →
      (3 : V) ∈ B → CrossGcdMin B 3 → False) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A := by
  intro A hcard hzero hgen hunit
  by_contra hn
  obtain ⟨B,hB,he,h3,hm⟩ := exists_bad_three
    (A := A) ⟨hcard,hzero,hgen,hunit,fun col => hn (collision_violation col)⟩
  exact exclude B hB he h3 hm

end Mod330
end

-- OutsiderCapacity
section
namespace Mod330
open Finset

/-- Each mod-3 residue can contain at most six points of a bad nine-set.
Seven centered choices there would force a fiber overflow. -/
theorem bad_mod_three_bound {A : Finset V} (hA : Bad A) (r : ℕ) :
    (A.filter fun x => x.val % 3 = r).card ≤ 6 := by
  by_contra! h
  exact hA.2.2.2.2 (violation_collision (Mod330Capacity.prefix_overflow_330 A A 3 r 6
    hA.1 (fun _ hx => hx) (by decide) (by decide) h (by decide)))

theorem bad_three_outsiders {A : Finset V} (hA : Bad A) :
    3 ≤ (A.filter fun x => x.val % 3 ≠ 0).card := by
  have hcap := bad_mod_three_bound hA 0
  have hsum := A.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
  have eqf : (A.filter (fun x => ¬ x.val % 3 = 0)) =
      A.filter (fun x => x.val % 3 ≠ 0) := by ext; simp
  rw [eqf,hA.1] at hsum
  omega

theorem exists_three_outsiders {A : Finset V} (hA : Bad A) :
    ∃ U ⊆ A.filter (fun x => x.val % 3 ≠ 0), U.card = 3 :=
  exists_subset_card_eq (bad_three_outsiders hA)

end Mod330
end

-- OutsideAffineMin
section
namespace Mod330

/-- A least mod-three outsider can be minimized simultaneously over every
affine normalization with the anchors zero and three. -/
theorem exists_affine_min_outsider {A : Finset V} (hA : Bad A) :
    ∃ (B : Finset V) (b : V), Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧ b ∈ B ∧ b.val % 3 ≠ 0 ∧
      (∀ x ∈ B, x.val % 3 ≠ 0 → b.val ≤ x.val) ∧
      ∀ (t s y : V) (u : Vˣ), t ∈ B → t.val % 2 = 0 → s ∈ B →
        (u : V)*(s-t) = 3 → y ∈ B → ((u : V)*(y-t)).val % 3 ≠ 0 →
          b.val ≤ ((u : V)*(y-t)).val := by
  classical
  let P (n : ℕ) : Prop := ∃ (B : Finset V) (b : V), Bad B ∧
    (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧
    b ∈ B ∧ b.val % 3 ≠ 0 ∧ b.val = n
  obtain ⟨C,hC,heC,h3C,hmC⟩ := exists_bad_three hA
  have hn : 0 < (C.filter fun x => x.val % 3 ≠ 0).card :=
    lt_of_lt_of_le (by decide : 0 < 3) (bad_three_outsiders hC)
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hn
  obtain ⟨hcC,hco⟩ := Finset.mem_filter.mp hc
  have H : ∃ n, P n := ⟨c.val,C,c,hC,heC,h3C,hmC,hcC,hco,rfl⟩
  obtain ⟨B,b,hB,he,h3,hm,hb,ho,hval⟩ := Nat.find_spec H
  refine ⟨B,b,hB,he,h3,hm,hb,ho,?_,?_⟩
  · intro x hx hxo
    rw [hval]
    exact Nat.find_min' H ⟨B,x,hB,he,h3,hm,hx,hxo,rfl⟩
  · intro t s y u ht heT hs hmap hy hyo
    obtain ⟨hB',he',h3',hm'⟩ := normalized_recenter_even hB he hm ht heT hs hmap
    rw [hval]
    exact Nat.find_min' H ⟨_,_,hB',he',h3',hm',Finset.mem_map.mpr ⟨y,hy,rfl⟩,hyo,rfl⟩

end Mod330
end

-- Stabilizer
section
namespace Mod330

/-- A unit preserves the multiples of every divisor of the modulus. -/
theorem unit_mul_mod_zero_iff (g : ℕ) (hg : g ∣ 330) (u : Vˣ) (x : V) :
    ((u : V) * x).val % g = 0 ↔ x.val % g = 0 := by
  have common (n : ℕ) : g ∣ n ↔ g ∣ n.gcd 330 :=
    ⟨fun h => Nat.dvd_gcd h hg, fun h => h.trans (Nat.gcd_dvd_left n 330)⟩
  calc
    _ ↔ g ∣ ((u : V) * x).val := Nat.dvd_iff_mod_eq_zero.symm
    _ ↔ g ∣ ((u : V) * x).val.gcd 330 := common _
    _ ↔ g ∣ x.val.gcd 330 := by rw [gcd_val_unit_mul]
    _ ↔ g ∣ x.val := (common _).symm
    _ ↔ _ := Nat.dvd_iff_mod_eq_zero

/-- The least residue outside the multiples of g is minimal under every unit fixing g. -/
def StableAtFirstNonmultiple (g : ℕ) (A : Finset V) : Prop :=
  ∀ x ∈ A, x.val % g ≠ 0 →
    (∀ y ∈ A, y.val % g ≠ 0 → x.val ≤ y.val) →
    ∀ v : Vˣ, (v : V) * (g : V) = (g : V) → x.val ≤ ((v : V)*x).val

private theorem scaled_mem {A : Finset V} (u : Vˣ) {x : V} (hx : x ∈ A) :
    (u : V)*x ∈ A.map (affineEquiv u 0).toEmbedding :=
  Finset.mem_map.mpr ⟨x, hx, by simp [affineEquiv]⟩

/-- Choose the minimum over the whole stabilizer orbit, not merely the least point
of the original set. Composing two stabilizer units is again an admissible choice. -/
theorem exists_stabilizing_unit (A : Finset V) (g : ℕ) (hg : g ∣ 330) :
    ∃ u : Vˣ, (u : V)*(g : V) = (g : V) ∧
      StableAtFirstNonmultiple g (A.map (affineEquiv u 0).toEmbedding) := by
  classical
  by_cases hnon : ∃ x ∈ A, x.val % g ≠ 0
  · let P (n : ℕ) : Prop := ∃ (u : Vˣ) (x : V), (u : V)*(g : V) = (g : V) ∧
      x ∈ A ∧ x.val % g ≠ 0 ∧ ((u : V)*x).val = n
    obtain ⟨x₀, hx₀, hn₀⟩ := hnon
    have existsP : ∃ n, P n := ⟨x₀.val, 1, x₀, by simp, hx₀, hn₀, by simp⟩
    obtain ⟨u, z, hfix, hz, hzn, hm⟩ := Nat.find_spec existsP
    refine ⟨u, hfix, ?_⟩
    intro x hx hxn hleast v hv
    have lower := hleast ((u : V)*z) (scaled_mem u hz) (fun h => hzn ((unit_mul_mod_zero_iff g hg u z).mp h))
    rw [hm] at lower
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hx
    have hxa : x = (u : V)*a := by simpa [affineEquiv] using he.symm
    have han : a.val % g ≠ 0 :=
      fun h => hxn (hxa ▸ (unit_mul_mod_zero_iff g hg u a).mpr h)
    have newP : P ((v : V)*x).val := by
      refine ⟨v * u, a, ?_, ha, han, ?_⟩
      · simpa only [Units.val_mul, mul_assoc, hfix] using hv
      · rw [hxa, Units.val_mul, mul_assoc]
    exact lower.trans (Nat.find_min' existsP newP)
  · refine ⟨1, by simp, ?_⟩
    intro x hx hxn
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hx
    have hxa : a = x := by simpa [affineEquiv] using he
    exact (hnon ⟨a, ha, hxa ▸ hxn⟩).elim

/-- The stabilizer choice preserves the existing parity and minimum-gcd conditions. -/
theorem stabilize_normalized_bad {g : ℕ} {A : Finset V} (hg : g ∣ 330) (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (hgA : (g : V) ∈ A)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      (g : V) ∈ B ∧ (∀ x ∈ B, x.val % 2 = 1 → g ≤ x.val.gcd 330) ∧
      StableAtFirstNonmultiple g B := by
  obtain ⟨u, hfix, stable⟩ := exists_stabilizing_unit A g hg
  refine ⟨_, bad_affine hA u hA.2.1, ?_, hfix ▸ scaled_mem u hgA, ?_, stable⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert he using 1
    congr 1
    ext x
    simp [affineEquiv, unit_mul_mod_zero_iff 2 (by decide) u]
  · intro x hx ho
    obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hx
    have hxa : x = (u : V)*a := by simpa [affineEquiv] using heq.symm
    rw [hxa, gcd_val_unit_mul]
    apply hmin a ha
    have hodd : a.val % 2 ≠ 0 := by
      intro h
      have := (unit_mul_mod_zero_iff 2 (by decide) u a).mpr h
      rw [← hxa] at this
      omega
    omega

end Mod330
end

-- OutsideChildAffine
section
namespace Mod330

def outsideCount (A : Finset V) : ℕ := (A.filter fun x => x.val % 3 ≠ 0).card

theorem outsideCount_affine (A : Finset V) (u : Vˣ) (t : V) :
    outsideCount (A.map (affineEquiv u t).toEmbedding) =
      (A.filter fun y => y.val % 3 ≠ t.val % 3).card := by
  rw [outsideCount,Finset.filter_map,Finset.card_map]
  congr 1
  ext y
  simp only [Finset.mem_filter,Function.comp_apply,Equiv.coe_toEmbedding]
  apply and_congr_right
  intro _
  change ((u : V)*(y-t)).val % 3 ≠ 0 ↔ _
  rw [ne_eq,unit_mul_mod_zero_iff 3 (by decide),grid_sub_mod_iff t y (by decide)]
  exact not_congr eq_comm

/-- A representative with a least outsider over all admissible recenterings
that preserve the exact outside cardinality. This applies within each of the
registered three-outsider and at-least-four-outsider cases independently. -/
theorem exists_min_outsider_same_count {A : Finset V} (hA : Bad A)
    (heA : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (h3A : (3:V) ∈ A)
    (hmA : CrossGcdMin A 3) :
    ∃ (B : Finset V) (b : V), Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧ outsideCount B = outsideCount A ∧
      b ∈ B ∧ b.val % 3 ≠ 0 ∧ (∀ x ∈ B, x.val % 3 ≠ 0 → b.val ≤ x.val) ∧
      ∀ (t s y : V) (u : Vˣ), t ∈ B → t.val % 2 = 0 → s ∈ B →
        (u : V)*(s-t) = 3 → y ∈ B → ((u : V)*(y-t)).val % 3 ≠ 0 →
        (B.filter fun z => z.val % 3 ≠ t.val % 3).card = outsideCount B →
          b.val ≤ ((u : V)*(y-t)).val := by
  classical
  let P (n : ℕ) : Prop := ∃ (B : Finset V) (b : V), Bad B ∧
    (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧
    outsideCount B = outsideCount A ∧ b ∈ B ∧ b.val % 3 ≠ 0 ∧ b.val = n
  have hn : 0 < (A.filter fun x => x.val % 3 ≠ 0).card :=
    lt_of_lt_of_le (by decide : 0 < 3) (bad_three_outsiders hA)
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hn
  obtain ⟨hcA,hco⟩ := Finset.mem_filter.mp hc
  have H : ∃ n, P n := ⟨c.val,A,c,hA,heA,h3A,hmA,rfl,hcA,hco,rfl⟩
  obtain ⟨B,b,hB,he,h3,hm,hcount,hb,ho,hval⟩ := Nat.find_spec H
  refine ⟨B,b,hB,he,h3,hm,hcount,hb,ho,?_,?_⟩
  · intro x hx hxo
    rw [hval]
    exact Nat.find_min' H ⟨B,x,hB,he,h3,hm,hcount,hx,hxo,rfl⟩
  · intro t s y u ht heT hs hmap hy hyo hpres
    obtain ⟨hB',he',h3',hm'⟩ := normalized_recenter_even hB he hm ht heT hs hmap
    rw [hval]
    exact Nat.find_min' H ⟨_,_,hB',he',h3',hm',
      (outsideCount_affine B u t).trans (hpres.trans hcount),
      Finset.mem_map.mpr ⟨y,hy,rfl⟩,hyo,rfl⟩

end Mod330
end

-- OutsideTransfer
section
namespace Mod330.Outside
open Finset

def missing (A W : Finset V) : Finset V := (A \ W).filter (fun x => x.val % 3 ≠ 0)

private theorem missing_insert (A W : Finset V) (b : V) :
    missing A (insert b W) = (missing A W).erase b := by
  ext x
  simp only [missing,mem_filter,mem_sdiff,mem_insert,mem_erase,not_or]
  tauto

private theorem first_hit {T : Finset V} (xs : List ℕ) (hn : T.Nonempty)
    (h : ∀ y ∈ T, y.val ∈ xs) :
    ∃ b ∈ T, ∃ pre post : List ℕ, xs = pre ++ b.val :: post ∧
      ∀ y ∈ T.erase b, y.val ∈ post := by
  induction xs with
  | nil =>
    obtain ⟨b,hb⟩ := hn
    exact False.elim (List.not_mem_nil (h b hb))
  | cons j js ih =>
    by_cases hj : ∃ b ∈ T, b.val = j
    · obtain ⟨b,hb,rfl⟩ := hj
      refine ⟨b,hb,[],js,rfl,?_⟩
      intro y hy
      obtain ⟨hne,hmem⟩ := mem_erase.mp hy
      exact (List.mem_cons.mp (h y hmem)).resolve_left (fun e => hne (ZMod.val_injective 330 e))
    · obtain ⟨b,hb,pre,post,he,rest⟩ := ih (fun y hy =>
        (List.mem_cons.mp (h y hy)).resolve_left (fun e => hj ⟨y,hy,e⟩))
      exact ⟨b,hb,j::pre,post,congrArg (j :: ·) he,rest⟩

private theorem length_of_cover {T : Finset V} {xs : List ℕ} (h : ∀ x ∈ T, x.val ∈ xs) :
    T.card ≤ xs.length := by
  calc
    T.card = (T.image ZMod.val).card := (card_image_of_injective T (ZMod.val_injective 330)).symm
    _ ≤ xs.toFinset.card := card_le_card (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      exact List.mem_toFinset.mpr (h b hb))
    _ ≤ xs.length := List.toFinset_card_le _

/-- The state invariant relates a genuine partial set to its computational
state. The final four-point checker receives the complete unchosen suffix. -/
theorem witness_of_bad {σ : Type} {A : Finset V} {advance : σ → ℕ → σ}
    {trim : σ → ℕ → List ℕ → List ℕ} {finish : σ → List ℕ → ℕ}
    (Live : σ → Finset V → Prop)
    (update : ∀ {s W} (b : V), Live s W → b ∈ A → b ∉ W →
      Live (advance s b.val) (insert b W))
    (safe : ∀ {s W} (b y : V) (tail : List ℕ), Live s W → b ∈ A → b ∉ W →
      y ∈ A → y ∉ insert b W → y.val ∈ tail → y.val ∈ trim (advance s b.val) b.val tail)
    (bounded : ∀ s b (tail : List ℕ), (∀ n ∈ tail, n < 330) →
      ∀ n ∈ trim s b tail, n < 330)
    (terminal : ∀ {s W} (pool : List ℕ), Live s W → W.card = 5 →
      (∀ n ∈ pool, n < 330) → (∀ y ∈ A \ W, y.val ∈ pool) → 0 < finish s pool)
    (k : ℕ) {s : σ} {W : Finset V} {outs ins : List ℕ} (live : Live s W)
    (size : k + W.card = 5) (need : k ≤ (missing A W).card)
    (ob : ∀ n ∈ outs, n < 330) (ib : ∀ n ∈ ins, n < 330)
    (outCover : ∀ y ∈ missing A W, y.val ∈ outs)
    (inCover : ∀ y ∈ A \ W, y.val % 3 = 0 → y.val ∈ ins) :
    OutsideScan.Witness advance trim finish k s outs ins := by
  induction k generalizing s W outs ins with
  | zero =>
    apply OutsideScan.Witness.endPhase
    apply terminal _ live (by omega) (fun n hn => (List.mem_append.mp hn).elim (ob n) (ib n))
    intro y hy
    by_cases h : y.val % 3 = 0
    · exact List.mem_append_right _ (inCover y hy h)
    · exact List.mem_append_left _ (outCover y (mem_filter.mpr ⟨hy,h⟩))
  | succ k ih =>
    obtain ⟨b,hb,pre,tail,rfl,htail⟩ := first_hit outs (card_pos.mp (by omega)) outCover
    obtain ⟨hbAW,_⟩ := mem_filter.mp hb
    obtain ⟨hbA,hbW⟩ := mem_sdiff.mp hbAW
    have live' := update b live hbA hbW
    have hsize : k + (insert b W).card = 5 := by rw [card_insert_of_notMem hbW]; omega
    have hneed : k ≤ (missing A (insert b W)).card := by
      rw [missing_insert,card_erase_of_mem hb]
      omega
    have houts (y : V) (hy : y ∈ missing A (insert b W)) :
        y.val ∈ trim (advance s b.val) b.val tail := by
      obtain ⟨hyA,hyW⟩ := mem_sdiff.mp (mem_filter.mp hy).1
      apply safe b y tail live hbA hbW hyA hyW
      exact htail y ((missing_insert A W b) ▸ hy)
    have hins (y : V) (hy : y ∈ A \ insert b W) (hp : y.val % 3 = 0) :
        y.val ∈ trim (advance s b.val) b.val ins := by
      obtain ⟨hyA,hyW⟩ := mem_sdiff.mp hy
      exact safe b y ins live hbA hbW hyA hyW (inCover y
        (mem_sdiff.mpr ⟨hyA,fun h => hyW (mem_insert_of_mem h)⟩) hp)
    have tb (n : ℕ) (hn : n ∈ tail) : n < 330 :=
      ob n (List.mem_append_right _ (List.mem_cons_of_mem _ hn))
    exact OutsideScan.Witness.choose (hneed.trans (length_of_cover houts))
      (ih live' hsize hneed (bounded _ _ _ tb) (bounded _ _ _ ib) houts hins)

/-- At the initial pair 0,3, the mod-three cardinality bound supplies the
three forced outsiders required by the outer search. -/
theorem three_at_seed {A : Finset V} (hA : Bad A) :
    3 ≤ (missing A {0,3}).card := by
  have eqf : missing A {0,3} = A.filter (fun x => x.val % 3 ≠ 0) := by
    ext x
    simp only [missing,mem_filter,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨⟨h,_⟩,hp⟩ => ⟨h,hp⟩
    · rintro ⟨h,hp⟩
      refine ⟨⟨h,?_⟩,hp⟩
      rintro (rfl | rfl) <;> exact hp (by decide)
  rw [eqf]
  exact bad_three_outsiders hA

/-- A sound three-outsider prefix and four-point leaf checker must count every
bad normalized nine-set containing three. -/
theorem positive_at_seed {σ : Type} {A : Finset V} (hA : Bad A)
    {advance : σ → ℕ → σ} {trim : σ → ℕ → List ℕ → List ℕ}
    {finish : σ → List ℕ → ℕ} (Live : σ → Finset V → Prop)
    (update : ∀ {s W} (b : V), Live s W → b ∈ A → b ∉ W →
      Live (advance s b.val) (insert b W))
    (safe : ∀ {s W} (b y : V) (tail : List ℕ), Live s W → b ∈ A → b ∉ W →
      y ∈ A → y ∉ insert b W → y.val ∈ tail → y.val ∈ trim (advance s b.val) b.val tail)
    (bounded : ∀ s b (tail : List ℕ), (∀ n ∈ tail, n < 330) →
      ∀ n ∈ trim s b tail, n < 330)
    (terminal : ∀ {s W} (pool : List ℕ), Live s W → W.card = 5 →
      (∀ n ∈ pool, n < 330) → (∀ y ∈ A \ W, y.val ∈ pool) → 0 < finish s pool)
    {seed : σ} {pool : List ℕ} (live : Live seed {0,3})
    (pb : ∀ n ∈ pool, n < 330)
    (cover : ∀ y ∈ A \ {0,3}, y.val ∈ pool) :
    0 < OutsideScan.count advance trim finish 3 seed
        (pool.filter fun n => n % 3 != 0) (pool.filter fun n => n % 3 == 0) := by
  apply OutsideScan.positive_of_witness
  apply witness_of_bad Live update safe bounded terminal 3 live (by decide) (three_at_seed hA)
    (fun n hn => pb n (List.mem_filter.mp hn).1) (fun n hn => pb n (List.mem_filter.mp hn).1)
  · intro y hy
    obtain ⟨hm,hp⟩ := mem_filter.mp hy
    exact List.mem_filter.mpr ⟨cover y hm,by simpa using hp⟩
  · intro y hy hp
    exact List.mem_filter.mpr ⟨cover y hy,by simpa using hp⟩

end Mod330.Outside
end

-- BitSupport
section
namespace Mod330.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 330) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centeredSum a S = centeredSum a T → S = T

theorem rotate_at (m : BitVec 330) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 330 - d.val + z.val < 330 by omega)]
  · simp [h, z.val_lt, ZMod.val_sub (le_of_not_gt h)]

private theorem split_subset {X S : Finset V} {x : V} (hS : S ⊆ insert x X) :
    S ⊆ X ∨ ∃ T ⊆ X, S = insert x T := by
  have h := mem_powerset.mpr hS
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨T, ht, hT⟩
  · exact Or.inl (mem_powerset.mp h)
  · exact Or.inr ⟨T, mem_powerset.mp ht, hT.symm⟩

private theorem centered_insert {a x : V} {S X : Finset V} (hx : x ∉ X) (hS : S ⊆ X) :
    centeredSum a (insert x S) = (x-a) + centeredSum a S := by
  have hxS : x ∉ S := fun h => hx (hS h)
  exact sum_insert hxS

theorem tracks_empty (a : V) : Tracks (1#330) a ∅ := by
  intro z
  simp [centeredSum]
  exact eq_comm

theorem tracks_insert {m : BitVec 330} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    Tracks (m ||| m.rotateLeft (x-a).val) a (insert x X) := by
  intro z
  rw [BitVec.getLsbD_or, Bool.or_eq_true, rotate_at, hm, hm]
  constructor
  · rintro (⟨S, hS, hs⟩ | ⟨S, hS, hs⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), hs⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, ?_⟩
      rw [centered_insert hx hS, hs]
      abel
  · rintro ⟨S, hS, hs⟩
    rcases split_subset hS with hin | ⟨T, hT, rfl⟩
    · exact Or.inl ⟨S, hin, hs⟩
    · rw [centered_insert hx hT] at hs
      exact Or.inr ⟨T, hT, by rw [← hs]; abel⟩

private theorem and_eq_zero_iff (m n : BitVec 330) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 330 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

theorem unique_insert_iff {m : BitVec 330} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔
      UniqueSums a X ∧ m &&& m.rotateLeft (x-a).val = 0 := by
  rw [and_eq_zero_iff]
  have hmask : ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z := hm
  simp only [rotate_at, hmask]
  constructor
  · intro hi
    refine ⟨fun _ _ hS hT => hi (hS.trans (subset_insert _ _))
      (hT.trans (subset_insert _ _)), ?_⟩
    rintro z ⟨⟨S, hS, hs⟩, ⟨T, hT, ht⟩⟩
    have he : centeredSum a S = centeredSum a (insert x T) := by
      rw [centered_insert hx hT, hs, ht]; abel
    have eqs := hi (hS.trans (subset_insert _ _)) (insert_subset_insert x hT) he
    exact hx (hS (eqs ▸ mem_insert_self x T))
  · rintro ⟨hi, hdis⟩ S T hS hT he
    have cross {P Q : Finset V} (hP : P ⊆ X) (hQ : Q ⊆ X)
        (eqs : centeredSum a P = centeredSum a (insert x Q)) : False := by
      apply hdis (centeredSum a P)
      refine ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, ?_⟩⟩
      rw [eqs, centered_insert hx hQ]; abel
    rcases split_subset hS with hs | ⟨P, hP, rfl⟩ <;>
      rcases split_subset hT with ht | ⟨Q, hQ, rfl⟩
    · exact hi hs ht he
    · exact (cross hs hQ he).elim
    · exact (cross ht hP he.symm).elim
    · rw [centered_insert hx hP, centered_insert hx hQ] at he
      rw [hi hP hQ (add_left_cancel he)]

/-- Rotation and support update used by the integer-mask search. -/
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^330 - 1)) ||| (s >>> (330-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^330 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

private theorem tracks_toNat_iff (m : BitVec 330) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

theorem rot_toNat (m : BitVec 330) (d : ℕ) (hd : d < 330) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#330) a ∅).mpr (tracks_empty a)

theorem tracksNat_insert {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    TracksNat (extendMask s (x-a).val) a (insert x X) := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  have hu := (tracks_toNat_iff _ _ _).mpr (tracks_insert hm hx)
  simpa only [BitVec.toNat_or, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT,
    extendMask] using hu

theorem unique_insert_nat_iff {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔ UniqueSums a X ∧ s &&& rot s (x-a).val = 0 := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  rw [unique_insert_iff hm hx]
  apply and_congr_right
  intro _
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT]
  rfl

theorem unique_of_no_collision {A X : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) : UniqueSums a X := by
  intro S T hS hT he
  by_contra hne
  exact hn ⟨a, ha, S, hS.trans hX, T, hT.trans hX, hne, he⟩

theorem no_overlap_of_no_collision {A X : Finset V} {a x : V} {s : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : insert x X ⊆ A.erase a)
    (hs : TracksNat s a X) (hx : x ∉ X) : s &&& rot s (x-a).val = 0 :=
  ((unique_insert_nat_iff hs hx).mp (unique_of_no_collision hn ha hX)).2


end Mod330.Bits
end

-- DifferenceSupport
section
namespace Mod330.Differences

open Finset Bits


def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centeredSum a S - centeredSum a T = z

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^330 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

theorem testBit_rot (m : ℕ) (hm : m < 2^330) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

theorem rot_lt (m : ℕ) (hm : m < 2^330) (d : V) : rot m d.val < 2^330 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^330
  rw [rot_toNat v d.val d.val_lt]
  exact BitVec.isLt _

private theorem from_insert {a x : V} {X S : Finset V} (hx : x ∉ X)
    (hs : S ⊆ insert x X) : ∃ U ⊆ X,
      centeredSum a S = centeredSum a U ∨ centeredSum a S = (x-a) + centeredSum a U := by
  have h := mem_powerset.mpr hs
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨U, hu, rfl⟩
  · exact ⟨S, mem_powerset.mp h, Or.inl rfl⟩
  · have sub := mem_powerset.mp hu
    exact ⟨U, sub, Or.inr (sum_insert (fun h => hx (sub h)))⟩

theorem difference_insert {a x z : V} {X : Finset V} (hx : x ∉ X) :
    Difference a (insert x X) z ↔
      (Difference a X z ∨ Difference a X (z-(x-a))) ∨ Difference a X (z-(a-x)) := by
  constructor
  · rintro ⟨S, hS, T, hT, he⟩
    obtain ⟨U, hU, hsu⟩ := from_insert (a := a) hx hS
    obtain ⟨W, hW, htw⟩ := from_insert (a := a) hx hT
    rcases hsu with hs | hs <;> rcases htw with ht | ht
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]⟩)
    · exact Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩
    · exact Or.inl (Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
  · have hi (S : Finset V) (hS : S ⊆ X) :
        centeredSum a (insert x S) = (x-a) + centeredSum a S :=
      sum_insert (fun h => hx (hS h))
    rintro ((⟨S, hS, T, hT, he⟩ | ⟨S, hS, T, hT, he⟩) | ⟨S, hS, T, hT, he⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
      rw [hi S hS]
      linear_combination he
    · refine ⟨S, hS.trans (subset_insert _ _), insert x T, insert_subset_insert _ hT, ?_⟩
      rw [hi T hT]
      linear_combination he

theorem tracksD_empty (a : V) : TracksD 1 a ∅ := by
  refine ⟨by decide, ?_⟩
  intro z
  simpa [Difference, centeredSum] using (tracksNat_empty a).2 z

theorem tracksD_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksD m a X) (hx : x ∉ X) :
    TracksD (m ||| rot m (x-a).val ||| rot m (a-x).val) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _), ?_⟩
  intro z
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_rot _ hm.1, hm.2]
  exact (difference_insert hx).symm

theorem differenceBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    m.testBit (b-a).val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨S, hS, T, hT, he⟩ := (hm.2 _).mp h
  have eqs : centeredSum a S = centeredSum a (insert b T) := by
    have hi : centeredSum a (insert b T) = (b-a) + centeredSum a T :=
      sum_insert (fun h => hb (hT h))
    rw [hi]
    linear_combination he
  have sets := unique_of_no_collision hn ha hX
    (hS.trans (subset_insert _ _)) (insert_subset_insert _ hT) eqs
  exact hb (hS (sets ▸ mem_insert_self b T))

/-- Test the globally indexed candidate bit removed by the rotated difference mask. -/
theorem candidateBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    (rot m a.val).testBit b.val = false := by
  rw [testBit_rot m hm.1]
  exact differenceBit_false hn ha hX hm hb


end Mod330.Differences
end

-- PairGraph
section
namespace Mod330.PairGraph

open Finset Bits Differences

/-- Two fresh members of a collision-free set avoid both the signed difference
and signed sum attached to each prior anchor. -/
theorem pair_bits_false {m : ℕ} {A X : Finset V} {a b c : V}
    (hn : ¬ Collision A) (ha : a ∈ A)
    (hX : insert c (insert b X) ⊆ A.erase a)
    (hm : TracksD m a X) (hb : b ∉ X) (hc : c ∉ insert b X) :
    m.testBit (c-b).val = false ∧ m.testBit (c+b-2*a).val = false := by
  have hu := tracksD_insert hm hb
  have h := differenceBit_false hn ha hX hu hc
  rw [Nat.testBit_or, Nat.testBit_or, testBit_rot _ hm.1,
    testBit_rot _ hm.1] at h
  rw [show c-a-(b-a) = c-b by abel,
    show c-a-(a-b) = c+b-2*a by ring] at h
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨h.1.2, h.2⟩


end Mod330.PairGraph
end

-- CliqueSoundFacts
section
namespace Mod330.CliqueSound

open Finset Bits Differences

def points (xs : List ℕ) : Finset V := (xs.map (fun x : ℕ => (x : V))).toFinset

@[simp] theorem points_nil : points [] = ∅ := rfl

@[simp] theorem points_cons (x : ℕ) (xs : List ℕ) :
    points (x :: xs) = insert (x : V) (points xs) := by simp [points]

theorem cast_inj_in_range {x y : ℕ} (hx : x < 330) (hy : y < 330)
    (he : (x : V) = (y : V)) : x = y := by
  simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val he

theorem points_sub {A : Finset V} {xs : List ℕ} (hs : ∀ x ∈ xs, (x : V) ∈ A) :
    points xs ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact hs y hy

theorem old_constraint {A X : Finset V} {a b c : V} {m : ℕ}
    (hn : ¬ Collision A) (hX : X ⊆ A) (ha : a ∈ X)
    (hb : b ∈ A) (hbX : b ∉ X) (hc : c ∈ A) (hcX : c ∉ X) (hcb : c ≠ b)
    (hm : TracksD m a (X.erase a)) :
    (rot m a.val).testBit b.val = false ∧ m.testBit (c-b).val = false ∧
      (rot m (2*a).val).testBit (c+b).val = false := by
  have hba : b ≠ a := fun h => hbX (h ▸ ha)
  have hca : c ≠ a := fun h => hcX (h ▸ ha)
  have hbs : insert b (X.erase a) ⊆ A.erase a :=
    insert_subset (mem_erase.mpr ⟨hba,hb⟩) (erase_subset_erase _ hX)
  have hb' : b ∉ X.erase a := fun h => hbX (mem_erase.mp h).2
  have hc' : c ∉ insert b (X.erase a) := by simp [hcb,hcX]
  have hcs := insert_subset (mem_erase.mpr ⟨hca,hc⟩) hbs
  have hp := PairGraph.pair_bits_false hn (hX ha) hcs hm hb' hc'
  exact ⟨candidateBit_false hn (hX ha) hbs hm hb', hp.1, by
    rw [testBit_rot _ hm.1]; exact hp.2⟩

theorem fresh_constraint {A X : Finset V} {b c : V} {m : ℕ}
    (hn : ¬ Collision A) (hX : X ⊆ A)
    (hb : b ∈ A) (hbX : b ∉ X) (hc : c ∈ A) (hcX : c ∉ X) (hcb : c ≠ b)
    (hm : TracksD m b X) : (rot m b.val).testBit c.val = false := by
  exact candidateBit_false hn hb
    (insert_subset (mem_erase.mpr ⟨hcb,hc⟩) (fun x hx =>
      mem_erase.mpr ⟨fun e => hbX (e ▸ hx),hX hx⟩)) hm hcX

theorem union_erase_cons (X Y : Finset V) (a b : V) (hb : b ≠ a) :
    insert b X ∪ Y.erase a = X ∪ (insert b Y).erase a := by
  ext z
  simp only [mem_union, mem_insert, mem_erase]
  grind

theorem raw_twice (a : V) : (2*a.val)%330 = (2*a).val := by
  rw [ZMod.val_mul]
  rfl

theorem raw_neg (a : V) : (330-a.val)%330 = (-a).val := by
  simpa only [ZMod.val_zero, Nat.zero_add, zero_sub] using raw_sub_val (0 : V) a

theorem raw_mod_cast (x : ℕ) (h : x < 330) : (x : V).val = x := ZMod.val_natCast_of_lt h

theorem old_and_fresh_step {A X : Finset V} {a x : V} {m : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a)
    (hx : x ∈ A) (hxa : x ≠ a) (hxf : x ∉ X) (hm : TracksD m a X) :
    m.testBit ((x.val + 330 - a.val) % 330) = false ∧
    TracksD (m ||| rot m ((x.val + 330 - a.val) % 330) |||
      rot m ((a.val + 330 - x.val) % 330)) a (insert x X) := by
  rw [raw_sub_val x a, raw_sub_val a x]
  exact ⟨differenceBit_false hn ha (insert_subset (mem_erase.mpr ⟨hxa,hx⟩) hX) hm hxf,
    tracksD_insert hm hxf⟩

theorem distinct_from_tail {x : ℕ} {xs : List ℕ} (hn : (x::xs).Nodup)
    (hx : x < 330) (hxs : ∀ y ∈ xs, y < 330) {y : ℕ} (hy : y ∈ xs) :
    (y : V) ≠ (x : V) := by
  intro he
  exact (List.nodup_cons.mp hn).1 ((cast_inj_in_range (hxs y hy) hx he) ▸ hy)

end Mod330.CliqueSound
end

-- Frontier
section
namespace Mod330

/-- A successful row means that every extension is ruled out. The empty
remaining depth is a complete counterexample and must therefore fail. -/
def exhausted {σ : Type*} (choices : σ → List ℕ) (advance : σ → ℕ → Option σ) :
    ℕ → σ → Bool
  | 0, _ => false
  | n+1, s =>
      (choices s).all fun x =>
        match advance s x with
        | none => true
        | some s' => exhausted choices advance n s'

/-- Soundness for any implementation with a complete one-step extension.
The relation W can carry the fixed bad set and its unenumerated points. -/
theorem exhausted_sound {σ : Type*} (choices : σ → List ℕ)
    (advance : σ → ℕ → Option σ) (W : ℕ → σ → Prop)
    (extend : ∀ n s, W (n+1) s →
      ∃ x ∈ choices s, ∃ s', advance s x = some s' ∧ W n s') :
    ∀ n s, exhausted choices advance n s = true → ¬ W n s := by
  intro n
  induction n with
  | zero => intro s h; simp [exhausted] at h
  | succ n ih =>
    intro s h hw
    obtain ⟨x, hx, s', hstep, hrem⟩ := extend n s hw
    have hit := List.all_eq_true.mp h x hx
    simp only [hstep] at hit
    exact ih s' hit hrem

/-- Collisions in a partial set persist under every extension. -/
theorem Collision.mono {S T : Finset V} (hst : S ⊆ T) (c : Collision S) :
    Collision T := by
  obtain ⟨a, ha, s, hs, t, ht, hst', he⟩ := c
  exact ⟨a, hst ha, s, hs.trans (Finset.erase_subset_erase a hst),
    t, ht.trans (Finset.erase_subset_erase a hst), hst', he⟩

end Mod330
end

-- Engine
section
namespace Mod330.Engine

abbrev Row := ℕ × ℕ

structure Node where
  rows : List Row
  pool : List ℕ
  deriving Repr

def diff (x a : ℕ) : ℕ := (x + 330 - a) % 330

def rotate (s d : ℕ) : ℕ :=
  ((s <<< d) &&& (2^330-1)) ||| (s >>> (330-d))

def push (s d : ℕ) : Option ℕ :=
  let t := rotate s d
  if s &&& t = 0 then some (s ||| t) else none

def oldRow (b : ℕ) (r : Row) : Option Row :=
  (push r.2 (diff b r.1)).map (fun q => (r.1, q))

/-- The support of the newly introduced anchor, grown from the empty sum. -/
def newRow (b : ℕ) (rows : List Row) : Option ℕ :=
  rows.foldlM (fun s r => push s (diff r.1 b)) 1

def compatible (x y : ℕ) : Bool := Nat.gcd (diff x y) 330 != 1

def choices (s : Node) : List ℕ :=
  if 9 ≤ s.rows.length + s.pool.length then s.pool else []

def advance (s : Node) (b : ℕ) : Option Node := do
  let rest ← s.rows.mapM (oldRow b)
  let m ← newRow b s.rows
  let rows := (b,m) :: rest
  let pool := s.pool.filter (fun y => b < y && compatible b y)
  return ⟨rows, pool⟩

def initial (g : ℕ) : Node :=
  ⟨[(0, 1 ||| (1 <<< g)), (g, 1 ||| (1 <<< (330-g)))],
    (List.range 330).filter fun y =>
      y != 0 && y != g && compatible y 0 && compatible y g⟩

def certificate (g : ℕ) : Bool :=
  Mod330.exhausted choices advance 7 (initial g)

end Mod330.Engine
end

-- Fast
section
namespace Mod330.Fast
open Engine

/-- Candidate bits are absolute representatives, while row masks contain
differences of centered subset sums. -/
structure Node where
  rows : List Row
  pool : ℕ

def full : ℕ := 2^330-1
def classMask (d r : ℕ) : ℕ := (full / (2^d-1)) <<< r
def shift (s d : ℕ) : ℕ := Engine.rotate s d
def signed (s plus minus : ℕ) : ℕ := s ||| shift s plus ||| shift s minus

def members : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, p =>
      if p = 0 then [] else
      let hi := p.log2
      hi :: members k (p % (2^hi))

def enough : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, p => p != 0 && enough n (p % 2^p.log2)

def oddMask : ℕ := classMask 2 1
def bases : ℕ :=
  (List.range 330).foldl (fun p n => if Nat.gcd n 330 == 1 then p else p ||| (1 <<< n)) 0

def residueCaps : List (ℕ × ℕ) :=
  [(110,1),(30,2),(55,2),(15,3),(22,3),(11,4),(3,6),(5,7),(6,5),(10,6),(33,4),(66,3)]

def capMask (rows : List Row) (b : ℕ) : ℕ :=
  let count (d : ℕ) := (rows.filter (fun r => r.1 % d == b % d)).length
  let initial := if b%2 == 0 && 4 ≤ count 2 then classMask 2 0 else 0
  residueCaps.foldl (fun ban dt =>
    if dt.2 ≤ count dt.1 then ban ||| classMask dt.1 (b % dt.1) else ban) initial

def allowed (forbid : ℕ) : ℕ := full ^^^ forbid

def rowsMask (rows : List Row) : ℕ :=
  rows.foldl (fun p r => p ||| shift r.2 r.1) 0

def next (s : Node) (b : ℕ) : Option Node := do
  let _ ← Engine.newRow b s.rows
  let rows := s.rows.map (fun r => (r.1, signed r.2 (diff b r.1) (diff r.1 b)))
  let m := s.rows.foldl (fun t r => signed t (diff r.1 b) (diff b r.1)) 1
  let rows := (b,m) :: rows
  let forbidden := (2^(b+1)-1) ||| rowsMask rows ||| capMask rows b
  let pool := s.pool &&& shift bases b &&& allowed forbidden
  return ⟨rows,pool⟩

def choose (s : Node) : List ℕ :=
  let k := s.rows.length
  let odds := (s.rows.filter (fun r => r.1 % 2 == 1)).length
  if enough (9-k) s.pool && enough (5-odds) (s.pool &&& oddMask)
  then members 330 s.pool else []

def start (g : ℕ) : Node :=
  let m := 1 ||| (1 <<< g) ||| (1 <<< (330-g))
  let rows := [(0,m),(g,m)]
  let prefixPool := (List.range 330).foldl (fun p n =>
    if n%2==0 || g ≤ Nat.gcd n 330 then p ||| (1 <<< n) else p) 0
  let forb := rowsMask rows ||| capMask rows 0 ||| capMask rows g
  ⟨rows, prefixPool &&& bases &&& shift bases g &&& allowed forb⟩

def branch (g b : ℕ) : Bool :=
  match next (start g) b with
  | none => true
  | some s => exhausted choose next 6 s

end Mod330.Fast
end

-- FastClass
section
namespace Mod330.Fast


set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem unshifted_bits :
    ∀ d : Fin 331, 0 < d.val → d.val ∣ 330 → ∀ x : Fin 330,
    (full / (2^d.val - 1)).testBit x.val = decide (x.val % d.val = 0) := by decide

theorem classMask_testBit {d r x : ℕ} (hd : 0 < d) (hdvd : d ∣ 330) (hr : r < d)
    (hx : x < 330) : (classMask d r).testBit x = decide (x % d = r) := by
  have hdle := Nat.le_of_dvd (by decide : 0 < 330) hdvd
  rw [classMask, Nat.testBit_shiftLeft]
  by_cases hxr : r ≤ x
  · simp only [decide_eq_true hxr, Bool.true_and]
    rw [unshifted_bits ⟨d, by omega⟩ hd hdvd ⟨x-r,by omega⟩]
    congr 1
    apply propext
    constructor
    · intro h
      have he := congrArg (fun n : ℕ => n % d) (Nat.sub_add_cancel hxr)
      simpa only [Nat.add_mod, h, Nat.mod_eq_of_lt hr, Nat.zero_add] using he.symm
    · intro h
      have he := Nat.mod_add_div x d
      rw [h] at he
      change (x-r) % d = 0
      rw [show x-r = d*(x/d) by omega]
      simp
  · have hxd : x < d := by omega
    simp [hxr, Nat.mod_eq_of_lt hxd, show x ≠ r by omega]

private theorem valid_fast_cap (p : ℕ × ℕ) (hp : p ∈ residueCaps) :
    0 < p.1 ∧ p.1 ∣ 330 ∧ p.1 * ((330 / p.1) / 2 ^ p.2) < 2 ^ (8 - p.2) := by
  simp only [residueCaps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

theorem bad_fast_residue_bound {A : Finset V} (hA : Bad A)
    (p : ℕ × ℕ) (hp : p ∈ residueCaps) (r : ℕ) :
    (A.filter (fun x => x.val % p.1 = r)).card ≤ p.2 := by
  by_contra! hcount
  obtain ⟨hd, hv, hnum⟩ := valid_fast_cap p hp
  exact hA.2.2.2.2 (violation_collision
    (Mod330Capacity.prefix_overflow_330 A A p.1 r p.2 hA.1 (by rfl) hd hv hcount hnum))

/-- The accumulated saturation masks never exclude an unused point of a
normalized counterexample, for any row used to update the masks. -/
theorem capMask_fresh {A : Finset V} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    {rows : List Engine.Row} (hn : (rows.map (fun r => (r.1 : V))).Nodup)
    (hmem : ∀ r ∈ rows, r.1 < 330 ∧ (r.1 : V) ∈ A)
    {x : V} (hx : x ∈ A) (hfresh : x ∉ (rows.map (fun r => (r.1 : V))).toFinset)
    (b : ℕ) : (capMask rows b).testBit x.val = false := by
  let count (d : ℕ) := (rows.filter fun r => r.1 % d == b % d).length
  have low (d : ℕ) : x.val % d = b % d →
      count d < (A.filter (fun z => z.val % d = b % d)).card := by
    intro he
    exact Mod330.row_count_lt_of_fresh (P := fun n => n % d = b % d) rows A hn hmem hx hfresh he
  let ini := if b%2 == 0 && 4 ≤ count 2 then classMask 2 0 else 0
  have hi : ini.testBit x.val = false := by
    dsimp only [ini]
    split
    · rename_i h
      have hh : b%2 = 0 ∧ 4 ≤ count 2 := by simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h
      rw [classMask_testBit (by decide) (by decide) (by decide) x.val_lt]
      by_cases he : x.val % 2 = 0
      · have hl := low 2 (he.trans hh.1.symm)
        rw [hh.1] at hl
        omega
      · simp [he]
    · simp
  let step := fun (ban : ℕ) (p : ℕ × ℕ) =>
    if p.2 ≤ count p.1 then ban ||| classMask p.1 (b % p.1) else ban
  have hs (ban : ℕ) (hb : ban.testBit x.val = false) (p) (hp : p ∈ residueCaps) :
      (step ban p).testBit x.val = false := by
    dsimp only [step]
    split
    · rename_i hc
      obtain ⟨hd,hdiv,_⟩ := valid_fast_cap p hp
      have hne : x.val % p.1 ≠ b % p.1 := by
        intro he
        exact (Nat.not_lt_of_ge hc) ((low _ he).trans_le (bad_fast_residue_bound hA p hp _))
      simp only [Nat.testBit_or, hb, Bool.false_or,
        classMask_testBit hd hdiv (Nat.mod_lt _ hd) x.val_lt, decide_eq_false hne]
    · exact hb
  exact List.foldlRecOn (motive := fun ban => ban.testBit x.val = false)
    residueCaps step (b := ini) hi hs

end Mod330.Fast
end

-- OutsideMask
section
namespace Mod330.OutsideModel

/-- The outsider scan uses precisely the capacity mask of the full-row search.
Only the first coordinate of each row enters the residue-class counts. -/
theorem cap_eq_capMask (xs : List ℕ) (b : ℕ) :
    cap xs b = Fast.capMask (xs.map fun n => (n, 0)) b := by
  simp only [cap, Fast.capMask, List.filter_map, List.length_map, Function.comp_def] <;> rfl

/-- No point of the completion outside the current prefix has its bit set
in the updated capacity mask. -/
theorem cap_fresh {A : Finset V} {xs : List ℕ} {x : V} (hBad : Bad A)
    (heven : (A.filter fun y => y.val % 2 = 0).card ≤ 4)
    (hn : (xs.map (fun n : ℕ => (n : V))).Nodup) (bounds : ∀ n ∈ xs, n < 330)
    (hsub : CliqueSound.points xs ⊆ A) (hx : x ∈ A) (hf : x ∉ CliqueSound.points xs)
    (b : ℕ) : (cap xs b).testBit x.val = false := by
  rw [cap_eq_capMask]
  refine Fast.capMask_fresh hBad heven ?_ ?_ hx ?_ b
  · simpa only [List.map_map, Function.comp_def] using hn
  · intro r hr
    obtain ⟨n, hmem, rfl⟩ := List.mem_map.mp hr
    exact ⟨bounds n hmem, hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨n, hmem, rfl⟩))⟩
  · simpa only [CliqueSound.points, List.map_map, Function.comp_def] using hf

theorem mask_lt {xs : List ℕ} (h : ∀ n ∈ xs, n < 330) : mask xs < 2^330 := by
  induction xs with
  | nil => exact Nat.two_pow_pos _
  | cons n ns ih =>
    apply Nat.or_lt_two_pow
    · simpa only [Nat.shiftLeft_eq, one_mul] using
        Nat.pow_lt_pow_right (by decide : 1 < 2) (h n List.mem_cons_self)
    · exact ih (fun _ hn => h _ (List.mem_cons_of_mem _ hn))

theorem mask_bit {xs : List ℕ} {n : ℕ} (hn : n ∈ xs) : (mask xs).testBit n = true := by
  induction xs with
  | nil => simp at hn
  | cons x xs ih =>
    rcases List.mem_cons.mp hn with rfl | h
    · simp [mask, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · simp [mask, Nat.testBit_or, ih h]

end Mod330.OutsideModel
end

-- PackingSound
section
namespace Mod330.Packing

open Finset Bits Differences


/-- Difference support after choosing one more centered direction. -/
def enlarged (m : ℕ) (d : V) : ℕ :=
  m ||| rot m d.val ||| rot m (-d).val

def eligible (m : ℕ) (ds : List V) : List V :=
  ds.filter fun d => !m.testBit d.val

/-- Try the first available direction and then the suffix without it. Fuel
is initialized to the list length and bounds the number of suffix operations. -/
def packsAux : ℕ → ℕ → List V → ℕ → Bool
  | 0, _, _, n => decide (n = 0)
  | _+1, _, _, 0 => true
  | _+1, _, [], _+1 => false
  | fuel+1, m, d::ds, k+1 =>
    if k ≤ ds.length then
      ((!m.testBit d.val) && packsAux fuel (enlarged m d) (eligible (enlarged m d) ds) k)
        || packsAux fuel m ds (k+1)
    else false

/-- In increasing residue order, materialize the set bits of a candidate mask. -/
def maskSteps (pool : ℕ) : List V :=
  ((List.range 330).map fun i : ℕ => (i:V)).filter fun d => pool.testBit d.val

def packs (m pool need : ℕ) : Bool :=
  let ds := eligible m (maskSteps pool)
  packsAux ds.length m ds need

theorem mem_maskSteps {m : ℕ} {d : V} : d ∈ maskSteps m ↔ m.testBit d.val = true := by
  rw [maskSteps,List.mem_filter]
  constructor
  · exact And.right
  · exact fun h => ⟨List.mem_map.mpr
      ⟨d.val,List.mem_range.mpr d.val_lt,ZMod.natCast_zmod_val d⟩,h⟩

private theorem completion_card_le (T : Finset V) (a : V) (ds : List V)
    (h : ∀ x ∈ T, x-a ∈ ds) : T.card ≤ ds.length := by
  have hinj : Function.Injective (fun x : V => x-a) := fun _ _ he => sub_left_inj.mp he
  calc
    T.card = (T.image fun x => x-a).card := (card_image_of_injective T hinj).symm
    _ ≤ ds.toFinset.card := card_le_card (by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact List.mem_toFinset.mpr (h x hx))
    _ ≤ ds.length := List.toFinset_card_le _

private theorem aux_of_completion (fuel : ℕ) {m n : ℕ} {ds : List V}
    {A X T : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) (hT : T ⊆ A.erase a)
    (hdis : ∀ x ∈ T, x ∉ X) (hm : TracksD m a X)
    (hcover : ∀ x ∈ T, x-a ∈ ds) (hsize : T.card = n) (hf : ds.length ≤ fuel) :
    packsAux fuel m ds n = true := by
  induction fuel generalizing m n ds X T with
  | zero =>
    have hlen : n ≤ ds.length := hsize ▸ completion_card_le T a ds hcover
    have : n = 0 := by omega
    simp [packsAux,this]
  | succ fuel ih =>
    have hlen : n ≤ ds.length := hsize ▸ completion_card_le T a ds hcover
    cases n with
    | zero => rfl
    | succ k =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
        have hk : k ≤ ds.length := by simpa using hlen
        have htail : ds.length ≤ fuel := by simpa using hf
        rw [packsAux,if_pos hk,Bool.or_eq_true]
        let z := a+d
        have hdir : z-a = d := by dsimp [z]; abel
        by_cases hz : z ∈ T
        · left
          have hzin := insert_subset (hT hz) hX
          have hfree := differenceBit_false hn ha hzin hm (hdis z hz)
          rw [hdir] at hfree
          simp only [hfree,Bool.not_false,Bool.true_and]
          have hup : TracksD (enlarged m d) a (insert z X) := by
            have h := tracksD_insert hm (hdis z hz)
            rw [hdir,show a-z = -d by dsimp [z]; abel] at h
            exact h
          have hnewdis (x : V) (hx : x ∈ T.erase z) : x ∉ insert z X := by
            exact fun h => (mem_insert.mp h).elim (mem_erase.mp hx).1
              (hdis x (mem_erase.mp hx).2)
          have hnewcover (x : V) (hx : x ∈ T.erase z) :
              x-a ∈ eligible (enlarged m d) ds := by
            obtain ⟨hneq,hxt⟩ := mem_erase.mp hx
            have hne : x-a ≠ d := fun e => hneq (sub_left_inj.mp (e.trans hdir.symm))
            have hmem := (List.mem_cons.mp (hcover x hxt)).resolve_left hne
            have hbit := differenceBit_false hn ha (insert_subset (hT hxt) hzin) hup (hnewdis x hx)
            simp [eligible,hmem,hbit]
          have hcnt := card_erase_of_mem hz
          have hs : (T.erase z).card = k := by omega
          exact ih hzin ((erase_subset _ _).trans hT) hnewdis hup hnewcover hs
            ((List.length_filter_le ..).trans htail)
        · right
          have hnewcover (x : V) (hx : x ∈ T) : x-a ∈ ds := by
            apply (List.mem_cons.mp (hcover x hx)).resolve_left
            intro he
            exact hz ((sub_left_inj.mp (he.trans hdir.symm)) ▸ hx)
          exact ih hX hT hdis hm hnewcover hsize htail

/-- Every collision-free full set passes a single-center packing check. The
prefix row tracks exactly its centered differences, and the global candidate
mask covers all points still needed for this completion. -/
theorem packs_of_completion {A W : Finset V} {a : V} {m pool : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ W) (hW : W ⊆ A) (hm : TracksD m a (W.erase a))
    (hp : pool < 2^330) (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    packs m (rot pool (-a).val) (A.card-W.card) = true := by
  have hX : W.erase a ⊆ A.erase a := erase_subset_erase _ hW
  have hT : A \ W ⊆ A.erase a := by
    intro x hx
    obtain ⟨hxA,hxW⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun e => hxW (e ▸ ha),hxA⟩
  have hdis (x : V) (hx : x ∈ A \ W) : x ∉ W.erase a :=
    fun h => (mem_sdiff.mp hx).2 ((mem_erase.mp h).2)
  apply aux_of_completion _ hn (hW ha) hX hT hdis hm _ (card_sdiff_of_subset hW) le_rfl
  intro x hx
  have hbit := differenceBit_false hn (hW ha) (insert_subset (hT hx) hX) hm (hdis x hx)
  have hpool : (x-a) ∈ maskSteps (rot pool (-a).val) := by
    rw [mem_maskSteps,testBit_rot _ hp,show x-a-(-a)=x by abel]
    exact hcover x hx
  simp [eligible,hpool,hbit]

theorem packs_of_bad {A W : Finset V} {a : V} {m pool : ℕ} (hA : Bad A)
    (ha : a ∈ W) (hW : W ⊆ A) (hm : TracksD m a (W.erase a))
    (hp : pool < 2^330) (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    packs m (rot pool (-a).val) (9-W.card) = true := by
  simpa only [hA.1] using packs_of_completion hA.2.2.2.2 ha hW hm hp hcover


/-- An absolute-coordinate row stores the centered difference at bit (a+d). -/
def TracksAbsolute (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^330 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X (z-a)

theorem tracksAbsolute_rotate {m : ℕ} {a : V} {X : Finset V} (hm : TracksD m a X) :
    TracksAbsolute (rot m a.val) a X :=
  ⟨rot_lt m hm.1 a, fun z => (testBit_rot m hm.1 a z) ▸ hm.2 (z-a)⟩

theorem tracksAbsolute_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksAbsolute m a X) (hx : x ∉ X) :
    TracksAbsolute (enlarged m (x-a)) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _),?_⟩
  intro z
  simp only [enlarged,Nat.testBit_or,Bool.or_eq_true,testBit_rot _ hm.1,hm.2]
  rw [difference_insert hx]
  rw [show z-(x-a)-a = z-a-(x-a) by abel,show z-(-(x-a))-a = z-a-(a-x) by abel]

theorem absolute_bit_false {m : ℕ} {a x : V} {A X : Finset V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hin : insert x X ⊆ A.erase a) (hm : TracksAbsolute m a X) (hx : x ∉ X) :
    m.testBit x.val = false := by
  have hrel : TracksD (rot m (-a).val) a X := by
    refine ⟨rot_lt m hm.1 _,?_⟩
    intro z
    rw [testBit_rot m hm.1,hm.2,show z-(-a)-a=z by abel]
  have he := differenceBit_false hn ha hin hrel hx
  simpa only [testBit_rot m hm.1,show x-a-(-a)=x by abel] using he

abbrev FixedRow := V × ℕ

def RowsTrack (rs : List FixedRow) (W : Finset V) : Prop :=
  ∀ r ∈ rs, r.1 ∈ W ∧ TracksAbsolute r.2 r.1 (W.erase r.1)

def allowed (rs : List FixedRow) (x : V) : Bool :=
  rs.all fun r => !r.2.testBit x.val

def advanceRows (rs : List FixedRow) (x : V) : List FixedRow :=
  rs.map fun r => (r.1,enlarged r.2 (x-r.1))

theorem allowed_of_completion {A W : Finset V} {rs : List FixedRow} (hn : ¬ Collision A)
    (hW : W ⊆ A) (hr : RowsTrack rs W) {x : V} (hx : x ∈ A) (hf : x ∉ W) :
    allowed rs x = true := by
  apply List.all_eq_true.mpr
  intro r h
  obtain ⟨ha,hm⟩ := hr r h
  have hin : insert x (W.erase r.1) ⊆ A.erase r.1 := insert_subset
    (mem_erase.mpr ⟨fun e => hf (e ▸ ha),hx⟩) (erase_subset_erase _ hW)
  simp [absolute_bit_false hn (hW ha) hin hm (fun h => hf (mem_erase.mp h).2)]

theorem advanceRows_tracks {W : Finset V} {rs : List FixedRow} (hr : RowsTrack rs W)
    {x : V} (hx : x ∉ W) : RowsTrack (advanceRows rs x) (insert x W) := by
  intro t ht
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp ht
  obtain ⟨ha,hm⟩ := hr r hr'
  have hne : r.1 ≠ x := fun e => hx (e ▸ ha)
  refine ⟨mem_insert_of_mem ha,?_⟩
  simpa only [erase_insert_of_ne hne.symm] using
    tracksAbsolute_insert hm (fun h => hx (mem_erase.mp h).2)

/-- Fixed centers all see the same candidate at each stage. Only the given
rows are maintained. The selector certifies the common packing decision. -/
def fixedAux : ℕ → List FixedRow → List V → ℕ → Bool
  | 0, _, _, n => decide (n = 0)
  | _+1, _, _, 0 => true
  | _+1, _, [], _+1 => false
  | fuel+1, rs, x::xs, k+1 =>
    if k ≤ xs.length then
      let next := advanceRows rs x
      (allowed rs x && fixedAux fuel next (xs.filter (allowed next)) k) ||
        fixedAux fuel rs xs (k+1)
    else false

def fixedPacks (rs : List FixedRow) (pool n : ℕ) : Bool :=
  let xs := (maskSteps pool).filter (allowed rs)
  fixedAux xs.length rs xs n

private theorem fixedAux_of_completion (fuel : ℕ) {rs : List FixedRow} {xs : List V}
    {n : ℕ} {A W T : Finset V} (hn : ¬ Collision A) (hW : W ⊆ A) (hT : T ⊆ A)
    (hdis : ∀ x ∈ T, x ∉ W) (hr : RowsTrack rs W)
    (hcover : ∀ x ∈ T, x ∈ xs) (hsize : T.card = n) (hf : xs.length ≤ fuel) :
    fixedAux fuel rs xs n = true := by
  induction fuel generalizing rs xs n W T with
  | zero =>
    have hlen := completion_card_le T 0 xs (by simpa using hcover)
    have : n=0 := by omega
    simp [fixedAux,this]
  | succ fuel ih =>
    have hlen := completion_card_le T 0 xs (by simpa using hcover)
    cases n with
    | zero => rfl
    | succ k =>
      cases xs with
      | nil => simp at hlen; simp [hlen] at hsize
      | cons x xs =>
        have hk : k ≤ xs.length := by simpa only [hsize,List.length_cons,Nat.add_le_add_iff_right] using hlen
        have htail : xs.length ≤ fuel := by simpa using hf
        rw [fixedAux,if_pos hk,Bool.or_eq_true]
        by_cases hx : x ∈ T
        · left
          have hfree := allowed_of_completion hn hW hr (hT hx) (hdis x hx)
          simp only [hfree,Bool.true_and]
          have hwin := insert_subset (hT hx) hW
          have hr' := advanceRows_tracks hr (hdis x hx)
          have hdis' (y : V) (hy : y ∈ T.erase x) : y ∉ insert x W :=
            fun h => (mem_insert.mp h).elim (mem_erase.mp hy).1 (hdis y (mem_erase.mp hy).2)
          have hcover' (y : V) (hy : y ∈ T.erase x) : y ∈ xs.filter (allowed (advanceRows rs x)) := by
            have hyT := (mem_erase.mp hy).2
            exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hcover y hyT)).resolve_left (mem_erase.mp hy).1,
              allowed_of_completion hn hwin hr' (hT hyT) (hdis' y hy)⟩
          have hc := card_erase_of_mem hx
          exact ih hwin ((erase_subset _ _).trans hT) hdis' hr' hcover' (by omega)
            ((List.length_filter_le ..).trans htail)
        · right
          exact ih hW hT hdis hr (fun y hy =>
            (List.mem_cons.mp (hcover y hy)).resolve_left (fun e => hx (e ▸ hy))) hsize htail

/-- Every collision-free completion passes the simultaneous relaxation for
any list of fixed centers with exact absolute-coordinate rows. -/
theorem fixedPacks_of_completion {rs : List FixedRow} {pool : ℕ} {A W : Finset V}
    (hn : ¬ Collision A) (hW : W ⊆ A) (hr : RowsTrack rs W)
    (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    fixedPacks rs pool (A.card-W.card) = true := by
  have hT : A \ W ⊆ A := sdiff_subset
  have hf (x : V) (hx : x ∈ A \ W) : x ∉ W := (mem_sdiff.mp hx).2
  apply fixedAux_of_completion _ hn hW hT hf hr _ (card_sdiff_of_subset hW) le_rfl
  intro x hx
  exact List.mem_filter.mpr ⟨mem_maskSteps.mpr (hcover x hx),
    allowed_of_completion hn hW hr (hT hx) (hf x hx)⟩

theorem fixedPacks_of_bad {rs : List FixedRow} {pool : ℕ} {A W : Finset V}
    (hA : Bad A) (hW : W ⊆ A) (hr : RowsTrack rs W)
    (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    fixedPacks rs pool (9-W.card) = true := by
  simpa only [hA.1] using fixedPacks_of_completion hA.2.2.2.2 hW hr hcover

/-- The two absolute rows for the initial pair `{0,g}`. -/
def pairRows (g : V) : List FixedRow :=
  let m := enlarged 1 g
  [(0,m),(g,rot m g.val)]

theorem pairRows_track {g : V} (hg : g ≠ 0) : RowsTrack (pairRows g) {0,g} := by
  have hfirst : TracksD (enlarged 1 g) 0 {g} := by
    simpa [enlarged] using tracksD_insert (x := g) (tracksD_empty 0) (notMem_empty _)
  have hsecond : TracksD (enlarged 1 g) g {0} := by
    simpa [enlarged,Nat.or_right_comm] using
      tracksD_insert (x := 0) (tracksD_empty g) (notMem_empty _)
  have e0 : ({0,g} : Finset V).erase 0 = {g} := by
    ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have eg : ({0,g} : Finset V).erase g = {0} := by
    ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  intro r hr
  simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · constructor
    · simp
    · change TracksAbsolute (enlarged 1 g) 0 (({0,g} : Finset V).erase 0)
      simpa only [e0,TracksAbsolute,TracksD,sub_zero] using hfirst
  · constructor
    · simp
    · change TracksAbsolute (rot (enlarged 1 g) g.val) g (({0,g} : Finset V).erase g)
      simpa only [eg] using tracksAbsolute_rotate hsecond

/-- A covered normalized bad nine-set forces the two-anchor search to find
seven further directions, even when no new centers are ever created. -/
theorem two_anchors_of_bad {g : V} {pool : ℕ} {A : Finset V} (hg : g ≠ 0)
    (hA : Bad A) (hgA : g ∈ A)
    (hcover : ∀ x ∈ A \ {0,g}, pool.testBit x.val = true) :
    fixedPacks (pairRows g) pool 7 = true := by
  have hW : ({0,g} : Finset V) ⊆ A :=
    insert_subset hA.2.1 (singleton_subset_iff.mpr hgA)
  simpa [hg,hg.symm] using fixedPacks_of_bad hA hW (pairRows_track hg) hcover

end Mod330.Packing
end

-- OutsidePrefix
section
namespace Mod330.OutsidePrefix
open Finset OutsideModel

def rows (s : Frame) : List Packing.FixedRow := [(0,s.zeroMask),(3,s.threeMask)]

structure Live (A : Finset V) (s : Frame) (W : Finset V) : Prop where
  points : CliqueSound.points s.points = W
  sub : W ⊆ A
  bounds : ∀ n ∈ s.points, n < 330
  nodup : (s.points.map (fun n : ℕ => (n : V))).Nodup
  tracks : Packing.RowsTrack (rows s) W

private theorem shift_val (m : ℕ) (d : V) : shift m d.val = Packing.enlarged m d := by
  have h : (330-d.val)%330 = (-d).val := by simpa using (raw_sub_val (0 : V) d)
  change (m ||| Bits.rot m d.val ||| Bits.rot m ((330-d.val)%330)) = _
  rw [h]
  rfl

private theorem rows_step (s : Frame) (b : V) :
    rows (advance s b.val) = Packing.advanceRows (rows s) b := by
  have h3 : (b.val+327)%330 = (b-(3:V)).val := by
    rw [← raw_sub_val b (3:V),show (3:V).val = 3 by decide]
    congr 1
  simp only [rows,advance,Packing.advanceRows,List.map_cons,List.map_nil,sub_zero,h3,shift_val]

theorem advance_live {A : Finset V} {s : Frame} {W : Finset V} (b : V)
    (live : Live A s W) (hb : b ∈ A) (hf : b ∉ W) :
    Live A (advance s b.val) (insert b W) := by
  constructor
  · simp [advance,live.points]
  · exact insert_subset hb live.sub
  · intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact b.val_lt
    · exact live.bounds n hn
  · change (((b.val : ℕ) : V) :: s.points.map (fun n : ℕ => (n : V))).Nodup
    rw [ZMod.natCast_zmod_val,List.nodup_cons]
    refine ⟨?_,live.nodup⟩
    intro h
    exact hf (live.points ▸ (show b ∈ CliqueSound.points s.points from List.mem_toFinset.mpr h))
  · rw [rows_step]
    exact Packing.advanceRows_tracks live.tracks hf

theorem seed_live {A : Finset V} (hA : Bad A) (h3 : (3 : V) ∈ A) :
    Live A start {0,3} := by
  constructor
  · rfl
  · exact insert_subset hA.2.1 (singleton_subset_iff.mpr h3)
  · decide
  · decide
  · exact Packing.pairRows_track (by decide : (3:V) ≠ 0)

private theorem mem_trim {A W : Finset V} {s : Frame} (hA : Bad A)
    (live : Live A s W) (b y : V) (hb : b ∈ A) (hy : y ∈ A) (hf : y ∉ W)
    (hban : s.banned.testBit y.val = false) {tail : List ℕ} (hin : y.val ∈ tail) :
    y.val ∈ trim s b.val tail := by
  have ha := Packing.allowed_of_completion hA.2.2.2.2 live.sub live.tracks hy hf
  have hr := raw_gcd_ne_one (hA.2.2.2.1 b hb y hy)
  have hgcd : (y.val+330-b.val).gcd 330 ≠ 1 := by rwa [Nat.gcd_comm,Nat.gcd_rec]
  have hs : s.zeroMask.testBit y.val = false ∧ s.threeMask.testBit y.val = false := by
    simpa [Packing.allowed,rows] using ha
  apply List.mem_filter.mpr
  exact ⟨hin,by simp [hgcd,Nat.testBit_or,hs.1,hs.2,hban]⟩

theorem trim_safe {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    {s : Frame} {W : Finset V} (b y : V) (tail : List ℕ)
    (live : Live A s W) (hb : b ∈ A) (hf : b ∉ W) (hy : y ∈ A)
    (hyf : y ∉ insert b W) (hin : y.val ∈ tail) :
    y.val ∈ trim (advance s b.val) b.val tail := by
  have live' := advance_live b live hb hf
  apply mem_trim hA live' b y hb hy hyf _ hin
  change (cap (advance s b.val).points b.val).testBit y.val = false
  exact OutsideModel.cap_fresh hA he live'.nodup live'.bounds
    (live'.points.symm ▸ live'.sub) hy (fun hh => hyf (live'.points ▸ hh)) b.val

theorem pool_covers {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (h3 : (3:V) ∈ A)
    (y : V) (hy : y ∈ A \ {0,3}) : y.val ∈ pool := by
  obtain ⟨hyA,hf⟩ := mem_sdiff.mp hy
  have li := seed_live hA h3
  have hc (b : ℕ) : (cap start.points b).testBit y.val = false :=
    OutsideModel.cap_fresh hA he li.nodup li.bounds (li.points.symm ▸ li.sub) hyA
      (fun hh => hf (li.points ▸ hh)) b
  have hb : start.banned.testBit y.val = false := by
    change ((cap start.points 0) ||| (cap start.points 3)).testBit y.val = false
    simp only [Nat.testBit_or,hc,Bool.false_or]
  apply mem_trim hA li (0 : V) y hA.2.1 hyA hf hb
  apply mem_trim hA li (3 : V) y h3 hyA hf hb
  exact List.mem_range.mpr y.val_lt

theorem trim_bounded (s : Frame) (b : ℕ) (tail : List ℕ)
    (ht : ∀ n ∈ tail, n < 330) (n : ℕ) (hn : n ∈ trim s b tail) : n < 330 :=
  ht n (List.mem_filter.mp hn).1

theorem pool_bounded (n : ℕ) (hn : n ∈ pool) : n < 330 :=
  List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hn).1).1

end Mod330.OutsidePrefix
end

-- CliqueQuadSort
section
namespace Mod330.CliqueGraph
open Finset CliqueSound

/-- Sort the four omitted residues by their canonical representatives. -/
theorem sorted_outsiders {xs : List ℕ} {A : Finset V} (ha : Bad A)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ [a,b,c,d].Nodup ∧
      ∀ x ∈ [a,b,c,d], x < 330 ∧ (x:V) ∈ A \ points xs := by
  let T := A \ points xs
  let N := T.image ZMod.val
  have hcard : N.card = 4 := by
    rw [show N.card = T.card from card_image_of_injective _ (ZMod.val_injective 330),
      show T.card = A.card - (points xs).card from card_sdiff_of_subset hsub,ha.1,hw]
  obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp (N.length_sort (· ≤ ·) |>.trans hcard)
  have hs := N.sortedLT_sort
  simp [he,List.sortedLT_iff_pairwise] at hs
  refine ⟨a,b,c,d,by omega,by omega,by omega,he ▸ N.sort_nodup (· ≤ ·),?_⟩
  intro x hx
  have hsort : x ∈ N.sort := he ▸ hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((N.mem_sort (· ≤ ·)).mp hsort)
  exact ⟨v.val_lt,by simpa only [ZMod.natCast_zmod_val] using hv⟩

end Mod330.CliqueGraph
end

-- CliqueSoundRows
section
namespace Mod330.CliqueSound
open Finset Differences

private theorem rowAux_ok {A : Finset V} {a : V} (hn : ¬ Collision A) (ha : a ∈ A)
    (xs : List ℕ) {X : Finset V} {m : ℕ} (hm : TracksD m a X) (hX : X ⊆ A.erase a)
    (hnd : xs.Nodup) (hs : ∀ x ∈ xs, x < 330 ∧ (x : V) ∈ A ∧ (x : V) ∉ X) :
    ∃ r, CliqueGraph.rowAux a.val m xs = some r ∧ TracksD r a (X ∪ (points xs).erase a) := by
  induction xs generalizing X m with
  | nil => simpa only [CliqueGraph.rowAux, points_nil, Finset.erase_empty, Finset.union_empty]
      using (show ∃ r, some m = some r ∧ TracksD r a X from ⟨m,rfl,hm⟩)
  | cons x xs ih =>
    obtain ⟨hxlt,hxA,hxf⟩ := hs x (by simp)
    have ht := (List.nodup_cons.mp hnd).2
    have htail := fun y (hy : y ∈ xs) => hs y (List.mem_cons_of_mem _ hy)
    have hxval : (x : V).val = x := ZMod.val_natCast_of_lt hxlt
    by_cases he : x = a.val
    · have he' : (x : V) = a := by rw [he, ZMod.natCast_zmod_val]
      obtain ⟨r,hr,htk⟩ := ih hm hX ht htail
      refine ⟨r, by simpa [CliqueGraph.rowAux, he] using hr, ?_⟩
      simpa only [points_cons, he', Finset.erase_insert_eq_erase] using htk
    · have hxa : (x : V) ≠ a := fun e => he (hxval.symm.trans (congrArg ZMod.val e))
      have h := old_and_fresh_step hn ha hX hxA hxa hxf hm
      rw [hxval] at h
      obtain ⟨r,hr,htk⟩ := ih h.2 (insert_subset (mem_erase.mpr ⟨hxa,hxA⟩) hX) ht (by
        intro y hy
        obtain ⟨hylt,hyA,hyf⟩ := htail y hy
        have hyx := distinct_from_tail hnd hxlt (fun z hz => (htail z hz).1) hy
        exact ⟨hylt,hyA,by simpa [hyx] using hyf⟩)
      refine ⟨r, ?_, ?_⟩
      · simp only [CliqueGraph.rowAux, beq_iff_eq, he, ↓reduceIte, CliqueGraph.step,
          h.1, Bool.false_eq_true, CliqueGraph.rot, CliqueGraph.full] 
        exact hr
      · rw [points_cons, ← union_erase_cons _ _ _ _ hxa]
        exact htk

theorem signedRow_ok {A : Finset V} (hA : Bad A) {a : V} (ha : a ∈ A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) :
    ∃ r, CliqueGraph.signedRow a.val xs = some r ∧ TracksD r a ((points xs).erase a) := by
  simpa only [CliqueGraph.signedRow, Finset.empty_union] using
    rowAux_ok hA.2.2.2.2 ha xs (tracksD_empty a) (empty_subset _) hnd
      (fun x hx => ⟨hbs x hx,hmem x hx,notMem_empty _⟩)

theorem legalNine_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) : CliqueGraph.legalNine xs = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨r,hr,_⟩ := signedRow_ok hA (hmem x hx) hnd hbs hmem
  rw [ZMod.val_natCast_of_lt (hbs x hx)] at hr
  simp [hr]

end Mod330.CliqueSound
end

-- CliqueSoundMasks
section
namespace Mod330.CliqueSound
open Finset Bits Differences CliqueGraph

structure CoreOK (A X : Finset V) (m : Masks) : Prop where
  difference_lt : m.difference < 2^330
  pairSum_lt : m.pairSum < 2^330
  coordinate_clear : ∀ b ∈ A, b ∉ X → m.coordinate.testBit b.val = false
  difference_clear : ∀ b ∈ A, b ∉ X → ∀ c ∈ A, c ∉ X → c ≠ b →
    m.difference.testBit (c-b).val = false
  pairSum_clear : ∀ b ∈ A, b ∉ X → ∀ c ∈ A, c ∉ X → c ≠ b →
    m.pairSum.testBit (c+b).val = false

private theorem coreOK_zero (A X : Finset V) : CoreOK A X ⟨0,0,0⟩ := by
  constructor <;> simp

private theorem coreOK_add {A X : Finset V} (hA : Bad A) (hX : X ⊆ A)
    {a : V} (ha : a ∈ X) {m : Masks} (hm : CoreOK A X m)
    {row : ℕ} (hr : TracksD row a (X.erase a)) : CoreOK A X (addBounds m a.val row) := by
  refine ⟨Nat.or_lt_two_pow hm.difference_lt hr.1, ?_, ?_, ?_, ?_⟩
  · change (m.pairSum ||| Bits.rot row ((2*a.val)%330)) < 2^330
    rw [raw_twice]
    exact Nat.or_lt_two_pow hm.pairSum_lt (rot_lt row hr.1 _)
  · intro b hb hbX
    have hba : b ≠ a := fun e => hbX (e ▸ ha)
    have h0 := candidateBit_false hA.2.2.2.2 (hX ha)
      (insert_subset (mem_erase.mpr ⟨hba,hb⟩) (erase_subset_erase _ hX)) hr
      (fun h => hbX (mem_erase.mp h).2)
    change (m.coordinate ||| Bits.rot row a.val).testBit b.val = false
    simp [Nat.testBit_or,hm.coordinate_clear b hb hbX,h0]
  · intro b hb hbX c hc hcX hcb
    have h0 := old_constraint hA.2.2.2.2 hX ha hb hbX hc hcX hcb hr
    change (m.difference ||| row).testBit (c-b).val = false
    simp [Nat.testBit_or,hm.difference_clear b hb hbX c hc hcX hcb,h0.2.1]
  · intro b hb hbX c hc hcX hcb
    have h0 := old_constraint hA.2.2.2.2 hX ha hb hbX hc hcX hcb hr
    change (m.pairSum ||| Bits.rot row ((2*a.val)%330)).testBit (c+b).val = false
    simp only [raw_twice, Nat.testBit_or, hm.pairSum_clear b hb hbX c hc hcX hcb,
      h0.2.2, Bool.false_or]

private theorem boundsAux_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A)
    (ys : List ℕ) (hys : ∀ y ∈ ys, y ∈ xs) (m : Masks) (hm : CoreOK A (points xs) m) :
    ∃ z, boundsAux xs m ys = some z ∧ CoreOK A (points xs) z := by
  induction ys generalizing m with
  | nil => exact ⟨m,rfl,hm⟩
  | cons y ys ih =>
    have hy := hys y (by simp)
    obtain ⟨r,hr,htr⟩ := signedRow_ok hA (hmem y hy) hnd hbs hmem
    have hyval := ZMod.val_natCast_of_lt (n := 330) (hbs y hy)
    have hyX : (y : V) ∈ points xs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)
    have had := coreOK_add hA (points_sub hmem) hyX hm htr
    rw [hyval] at hr had
    obtain ⟨z,hz,hzc⟩ := ih (fun t ht => hys t (List.mem_cons_of_mem _ ht)) _ had
    exact ⟨z, by simpa [boundsAux,hr] using hz,hzc⟩

theorem coreBounds_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) :
    ∃ m, coreBounds xs = some m ∧ CoreOK A (points xs) m :=
  boundsAux_ok hA hnd hbs hmem xs (fun _ h => h) _ (coreOK_zero _ _)

private theorem full_test (x : V) : CliqueGraph.full.testBit x.val = true := by
  exact (Nat.testBit_two_pow_sub_one 330 x.val).trans (decide_eq_true x.val_lt)

private theorem nonunit_mask_lt : nonunitMask < 2^330 := by decide

set_option maxRecDepth 10000 in
private theorem nonunit_mask_bits :
    ∀ z : Fin 330, z.val ≠ 0 → z.val.gcd 330 ≠ 1 → nonunitMask.testBit z.val = true := by decide

theorem pool_bit_of_ok {A X : Finset V} {m : Masks} (hm : CoreOK A X m) {b : V}
    (hb : b ∈ A) (hbX : b ∉ X) {pool : ℕ} (hp : pool.testBit b.val = true) :
    (allowedPool m pool).testBit b.val = true := by
  simp [allowedPool,Nat.testBit_and,Nat.testBit_xor,hp,full_test,hm.coordinate_clear b hb hbX]

theorem outgoing_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) {m : Masks} (hm : CoreOK A (points xs) m)
    {b : V} (hb : b ∈ A) (hbX : b ∉ points xs) :
    ∃ row, outgoing m xs b.val = some row ∧ ∀ c ∈ A, c ∉ points xs → c ≠ b →
      row.testBit c.val = true := by
  obtain ⟨r,hr,htr⟩ := signedRow_ok hA hb hnd hbs hmem
  rw [Finset.erase_eq_of_notMem hbX] at htr
  refine ⟨oldAdj m b.val &&& (CliqueGraph.full ^^^ CliqueGraph.rot r b.val),
    by simp [outgoing,hr],?_⟩
  intro c hc hcX hcb
  have hnew := fresh_constraint hA.2.2.2.2 (points_sub hmem) hb hbX hc hcX hcb htr
  have hg := raw_gcd_ne_one (hA.2.2.2.1 b hb c hc)
  rw [raw_sub_val] at hg
  have hnz : (c-b).val ≠ 0 := by simpa only [ne_eq, ZMod.val_eq_zero, sub_eq_zero] using hcb
  have hnon := nonunit_mask_bits ⟨(c-b).val,(c-b).val_lt⟩ hnz hg
  have hneg : step 0 b.val = (-b).val := by simpa only [step,Nat.zero_add] using raw_neg b
  change ((Bits.rot nonunitMask b.val &&& (CliqueGraph.full ^^^
    (Bits.rot m.difference b.val ||| Bits.rot m.pairSum (step 0 b.val)))) &&&
    (CliqueGraph.full ^^^ Bits.rot r b.val)).testBit c.val = true
  rw [hneg]
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,testBit_rot _ nonunit_mask_lt,
    testBit_rot _ hm.difference_lt,testBit_rot _ hm.pairSum_lt,sub_neg_eq_add,hnon,
    hm.difference_clear b hb hbX c hc hcX hcb,hm.pairSum_clear b hb hbX c hc hcX hcb,
    full_test,hnew]
  rfl

end Mod330.CliqueSound
end

-- FastBits
section
namespace Mod330.Fast

private theorem bit_le_log {m x : ℕ} (hm : m ≠ 0) (hx : m.testBit x = true) :
    x ≤ m.log2 := by
  apply (Nat.le_log2 hm).mpr
  exact le_of_not_gt (fun h => by simp [Nat.testBit_lt_two_pow h] at hx)

theorem mem_members {m x k : ℕ} (hmk : m < 2^k) (hbit : m.testBit x = true) :
    x ∈ members k m := by
  induction k generalizing m with
  | zero => have : m = 0 := by simpa using hmk
            simp [this] at hbit
  | succ k ih =>
    have hm : m ≠ 0 := fun e => by simp [e] at hbit
    have hhi := (Nat.log2_lt hm).mpr hmk
    have hx := bit_le_log hm hbit
    rw [members, if_neg hm, List.mem_cons]
    rcases lt_or_eq_of_le hx with hl | he
    · right
      apply ih
      · have hmod : m % 2^m.log2 < 2^m.log2 := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hpow : (2:ℕ)^m.log2 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        exact hmod.trans_le hpow
      · simpa [Nat.testBit_mod_two_pow, hl] using hbit
    · exact Or.inl he

theorem enough_of_card {m n : ℕ} (T : Finset ℕ) (hsize : n ≤ T.card)
    (hs : ∀ x ∈ T, m.testBit x = true) : enough n m = true := by
  induction n generalizing m T with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have hm : m ≠ 0 := fun e => by simpa [e] using hs t ht
    have sz : n ≤ (T.erase m.log2).card := by
      have := Finset.pred_card_le_card_erase (a := m.log2) (s := T)
      omega
    rw [enough, Bool.and_eq_true]
    refine ⟨by simpa using hm, ih (T.erase m.log2) sz ?_⟩
    intro x h
    have hx := hs x (Finset.mem_erase.mp h).2
    have hl := lt_of_le_of_ne (bit_le_log hm hx) (Finset.mem_erase.mp h).1
    simpa [Nat.testBit_mod_two_pow,hl] using hx

end Mod330.Fast
end

-- CliqueSound
section
namespace Mod330.Clique

theorem members_eq_fast (fuel mask : ℕ) : members fuel mask = Fast.members fuel mask := by
  induction fuel generalizing mask with
  | zero => rfl
  | succ k ih => simp only [members,Fast.members,ih]

theorem mem_members {m x k : ℕ} (hm : m < 2^k) (hb : m.testBit x = true) :
    x ∈ members k m := members_eq_fast k m ▸ Fast.mem_members hm hb

theorem bit_neighborsAfter {pool row x y : ℕ}
    (hxy : x < y) (hp : pool.testBit y = true) (he : row.testBit y = true) :
    (neighborsAfter pool row x).testBit y = true := by
  have hn : ¬ y < x+1 := by omega
  simp [neighborsAfter,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,hp,he,hn]

theorem neighborsAfter_le (pool row x : ℕ) : neighborsAfter pool row x ≤ pool :=
  Nat.and_le_left

/-- One increasing four-vertex witness with six directed edges suffices.
The adjacency masks may contain arbitrary bits at other vertices. -/
theorem four_of_witness {pool : ℕ} {adj : ℕ → ℕ} {leaf : ℕ → ℕ → ℕ → ℕ → Bool}
    {a b c d : ℕ} (hp : pool < 2^330) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpa : pool.testBit a = true) (hpb : pool.testBit b = true)
    (hpc : pool.testBit c = true) (hpd : pool.testBit d = true)
    (habEdge : (adj a).testBit b = true) (hacEdge : (adj a).testBit c = true)
    (hadEdge : (adj a).testBit d = true) (hbcEdge : (adj b).testBit c = true)
    (hbdEdge : (adj b).testBit d = true) (hcdEdge : (adj c).testBit d = true)
    (hleaf : leaf a b c d = true) : four pool adj leaf = true := by
  let pa := neighborsAfter pool (adj a) a
  let pab := neighborsAfter pa (adj b) b
  let pabc := neighborsAfter pab (adj c) c
  have hA : pa < 2^330 := (neighborsAfter_le ..).trans_lt hp
  have hAB : pab < 2^330 := (neighborsAfter_le ..).trans_lt hA
  have hABC : pabc < 2^330 := (neighborsAfter_le ..).trans_lt hAB
  have hab' : pa.testBit b = true := bit_neighborsAfter hab hpb habEdge
  have hac' : pa.testBit c = true := bit_neighborsAfter (hab.trans hbc) hpc hacEdge
  have had' : pa.testBit d = true := bit_neighborsAfter (hab.trans (hbc.trans hcd)) hpd hadEdge
  have hbc' : pab.testBit c = true := bit_neighborsAfter hbc hac' hbcEdge
  have hbd' : pab.testBit d = true := bit_neighborsAfter (hbc.trans hcd) had' hbdEdge
  have hcd' : pabc.testBit d = true := bit_neighborsAfter hcd hbd' hcdEdge
  exact List.any_eq_true.mpr ⟨a,mem_members hp hpa,List.any_eq_true.mpr
    ⟨b,mem_members hA hab',List.any_eq_true.mpr
      ⟨c,mem_members hAB hbc',List.any_eq_true.mpr ⟨d,mem_members hABC hcd',hleaf⟩⟩⟩⟩

end Mod330.Clique
end

-- CliqueBoardSound
section
namespace Mod330.CliqueGraph

private theorem selectedRow_mem {m : Masks} {xs vs : List ℕ} {x r : ℕ}
    (hx : x ∈ vs) (ho : outgoing m xs x = some r) : (x,r) ∈ buildRows m xs vs := by
  induction vs with
  | nil => simp at hx
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl | htail
    · simp [buildRows,ho]
    · cases hv : outgoing m xs v with
      | none => simpa [buildRows,hv] using ih htail
      | some s => simpa only [buildRows,hv] using List.mem_cons_of_mem (v,s) (ih htail)

private theorem lookup_selected {m : Masks} {xs vs : List ℕ} {x r : ℕ}
    (hx : x ∈ vs) (ho : outgoing m xs x = some r) : lookup x (buildRows m xs vs) = r := by
  induction vs with
  | nil => simp at hx
  | cons v vs ih =>
    by_cases he : x = v
    · subst v
      simp [buildRows,ho,lookup]
    · have ht := (List.mem_cons.mp hx).resolve_left he
      cases hv : outgoing m xs v <;> simp [buildRows,hv,lookup,he,ih ht]

private theorem poolOf_bit {rows : Rows} {x r : ℕ} (hx : (x,r) ∈ rows) :
    (poolOf rows).testBit x = true := by
  induction rows with
  | nil => simp at hx
  | cons p tail ih =>
    rcases p with ⟨v,s⟩
    rcases List.mem_cons.mp hx with he | ht
    · cases he
      simp [poolOf,Nat.testBit_or,Nat.shiftLeft_eq]
    · simp [poolOf,Nat.testBit_or,ih ht]

private theorem reverseMask_bit {rows : Rows} {x y r : ℕ} (hr : (x,r) ∈ rows)
    (he : r.testBit y = true) : (reverseMask y rows).testBit x = true := by
  induction rows with
  | nil => simp at hr
  | cons p tail ih =>
    rcases p with ⟨v,s⟩
    rcases List.mem_cons.mp hr with hrow | ht
    · cases hrow
      simp [reverseMask,he,Nat.testBit_or,Nat.shiftLeft_eq]
    · cases hvs : s.testBit y <;> simp [reverseMask,hvs,Nat.testBit_or,ih ht]

/-- Individually sound outgoing rows at four covered vertices survive the
board's mutual-edge test and reach the full nine-point leaf. -/
theorem board_of_four {xs : List ℕ} {pool : ℕ} {m : Masks} {a b c d : ℕ}
    (hcore : coreBounds xs = some m) (hpool : pool < 2^330)
    (hcoords : ∀ x ∈ [a,b,c,d], (allowedPool m pool).testBit x = true)
    (hout : ∀ x ∈ [a,b,c,d], ∃ r, outgoing m xs x = some r ∧
      ∀ y ∈ [a,b,c,d], y ≠ x → r.testBit y = true)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hlegal : legalNine (xs++[a,b,c,d]) = true) : board xs pool = true := by
  let p := allowedPool m pool
  let vs := Clique.members 330 p
  let rows := buildRows m xs vs
  have hp : p < 2^330 := Nat.lt_of_le_of_lt Nat.and_le_left hpool
  have hvs (x : ℕ) (hx : x ∈ [a,b,c,d]) : x ∈ vs := Clique.mem_members hp (hcoords x hx)
  have vertices (x : ℕ) (hx : x ∈ [a,b,c,d]) : (p &&& poolOf rows).testBit x = true := by
    obtain ⟨r,hr,_⟩ := hout x hx
    exact (by simpa only [Nat.testBit_and,Bool.and_eq_true] using
      And.intro (hcoords x hx) (poolOf_bit (selectedRow_mem (hvs x hx) hr)))
  have edges (x y : ℕ) (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) (hxy : x < y) :
      (mutualAdj rows x).testBit y = true := by
    obtain ⟨r,hr,he⟩ := hout x hx
    obtain ⟨s,hs,hf⟩ := hout y hy
    have hlook : lookup x rows = r := lookup_selected (hvs x hx) hr
    have hrev := reverseMask_bit (selectedRow_mem (hvs y hy) hs) (hf x hx hxy.ne)
    simp only [mutualAdj,Nat.testBit_and,hlook,Bool.and_eq_true]
    exact ⟨he y hy hxy.ne',hrev⟩
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  simp only [board,hcore]
  exact Clique.four_of_witness (Nat.lt_of_le_of_lt Nat.and_le_left hp) hab hbc hcd
    (vertices a ha) (vertices b hb) (vertices c hc) (vertices d hd)
    (edges a b ha hb hab) (edges a c ha hc (hab.trans hbc))
    (edges a d ha hd (hab.trans (hbc.trans hcd))) (edges b c hb hc hbc)
    (edges b d hb hd (hbc.trans hcd)) (edges c d hc hd hcd) hlegal

end Mod330.CliqueGraph
end

-- CliqueSoundBoard
section
namespace Mod330.CliqueSound

/-- A bounded distinct list of four increasing points of a bad set reaches a
true board whenever its core also consists of members and its start mask
covers the four outsiders. -/
theorem board_of_bad {A : Finset V} (hA : Bad A) {xs : List ℕ} {a b c d pool : ℕ}
    (hn : (xs ++ [a,b,c,d]).Nodup)
    (hr : ∀ x ∈ xs ++ [a,b,c,d], x < 330)
    (hm : ∀ x ∈ xs ++ [a,b,c,d], (x : V) ∈ A)
    (hpool : pool < 2^330) (hc : ∀ x ∈ [a,b,c,d], pool.testBit x = true)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : CliqueGraph.board xs pool = true := by
  obtain ⟨hxs,_,hdis⟩ := List.nodup_append.mp hn
  have hrx x (hx : x ∈ xs) := hr x (List.mem_append_left _ hx)
  have hrs x (hx : x ∈ [a,b,c,d]) := hr x (List.mem_append_right _ hx)
  have hmx x (hx : x ∈ xs) := hm x (List.mem_append_left _ hx)
  have hms x (hx : x ∈ [a,b,c,d]) := hm x (List.mem_append_right _ hx)
  have hf x (hx : x ∈ [a,b,c,d]) : (x : V) ∉ points xs := by
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact hdis y hy x hx (cast_inj_in_range (hrx y hy) (hrs x hx) he)
  obtain ⟨m,hcore,hok⟩ := coreBounds_ok hA hxs hrx hmx
  apply CliqueGraph.board_of_four hcore hpool _ _ hab hbc hcd (legalNine_ok hA hn hr hm)
  · intro x hx
    have hv := ZMod.val_natCast_of_lt (n := 330) (hrs x hx)
    rw [← hv]
    apply pool_bit_of_ok hok (hms x hx) (hf x hx)
    simpa only [hv] using hc x hx
  · intro x hx
    obtain ⟨r,hout,hy⟩ := outgoing_ok hA hxs hrx hmx hok (hms x hx) (hf x hx)
    rw [ZMod.val_natCast_of_lt (hrs x hx)] at hout
    refine ⟨r,hout,?_⟩
    intro y hys hyx
    have hyx' : (y : V) ≠ (x : V) :=
      fun he => hyx (cast_inj_in_range (hrs y hys) (hrs x hx) he)
    simpa only [ZMod.val_natCast_of_lt (hrs y hys)] using hy _ (hms y hys) (hf y hys) hyx'

end Mod330.CliqueSound
end

-- CliqueBad
section
namespace Mod330.CliqueGraph
open Finset CliqueSound

theorem board_of_bad_of_four {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true) : board xs pool = true := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,distinct,extra⟩ := sorted_outsiders ha hsub hw
  have coreMem {x : ℕ} (hx : x ∈ xs) : (x:V) ∈ points xs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have both : (xs++[a,b,c,d]).Nodup := by
    refine List.nodup_append'.mpr ⟨List.Nodup.of_map _ hn,distinct,?_⟩
    intro x hx hy
    exact (mem_sdiff.mp (extra x hy).2).2 (coreMem hx)
  apply board_of_bad ha both _ _ hbound _ hab hbc hcd
  · intro x hx
    exact (List.mem_append.mp hx).elim (hxs x) (fun h => (extra x h).1)
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hsub (coreMem h))
      (fun h => (mem_sdiff.mp (extra x h).2).1)
  · intro x hx
    obtain ⟨hxb,hxt⟩ := extra x hx
    simpa only [ZMod.val_natCast_of_lt hxb] using hm (x:V) hxt

end Mod330.CliqueGraph
end

-- OutsideEndpoint
section
namespace Mod330

/-- Every normalized counterexample yields an accepting leaf of the concrete
three-outsider, four-clique computation. -/
theorem positive_outside_count {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (h3 : (3:V) ∈ A) :
    0 < OutsideModel.count := by
  apply Outside.positive_at_seed hA (OutsidePrefix.Live A) OutsidePrefix.advance_live
    (OutsidePrefix.trim_safe hA he) OutsidePrefix.trim_bounded _
    (OutsidePrefix.seed_live hA h3) OutsidePrefix.pool_bounded (OutsidePrefix.pool_covers hA he h3)
  intro s W pool live hcard hsmall hc
  have hw : (CliqueSound.points s.points).card = 5 := by rw [live.points,hcard]
  have safe := CliqueGraph.board_of_bad_of_four hA live.bounds live.nodup
    (live.points.symm ▸ live.sub) hw (OutsideModel.mask_lt hsmall)
    (fun y hy => OutsideModel.mask_bit (hc y (by simpa only [live.points] using hy)))
  simp [OutsideModel.finish,safe]

/-- A zero certificate for this one closed numerical count implies the
literal registered modulus-330 statement. -/
theorem registered_of_outside_count (checked : OutsideModel.count = 0) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A :=
  registered_of_normalized_three fun _ hA he h3 _ =>
    (Nat.ne_of_gt (positive_outside_count hA he h3)) checked

end Mod330
end

-- CliqueForward
section
namespace Mod330.CliqueGraph

/-- At each core center a, every genuine pair b,c passes the two signed
difference tests. Checking the six forward edges is enough before legalNine. -/
def forward (xs : List Nat) (pool : Nat) : Bool := Id.run do
  let some m := coreBounds xs | return false
  return Clique.four (allowedPool m pool) (oldAdj m) fun a b c d =>
    legalNine (xs ++ [a,b,c,d])

/-- Additionally check each selected forward endpoint as a new center. -/
def forwardFresh (xs : List Nat) (pool : Nat) : Bool := Id.run do
  let some m := coreBounds xs | return false
  return Clique.four (allowedPool m pool) (fun b => (outgoing m xs b).getD 0) fun a b c d =>
    legalNine (xs ++ [a,b,c,d])

end Mod330.CliqueGraph
end

-- CliqueForwardSound
section
namespace Mod330.Clique

private theorem bit_of_mem_members {fuel mask x : ℕ} (h : x ∈ members fuel mask) :
    mask.testBit x = true := by
  induction fuel generalizing mask with
  | zero => simp [members] at h
  | succ n ih =>
    by_cases he : mask = 0
    · simp [members,he] at h
    · rw [members,if_neg he,List.mem_cons] at h
      rcases h with rfl | hh
      · exact Nat.testBit_log2 he
      · have hb := ih hh
        rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hb
        exact hb.2

private theorem neighborsAfter_iff {pool row x y : ℕ} :
    (neighborsAfter pool row x).testBit y = true ↔
      pool.testBit y = true ∧ row.testBit y = true ∧ x < y := by
  by_cases h : y < x+1
  · have he : ¬ x < y := by omega
    simp [neighborsAfter,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,h,he]
  · have he : x < y := by omega
    simp [neighborsAfter,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,h,he]

/-- Adding vertices or forward edges preserves every successful leaf. -/
theorem four_mono {p q : ℕ} {adj adj' : ℕ → ℕ} {leaf : ℕ → ℕ → ℕ → ℕ → Bool}
    (hq : q < 2^330) (hpool : ∀ x, p.testBit x = true → q.testBit x = true)
    (hadj : ∀ x y, (adj x).testBit y = true → (adj' x).testBit y = true)
    (h : four p adj leaf = true) : four q adj' leaf = true := by
  obtain ⟨a,ha,ha'⟩ := List.any_eq_true.mp h
  obtain ⟨b,hb,hb'⟩ := List.any_eq_true.mp ha'
  obtain ⟨c,hc,hc'⟩ := List.any_eq_true.mp hb'
  obtain ⟨d,hd,hl⟩ := List.any_eq_true.mp hc'
  have ab := neighborsAfter_iff.mp (bit_of_mem_members hb)
  have bc := neighborsAfter_iff.mp (bit_of_mem_members hc)
  have ac := neighborsAfter_iff.mp bc.1
  have cd := neighborsAfter_iff.mp (bit_of_mem_members hd)
  have bd := neighborsAfter_iff.mp cd.1
  have ad := neighborsAfter_iff.mp bd.1
  exact four_of_witness hq ab.2.2 bc.2.2 cd.2.2 (hpool _ (bit_of_mem_members ha))
    (hpool _ ab.1) (hpool _ ac.1) (hpool _ ad.1) (hadj _ _ ab.2.1)
    (hadj _ _ ac.2.1) (hadj _ _ ad.2.1) (hadj _ _ bc.2.1) (hadj _ _ bd.2.1)
    (hadj _ _ cd.2.1) hl

end Mod330.Clique

namespace Mod330.CliqueGraph

private theorem and_bit_left {p q i : ℕ} (h : (p &&& q).testBit i = true) :
    p.testBit i = true := by
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1

private theorem lookup_outgoing {m : Masks} {xs : List ℕ} (vs : List ℕ) (x y : ℕ)
    (hb : (lookup x (buildRows m xs vs)).testBit y = true) :
    ((outgoing m xs x).getD 0).testBit y = true := by
  induction vs with
  | nil => simp [lookup,buildRows] at hb
  | cons v vs ih =>
    cases ho : outgoing m xs v with
    | none => exact ih (by simpa only [buildRows,ho] using hb)
    | some r =>
      by_cases he : x = v
      · subst v
        simpa [buildRows,lookup,ho] using hb
      · exact ih (by simpa [buildRows,lookup,ho,he] using hb)

private theorem oldAdj_of_outgoing {m : Masks} {xs : List ℕ} {x y : ℕ}
    (h : ((outgoing m xs x).getD 0).testBit y = true) : (oldAdj m x).testBit y = true := by
  cases hr : signedRow x xs with
  | none => simp [outgoing,hr] at h
  | some r =>
    have ho : outgoing m xs x = some (oldAdj m x &&& (full ^^^ rot r x)) := by
      simp [outgoing,hr]
    rw [ho] at h
    exact and_bit_left h

theorem forwardFresh_of_board {xs : List ℕ} {pool : ℕ} (hp : pool < 2^330)
    (h : board xs pool = true) : forwardFresh xs pool = true := by
  cases hc : coreBounds xs with
  | none => simp [board,hc] at h
  | some m =>
    simp only [board,hc] at h
    simp only [forwardFresh,hc]
    apply Clique.four_mono (Nat.lt_of_le_of_lt Nat.and_le_left hp) _ _ h
    · intro x hx
      exact and_bit_left hx
    · intro x y hy
      apply lookup_outgoing (Clique.members 330 (allowedPool m pool)) x y
      exact and_bit_left hy

theorem forward_of_forwardFresh {xs : List ℕ} {pool : ℕ} (hp : pool < 2^330)
    (h : forwardFresh xs pool = true) : forward xs pool = true := by
  cases hc : coreBounds xs with
  | none => simp [forwardFresh,hc] at h
  | some m =>
    simp only [forwardFresh,hc] at h
    simp only [forward,hc]
    exact Clique.four_mono (Nat.lt_of_le_of_lt Nat.and_le_left hp) (fun _ h => h)
      (fun _ _ he => oldAdj_of_outgoing he) h

theorem forward_of_board {xs : List ℕ} {pool : ℕ} (hp : pool < 2^330)
    (h : board xs pool = true) : forward xs pool = true :=
  forward_of_forwardFresh hp (forwardFresh_of_board hp h)

open CliqueSound

theorem forward_of_bad_of_four {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true) : forward xs pool = true :=
  forward_of_board hbound (board_of_bad_of_four ha hxs hn hsub hw hbound hm)

theorem forwardFresh_of_bad_of_four {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true) : forwardFresh xs pool = true :=
  forwardFresh_of_board hbound (board_of_bad_of_four ha hxs hn hsub hw hbound hm)

end Mod330.CliqueGraph
end

-- OutsideAffineCount
section
namespace Mod330.OutsideAffineModel
open Finset

private theorem lower_le {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) (hp : x%3 ≠ 0) :
    lower xs ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · simp [lower,hp]
    · simp only [lower]
      split
      · exact ih hm
      · exact (min_le_right _ _).trans (ih hm)

abbrev Canonical (A : Finset V) (b : V) (child : Bool) : Prop :=
  ∀ (t s y : V) (u : Vˣ), t∈A → t.val%2=0 → (child=true → t.val%3=0) →
    s∈A → (u:V)*(s-t)=3 → y∈A → ((u:V)*(y-t)).val%3≠0 →
    b.val ≤ ((u:V)*(y-t)).val

abbrev Accepts (A : Finset V) (board : List ℕ → ℕ → Bool) : Prop :=
  ∀ {xs : List ℕ} {pool : ℕ}, (∀ n∈xs, n<330) →
    (xs.map (fun n : ℕ => (n:V))).Nodup → CliqueSound.points xs ⊆ A →
    (CliqueSound.points xs).card = 5 → (0:V)∈CliqueSound.points xs →
    (3:V)∈CliqueSound.points xs → pool < 2^330 →
    (∀ y ∈ A \ CliqueSound.points xs, pool.testBit y.val = true) → board xs pool = true

theorem positive_of_canonical {A : Finset V} {b : V} {child : Bool}
    (hA : Bad A) (he : (A.filter fun x => x.val%2=0).card ≤ 4) (h3 : (3:V)∈A)
    (hb : b∈A) (ho : b.val%3≠0) (hc : Canonical A b child) {board : List ℕ→ℕ→Bool}
    (hboard : Accepts A board) : 0 < count child board := by
  let Inv (s : OutsideModel.Frame) (W : Finset V) : Prop :=
    OutsidePrefix.Live A s W ∧ (0:V)∈W ∧ (3:V)∈W
  apply Outside.positive_at_seed hA Inv
    (fun b h hb hf => ⟨OutsidePrefix.advance_live b h.1 hb hf,mem_insert_of_mem h.2.1,
      mem_insert_of_mem h.2.2⟩)
    (fun b y tail h => OutsidePrefix.trim_safe hA he b y tail h.1)
    OutsidePrefix.trim_bounded _ (show Inv _ _ from ⟨OutsidePrefix.seed_live hA h3,by simp,by simp⟩)
    OutsidePrefix.pool_bounded (OutsidePrefix.pool_covers hA he h3)
  intro s W pool hInv hcard hsmall cover
  obtain ⟨live,h0W,h3W⟩ := hInv
  have hs : CliqueSound.points s.points ⊆ A := live.points.symm ▸ live.sub
  have hmember (n : ℕ) (hn : n∈s.points) : (n:V)∈A :=
    hs (List.mem_toFinset.mpr (List.mem_map.mpr ⟨n,hn,rfl⟩))
  have hk : min (lower s.points) (lower pool) ≤ b.val := by
    by_cases hw : b∈W
    · rw [←live.points] at hw
      obtain ⟨n,hn,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      have hv : n = b.val := by simpa [ZMod.val_natCast_of_lt (live.bounds n hn)] using congrArg ZMod.val heq
      exact (min_le_left _ _).trans (lower_le (hv ▸ hn) ho)
    · exact (min_le_right _ _).trans (lower_le (cover b (mem_sdiff.mpr ⟨hb,hw⟩)) ho)
  have hg := good_of_min b hk live.bounds hmember hc
  have hd := hboard live.bounds live.nodup hs (by rw [live.points,hcard])
    (live.points.symm ▸ h0W) (live.points.symm ▸ h3W)
    (OutsideModel.mask_lt hsmall) (fun y hy => OutsideModel.mask_bit (cover y
      (by simpa only [live.points] using hy)))
  simp [finish,hg,hd]

/-- A closed zero for the affine-pruned forward graph implies the original
registered gcd-330 leaf without any numerical assumption about its sectors. -/
theorem registered_of_count (hzero : count false CliqueGraph.forward = 0) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A := by
  intro A hcard h0 hgen hunit
  by_contra hn
  have hA : Bad A := ⟨hcard,h0,hgen,hunit,fun h => hn (collision_violation h)⟩
  obtain ⟨B,b,hB,he,h3,_,hb,ho,_,hmin⟩ := exists_affine_min_outsider hA
  have hcanon : Canonical B b false := fun t s y u ht ht2 _ hs eq hy hyo =>
    hmin t s y u ht ht2 hs eq hy hyo
  exact (Nat.ne_of_gt (positive_of_canonical hB he h3 hb ho hcanon
    (fun hs hd hsub hw _ _ => CliqueGraph.forward_of_bad_of_four hB hs hd hsub hw))) hzero

/-- The same concrete affine filter, restricted to origins divisible by three,
works inside each fixed outsider count and preserves that count exactly. -/
theorem child_positive {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val%2=0).card ≤ 4) (h3 : (3:V)∈A) (hm : CrossGcdMin A 3)
    {board : List ℕ→ℕ→Bool}
    (proof : ∀ B : Finset V, Bad B → outsideCount B = outsideCount A → Accepts B board) :
    0 < count true board := by
  obtain ⟨B,b,hB,heB,h3B,_,hn,hb,ho,_,hmin⟩ := exists_min_outsider_same_count hA he h3 hm
  have hcanon : Canonical B b true := by
    intro t s y u ht ht2 ht3 hs eq hy hyo
    apply hmin t s y u ht ht2 hs eq hy hyo
    rw [ht3 rfl]
    rfl
  exact positive_of_canonical hB heB h3B hb ho hcanon (proof B hB hn)

end Mod330.OutsideAffineModel
end

-- OutsideSectors
section
universe u v
variable {α : Type u} {σ : Type v}
namespace Mod330.OutsideSectors

def tailOf (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else tailOf x ys

theorem tailOf_split (before : List Nat) (x : Nat) (after : List Nat)
    (hn : (before ++ x :: after).Nodup) :
    tailOf x (before ++ x :: after) = after := by
  induction before with
  | nil => simp [tailOf]
  | cons y ys ih =>
    have h := List.nodup_cons.mp hn
    have hy : y ≠ x := by
      intro he
      exact h.1 (by simp [he])
    simpa [tailOf,hy] using ih h.2

theorem scan_zero (visit : Nat → List Nat → Nat) (xs : List Nat)
    (hz : ∀ pre x post, xs = pre ++ x :: post → visit x post = 0) :
    SuffixScan.scan visit xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h₁ := hz [] x xs rfl
    have h₂ := ih (fun p b q h => hz (x::p) b q (congrArg (x :: ·) h))
    simp [SuffixScan.scan,h₁,h₂]

/-- The closed computation assigned to an ordered pair of initial outsiders.
Tail lookup is only used on duplicate-free input lists. -/
def sector (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) (k : Nat) (s : σ)
    (outside inside : List Nat) (x y : Nat) : Nat :=
  let t := advance s x
  let xs := trim t x (tailOf x outside)
  let inner := trim t x inside
  let u := advance t y
  OutsideScan.count advance trim finish k u (trim u y (tailOf y xs)) (trim u y inner)

theorem zero_of_sectors (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) (k : Nat) (s : σ) (outside inside : List Nat)
    (hn : outside.Nodup)
    (htrim : ∀ t x (xs : List Nat), xs.Nodup → (trim t x xs).Nodup)
    (hsector : ∀ x ∈ outside, ∀ y ∈ trim (advance s x) x (tailOf x outside),
        sector advance trim finish k s outside inside x y = 0) :
    OutsideScan.count advance trim finish (k+2) s outside inside = 0 := by
  rw [OutsideScan.count]
  apply scan_zero
  intro pre x post he
  have hx : x ∈ outside := by simp [he]
  have hsplit : tailOf x outside = post := by
    subst outside
    exact tailOf_split pre x post hn
  have hp : post.Nodup := by
    subst outside
    exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  dsimp only
  split
  next =>
    rw [OutsideScan.count]
    apply scan_zero
    intro p y q hy
    have hmem : y ∈ trim (advance s x) x (tailOf x outside) := by
      rw [hsplit,hy]
      simp
    have ht : tailOf y (trim (advance s x) x post) = q := by
      have hd := htrim (advance s x) x post hp
      rw [hy] at hd ⊢
      exact tailOf_split p y q hd
    dsimp only
    split
    next =>
      have hv := hsector x hx y hmem
      simpa only [sector,hsplit,ht] using hv
    next => rfl
  next => rfl

/-- The first two branch indices can be computed without invoking the finish
function. They are the complete domain of the independently certified sectors. -/
def domain (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (s : σ) (outside : List Nat) : List (Nat × Nat) :=
  outside.flatMap fun x =>
    (trim (advance s x) x (tailOf x outside)).map fun y => (x,y)

theorem zero_of_domain (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) (k : Nat) (s : σ) (outside inside : List Nat)
    (hn : outside.Nodup)
    (htrim : ∀ t x (xs : List Nat), xs.Nodup → (trim t x xs).Nodup)
    (hdom : ∀ p ∈ domain advance trim s outside,
      sector advance trim finish k s outside inside p.1 p.2 = 0) :
    OutsideScan.count advance trim finish (k+2) s outside inside = 0 := by
  apply zero_of_sectors _ _ _ _ _ _ _ hn htrim
  intro x hx y hy
  apply hdom (x,y)
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩


end Mod330.OutsideSectors
end

-- PairView
section
namespace Mod330.PairView
open OutsideModel OutsideSectors

abbrev Data := Frame × List Nat × List Nat

def atPair (x y : Nat) : Data :=
  let t := advance start x
  let xx := trim t x (tailOf x outs)
  let u := advance t y
  (u, trim u y (tailOf y xx), trim u y (trim t x ins))

def run (v : Data) : Nat :=
  OutsideScan.count advance trim finish 1 v.1 v.2.1 v.2.2

set_option maxRecDepth 100000 in
theorem sector_eq (x y : Nat) : sector advance trim finish 1 start outs ins x y = run (atPair x y) :=
  rfl

def leaf (v : Data) (z : Nat) : Nat :=
  let t := advance v.1 z
  finish t (trim t z (tailOf z v.2.1) ++ trim t z v.2.2)

theorem clear_of_leaves (v : Data) (hn : v.2.1.Nodup)
    (h : ∀ z ∈ v.2.1, leaf v z = 0) : run v = 0 := by
  unfold run
  rw [OutsideScan.count]
  apply scan_zero
  intro pre z post he
  have hz : z ∈ v.2.1 := by rw [he]; simp
  have ht : tailOf z v.2.1 = post := by
    rw [he] at hn ⊢
    exact tailOf_split pre z post hn
  simpa only [leaf,ht,Nat.zero_le,if_true,OutsideScan.count] using h z hz


end Mod330.PairView
end

-- PairIndex
section
namespace Mod330.PairIndex
open OutsideModel OutsideSectors PairView

private theorem trim_nodup (s x) {xs : List Nat} (hn : xs.Nodup) : (trim s x xs).Nodup :=
  hn.filter _

private theorem tail_nodup (x) {xs : List Nat} (hn : xs.Nodup) : (tailOf x xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a ss ih =>
    rw [tailOf]
    split
    next => exact (List.nodup_cons.mp hn).2
    next => exact ih (List.nodup_cons.mp hn).2

private theorem outer_nodup : outs.Nodup := by
  exact (trim_nodup _ _ (trim_nodup _ _ List.nodup_range)).filter _

theorem pair_nodup (x y : Nat) : (atPair x y).2.1.Nodup := by
  exact trim_nodup _ _ (tail_nodup _ (trim_nodup _ _ (tail_nodup _ outer_nodup)))

def nth (x y i : Nat) : Nat := ((atPair x y).2.1[i]?).getD 0

/-- Enumerating a literal bounded finite index avoids placing all per-quintet
numbers in the submitted source. Only actual list indices must be checked. -/
theorem close (x y n : Nat) (hlen : (atPair x y).2.1.length = n)
    (checks : ∀ i : Fin n, leaf (atPair x y) (nth x y i.val) = 0) :
    sector advance trim finish 1 start outs ins x y = 0 := by
  rw [sector_eq]
  apply clear_of_leaves _ (pair_nodup x y)
  intro z hz
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
  have found := checks ⟨i,hlen ▸ hi⟩
  simpa only [nth, List.getElem?_eq_getElem hi, Option.getD_some, he] using found

def Below (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | k+1 => P k ∧ Below P k

theorem get_below {P : Nat → Prop} {n : Nat} (h : Below P n) :
    ∀ i : Fin n, P i.val := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    intro i
    by_cases hi : i.val = k
    · rw [hi]
      exact h.1
    · exact ih h.2 ⟨i.val,by omega⟩

theorem close_below (n x y : Nat) (hlen : (atPair x y).2.1.length = n)
    (checks : Below (fun i => leaf (atPair x y) (nth x y i) = 0) n) :
    sector advance trim finish 1 start outs ins x y = 0 :=
  close x y n hlen (get_below checks)


end Mod330.PairIndex
end

-- AllFacts
section
universe u v
variable {α : Type u} {σ : Type v}
namespace Mod330.AllFacts

/-- A right-nested conjunction for a literal finite list of independently
checked declarations. Looking up a proof never evaluates the predicate. -/
def Every (P : α → Prop) : List α → Prop
  | [] => True
  | x::xs => P x ∧ Every P xs

theorem get {P : α → Prop} {xs : List α} (h : Every P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    intro x hx
    cases List.mem_cons.mp hx with
    | inl e => exact e ▸ h.1
    | inr e => exact ih h.2 x e

theorem append {P : α → Prop} {xs ys : List α} (hx : Every P xs) (hy : Every P ys) :
    Every P (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a as ih => exact ⟨hx.1,ih hx.2⟩


end Mod330.AllFacts
end

-- MergeFacts
section
universe u v
variable {α : Type u} {σ : Type v}
namespace Mod330.MergeFacts
open AllFacts

/-- Executable merge with explicit structural fuel. At zero, concatenation
still preserves every supplied fact. -/
def aux (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | k+1, x::xs, y::ys =>
    if le x y then x :: aux le k xs (y::ys) else y :: aux le k (x::xs) ys

def merge (le : α → α → Bool) (xs ys : List α) : List α :=
  aux le (xs.length+ys.length) xs ys

theorem aux_facts (le : α → α → Bool) (P : α → Prop) (k : Nat) (xs ys : List α)
    (hx : Every P xs) (hy : Every P ys) : Every P (aux le k xs ys) := by
  induction k generalizing xs ys with
  | zero => exact AllFacts.append hx hy
  | succ k ih =>
    cases xs with
    | nil => exact hy
    | cons x xs =>
      cases ys with
      | nil => exact hx
      | cons y ys =>
        rw [aux]
        split
        next => exact ⟨hx.1,ih _ _ hx.2 hy⟩
        next => exact ⟨hy.1,ih _ _ hx hy.2⟩

theorem merge_facts (le : α → α → Bool) {P : α → Prop} {xs ys : List α}
    (hx : Every P xs) (hy : Every P ys) : Every P (merge le xs ys) :=
  aux_facts le P _ _ _ hx hy

end Mod330.MergeFacts
end

-- FinishIndex
section
namespace Mod330.FinishIndex
open OutsideModel OutsideSectors PairView PairIndex

abbrev Finish := Frame → List Nat → Nat

def leaf (f : Finish) (v : Data) (z : Nat) : Nat :=
  let t := advance v.1 z
  f t (trim t z (tailOf z v.2.1) ++ trim t z v.2.2)

def run (f : Finish) (v : Data) :=
  OutsideScan.count advance trim f 1 v.1 v.2.1 v.2.2

set_option maxRecDepth 100000 in
theorem sector_eq (f : Finish) (x y : Nat) :
    sector advance trim f 1 start outs ins x y = run f (atPair x y) := rfl

theorem clear_of_leaves (f : Finish) (v : Data) (hn : v.2.1.Nodup)
    (h : ∀ z ∈ v.2.1, leaf f v z = 0) : run f v = 0 := by
  unfold run
  rw [OutsideScan.count]
  apply scan_zero
  intro pre z post he
  have hz : z ∈ v.2.1 := by rw [he]; simp
  have ht : tailOf z v.2.1 = post := by
    rw [he] at hn ⊢
    exact tailOf_split pre z post hn
  simpa only [leaf,ht,Nat.zero_le,if_true,OutsideScan.count] using h z hz

theorem close_below (f : Finish) (n x y : Nat) (hlen : (atPair x y).2.1.length = n)
    (hc : Below (fun i => leaf f (atPair x y) (nth x y i) = 0) n) :
    sector advance trim f 1 start outs ins x y = 0 := by
  rw [sector_eq]
  apply clear_of_leaves _ _ (pair_nodup x y)
  intro z hz
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
  have h := get_below hc ⟨i,hlen ▸ hi⟩
  simpa only [nth, List.getElem?_eq_getElem hi, Option.getD_some, he] using h

end Mod330.FinishIndex
end

-- CompleteShape
section
namespace Mod330.CompleteShape
open OutsideModel OutsideSectors

theorem of_domain (f : FinishIndex.Finish) (keys : List (Nat × Nat))
    (he : domain advance trim start outs = keys)
    (hh : AllFacts.Every (fun p : Nat × Nat => sector advance trim f 1 start outs ins p.1 p.2 = 0) keys) :
    OutsideScan.count advance trim f 3 start outs ins = 0 := by
  apply OutsideSectors.zero_of_domain advance trim f 1 start outs ins
  · exact ((List.nodup_range.filter _).filter _).filter _
  · intro s b xs hn; exact hn.filter _
  · intro p hp
    apply AllFacts.get hh p
    rwa [←he]

end Mod330.CompleteShape
end

-- CliqueOutsideFirst
section
namespace Mod330.CliqueGraph

/-- Absolute coordinates whose representatives are not multiples of three. -/
def outsideThree : Nat :=
  1874786335528295935176430480386532598874145226479896374079231948351388285028036505620154151734046134

/-- First choose a marked fourth outsider, then three increasing neighbors.
The remaining neighbors may lie on either side of the marked vertex. -/
def firstMarked (marked : Nat) (xs : List Nat) (pool : Nat) : Bool :=
  if pool &&& marked == 0 then false else
  match coreBounds xs with
  | none => false
  | some m =>
    let p := allowedPool m pool
    (Clique.members 330 (p &&& marked)).any fun a =>
      let pa := p &&& oldAdj m a
      (Clique.members 330 pa).any fun b =>
        let pab := Clique.neighborsAfter pa (oldAdj m b) b
        (Clique.members 330 pab).any fun c =>
          let pabc := Clique.neighborsAfter pab (oldAdj m c) c
          (Clique.members 330 pabc).any fun d => legalNine (xs++[a,b,c,d])

end Mod330.CliqueGraph
end

-- FirstCache
section
namespace Mod330.FirstCache

open OutsideModel OutsideSectors PairView

/-- The first outsider's frame and its two ordered candidate lists. -/
def atFirst (x : Nat) : Data :=
  let t := advance start x
  (t,trim t x (tailOf x outs),trim t x ins)

def second (d : Data) (y : Nat) : Data :=
  let u := advance d.1 y
  (u,trim u y (tailOf y d.2.1),trim u y d.2.2)

set_option maxRecDepth 10000 in
theorem atPair_eq (x y : Nat) : atPair x y = second (atFirst x) y := rfl

end Mod330.FirstCache
end

-- FirstCacheClose
section
namespace Mod330.FirstCache
open OutsideModel OutsideSectors

/-- A computed first-stage value can be reused in every sector with that
first coordinate. -/
theorem close (f : FinishIndex.Finish) (x y : Nat) (d : PairView.Data)
    (hd : d = atFirst x) (h : FinishIndex.run f (second d y) = 0) :
    sector advance trim f 1 start outs ins x y = 0 := by
  rw [FinishIndex.sector_eq,atPair_eq,← hd]
  exact h

/-- Each checked leaf is indexed in the cached pair's own continuation list. -/
theorem close_below (f : FinishIndex.Finish) (n x y : Nat) (d : PairView.Data)
    (hd : d = atFirst x) (hlen : (second d y).2.1.length = n)
    (hc : PairIndex.Below
      (fun i => FinishIndex.leaf f (second d y) (((second d y).2.1[i]?).getD 0) = 0) n) :
    sector advance trim f 1 start outs ins x y = 0 := by
  have he : PairView.atPair x y = second d y := by rw [hd,atPair_eq]
  apply FinishIndex.close_below f n x y
  · simpa only [he] using hlen
  · simpa only [PairIndex.nth,he] using hc

end Mod330.FirstCache
end

-- FirstCacheLiterals
section
namespace Mod330.FirstCache

/-- Only the 58 first outsiders that start an actual ordered pair are stored. -/
def literal : Nat → PairView.Data
  | 5 => (⟨[5,0,3],897114555086782234605909116591211888133135899389794163377757475285332284827869031009644076513362221,546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763839,53919893334301279589334030174039302885649157123702173206177854259232⟩,[11,14,25,35,38,55,65,68,77,80,85,95,98,121,125,128,143,145,146,148,155,158,175,185,187,188,190,205,209,212,215,218,235,245,248,253,265,275,278,295,305,308,319],[9,15,21,27,30,33,39,45,51,57,60,63,69,75,81,87,90,93,99,105,111,117,120,123,126,129,135,141,147,150,153,159,165,171,177,180,183,189,192,195,201,207,210,213,219,231,237,240,243,249,255,258,261,267,270,273,279,285,291,297,300,303,309,315,321,324])
  | 8 => (⟨[8,0,3],351369867408989708553981070664891322852144893927669380656288344486755144890915370478777263301069097,615164266345222103729766251376831009005578902438715997744747983052799281024824478406613081037736299,431359146674410236714672241392314423085193256989617385649422834073856⟩,[14,28,35,38,58,65,68,77,80,85,88,95,98,124,125,128,143,146,148,155,158,178,185,188,190,208,209,212,215,218,238,245,248,253,256,268,275,278,298,305,308],[12,18,24,30,33,36,42,48,54,60,63,66,72,78,84,90,93,96,102,108,114,120,123,126,129,132,138,144,150,153,156,162,168,174,180,183,186,192,195,198,204,210,213,216,222,234,240,243,246,252,258,261,264,270,273,276,282,288,294,300,303,306,312,318,324])
  | 11 => (⟨[11,0,3],283151781449265642797490064924101252192021018244903782816104703136933002398796162912418911649548553,623708214488905744059346338201509217463989720528142608824536149484088159927947040606704929385498953,3450873173395281893717377931138515384681546055916939085195382672590848⟩,[25,35,38,55,65,68,77,80,85,88,95,98,115,125,128,143,145,146,155,158,175,185,187,188,205,209,212,215,218,235,245,248,253,256,265,275,278,295,305,308],[9,15,21,27,33,36,39,45,51,57,63,66,69,75,81,87,93,96,99,105,111,117,123,126,129,132,135,141,147,153,156,159,165,171,177,183,186,189,195,198,201,207,213,216,219,225,237,243,246,249,255,261,264,267,273,276,279,285,291,297,303,306,309,315,321])
  | 14 => (⟨[14,0,3],274624520704300134577928689206502493359505533784558083086081747968205234587281261966624117693237257,77963526811113218007418292275188652182998715066017826103067018685511019990993380075838116173334601,27606985387162255149739023449108123077452368447335512681563061380726784⟩,[25,28,35,38,58,65,68,77,80,88,95,98,118,125,128,143,146,148,155,158,178,185,188,190,208,209,212,215,218,238,245,248,256,268,275,278,298,305,308,328],[9,12,18,24,30,36,39,42,48,54,60,66,69,72,78,84,90,96,99,102,108,114,120,126,129,132,135,138,144,150,156,159,162,168,174,180,186,189,192,198,201,204,210,216,219,222,228,240,246,249,252,258,264,267,270,276,279,282,288,294,300,306,309,312,318,324])
  | 25 => (⟨[25,0,3],273406935412381580216499968775843686207569205890422505006606511554255336379261521297257352986099721,38068128325738875980184713024994459073729841340829016651888192717534677729977236365155636346953,56539106072908298546665520023773436062622450580143129971841149707728453632⟩,[35,55,58,65,77,80,85,88,95,115,118,121,124,125,143,145,146,148,155,175,178,185,187,190,205,208,209,212,215,235,238,253,256,265,268,275,278,295,298,319,322,325,328],[9,15,21,27,30,33,36,39,45,51,57,60,63,69,75,81,87,90,93,99,102,105,111,117,120,123,129,141,147,150,153,159,165,168,171,177,180,183,189,195,201,207,210,213,219,225,231,234,237,240,243,249,255,261,267,270,273,279,285,291,297,300,303,309,315,321])
  | 28 => (⟨[28,0,3],273406414949689626755304927187970297611449057240247923359894474020370526334839431764728925271359497,4758516040717359497523089128124307384216230167603627081486024089691834716247154545646865743945,452312848583266388373324160190187488500979604641145039774729197661827629056⟩,[38,55,58,68,80,85,88,98,115,118,121,124,128,143,145,146,148,158,175,178,187,188,190,205,208,212,215,218,235,238,253,256,265,268,278,295,298,319,322,325,328],[12,18,24,30,33,36,39,42,48,54,60,63,66,72,78,84,90,93,96,102,105,108,114,120,123,126,132,144,150,153,156,162,168,171,174,180,183,186,192,198,204,210,213,216,222,228,234,237,240,243,246,252,258,264,270,273,276,282,288,294,300,303,306,312,318,324])
  | 35 => (⟨[35,0,3],273406341178750030673193576427189136504632920098984338684523459771706049911132282913578443283103753,37175906568104371074399133813471151439189298184403336574109563200717458720680895201379614793,57896044618658097711785492504343998528125389394066565091165337300713936519168⟩,[55,65,68,77,80,85,95,98,115,121,125,128,143,146,155,158,175,178,185,187,188,190,205,209,212,215,218,235,245,248,253,265,275,278,305,308,319,325],[9,15,21,24,27,30,33,39,45,51,57,60,63,69,75,81,87,90,93,99,105,111,117,120,123,129,135,141,147,150,153,156,159,165,171,177,180,183,189,195,201,207,210,213,219,222,225,231,237,240,243,249,261,267,270,273,279,285,288,291,297,300,303,309,315,321])
  | 38 => (⟨[38,0,3],273406340670485683062391628144388478898582021516318152569634092547551865526323276966771528216608777,4646988321013046384299891726683893929898662273050417071763695400089682340085114369241776201,463168356949264781694283940034751988225003115152532520729322698405711492153344⟩,[58,65,68,77,80,88,95,98,115,118,124,125,128,143,146,155,158,178,185,188,190,208,209,212,215,218,238,245,248,253,256,268,275,278,305,308,322,328],[12,18,24,27,30,33,36,42,48,54,60,63,66,72,78,84,90,93,96,102,108,114,120,123,126,132,138,144,150,153,156,159,162,168,174,180,183,186,192,198,204,210,213,216,222,225,228,234,240,243,246,252,264,270,273,276,282,288,291,294,300,303,306,312,318,324])
  | 55 => (⟨[55,0,3],273406340597877044510739077132758050046955546505714776802046524262904481862054455341126997973663753,35453707283119555544280179799529220046223924812701546262845576477735331967767853137993,60708402882054035151229851285149999767316051248000957733569944841126329392581050369⟩,[65,77,80,85,88,95,115,118,121,124,125,143,145,148,155,175,178,185,187,190,205,208,209,215,235,238,245,253,256,265,268,295,298,305,308,319,322,325,328],[9,15,21,27,30,33,39,45,51,57,60,63,66,69,75,81,87,90,93,99,105,111,117,120,123,129,132,135,141,147,150,153,159,171,177,180,183,189,195,198,201,207,210,213,219,225,231,237,240,243,249,255,261,264,267,270,273,279,285,291,297,300,303,309,315,321])
  | 58 => (⟨[58,0,3],273406340597876559792084815732584593091372349817159457334324475608951669520188551109219464268218377,4431713410389944443035022474941152505777990601587693282855697059719505502806766256201,485667223056432281209838810281199998138528409984007661868559558729010635140648402952⟩,[68,80,85,88,98,115,118,121,124,128,143,145,146,148,158,175,178,187,188,190,205,208,212,218,235,238,245,248,253,256,265,268,295,298,308,319,322,325,328],[12,18,24,30,33,36,42,48,54,60,63,66,69,72,78,84,90,93,96,102,108,114,120,123,126,132,135,138,144,150,153,156,162,174,180,183,186,192,198,201,204,210,213,216,222,228,234,240,243,246,252,258,264,267,270,273,276,282,288,294,300,303,306,312,318,324])
  | 65 => (⟨[65,0,3],273406340597876491087543419306443935688069820822241460043698694159116840092268159540988634004979721,34622761018671440961211113085477753951390551574903853772310133615691168412577300553,62165404551223330269422781018352652903042670908695288378402595558843818700311659282432⟩,[77,80,85,95,98,115,121,125,128,143,145,146,155,158,185,187,188,190,205,208,209,212,215,218,235,245,248,253,275,278,295,305,308,319,325],[9,15,21,27,30,33,39,45,51,54,57,60,63,69,75,81,87,90,93,99,105,111,117,120,123,129,135,141,147,150,153,159,165,171,177,180,183,186,189,195,201,207,210,213,219,225,231,237,240,243,249,252,255,261,267,270,273,279,291,297,300,303,309,315,318,321])
  | 68 => (⟨[68,0,3],273406340597876490614185358504295328796511634106725292739530996845978214298967912688195176432140297,4327845127333930120151389135684719243923818946862981721538769353104395895016783945,497323236409786642155382248146821223224341367269562307027220764470750549602493274259456⟩,[77,80,88,95,98,118,124,125,128,143,145,146,148,155,158,185,188,190,208,209,212,215,218,238,245,248,253,256,275,278,298,305,308,322,328],[12,18,24,30,33,36,42,48,54,57,60,63,66,72,78,84,90,93,96,102,108,114,120,123,126,132,138,144,150,153,156,162,168,174,180,183,186,189,192,198,204,210,213,216,222,228,234,240,243,246,252,255,258,264,270,273,276,282,294,300,303,306,312,318,321,324])
  | 77 => (⟨[77,0,3],273406340597876490546694853741488984454551189516427089198116461877503371169658427722696109443776521,8452822514324082265920681905634217273288708880591761176259334645575594866114633,254629497041810760783555711051172466290862780042015901197937031409024281396476556420841472⟩,[85,88,95,98,115,121,125,128,143,145,146,155,158,175,185,188,205,209,212,215,218,235,245,248,265,275,278,295,305,308,319,322,325],[9,12,15,21,27,33,39,42,45,51,57,63,66,69,72,75,81,87,93,99,102,105,111,117,123,129,132,135,141,147,153,159,162,165,171,177,183,189,192,195,198,201,207,213,219,222,225,231,237,243,249,252,255,261,264,267,273,279,282,285,291,303,309,312,315,321])
  | 80 => (⟨[80,0,3],273406340597876490546579287808675959892321805193498496383833217810776530694498126795267516586262537,1056602814290510283240085238204277159161088610073970157891498558055698527158345,2037035976334486086268445688409379730326902240336127209583496251272194251171812451366731776⟩,[85,88,95,98,115,118,124,125,128,143,145,146,148,155,158,175,178,185,188,205,208,209,212,215,218,235,238,245,248,265,268,275,278,295,298,305,308,322,325,328],[12,15,18,24,30,36,42,45,48,54,60,66,69,72,75,78,84,90,96,102,105,108,114,120,126,132,135,138,144,150,156,162,165,168,174,180,186,192,195,198,201,204,210,216,222,225,228,234,240,246,252,255,258,264,267,270,276,282,285,288,294,306,312,315,318,324])
  | 85 => (⟨[85,0,3],273406340597876490546563294309045585957370417184521771485427947426542012933664101239421643587059721,33018837946578446351252663693883661223784019064811920095715904161475492577353,65185151242703554760590262029100151370460871690756070706671880040710216037497998443735416832⟩,[95,115,118,121,124,125,143,145,148,155,175,178,185,187,190,205,208,209,215,235,238,253,256,265,268,275,295,298,319,322,325,328],[9,15,21,27,30,33,39,45,51,57,60,63,69,75,81,87,90,93,96,99,105,111,117,120,123,129,135,141,147,150,153,159,162,165,171,177,180,183,189,201,207,210,213,219,225,228,231,237,240,243,249,255,261,267,270,273,279,285,291,294,297,300,303,309,315,321])
  | 88 => (⟨[88,0,3],273406340597876490546562842879620535080174208652010331669747153504406363684064676461339246422130697,4127354743322305793906582961735457652973002383104269936886691859971673423945,521481209941628438084722096232801210963686973526048565653375040325681728299983987549883334656⟩,[98,115,118,121,124,128,143,145,146,148,158,175,178,187,188,190,205,208,209,212,218,235,238,253,256,265,268,275,278,295,298,319,322,325,328],[12,18,24,30,33,36,42,48,54,60,63,66,72,78,84,90,93,96,99,102,108,114,120,123,126,132,138,144,150,153,156,162,165,168,174,180,183,186,192,204,210,213,216,222,228,231,234,240,243,246,252,258,264,270,273,276,282,288,294,297,300,303,306,312,318,324])
  | 95 => (⟨[95,0,3],273406340597876490546562778893530153984857335344388732499444183830175441346851680260843686009503753,32244958932205514014895179388558262913851581479458537457050353444134584393,66749594872528440074844428317798555003351932611334216403632005161687261222397950406385066835968⟩,[115,121,125,128,143,145,146,155,158,175,185,187,188,190,209,212,215,218,245,248,253,265,275,278,295,305,308,319,325],[9,15,18,21,27,30,33,39,45,51,57,60,63,69,75,81,84,87,90,93,99,105,111,117,120,123,129,135,141,147,150,153,159,165,171,177,180,183,189,195,201,207,210,213,216,219,225,231,237,240,243,249,255,261,267,270,273,279,282,285,291,297,300,303,309,321])
  | 98 => (⟨[98,0,3],273406340597876490546562778452681106083610073421993701796499183054863386098908538367119345024237577,4030619866525689251861897423569782864231450531575437518863236311052976201,533996758980227520598755426542388440026815460890673731229056041293498089779183603251080534687744⟩,[118,124,125,128,143,146,148,155,158,175,178,185,188,190,209,212,215,218,245,248,253,256,268,275,278,298,305,308,322,328],[12,18,21,24,30,33,36,42,48,54,60,63,66,72,78,84,87,90,93,96,102,108,114,120,123,126,132,138,144,150,153,156,162,168,174,180,183,186,192,198,204,210,213,216,219,222,228,234,240,243,246,252,258,264,270,273,276,282,285,288,294,300,303,306,312,324])
  | 115 => (⟨[115,0,3],273406340597876490546562778389703151156476916653815863804222632926629250531837172290985476954783753,30751189167218698515792064083632145274788040899377223212490838507593,53919893334301279589334030174039302885649157123702173206177854259232⟩,[121,124,125,143,145,148,155,175,178,185,187,190,205,208,209,235,238,245,253,256,265,268,275,295,298,305,319,322,325,328],[9,15,21,27,30,33,39,45,51,57,60,63,69,75,81,87,90,93,99,105,111,117,120,123,126,129,135,141,147,150,153,159,165,171,177,180,183,189,192,195,201,207,210,213,219,231,237,240,243,249,255,258,261,267,270,273,279,285,291,297,300,303,309,315,321,324])
  | 118 => (⟨[118,0,3],273406340597876490546562778389702730730062521085672093209596492176838922154120421090414015616647177,3843898645902337314474008010457003081005055321455104370638615216201,431359146674410236714672241392314423085193256989617385649422834073856⟩,[124,128,143,145,146,148,158,175,178,187,188,190,205,208,235,238,248,253,256,265,268,278,295,298,305,308,319,322,325,328],[12,18,24,30,33,36,42,48,54,60,63,66,72,78,84,90,93,96,102,108,114,120,123,126,129,132,138,144,150,153,156,162,168,174,180,183,186,192,195,198,204,210,213,216,222,234,240,243,246,252,258,261,264,270,273,276,282,288,294,300,303,306,312,318,324])
  | 121 => (⟨[121,0,3],273406340597876490546562778389702678176760721639654121885268245477566726958369057850626123772198921,480487330737792164309251001331004758378033587445499798947910123593,3450873173395281893717377931138515384681546055916939085195382672590848⟩,[125,143,145,146,148,155,175,178,185,187,190,205,208,235,238,245,253,256,265,268,275,295,298,305,308,319,322,325,328],[9,15,21,27,33,36,39,45,51,57,63,66,69,75,81,87,93,96,99,105,111,117,123,126,129,132,135,141,147,153,156,159,165,171,177,183,186,189,195,198,201,207,213,216,219,225,237,243,246,249,255,261,264,267,273,276,279,285,291,297,303,306,309,315,321])
  | 124 => (⟨[124,0,3],273406340597876490546562778389702671607597996708901875469727381795770469370605982727920963874193417,60060916342224020538656375357410580816467576539581495813154537545,27606985387162255149739023449108123077452368447335512681563061380726784⟩,[128,145,146,148,158,175,178,187,188,190,205,208,218,235,238,245,248,253,256,265,268,278,295,298,308,319,322,325,328],[9,12,18,24,30,36,39,42,48,54,60,66,69,72,78,84,90,96,99,102,108,114,120,126,129,132,135,138,144,150,156,159,162,168,174,180,186,189,192,198,201,204,210,216,219,222,228,240,246,249,252,258,264,267,270,276,279,282,288,294,300,306,309,312,318,324])
  | 125 => (⟨[125,0,3],273406340597876490546562778389702671138372087785276715011474644899438374031840152499176256896499721,30030458171112010269328187969806221485130364435724494107972730953,55213970774324510299478046898216246154904736894671025363126122761453568⟩,[143,145,146,155,158,175,185,187,188,190,209,212,215,218,245,248,253,265,268,275,278,295,305,308,319,325],[9,21,27,30,33,39,45,48,51,57,60,63,69,75,81,87,90,93,99,105,111,114,117,120,123,129,135,141,147,150,153,159,165,171,177,180,183,189,195,201,207,210,213,219,225,231,237,240,243,246,249,255,261,267,270,273,279,285,291,297,300,303,309,312,315,321])
  | 128 => (⟨[128,0,3],273406340597876490546562778389702670727799417477104699610506047248294713455461502969303900501311497,3753807271389001283666026552785553993055345296769896878148943945,441711766194596082395824375185729969239237895157368202905008982091628544⟩,[143,146,148,155,158,178,185,188,190,209,212,215,218,245,248,253,256,268,275,278,298,305,308,322,328],[12,24,30,33,36,42,48,51,54,60,63,66,72,78,84,90,93,96,102,108,114,117,120,123,126,132,138,144,150,153,156,162,168,174,180,183,186,192,198,204,210,213,216,222,228,234,240,243,246,249,252,258,264,270,273,276,282,288,294,300,303,306,312,315,318,324])
  | 143 => (⟨[143,0,3],273406340597876490546562778389702670669147968816443286013155038318867804544305171709192006946258953,114557106670807025687153125269507995350582605819618000896073,14474011154664524427946373126085999632031347348516641272791334325178484129792⟩,[145,148,155,158,175,178,185,188,205,208,209,212,215,218,235,238,245,248,265,268,275,278,295,298,305,308,319,325,328],[9,15,18,21,27,39,45,48,51,57,63,66,69,75,78,81,87,93,99,105,108,111,117,123,129,132,135,138,141,147,153,159,165,168,171,177,183,189,195,198,201,207,213,219,225,228,231,237,243,249,255,258,261,264,267,273,279,285,288,291,297,303,309,315,318,321])
  | 145 => (⟨[145,0,3],273406340597876490546562778389702670669146626350349487799756566311759925123230465550595422223859721,28639276667702137973600662427257311050325472547964641607753,57896044618658097711785492504343998528125389394066565091165337300713936519168⟩,[155,175,178,187,190,205,208,209,215,235,238,245,253,256,265,268,275,295,298,305,319,322,325,328],[9,15,21,24,27,30,33,39,45,51,57,60,63,69,75,81,87,90,93,99,105,111,117,120,123,129,135,141,147,150,153,156,159,165,171,177,180,183,189,195,201,207,210,213,219,222,225,231,237,240,243,249,261,267,270,273,279,285,288,291,297,300,303,309,315,321])
  | 146 => (⟨[146,0,3],273406340597876490546562778389702670669146402606000521786971845866277833511116515690516180902084617,14319638333851679469700140989437155065450450022878547017801,115792089237316195423570985008687997056250778788133130182330674601427873038336⟩,[148,155,158,178,185,188,208,209,212,215,218,238,245,248,268,275,278,298,305,308,322,328],[12,18,21,24,30,42,48,51,54,60,66,69,72,78,81,84,90,96,102,108,111,114,120,126,132,135,138,141,144,150,156,162,168,171,174,180,186,192,198,201,204,210,216,222,228,231,234,240,246,252,258,261,264,267,270,276,282,288,291,294,300,306,312,318,321,324])
  | 148 => (⟨[148,0,3],273406340597876490546562778389702670669146234797738799414073454866381594550422060293577886702501897,3579909583465972281924084126401786467801181250200767823945,463168356949264781694283940034751988225003115152532520729322698405711492153344⟩,[158,175,178,187,190,205,208,212,218,235,238,248,253,256,265,268,278,295,298,308,319,322,325,328],[12,18,24,27,30,33,36,42,48,54,60,63,66,72,78,84,90,93,96,102,108,114,120,123,126,132,138,144,150,153,156,159,162,168,174,180,183,186,192,198,204,210,213,216,222,225,228,234,240,243,246,252,264,270,273,276,282,288,291,294,300,303,306,312,318,324])
  | 155 => (⟨[155,0,3],273406340597876490546562778389702670669146179298652652884586215707776788380255422796800048700063753,27968044037558797935180118514512645680294568803612753993,59285549689505892056868344324448254492800398739524162653353305395931070995628032⟩,[185,187,188,190,205,209,212,215,218,235,245,248,253,275,278,295,298,305,308,319,325],[9,12,15,21,27,30,33,39,51,57,60,63,69,75,78,81,87,90,93,99,105,111,117,120,123,129,135,141,144,147,150,153,159,165,171,177,180,183,189,195,201,207,210,213,219,225,231,237,240,243,249,255,261,267,270,273,276,279,285,291,297,300,303,309,315,321])
  | 158 => (⟨[158,0,3],273406340597876490546562778389702670669146178916279973800711314394307201363550418566237871950266377,3496008786650919119252261307842667459150887212577456201,474284397516047136454946754595586035942403189916193301226826443167448567965024256⟩,[185,188,190,208,209,212,215,218,235,238,245,248,253,256,275,278,298,305,308,322,328],[12,15,18,24,30,33,36,42,54,60,63,66,72,78,81,84,90,93,96,102,108,114,120,123,126,132,138,144,147,150,153,156,162,168,174,180,183,186,192,198,204,210,213,216,222,228,234,240,243,246,252,258,264,270,273,276,279,282,288,294,300,303,306,312,318,324])
  | 175 => (⟨[175,0,3],273406340597876490546562778389702670669146179298652652884586215707776788380255422796800048700063753,437027353979919908744504611709027425306389798579077193,62165404551223330269422781018352652903042670908695288378402595558843818700311659282432⟩,[185,187,190,205,208,209,215,235,238,245,253,256,265,268,275,295,298,305,319,322,325,328],[9,15,21,27,30,33,39,45,51,54,57,60,63,69,75,81,87,90,93,99,105,111,117,120,123,129,135,141,147,150,153,159,165,171,177,180,183,186,189,195,201,207,210,213,219,225,231,237,240,243,249,252,255,261,267,270,273,279,291,297,300,303,309,315,318,321])
  | 178 => (⟨[178,0,3],273406340597876490546562778389702670669146182357657059248071067698758939214002700439760247579475977,3496008786650919119252261307842667459150887212577456201,497323236409786642155382248146821223224341367269562307027220764470750549602493274259456⟩,[187,188,190,205,208,212,218,235,238,248,253,256,265,268,278,295,298,308,319,322,325,328],[12,18,24,30,33,36,42,48,54,57,60,63,66,72,78,84,90,93,96,102,108,114,120,123,126,132,138,144,150,153,156,162,168,174,180,183,186,189,192,198,204,210,213,216,222,228,234,240,243,246,252,255,258,264,270,273,276,282,294,300,303,306,312,318,321,324])
  | 185 => (⟨[185,0,3],273406340597876490546562778389702670669146626350349487799756566311759925123230465550595422223859721,447488697958886817032521099757204000559125109916596961353,63657374260452690195888927762793116572715695010503975299484257852256070349119139105210368⟩,[187,190,205,209,212,215,218,235,245,248,253,265,275,278,305,308,319,325,328],[9,15,21,27,30,33,39,42,45,51,57,60,63,69,81,87,90,93,99,105,108,111,117,120,123,129,135,141,147,150,153,159,165,171,174,177,180,183,189,195,201,207,210,213,219,225,231,237,240,243,249,255,261,267,270,273,279,285,291,297,300,303,306,309,315,321])
  | 187 => (⟨[187,0,3],273406340597876490546562778389702670669147968816443286013155038318867804544305171709192006946258953,1789954791737870004160520269668889556202300616270193623113,254629497041810760783555711051172466290862780042015901197937031409024281396476556420841472⟩,[205,208,209,212,215,235,238,245,253,256,265,268,275,295,298,305,308,319,322,325,328],[9,12,15,21,27,33,39,42,45,51,57,63,66,69,72,75,81,87,93,99,102,105,111,117,123,129,132,135,141,147,153,159,162,165,171,177,183,189,192,195,198,201,207,213,219,222,225,231,237,243,249,252,255,261,264,267,273,279,282,285,291,303,309,312,315,321])
  | 188 => (⟨[188,0,3],273406340597876490546562778389702670669149758771235017320468025884047532063803281087007642708082697,3579909583465972281924084126401786467801181250200767823945,509258994083621521567111422102344932581725560084031802395874062818048562792953112841682944⟩,[190,208,209,212,215,218,238,245,248,253,256,265,268,275,278,305,308,322,328],[12,18,24,30,33,36,42,45,48,54,60,63,66,72,84,90,93,96,102,108,111,114,120,123,126,132,138,144,150,153,156,162,168,174,177,180,183,186,192,198,204,210,213,216,222,228,234,240,243,246,252,258,264,270,273,276,282,288,294,300,303,306,309,312,318,324])
  | 190 => (⟨[190,0,3],273406340597876490546562778389702670669160498499985405431432219941902813399340813228666599377993737,14319638333851679469700140989437155065450450022878547017801,2037035976334486086268445688409379730326902240336127209583496251272194251171812451366731776⟩,[205,208,212,215,218,235,238,245,248,253,256,265,268,275,278,295,298,305,308,319,322,325,328],[12,15,18,24,30,36,42,45,48,54,60,66,69,72,75,78,84,90,96,102,105,108,114,120,126,132,135,138,144,150,156,162,165,168,174,180,186,192,195,198,201,204,210,216,222,225,228,234,240,246,252,255,258,264,267,270,276,282,285,288,294,306,312,315,318,324])
  | 205 => (⟨[205,0,3],273406340597876490546562778389702671138372087785276715011474644899438374031840152499176256896499721,469225908923625160458277771576404708444316100530918026987438153,66749594872528440074844428317798555003351932611334216403632005161687261222397950406385066835968⟩,[209,215,235,238,245,253,256,265,268,275,295,298,305,319,322,325,328],[9,15,18,21,27,30,33,39,45,51,57,60,63,69,75,81,84,87,90,93,99,105,111,117,120,123,129,135,141,147,150,153,159,165,171,177,180,183,189,195,201,207,210,213,216,219,225,231,237,240,243,249,255,261,267,270,273,279,282,285,291,297,300,303,309,321])
  | 208 => (⟨[208,0,3],273406340597876490546562778389702674422953450250652838219244822027021810541217544868500910624473097,3753807271389001283666026552785553993055345296769896878148943945,533996758980227520598755426542388440026815460890673731229056041293498089779183603251080534687744⟩,[212,218,235,238,248,253,256,265,268,278,295,298,308,319,322,325,328],[12,18,21,24,30,33,36,42,48,54,60,63,66,72,78,84,87,90,93,96,102,108,114,120,123,126,132,138,144,150,153,156,162,168,174,180,183,186,192,198,204,210,213,216,219,222,228,234,240,243,246,252,258,264,270,273,276,282,285,288,294,300,303,306,312,324])
  | 209 => (⟨[209,0,3],273406340597876490546562778389702678176760721639654121885268245477566726958369057850626123772198921,7507614542778002567332048447956210755765471938599854533970493513,1067993517960455041197510853084776880053630921781347462458112082586996179558367206502161069375488⟩,[215,218,235,245,248,253,265,275,278,295,305,308,325],[9,15,21,24,27,33,39,45,51,54,57,63,66,69,75,81,84,87,93,105,111,114,117,123,129,132,135,141,144,147,153,159,165,171,174,177,183,189,195,198,201,204,207,213,219,225,231,234,237,243,249,255,261,264,267,273,279,285,291,294,297,303,309,315,321,324])
  | 212 => (⟨[212,0,3],273406340597876490546562778389702730730062521085672093209596492176838922154120421090414015616647177,60060916342224020538656375357410580816467576539581495813154537545,8543948143683640329580086824678215040429047374250779699664896660695969436466937652017288555003904⟩,[218,238,245,248,256,268,275,278,298,305,308,328],[12,18,24,27,30,36,42,48,54,57,60,66,69,72,78,84,87,90,96,108,114,117,120,126,132,135,138,144,147,150,156,162,168,174,177,180,186,192,198,201,204,207,210,216,222,228,234,237,240,246,252,258,264,267,270,276,282,288,294,297,300,306,312,318,324])
  | 215 => (⟨[215,0,3],273406340597876490546562778389703151156476916653815863804222632926629250531837172290985476954783753,480487330737792164309251001331004758378033587445499798947910123593,68351585149469122636640694597425720323432378994006237597319173285567755491735501216138308440031232⟩,[235,245,248,253,265,275,278,295,305,308,319],[9,15,21,27,30,33,39,45,51,57,60,63,69,72,75,81,87,90,93,99,111,117,120,123,129,135,138,141,147,150,153,159,165,171,177,180,183,189,195,201,204,207,210,213,219,225,231,237,240,243,249,255,261,267,270,273,279,285,291,297,300,303,309,315,321])
  | 218 => (⟨[218,0,3],273406340597876490546562778389706514567792081198966028561231779819403473405034412555840708482695177,3843898645902337314474008010457003081005055321455104370638615216201,546812681195752981093125556779405762587459031952049900778553386284542043933884009729106467520249856⟩,[238,245,248,253,256,268,275,278,295,298,305,308,322],[9,12,18,24,30,33,36,42,48,54,60,63,66,72,75,78,84,90,93,96,102,114,120,123,126,132,138,141,144,150,153,156,162,168,174,180,183,186,192,198,204,207,210,213,216,222,228,234,240,243,246,252,258,264,270,273,276,282,288,294,300,303,306,312,318,324])
  | 235 => (⟨[235,0,3],273406340597876490546562778893530153984857335344388732499444183830175441346851680260843686009503753,503827483315711156482737177946222858028954089591892383713441583170846793,55213970774324510299478046898216246154904736894671025363126122761453568⟩,[245,253,256,265,268,275,295,298,305,319,322,325,328],[9,21,27,30,33,39,45,48,51,57,60,63,69,75,81,87,90,93,99,105,111,114,117,120,123,129,135,141,147,150,153,159,165,171,177,180,183,189,195,201,207,210,213,219,225,231,237,240,243,246,249,255,261,267,270,273,279,285,291,297,300,303,309,312,315,321])
  | 238 => (⟨[238,0,3],273406340597876490546562782420322537194835430723548978123004190032691809832239172534233327644704777,4030619866525689251861897423569782864231450531575437518863236311052976201,441711766194596082395824375185729969239237895157368202905008982091628544⟩,[248,253,256,265,268,278,295,298,308,319,322,325,328],[12,24,30,33,36,42,48,51,54,60,63,66,72,78,84,90,93,96,102,108,114,117,120,123,126,132,138,144,150,153,156,162,168,174,180,183,186,192,198,204,210,213,216,222,228,234,240,243,246,249,252,258,264,270,273,276,282,288,294,300,303,306,312,315,318,324])
  | 245 => (⟨[245,0,3],273406340597876490546563294309045585957370417184521771485427947426542012933664101239421643587059721,515919342915288224238322870216932206621625297910273141488467200794353991753,56539106072908298546665520023773436062622450580143129971841149707728453632⟩,[253,256,265,275,278,295,305,308,319,322,325],[9,15,21,27,30,33,36,39,45,51,57,60,63,69,75,81,87,90,93,99,102,105,111,117,120,123,129,141,147,150,153,159,165,168,171,177,180,183,189,195,201,207,210,213,219,225,231,234,237,240,243,249,255,261,267,270,273,279,285,291,297,300,303,309,315,321])
  | 248 => (⟨[248,0,3],273406340597876490546566905744445992974940085444613290010874298803627226389933954890959331564453897,4127354743322305793906582961735457652973002383104269936886691859971673423945,452312848583266388373324160190187488500979604641145039774729197661827629056⟩,[253,256,268,275,278,298,305,308,322,325,328],[12,18,24,30,33,36,39,42,48,54,60,63,66,72,78,84,90,93,96,102,105,108,114,120,123,126,132,144,150,153,156,162,168,171,174,180,183,186,192,198,204,210,213,216,222,228,234,237,240,243,246,252,258,264,270,273,276,282,288,294,300,303,306,312,318,324])
  | 253 => (⟨[253,0,3],273406340597876490546694853741488984454551189516427089198116461877503371169658427722696109443776521,132075351786313785405010654775534644895136076259246356609091138626955667046473,14474011154664524427946373126085999632031347348516641272791334325178484129792⟩,[265,268,275,278,295,298,305,308,319,322,325,328],[9,15,18,21,27,39,45,48,51,57,63,66,69,75,78,81,87,93,99,105,108,111,117,123,129,132,135,138,141,147,153,159,165,168,171,177,183,189,195,198,201,207,213,219,225,228,231,237,243,249,255,258,261,264,267,273,279,285,288,291,297,303,309,315,318,321])
  | 256 => (⟨[256,0,3],273406340597876490547619381203993180952386264099855831712382414411318095046954407233636096486146057,1056602814290510283240085238204277159161088610073970157891498558055698527158345,115792089237316195423570985008687997056250778788133130182330674601427873038336⟩,[265,268,278,295,298,308,319,322,325,328],[12,18,21,24,30,42,48,51,54,60,66,69,72,78,81,84,90,96,102,108,111,114,120,126,132,135,138,141,144,150,156,162,168,171,174,180,186,192,198,201,204,210,216,222,228,231,234,240,246,252,258,261,264,267,270,276,282,288,291,294,300,306,312,318,321,324])
  | 265 => (⟨[265,0,3],273406340597876491087543419306443935688069820822241460043698694159116840092268159540988634004979721,540980640916741265018923641960589905490477368357872715192367378282048234434068553,59285549689505892056868344324448254492800398739524162653353305395931070995628032⟩,[275,295,298,305,319,322,325,328],[9,12,15,21,27,30,33,39,51,57,60,63,69,75,78,81,87,90,93,99,105,111,117,120,123,129,135,141,144,147,150,153,159,165,171,177,180,183,189,195,201,207,210,213,219,225,231,237,240,243,249,255,261,267,270,273,276,279,285,291,297,300,303,309,315,321])
  | 268 => (⟨[268,0,3],273406340597876494874407905723632790820535314546370798477040272664225846438688692364335198700044297,4327845127333930120151389135684719243923818946862981721538769353104395895016783945,474284397516047136454946754595586035942403189916193301226826443167448567965024256⟩,[278,295,298,308,319,322,325,328],[12,15,18,24,30,33,36,42,54,60,63,66,72,78,81,84,90,93,96,102,108,114,120,123,126,132,138,144,147,150,153,156,162,168,174,180,183,186,192,198,204,210,213,216,222,228,234,240,243,246,252,258,264,270,273,276,279,282,288,294,300,303,306,312,318,324])
  | 275 => (⟨[275,0,3],273406340597877044510739077132758050046955546505714776802046524262904481862054455341126997973663753,553964176298743055379377809367644063222248825198461660356962132485650242537122693193,60708402882054035151229851285149999767316051248000957733569944841126329392581050369⟩,[295,305,308,319,325],[9,15,21,27,30,33,39,45,51,57,60,63,66,69,75,81,87,90,93,99,105,111,117,120,123,129,132,135,141,147,150,153,159,171,177,180,183,189,195,198,201,207,210,213,219,225,231,237,240,243,249,255,261,264,267,270,273,279,285,291,297,300,303,309,315,321])
  | 278 => (⟨[278,0,3],273406340597880922259973168334145705691621120014157332543822913494526980596981707319435118109523977,4431713410389944443035022474941152505777990601587693282855697059719505502806766256201,485667223056432281209838810281199998138528409984007661868559558729010635140648402952⟩,[298,305,308,322,328],[12,18,24,30,33,36,42,48,54,60,63,66,69,72,78,84,90,93,96,102,108,114,120,123,126,132,135,138,144,150,153,156,162,174,180,183,186,192,198,201,204,210,213,216,222,228,234,240,243,246,252,258,264,267,270,273,276,282,288,294,300,303,306,312,318,324])
  | 295 => (⟨[295,0,3],273406341178750030673193576427189136504632920098984338684523459771706049911132282913578443283103753,580873540126630798037486465835486741237332784131302133970461925011210292510659048709816393,63657374260452690195888927762793116572715695010503975299484257852256070349119139105210368⟩,[305,319,322,325,328],[9,15,21,27,30,33,39,42,45,51,57,60,63,69,81,87,90,93,99,105,108,111,117,120,123,129,135,141,147,150,153,159,165,171,174,177,180,183,189,195,201,207,210,213,219,225,231,237,240,243,249,255,261,267,270,273,279,285,291,297,300,303,306,309,315,321])
  | 298 => (⟨[298,0,3],273406345244864811559609162689594397353040108760313827603638397564939524989604330488051047300333577,4646988321013046384299891726683893929898662273050417071763695400089682340085114369241776201,509258994083621521567111422102344932581725560084031802395874062818048562792953112841682944⟩,[308,319,322,325,328],[12,18,24,30,33,36,42,45,48,54,60,63,66,72,84,90,93,96,102,108,111,114,120,123,126,132,138,144,150,153,156,162,168,174,177,180,183,186,192,198,204,210,213,216,222,228,234,240,243,246,252,258,264,270,273,276,282,288,294,300,303,306,309,312,318,324])
  | 305 => (⟨[305,0,3],273406935412381580216499968775843686207569205890422505006606511554255336379261521297257352986099721,594814505089669937190386141015538423027028770950453385185753011211479339530894318225147822153,65185151242703554760590262029100151370460871690756070706671880040710216037497998443735416832⟩,[319,325],[9,15,21,27,30,33,39,45,51,57,60,63,69,75,81,87,90,93,96,99,105,111,117,120,123,129,135,141,147,150,153,159,162,165,171,177,180,183,189,201,207,210,213,219,225,228,231,237,240,243,249,255,261,267,270,273,279,285,291,294,297,300,303,309,315,321])
  | 308 => (⟨[308,0,3],273411099113917207906060301478830794976530395091819158180302811825333816734638237557484791582425097,4758516040717359497523089128124307384216230167603627081486024089691834716247154545646865743945,521481209941628438084722096232801210963686973526048565653375040325681728299983987549883334656⟩,[319,322,328],[12,18,24,30,33,36,42,48,54,60,63,66,72,78,84,90,93,96,99,102,108,114,120,123,126,132,138,144,150,153,156,162,165,168,174,180,183,186,192,204,210,213,216,222,228,231,234,240,243,246,252,258,264,270,273,276,282,288,294,297,300,303,306,312,318,324])
  | 319 => (⟨[319,0,3],283151781449265642797490064924101252192021018244903782816104703136933002398796162912418911649548553,9745440851389152250927286534398581522874839383252228262883377335688877498874172509479764522844233,1067993517960455041197510853084776880053630921781347462458112082586996179558367206502161069375488⟩,[325,328],[9,15,21,24,27,33,39,45,51,54,57,63,66,69,75,81,84,87,93,105,111,114,117,123,129,132,135,141,144,147,153,159,165,171,174,177,183,189,195,198,201,204,207,213,219,225,231,234,237,243,249,255,261,264,267,273,279,285,291,294,297,303,309,315,321,324])
  | 322 => (⟨[322,0,3],351369867408989708553981070664891322852144893927669380656288344486755144890915370478777263301069097,77963526811113218007418292275188652182998715066017826103067018685511019990993380075838116173334601,8543948143683640329580086824678215040429047374250779699664896660695969436466937652017288555003904⟩,[328],[12,18,24,27,30,36,42,48,54,57,60,66,69,72,78,84,87,90,96,108,114,117,120,126,132,135,138,144,147,150,156,162,168,174,177,180,186,192,198,201,204,207,210,216,222,228,234,237,240,246,252,258,264,267,270,276,282,288,294,297,300,306,312,318,324])
  | x => atFirst x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem literal_correct (x : Nat) : literal x = atFirst x := by
  unfold literal
  split <;> rfl

end Mod330.FirstCache
end

-- CompactNumericAffineFirst
section
namespace Mod330.CompactNumericAffineFirst
open OutsideModel OutsideSectors PairView AllFacts
private abbrev F := OutsideAffineModel.finish false CliqueGraph.forward
private abbrev P (p : Nat × Nat) :=
  sector advance trim F 1 start outs ins p.1 p.2 = 0
private def comp (p q : Nat × Nat) := decide (330*p.1+p.2 ≤ 330*q.1+q.2)

private def keys0 : List (Nat × Nat) := [(5,319),(8,305),(8,308),(11,305),(11,308),(14,305),(14,328),(25,319),(25,325),(25,328),(28,325),(28,328),(35,325),(38,305),(38,328),(55,325),(55,328),(58,325),(58,328),(65,325),(68,305),(68,328),(77,322),(77,325),(80,325),(80,328),(85,325),(85,328),(88,325),(88,328),(95,325),(98,305),(98,328),(115,325),(115,328),(118,325),(118,328),(121,325),(121,328),(124,325),(124,328),(125,325),(128,305),(128,328),(143,325),(143,328),(145,325),(145,328),(146,305),(146,328),(148,325),(148,328),(155,325),(158,305),(158,328),(175,325),(175,328),(178,325),(178,328),(185,325),(185,328),(187,325),(187,328),(188,305),(188,328),(190,325),(190,328),(205,325),(205,328),(208,325),(208,328),(209,308),(209,325),(212,305),(212,328),(215,319),(218,305),(218,322),(235,325),(235,328),(238,325),(238,328),(245,322),(245,325),(248,325),(248,328),(253,325),(253,328),(256,325),(256,328),(265,325),(265,328),(268,325),(268,328),(275,325),(278,305),(278,328),(295,325),(295,328),(298,325),(298,328),(305,325),(308,328),(319,325),(319,328),(322,328)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals0 : Every P keys0 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 0 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys1 : List (Nat × Nat) := [(5,305),(5,308),(8,298),(11,295),(14,308),(25,322),(28,319),(28,322),(35,308),(35,319),(38,322),(55,322),(58,322),(65,308),(65,319),(68,322),(77,278),(77,319),(80,305),(80,322),(85,322),(88,322),(95,308),(95,319),(98,322),(115,322),(118,322),(121,322),(124,322),(125,308),(125,319),(128,322),(145,322),(146,322),(148,322),(155,308),(155,319),(158,322),(175,322),(178,322),(187,322),(188,322),(190,322),(205,322),(208,322),(209,305),(212,308),(215,305),(215,308),(218,308),(235,322),(238,322),(245,319),(248,305),(248,322),(253,322),(256,322),(265,322),(268,322),(275,308),(275,319),(278,322),(295,322),(298,322),(305,319),(308,319),(308,322)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals1 : Every P keys1 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 1 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys2 : List (Nat × Nat) := [(5,278),(5,295),(8,275),(8,278),(11,278),(14,275),(14,298),(35,278),(35,305),(38,275),(38,308),(55,295),(55,305),(55,319),(58,319),(65,278),(65,305),(68,275),(68,308),(77,305),(77,308),(80,275),(80,308),(85,319),(88,319),(95,278),(95,305),(98,275),(98,308),(115,305),(115,319),(118,305),(118,319),(121,305),(121,319),(124,319),(125,278),(125,305),(128,275),(128,308),(143,305),(143,308),(143,319),(145,305),(145,319),(146,275),(146,308),(148,319),(155,305),(158,275),(158,308),(175,305),(175,319),(178,319),(185,305),(185,308),(185,319),(187,305),(187,319),(188,275),(188,308),(190,305),(190,319),(205,305),(205,319),(208,319),(209,278),(209,295),(212,275),(212,298),(215,278),(215,295),(218,295),(218,298),(235,305),(235,319),(238,319),(245,305),(245,308),(248,308),(253,305),(253,319),(256,319),(265,305),(265,319),(268,319),(275,305),(278,308),(295,305),(295,319),(298,319)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals2 : Every P keys2 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 2 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys3 : List (Nat × Nat) := [(5,275),(8,268),(11,265),(11,275),(25,275),(25,278),(25,295),(28,278),(28,298),(35,275),(38,278),(55,308),(58,295),(58,308),(65,295),(68,298),(77,275),(80,278),(85,265),(85,275),(85,295),(88,275),(88,278),(88,298),(95,295),(98,298),(118,308),(121,308),(124,308),(125,295),(128,298),(146,245),(146,298),(148,308),(155,278),(155,295),(155,298),(158,298),(178,308),(185,275),(185,278),(187,308),(188,278),(190,308),(208,308),(215,275),(218,275),(218,278),(238,308),(245,278),(248,275),(253,275),(253,278),(253,308),(256,278),(256,308),(268,308),(275,295),(278,298),(298,308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals3 : Every P keys3 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 3 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys4 : List (Nat × Nat) := [(5,248),(5,265),(8,245),(8,248),(8,256),(11,248),(11,256),(14,245),(14,268),(14,278),(25,298),(28,295),(35,265),(38,268),(55,298),(58,298),(65,275),(68,278),(77,248),(77,295),(80,295),(80,298),(85,256),(85,298),(88,295),(95,275),(98,278),(115,275),(115,295),(115,298),(118,298),(124,278),(124,295),(125,275),(128,278),(143,278),(143,295),(143,298),(145,275),(145,295),(145,298),(146,215),(148,278),(148,295),(148,298),(155,275),(158,278),(175,275),(175,295),(175,298),(178,278),(178,295),(178,298),(188,256),(188,265),(188,268),(205,275),(205,295),(205,298),(208,278),(208,295),(208,298),(209,265),(209,275),(212,268),(212,278),(215,265),(218,256),(235,275),(235,295),(235,298),(238,278),(238,295),(238,298),(245,256),(245,275),(245,295),(248,256),(248,278),(248,298),(256,295),(265,275),(265,295),(265,298),(268,278),(268,295),(268,298)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals4 : Every P keys4 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 4 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys5 : List (Nat × Nat) := [(5,245),(14,256),(25,265),(28,268),(38,256),(55,265),(58,268),(68,256),(85,253),(85,268),(88,256),(88,268),(95,265),(98,268),(118,278),(118,295),(121,275),(121,295),(121,298),(124,298),(125,265),(125,268),(128,268),(143,275),(146,268),(146,278),(158,256),(185,265),(187,275),(187,295),(187,298),(190,275),(190,278),(190,295),(190,298),(212,245),(212,256),(215,248),(218,268),(253,295),(253,298),(256,298)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals5 : Every P keys5 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 5 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys6 : List (Nat × Nat) := [(8,253),(11,245),(11,253),(14,215),(28,215),(28,265),(35,215),(35,218),(35,245),(35,248),(38,215),(38,218),(58,265),(65,245),(65,248),(77,245),(77,265),(80,245),(80,248),(85,215),(88,253),(88,265),(95,248),(98,256),(115,256),(115,265),(115,268),(118,268),(124,265),(128,256),(143,245),(143,248),(145,256),(145,265),(145,268),(146,209),(146,248),(148,265),(148,268),(155,245),(158,235),(158,238),(175,265),(175,268),(178,265),(178,268),(185,245),(188,253),(205,265),(205,268),(208,265),(208,268),(209,248),(215,245),(215,253),(218,253),(235,265),(235,268),(238,265),(238,268),(245,253),(245,265),(248,253),(248,268),(256,265)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals6 : Every P keys6 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 6 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys7 : List (Nat × Nat) := [(5,212),(5,235),(5,253),(8,215),(8,238),(11,235),(14,238),(14,248),(25,212),(25,215),(25,268),(28,212),(35,212),(35,235),(35,253),(38,245),(38,248),(38,253),(55,268),(65,212),(65,215),(65,235),(65,253),(68,215),(68,245),(68,248),(68,253),(77,212),(77,218),(80,265),(80,268),(85,209),(95,212),(95,215),(95,245),(98,215),(98,245),(118,265),(121,268),(125,215),(125,245),(125,248),(128,215),(128,245),(143,265),(143,268),(146,238),(155,212),(155,215),(155,235),(155,248),(158,245),(158,248),(158,253),(185,212),(185,215),(185,218),(185,248),(185,253),(187,212),(187,215),(187,268),(188,248),(209,218),(209,235),(209,253),(212,238),(215,235),(218,248)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals7 : Every P keys7 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 7 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys8 : List (Nat × Nat) := [(5,215),(5,218),(8,218),(11,212),(14,209),(25,209),(25,235),(25,253),(25,256),(28,218),(28,238),(28,253),(28,256),(38,238),(55,215),(55,253),(55,256),(58,245),(58,248),(58,253),(58,256),(65,218),(68,218),(68,238),(77,235),(80,215),(85,235),(88,209),(88,212),(88,238),(95,218),(95,253),(98,218),(98,248),(98,253),(115,209),(115,235),(115,253),(118,256),(121,256),(121,265),(124,268),(125,212),(128,218),(128,248),(128,253),(143,215),(143,218),(145,215),(145,253),(146,218),(148,253),(148,256),(155,253),(158,215),(158,218),(175,215),(175,235),(175,238),(175,256),(178,235),(178,238),(185,235),(187,209),(187,265),(188,215),(188,218),(188,245),(190,265),(190,268),(205,215),(205,256),(209,215),(209,245),(212,248),(218,245),(235,256),(253,265),(253,268),(256,268)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals8 : Every P keys8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 8 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys9 : List (Nat × Nat) := [(8,209),(11,218),(38,209),(55,209),(55,235),(55,245),(58,212),(58,238),(68,209),(77,215),(80,218),(88,218),(98,209),(115,238),(115,245),(118,253),(121,253),(124,245),(124,248),(124,253),(125,218),(125,253),(128,209),(143,212),(145,209),(145,245),(146,208),(146,212),(148,212),(148,248),(155,218),(158,209),(175,209),(175,245),(178,212),(178,248),(187,245),(187,256),(188,209),(188,238),(190,215),(190,245),(190,248),(205,209),(205,245),(208,212),(208,248),(218,238),(235,245),(238,248)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals9 : Every P keys9 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 9 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys10 : List (Nat × Nat) := [(5,205),(8,208),(11,205),(11,215),(14,208),(14,218),(28,235),(35,205),(58,218),(65,205),(65,208),(80,235),(80,238),(85,238),(118,235),(118,238),(118,248),(121,238),(121,245),(124,235),(124,256),(143,209),(143,235),(143,238),(145,235),(145,238),(146,185),(148,218),(148,235),(148,238),(155,209),(175,253),(178,218),(178,253),(178,256),(185,209),(190,212),(190,256),(205,235),(205,238),(205,253),(208,218),(208,235),(208,238),(208,253),(208,256),(212,218),(235,253),(238,253),(238,256)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals10 : Every P keys10 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 10 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys11 : List (Nat × Nat) := [(5,185),(8,185),(8,188),(8,212),(25,205),(25,238),(28,146),(28,208),(38,208),(38,212),(55,238),(58,235),(68,188),(68,208),(68,212),(77,188),(77,205),(80,212),(85,205),(88,208),(88,235),(98,158),(98,175),(98,178),(98,212),(118,208),(124,218),(124,238),(125,187),(128,212),(145,205),(145,208),(146,178),(148,205),(155,205),(158,212),(185,205),(187,238),(187,253),(188,212),(190,218)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals11 : Every P keys11 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 11 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys12 : List (Nat × Nat) := [(5,146),(5,188),(5,209),(11,209),(14,185),(14,212),(25,146),(35,146),(35,155),(35,175),(35,178),(35,209),(55,205),(58,208),(65,185),(65,187),(65,188),(65,209),(68,145),(68,148),(68,185),(77,175),(77,209),(80,209),(85,185),(85,208),(95,155),(95,175),(95,185),(95,187),(95,209),(98,188),(115,205),(115,208),(118,146),(121,146),(121,208),(124,205),(125,185),(125,209),(128,188),(143,205),(143,208),(146,148),(146,155),(155,187),(155,188),(158,208),(175,208),(178,205),(185,187),(187,208),(188,208),(190,253)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals12 : Every P keys12 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 12 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys13 : List (Nat × Nat) := [(5,145),(5,148),(5,187),(8,148),(8,158),(8,178),(11,146),(11,175),(11,187),(11,188),(14,178),(28,188),(28,205),(35,187),(35,188),(38,155),(38,158),(38,178),(38,185),(55,208),(58,146),(58,205),(65,125),(77,145),(77,158),(85,155),(88,146),(95,158),(95,188),(98,185),(115,185),(118,188),(118,205),(121,185),(121,235),(125,155),(125,190),(128,158),(128,178),(128,185),(148,187),(148,208),(155,185),(158,188),(175,205),(178,208),(187,235),(190,235),(190,238)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals13 : Every P keys13 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 13 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys14 : List (Nat × Nat) := [(5,155),(5,175),(11,145),(14,148),(14,155),(25,185),(25,208),(28,158),(28,187),(35,158),(35,185),(38,188),(55,185),(58,188),(65,145),(65,146),(65,190),(68,128),(77,185),(80,185),(80,188),(80,205),(80,208),(88,188),(88,205),(95,145),(95,146),(95,190),(98,155),(115,155),(118,158),(118,187),(121,155),(124,146),(124,188),(124,208),(125,146),(125,158),(125,175),(125,188),(128,148),(128,190),(143,185),(143,188),(145,155),(146,188),(148,158),(155,190),(158,185),(175,185),(178,187),(178,188),(185,190),(190,205)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals14 : Every P keys14 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 14 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys15 : List (Nat × Nat) := [(5,158),(5,190),(8,155),(8,190),(11,158),(11,185),(14,190),(25,155),(25,175),(25,187),(28,178),(28,190),(35,190),(55,155),(58,158),(65,128),(65,155),(68,155),(68,158),(68,190),(77,146),(80,175),(80,178),(85,175),(85,190),(88,158),(88,178),(98,148),(98,190),(118,178),(121,205),(124,158),(124,187),(125,145),(128,155),(143,175),(143,178),(145,190),(148,190),(187,205),(190,208)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals15 : Every P keys15 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 15 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys16 : List (Nat × Nat) := [(5,125),(8,85),(11,85),(14,188),(25,145),(25,190),(28,118),(28,148),(38,115),(38,143),(38,190),(55,175),(58,178),(58,187),(65,158),(68,125),(77,85),(77,155),(80,155),(80,158),(85,125),(85,145),(85,178),(85,187),(88,148),(88,187),(88,190),(115,175),(115,178),(115,190),(118,148),(118,190),(121,187),(121,190),(143,155),(143,158),(145,175),(145,178),(146,158),(148,175),(148,178),(158,190),(175,190),(188,190)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals16 : Every P keys16 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 16 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys17 : List (Nat × Nat) := [(8,128),(8,143),(8,146),(11,115),(11,128),(11,155),(14,125),(28,121),(28,128),(28,175),(35,125),(35,143),(38,118),(38,128),(38,146),(55,145),(55,178),(55,190),(58,148),(58,175),(58,190),(77,98),(77,115),(77,128),(80,145),(80,148),(115,125),(115,145),(115,187),(118,128),(118,175),(121,178),(124,128),(124,175),(143,145),(143,148),(145,187),(175,187),(178,190)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals17 : Every P keys17 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 17 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys18 : List (Nat × Nat) := [(5,128),(5,143),(8,77),(8,124),(8,125),(11,143),(14,77),(14,95),(14,118),(14,158),(25,115),(25,124),(25,178),(28,143),(35,95),(35,115),(38,124),(55,125),(55,187),(58,128),(77,121),(85,95),(85,148),(88,128),(88,175),(95,115),(95,121),(95,128),(115,148),(121,125),(124,190),(128,143)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals18 : Every P keys18 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 18 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys19 : List (Nat × Nat) := [(5,85),(8,88),(8,98),(11,88),(25,125),(25,143),(28,145),(35,121),(35,128),(38,77),(38,125),(55,148),(58,145),(65,115),(65,121),(65,143),(68,124),(68,143),(68,146),(77,88),(85,143),(88,118),(95,125),(98,124),(98,128),(118,143),(118,145),(121,143),(121,148),(124,145),(125,143),(128,146)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals19 : Every P keys19 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 19 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys20 : List (Nat × Nat) := [(5,95),(5,121),(8,95),(11,98),(14,88),(14,143),(25,118),(25,148),(28,115),(35,85),(38,95),(38,98),(55,85),(55,95),(58,88),(58,143),(65,85),(65,95),(65,98),(68,77),(68,98),(68,118),(85,124),(88,143),(88,145),(95,143),(98,118),(98,125),(98,143),(98,146),(115,143),(121,175)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals20 : Every P keys20 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 20 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys21 : List (Nat × Nat) := [(14,128),(14,146),(25,95),(28,98),(28,124),(35,98),(55,77),(55,124),(55,143),(58,118),(68,95),(80,95),(85,115),(85,118),(115,124),(124,178)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals21 : Every P keys21 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 21 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys22 : List (Nat × Nat) := [(5,98),(11,125),(25,77),(25,121),(55,115),(58,85),(58,98),(77,125),(77,143),(80,115),(80,125),(80,128),(80,146),(88,98),(121,145)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals22 : Every P keys22 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 22 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys23 : List (Nat × Nat) := [(8,68),(14,65),(25,55),(38,88),(55,88),(58,121),(68,88),(77,95),(80,85),(80,98),(80,118),(88,121),(124,148)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals23 : Every P keys23 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 23 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys24 : List (Nat × Nat) := [(5,65),(14,58),(14,98),(25,85),(28,58),(28,68),(35,65),(35,68),(35,80),(38,68),(38,80),(55,118),(58,115),(80,124),(88,115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals24 : Every P keys24 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 24 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys25 : List (Nat × Nat) := [(5,80),(8,38),(8,58),(8,80),(11,55),(11,68),(11,77),(11,80),(11,95),(14,28),(14,35),(28,88),(55,65),(58,68),(65,80),(85,121)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals25 : Every P keys25 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 25 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys26 : List (Nat × Nat) := [(5,35),(5,38),(5,55),(5,68),(5,77),(8,28),(8,65),(14,80),(25,65),(28,38),(28,55),(28,85),(35,55),(35,77),(38,58),(38,65),(58,124),(65,77),(68,80),(80,88),(88,124)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals26 : Every P keys26 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 26 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys27 : List (Nat × Nat) := [(11,38),(14,25),(25,58),(55,121),(115,121),(118,124)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals27 : Every P keys27 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 27 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys28 : List (Nat × Nat) := [(5,14),(8,35),(11,25),(25,35),(55,80),(80,143)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals28 : Every P keys28 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 28 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys29 : List (Nat × Nat) := [(5,25),(14,68),(25,80),(28,80)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals29 : Every P keys29 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 29 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys30 : List (Nat × Nat) := [(11,65),(25,88),(58,80)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals30 : Every P keys30 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 30 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys32 : List (Nat × Nat) := [(14,38)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals32 : Every P keys32 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 32 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys33 : List (Nat × Nat) := [(11,35)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals33 : Every P keys33 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 33 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys35 : List (Nat × Nat) := [(8,14)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals35 : Every P keys35 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 35 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys37 : List (Nat × Nat) := [(5,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals37 : Every P keys37 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 37 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys := (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys0 keys1) (MergeFacts.merge comp keys2 keys3)) (MergeFacts.merge comp (MergeFacts.merge comp keys4 keys5) (MergeFacts.merge comp keys6 keys7))) (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys8 keys9) (MergeFacts.merge comp keys10 keys11)) (MergeFacts.merge comp (MergeFacts.merge comp keys12 keys13) (MergeFacts.merge comp keys14 keys15)))) (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys16 keys17) (MergeFacts.merge comp keys18 keys19)) (MergeFacts.merge comp (MergeFacts.merge comp keys20 keys21) (MergeFacts.merge comp keys22 keys23))) (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys24 keys25) (MergeFacts.merge comp keys26 keys27)) (MergeFacts.merge comp (MergeFacts.merge comp keys28 keys29) (MergeFacts.merge comp keys30 keys32))))) (MergeFacts.merge comp (MergeFacts.merge comp keys33 keys35) keys37))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_checked : Every P keys := (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals0 vals1) (MergeFacts.merge_facts comp vals2 vals3)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals4 vals5) (MergeFacts.merge_facts comp vals6 vals7))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals8 vals9) (MergeFacts.merge_facts comp vals10 vals11)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals12 vals13) (MergeFacts.merge_facts comp vals14 vals15)))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals16 vals17) (MergeFacts.merge_facts comp vals18 vals19)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals20 vals21) (MergeFacts.merge_facts comp vals22 vals23))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals24 vals25) (MergeFacts.merge_facts comp vals26 vals27)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals28 vals29) (MergeFacts.merge_facts comp vals30 vals32))))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals33 vals35) vals37))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover : domain advance trim start outs = keys := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete : OutsideScan.count advance trim F 3 start outs ins = 0 :=
  CompleteShape.of_domain F keys cover all_checked
end Mod330.CompactNumericAffineFirst
end

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H1 :=
  Mod330.OutsideAffineModel.registered_of_count Mod330.CompactNumericAffineFirst.complete
