import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H1_R1

/-
## A cut for a triangle-free graph on 21 vertices with a degree-11 vertex

Delete the vertex v and its independent neighbourhood, leaving nine vertices.
If they span at most 16 edges the neighbourhood cut works. In a bipartite
remainder with at least 17 edges, at most three cross pairs are missing.
Thus each neighbour of v can be placed at cost at most one, and v costs at
most five.

In the nonbipartite case the nine vertices span exactly 17 edges. For each
of the two possible templates, two cuts lose four edges altogether, and
any independent set pays at most one over the two cuts combined. Extending
both cuts and taking the cheaper one suffices.

The template enumeration and the row splitting for independent extensions
are adapted from the order-22 reductions cited below.
-/

open Finset SimpleGraph
open scoped Classical
namespace Order21Nine
/- Catalogue of spanning triangle-free graphs on nine vertices adapted
from the merged reductions Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2
(extension tables through order nine) and its H2.R2 (cover_nine). -/
private lemma pack_bits {n : ℕ} (f : Fin n → Bool) :
    ∃ k : Fin (2^n),∀ i,k.val.testBit i.val=f i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i => f i.succ)
    have bound : Nat.bit (f 0) k.val < 2^(n+1) := by
      have h := k.isLt
      cases val : f 0 <;> simp [Nat.bit,pow_succ] <;> omega
    refine ⟨⟨_,bound⟩,Fin.cases ?_ (fun i => ?_)⟩
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (hk i)

/-- Insert a new vertex after embedding the first n vertices in a representative.
Delete all old edges inside the new neighborhood, then use the certified
embedding of this extension. Triangle-freeness protects every original edge. -/
lemma grow_catalog {n a b : ℕ} (base : Fin a → ℕ → ℕ → Bool) (next : Fin b → ℕ → ℕ → Bool)
    (old : ∀ G : SimpleGraph (Fin n),G.CliqueFree 3 →
    ∃ k : Fin a,∃ f : Equiv.Perm (Fin n),∀ i j,G.Adj i j → base k (f i).val (f j).val=true) :
  let ext (k) (m : Fin (2^n)) (i j : ℕ) :=
    if i=n then decide (j<n) && m.val.testBit j else if j=n then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  (∀ k m,∃ t : Fin b,∃ h : Equiv.Perm (Fin (n+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true) →
  ∀ G : SimpleGraph (Fin (n+1)),G.CliqueFree 3 →
    ∃ k : Fin b,∃ f : Equiv.Perm (Fin (n+1)),∀ i j,G.Adj i j → next k (f i).val (f j).val=true := by
  intro ext certified G tri
  let R := G.comap (Fin.castSucc : Fin n → Fin (n+1))
  have clean : R.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj i.castSucc j.castSucc from ij,show G.Adj i.castSucc k.castSucc from ik,
       show G.Adj j.castSucc k.castSucc from jk⟩)
  obtain ⟨k,f,hf⟩ := old R clean
  let last := Fin.last n
  obtain ⟨m,hm⟩ := pack_bits (fun i : Fin n => decide (G.Adj (f.symm i).castSucc last))
  have bit (i : Fin n) : m.val.testBit (f i).val = decide (G.Adj i.castSucc last) := by
    simpa only [Equiv.symm_apply_apply] using hm (f i)
  obtain ⟨t,h,map⟩ := certified k m
  let up (e : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases last (fun i => (e i).castSucc)
  have cancel (e : Equiv.Perm (Fin n)) (i : Fin (n+1)) : up e.symm (up e i)=i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [up,last]
  let e : Equiv.Perm (Fin (n+1)) := ⟨up f,up f.symm,cancel f,fun i => by simpa only [Equiv.symm_symm] using cancel f.symm i⟩
  refine ⟨t,e.trans h,?_⟩
  intro i j edge
  apply map
  change ext k m (up f i).val (up f j).val=true
  revert edge
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      intro adj
      simpa [up,last,ext,bit,(f j).isLt] using (show G.Adj j.castSucc (Fin.last n) from adj.symm)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      intro adj
      simpa [up,last,ext,bit,ne_of_lt (f i).isLt] using adj
    | cast j =>
      intro adj
      have sep : ¬ (G.Adj i.castSucc last ∧ G.Adj j.castSucc last) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨adj,h.1,h.2⟩)
      have elem := hf i j (show R.Adj i j from adj)
      by_cases hi : G.Adj i.castSucc last
      · have hj : ¬G.Adj j.castSucc last := fun h => sep ⟨hi,h⟩
        simp [up,ext,ne_of_lt (f i).isLt,ne_of_lt (f j).isLt,bit,elem,hj]
      · simp [up,ext,ne_of_lt (f i).isLt,ne_of_lt (f j).isLt,bit,elem,hi]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_1 :
  let base (k : Fin 1) (i j : ℕ) := (0x0 : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 1) (i j : ℕ) := (0x402 : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^1)) (i j : ℕ) :=
    if i=1 then decide (j<1) && m.val.testBit j else if j=1 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 1,∃ h : Equiv.Perm (Fin (1+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 1 → Fin 1 → ℕ := ![
    ![
      0x400200]]
  let code (k : Fin 1) (m : Fin (2^1)) :=
    (blocks k (Fin.ofNat 1 (m.val/2))) >>> (13*(m.val%2))
  let choice (k m) := Fin.ofNat 1 ((code k m)%32)
  let lab (k m) (i : Fin 2) := Fin.ofNat 2 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 2,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 2) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_2 :
  let base (k : Fin 1) (i j : ℕ) := (0x402 : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 1) (i j : ℕ) := (0x100406 : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^2)) (i j : ℕ) :=
    if i=2 then decide (j<2) && m.val.testBit j else if j=2 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 1,∃ h : Equiv.Perm (Fin (2+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 1 → Fin 1 → ℕ := ![
    ![
      0x2101008084004200]]
  let code (k : Fin 1) (m : Fin (2^2)) :=
    (blocks k (Fin.ofNat 1 (m.val/4))) >>> (17*(m.val%4))
  let choice (k m) := Fin.ofNat 1 ((code k m)%32)
  let lab (k m) (i : Fin 3) := Fin.ofNat 3 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 3,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 3) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_3 :
  let base (k : Fin 1) (i j : ℕ) := (0x100406 : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 2) (i j : ℕ) := (0x180902406000000000000000004010040e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^3)) (i j : ℕ) :=
    if i=3 then decide (j<3) && m.val.testBit j else if j=3 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 2,∃ h : Equiv.Perm (Fin (3+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 1 → Fin 1 → ℕ := ![
    ![
      0x32101908048c4026420121300990804c840064200]]
  let code (k : Fin 1) (m : Fin (2^3)) :=
    (blocks k (Fin.ofNat 1 (m.val/8))) >>> (21*(m.val%8))
  let choice (k m) := Fin.ofNat 2 ((code k m)%32)
  let lab (k m) (i : Fin 4) := Fin.ofNat 4 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 4,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 4) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_4 :
  let base (k : Fin 2) (i j : ℕ) := (0x180902406000000000000000004010040e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 3) (i j : ℕ) := (0x3018090601400000000000000e044110440e000000000000001004010041e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^4)) (i j : ℕ) :=
    if i=4 then decide (j<4) && m.val.testBit j else if j=4 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 3,∃ h : Equiv.Perm (Fin (4+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 2 → Fin 1 → ℕ := ![
    ![
      0x4321021908050c8042864201430210a190804d08402864201403210a190804c90402864201321400a1908050c8400864200],
    ![
      0x4321021908050c804226840243021098a1008d0840268420140321099200850c48046480214321011920084d08402684201]]
  let code (k : Fin 2) (m : Fin (2^4)) :=
    (blocks k (Fin.ofNat 1 (m.val/16))) >>> (25*(m.val%16))
  let choice (k m) := Fin.ofNat 3 ((code k m)%32)
  let lab (k m) (i : Fin 5) := Fin.ofNat 5 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 5,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 5) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_5 :
  let base (k : Fin 3) (i j : ℕ) := (0x3018090601400000000000000e044110440e000000000000001004010041e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 4) (i j : ℕ) := (0xc0e044110c02c000000000001c0701c380e038000000000007821084210841e000000000000401004010043e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^5)) (i j : ℕ) :=
    if i=5 then decide (j<5) && m.val.testBit j else if j=5 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 4,∃ h : Equiv.Perm (Fin (5+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 3 → Fin 2 → ℕ := ![
    ![
      0x5043210aa1908055084c04a86420154231012a1908050d48402a86420154321012a1908050c94402a8642014321500aa19080550c8400a864200,
      0x5432102a19080550c8042a8642015430210aa1908054850c04a8642015403210aa1908054904c04a86420152431012a19080514c8402a864201],
    ![
      0x504321090aa180900c944642a8602403521190aa1809504c80642a8602405321190aa180950c480642a8602543210190aa180914c84028a64201,
      0x5432102a19080550c80428264a035430210a09a900d4850c0428a64035403210a0a9900d4904c04286a40352431010a19280d14c84028a64201],
    ![
      0x5043210a299080d14c80464a8620254231012a118808d5084066a8420354321011a92008d50c84046a480233215401990aa00cc855006642a803,
      0x5432102a19080550c80424a862025430210a18a900d4850c04680a4235403210928a18090d4408668a02434350121928a18094850c0468a0243]]
  let code (k : Fin 3) (m : Fin (2^5)) :=
    (blocks k (Fin.ofNat 2 (m.val/16))) >>> (29*(m.val%16))
  let choice (k m) := Fin.ofNat 4 ((code k m)%32)
  let lab (k m) (i : Fin 6) := Fin.ofNat 6 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 6,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 6) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_6 :
  let base (k : Fin 4) (i j : ℕ) := (0xc0e044110c02c000000000001c0701c380e038000000000007821084210841e000000000000401004010043e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 6) (i j : ℕ) := (0x901c07118380e0700000000007078210846018058000000000307821084211805c000000000701c0701c781e078000000003e10441104411043e000000000100401004010047e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^6)) (i j : ℕ) :=
    if i=6 then decide (j<6) && m.val.testBit j else if j=6 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 6,∃ h : Equiv.Perm (Fin (6+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 4 → Fin 4 → ℕ := ![
    ![
      0x2106543132a19080595084c04ca8642016542310132a19080550d88402ca8642016543210132a19080550c98402ca86420154321600b2a190805950c8400ca864200,
      0x60543210b2a190804859500c4ca8642012165043132a19080594850c04ca8642012160543132a19080594904c04ca8642016524310132a190805518c8402ca864201,
      0x65043210b2a190804985500c4ca8642012615043132a19080589450c04ca8642012610543132a19080589504c04ca8642016254310132a190805590c8402ca864201,
      0x654321032a190805950c8042ca86420165430210b2a190804995040c4ca86420165403210b2a190804994500c4ca8642012651043132a19080588550c04ca864201],
    ![
      0x5064321190b2a180995084c0842ca86026542310210b2a18099504c80642ca86026543210210b2a1809950c480642ca86026543210190b2a1809590c8402ac864201,
      0x6054321090b2a1809410c984642ca86025043621190b2a180994850c0842ca86025046321190b2a180994904c0842ca86026524310210b2a18099450c80642ca8602,
      0x65043210a8b21900c985500c4c08426a426150431302118a9189450c042a8c640326105431302190a9189504c042a86c403625431010aa19300d590c8402ac864201,
      0x654321032a190805950c8042a2864c0365430210a8a1b100c995040c4c04286a465403210a8a31900c994500c4c04826a426510431301218a9188550c042ac86403],
    ![
      0x210654311aa310814d518804aca86042535460212b2a190095950c840ac420a8626543210132a190809950c8404ca8642026543210132a190809950c8404ca864202,
      0x60543210ab2190811590c80486042ca85564302121810ab214c085518ac420a862216054311ab210814d590804aca68042535640212b29a1009594d0840ac420a862,
      0x65043210aa3190811518c80486402ca85546302121900ab214c805518ac420a862261054311b2a10814d950804ac6a8042536540212b1aa100958d50840ac420a862,
      0x654321032a190805950c80424ca8620265430210932a09808995040c4c420a86265403210aa1b1081150d880486420ca855436021219082b214c841518ac420a862],
    ![
      0x21065431130aa1814841950c44c2a860554326102930aa181550c9840a4c2a860554362102930aa181550d8840a4c2a86054362105221b1082910d88414886c420a4,
      0x60543210ab219080d590c80464ca86202216504311a932081558850c0a4a68c205216054311a923081558904c0a4a6c820565243101329218809194c84068ca64203,
      0x65043210930aa1809518840c8460a8c2554620132130aa1808c819504a460a8c2554602132130aa1808c815904a460a8c2532054612930aa180988550c04460a8c25,
      0x654321032a190805950c80424ca8620265430210aa09b100c995040c44a68c20565403210aa0b1900c994500c44a6c820526510431310218a9188550c044ca86204]]
  let code (k : Fin 4) (m : Fin (2^6)) :=
    (blocks k (Fin.ofNat 4 (m.val/16))) >>> (33*(m.val%16))
  let choice (k m) := Fin.ofNat 6 ((code k m)%32)
  let lab (k m) (i : Fin 7) := Fin.ofNat 7 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 7,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 7) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_7 :
  let base (k : Fin 6) (i j : ℕ) := (0x901c07118380e0700000000007078210846018058000000000307821084211805c000000000701c0701c781e078000000003e10441104411043e000000000100401004010047e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 10) (i j : ℕ) := (0xa8072502321468340580000006c0701c8421078380e0000000640701c86218781e0e0000000240701c07218781e0f00000001c3e10441104c0300b80000000c3e1044110441300bc0000003c0f03c0f3c0f03c0f00000001c0701c0701cf83e0f8000001f88120481204812047e00000004010040100401004fe : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^7)) (i j : ℕ) :=
    if i=7 then decide (j<7) && m.val.testBit j else if j=7 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 10,∃ h : Equiv.Perm (Fin (7+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 6 → Fin 8 → ℕ := ![
    ![
      0x765432101bb2a190805d95084c04eca8642017654231013b2a190805950dc8402eca8642017654321013b2a190805950c9c402eca864201654321700bb2a190805d950c8400eca864200,
      0x2107654313b2a190805d94c85006eca864201765324101bb2a190805d94850c04eca864201765342101bb2a190805d94904c04eca8642017652431013b2a190805951cc8402eca864201,
      0x2170654313b2a190805d8d485006eca864201763524101bb2a190805d89450c04eca864201763542101bb2a190805d89504c04eca8642017625431013b2a19080595d0c8402eca864201,
      0x706543210bb2a19080485d9500c4eca8642012176504313b2a190805d8c855006eca8642012176054313b2a190805d8c945006eca864201763254101bb2a190805d88550c04eca864201,
      0x2710654313b2a190805cd9485006eca864201736524101bb2a190805c99450c04eca864201736542101bb2a190805c99504c04eca8642017265431013b2a1908059d50c8402eca864201,
      0x760543210bb2a1908049c59500c4eca8642012716504313b2a190805cd8855006eca8642012716054313b2a190805cd8945006eca864201736254101bb2a190805c98550c04eca864201,
      0x765043210bb2a1908049d85500c4eca8642012761504313b2a190805cc9855006eca8642012761054313b2a190805cc9945006eca864201732654101bb2a190805c85950c04eca864201,
      0x765432103b2a190805d950c8042eca864201765430210bb2a1908049d95040c4eca864201765403210bb2a1908049d94500c4eca8642012765104313b2a190805cc8595006eca864201],
    ![
      0x6215437290bb2a1809d95084c0a42eca860276542310290bb2a1809d9504c80842eca860276543210290bb2a1809d950c480842eca860276543210210bb2a18099d50c8402cea864201,
      0x60754321210bb2a180818950c5ca42eca860206254137290bb2a1809d94850c0a42eca860206251437290bb2a1809d94904c0a42eca860276524310290bb2a1809d9450c80842eca8602,
      0x60574321210bb2a180819490c5ca42eca860206524137290bb2a1809d89450c0a42eca860206521437290bb2a1809d89504c0a42eca860276254310290bb2a1809d8550c80842eca8602,
      0x70654321090bb2a18098150c9c4842eca860260543721210bb2a18081950c85ca42eca860260547321210bb2a180819508c5ca42eca860206542137290bb2a1809d88550c0a42eca8602,
      0x2710654310390aa1b15cd9485006e0a8426c5736524101b82a118b15c99450c042ca8e6404736542101b82a190b15c99504c042ca86e4047265431010b2a1938119d50c8402cea864201,
      0x760543210b0baa190109c59500c40e4a862c52716504310392a09b15cd8855006e0a4286c527160543103928a1b15cd8945006e0a4826c5736254101b829218b15c98550c042cae86404,
      0x765043210b0aba190109d85500c40ea4862c527615043103a9209b15cc9855006e04a286c527610543103a90a1b15cc9945006e04a826c5732654101b812a18b15c85950c042cea86404,
      0x765432103b2a190805d950c8042c2a864e04765430210b0aa1b90109d95040c40ea8642c5765403210b0aa3990109d94500c40ea8462c527651043103aa109b15cc8595006e042a86c5],
    ![
      0x7654321019b2a390818d951c804ceca8604263654702133b2a190099d950c840c6eca842037654321013b2a190809d950c8404eca8642027654321013b2a190809d950c8404eca864202,
      0x2107654313b2a188121d950c4810eca8604277654321043b2a19009dd950c840e6eca842037653421019b2ba10818d95d0804ceca6804263657402133b29a10099d94d0840c6eca84203,
      0x2170654313b22988121d914c4810ec8a604277645321043b2299009dd914c840e6eca842037635421019b3aa10818d9d50804cec6a804263675402133b1aa10099d8d50840c6eca84203,
      0x706543210b3aa1908159d50c804a06ca8e42667543021281b2a138980d95085cc6eca842032176054313b21a88121d90d44810ec86a04277643521043b21a9009dd90d4840e6eca84203,
      0x2710654313a32988121d194c4810e8ca604277465321043a3299009dd194c840e6eca842037365421019bb2a10818dd950804ce6ca8042637654021339b2a10099cd950840c6eca84203,
      0x760543210b2ba19081595d0c804a0c6a8e426657430212831aa1389818d5085cc6eca842032716054313a31a88121d18d44810e8c6a04277463521043a31a9009dd18d4840e6eca84203,
      0x765043210b2a3990815951cc804a0ca68e4266547302128329a13898194d085cc6eca842032761054313a1b288121d0d944810e86ca04277436521043a1b29009dd0d94840e6eca84203,
      0x765432103b2a190805d950c80424eca8620276543021093b2a098089d95040c46eca84203765403210b2a1b90815950dc804a0ca86e426654370212832a1938981950c85cc6eca84203],
    ![
      0x210765433138b2a1818841d950cc4e2ca8606657413024138b2a181995d04c0904e2ca8606657431024138b2a181995d0c40904e2ca86062105437629082a1bb1484150dd8a420a86ec5,
      0x210765431138b2a1818841d950c44e2ca8606210657433138b2a181884195d0cc4e2ca8606210675433138b2a18188419d50cc4e2ca8606657143024138b2a181995c50c0904e2ca8606,
      0x2170654313b0aa181209d85500cc4c6ea82067635241019b12ba08199c9450c0c2ce8a60487635421019b12a388199c9504c0c2ce86a0487625431013b12a188095d90c8408aec864204,
      0x706543210b3aa1908119d50c80484eca862022176504313b0a1a81209d95040cc4c6a8e2062176054313b0a2981209d94500cc4c6ae82067632541019b13aa08199c8550c0c2cea86048,
      0x620754312938b2a1809c4990d410460ca8e26712645304138b2a1808c819d504c460ca8e26712654304138b2a1808c8195d04c460ca8e26320654713138b2a1809c85950c04460ca8e26,
      0x760543210938b2a180988150dc4a460ca8e26620547312938b2a1809c490d9410460ca8e26620574312938b2a1809c4918d410460ca8e26712465304138b2a1808c81d9504c460ca8e26,
      0x765043210b28ba190109d85500c44c6ea820627615043102b9209b15cc98550062ce8a604827610543102b90a1b15cc99450062ce86a048732654101b902a18b15c85950c044eca86205,
      0x765432103b2a190805d950c80424eca86202765430210b28a1b90109d95040c44c6a8e206765403210b28a3990109d94500c44c6ae820627651043102ba109b15cc85950062cea86048],
    ![
      0x210765433138b2a181c841d950cc4e2ca8607210765433138b2a181c841d950cc4e2ca860765743102432ba18812195d0c4090cae86204865743102432ba18812195d0c4090cae862048,
      0x210765431138b2a181c841d950c44e2ca8607210765431138b2a181c841d950c44e2ca8607210675433138b2a181c8419d50cc4e2ca8607210675433138b2a181c8419d50cc4e2ca8607,
      0x2170654310130baa1989d85500ceeca862409276150433bb2a1908259c9450c0ec40e2a866763542101bb1aa1080d8c1509c4cc60a84e266305472133182a390995d90c840aaec864205,
      0x706543210b3aa1908159d50c804a06ca8e42667543021281b2a138980d95085cc6eca8420321760543101338aa1989d94500ceace864209276510433ab3a1890259c8550c0ec402ea866,
      0x620754312938b2a1809c4990d410460ca8e2671264530411832ba098c819d504c2e4ca8608712654304138b2a1808c8195d04c460ca8e2632065471311832ba099c85950c042e4ca8608,
      0x760543210938b2a180988150dc4a460ca8e2662054731291832ba099c490d94102e4ca8608620574312938b2a1809c4918d410460ca8e2671246530411832ba098c81d9504c2e4ca8608,
      0x765043210b28ba190109d85500c44c6ea8206276150431131ba8a019cc9855006c40e2a86627610543102b90a1b15cc99450062ce86a0487326541018b3a182921c85950c04a0c4286e5,
      0x765432103b2a190805d950c80424eca8620276543021093b2a098089d95040c46eca84203765403210b28a3990109d94500c44c6ae8206276510431131ab8a019cc8595006c402ea866],
    ![
      0x765432101bb2a19080d0d95c804e86cae4027436570213a1b2b8109d0d95c409086cae204867543210333aa1908199d50c840ccea86420667543210333aa1908199d50c840ccea864206,
      0x210765431010bb2a19885d9500cee8c6a2409217650433ba31a9082595c850c0ece420a866271605433133a8a181d90c549c12468cea20964315720491a338a82595c850c0ece420a866,
      0x2170654310138b2a198859d500cea68ce4209216750433ba1b290825949c50c0ece420a866276105433132b8a181d904d49c1228c6ae4096413572048a31a93825949c50c0ece420a866,
      0x706543210b3aa09901085d9500c44eca6820621765043113b298a019d8c855006ce420a86667540321213b28a18080994dc50c48cae60270265317431232b8189dd8c855006ce420a866,
      0x2710654313a32988121d194c4810e8ca604277465321043a3299009dd194c840e6eca84203736542101a3b299081dcd95084068eca64207736542101a3b299081dcd95084068eca64207,
      0x760543210b2ba19081595d0c804a0c6a8e426657430212831aa1389818d5085cc6eca84203271605431133a8a181c189c54d0c468cea20906271354311a338a825d080594ce8e420ca67,
      0x765043210b2a3990815951cc804a0ca68e4266547302128329a13898194d085cc6eca84203276105431132b8a181c19c854d0c28c6ae4090672135430a31a93825d008594ce8e420ca67,
      0x765432103b2a190805d950c80424eca8620276543021093b2a098089d95040c46eca8420376540321093b28a18098951c40ca48cae60276254701329232b8189c1d94c850c8e420ca67]]
  let code (k : Fin 6) (m : Fin (2^7)) :=
    (blocks k (Fin.ofNat 8 (m.val/16))) >>> (37*(m.val%16))
  let choice (k m) := Fin.ofNat 10 ((code k m)%32)
  let lab (k m) (i : Fin 8) := Fin.ofNat 8 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 8,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 8) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_8 :
  let base (k : Fin 10) (i j : ℕ) := (0xa8072502321468340580000006c0701c8421078380e0000000640701c86218781e0e0000000240701c07218781e0f00000001c3e10441104c0300b80000000c3e1044110441300bc0000003c0f03c0f3c0f03c0f00000001c0701c0701cf83e0f8000001f88120481204812047e00000004010040100401004fe : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 16) (i j : ℕ) := (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^8)) (i j : ℕ) :=
    if i=8 then decide (j<8) && m.val.testBit j else if j=8 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 16,∃ h : Equiv.Perm (Fin (8+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 10 → Fin 16 → ℕ := ![
    ![
      0x8765432101c3b2a1908061d95084c050eca864201876542310143b2a190805d950e084030eca864201876543210143b2a190805d950ca04030eca8642017654321800c3b2a1908061d950c84010eca864200,
      0x3210876541c3b2a1908061d94c850070eca8642018765324101c3b2a1908061d94850c050eca8642018765342101c3b2a1908061d94904c050eca864201876524310143b2a190805d9520c84030eca864201,
      0x3218076541c3b2a1908061d8d4850070eca8642018763524101c3b2a1908061d89450c050eca8642018763542101c3b2a1908061d89504c050eca864201876254310143b2a190805d9610c84030eca864201,
      0x210876543143b2a190804c861d941070eca8642013218760541c3b2a1908061d8c8550070eca8642013218706541c3b2a1908061d8c9450070eca8642018763254101c3b2a1908061d88550c050eca864201,
      0x3281076541c3b2a1908061cd94850070eca8642018736524101c3b2a1908061c99450c050eca8642018736542101c3b2a1908061c99504c050eca864201872654310143b2a190805da150c84030eca864201,
      0x218076543143b2a190804ca05d941070eca8642013281760541c3b2a1908061cd88550070eca8642013281706541c3b2a1908061cd89450070eca8642018736254101c3b2a1908061c98550c050eca864201,
      0x218706543143b2a190804ca1c5941070eca8642013287160541c3b2a1908061cc98550070eca8642013287106541c3b2a1908061cc99450070eca8642018732654101c3b2a1908061c85950c050eca864201,
      0x8076543210c3b2a190804861d9500c50eca864201218765043143b2a190804ca1d9441070eca864201218760543143b2a190804ca1d8541070eca8642013287610541c3b2a1908061cc85950070eca864201,
      0x3821076541c3b2a1908060dd94850070eca8642018376524101c3b2a19080609d9450c050eca8642018376542101c3b2a19080609d9504c050eca864201827654310143b2a190805e1950c84030eca864201,
      0x281076543143b2a190804e085d941070eca8642013821760541c3b2a1908060dd88550070eca8642013821706541c3b2a1908060dd89450070eca8642018376254101c3b2a19080609d8550c050eca864201,
      0x281706543143b2a190804e09c5941070eca8642013827160541c3b2a1908060dc98550070eca8642013827106541c3b2a1908060dc99450070eca8642018372654101c3b2a19080609c5950c050eca864201,
      0x8706543210c3b2a190804a05d9500c50eca864201281765043143b2a190804e09d9441070eca864201281760543143b2a190804e09d8541070eca8642013827610541c3b2a1908060dc85950070eca864201,
      0x287106543143b2a190804e1c85941070eca8642013872160541c3b2a1908060c9d8550070eca8642013872106541c3b2a1908060c9d9450070eca8642018327654101c3b2a190806085d950c050eca864201,
      0x8760543210c3b2a190804a1c59500c50eca864201287165043143b2a190804e1c99441070eca864201287160543143b2a190804e1c98541070eca8642013872610541c3b2a1908060c9c5950070eca864201,
      0x8765043210c3b2a190804a1d85500c50eca864201287615043143b2a190804e1d89441070eca864201287610543143b2a190804e1d88541070eca8642013876210541c3b2a1908060c85d950070eca864201,
      0x87654321043b2a1908061d950c80430eca8642018765430210c3b2a190804a1d95040c50eca8642018765403210c3b2a190804a1d94500c50eca864201287651043143b2a190804e1d94841070eca864201],
    ![
      0x876543210310c3b2a180a1d95084c0a430eca8602876542310290c3b2a180a1d9504c808430eca8602876543210290c3b2a180a1d950c4808430eca8602876543210210c3b2a1809e1950c8402f0ca864201,
      0x72165438290c3b2a180a1d94c8500c430eca8602876532410310c3b2a180a1d94850c0a430eca8602876534210310c3b2a180a1d94904c0a430eca8602876524310290c3b2a180a1d9450c808430eca8602,
      0x72615438290c3b2a180a1d8d48500c430eca8602876352410310c3b2a180a1d89450c0a430eca8602876354210310c3b2a180a1d89504c0a430eca8602876254310290c3b2a180a1d8550c808430eca8602,
      0x708654321210c3b2a18081c9950c60a430eca8602072654138290c3b2a180a1d8c85500c430eca8602072651438290c3b2a180a1d8c94500c430eca8602876325410310c3b2a180a1d88550c0a430eca8602,
      0x76215438290c3b2a180a1cd948500c430eca8602873652410310c3b2a180a1c99450c0a430eca8602873654210310c3b2a180a1c99504c0a430eca8602872654310290c3b2a180a1c5950c808430eca8602,
      0x706854321210c3b2a18081d8950c60a430eca8602076254138290c3b2a180a1cd885500c430eca8602076251438290c3b2a180a1cd894500c430eca8602873625410310c3b2a180a1c98550c0a430eca8602,
      0x706584321210c3b2a18081d9490c60a430eca8602076524138290c3b2a180a1cc985500c430eca8602076521438290c3b2a180a1cc994500c430eca8602873265410310c3b2a180a1c85950c0a430eca8602,
      0x807654321090c3b2a1809c1950ca048430eca8602706543821210c3b2a18081d950c860a430eca8602706548321210c3b2a18081d9508c60a430eca8602076542138290c3b2a180a1cc859500c430eca8602,
      0x3821076541c032a190b9a0dd948500700ca8426e58376524101c032a118b9609d9450c042eca9064048376542101c032a190b9609d9504c042eca87040482765431010bb2a194011e1950c8402f0ca864201,
      0x28107654310410b2a1b94e085d9410700ca6428e63821760541c0329920b9a0dd885500700ca4286e53821706541c0329a10b9a0dd894500700ca4826e58376254101c0329218b9609d8550c042ecb086404,
      0x281706543104130aa1b94e09c59410700c6a428e63827160541c031a920b9a0dc985500700c4a286e53827106541c031aa10b9a0dc994500700c4a826e58372654101c0312a18b9609c5950c042ed0a86404,
      0x8706543210b8c32a19010a05d9500c4104ca862e5281765043104132a09b94e09d94410700c642a8e62817605431041328a1b94e09d85410700c64a28e63827610541c03192a0b9a0dc859500700c42a86e5,
      0x287106543104310aa1b94e1c8594107006ca428e63872160541c01b2920b9a0c9d855007004ca286e53872106541c01b2a10b9a0c9d945007004ca826e58327654101c0132a18b96085d950c042f0ca86404,
      0x8760543210b8b42a19010a1c59500c410c4a862e5287165043104312a09b94e1c9944107006c42a8e62871605431043128a1b94e1c9854107006c4a28e63872610541c01b12a0b9a0c9c595007004c2a86e5,
      0x8765043210b8b2c219010a1d85500c410ca4862e5287615043104329209b94e1d89441070064c2a8e62876105431043290a1b94e1d88541070064ca28e63876210541c01932a0b9a0c85d950070042ca86e5,
      0x87654321043b2a1908061d950c8042e2ca8650048765430210b8b2a1c1010a1d95040c410ca8642e58765403210b8b2a419010a1d94500c410ca8462e528765104310432a109b94e1d948410700642ca8e6],
    ![
      0x87654321019bb2a41081cdd9520804f0eca8604273765480213c3b2a19009e1d950c840e70eca84203876543210143b2a19080a1d950c84050eca864202876543210143b2a19080a1d950c84050eca864202,
      0x3210876541c3b2a1881261d950c48130eca8604288765432104c3b2a1900a21d950c841070eca8420387653421019bb2c21081cdd9610804f0eca6804273765840213c3b29a1009e1d94d0840e70eca84203,
      0x3218076541c3b229881261d914c48130ec8a604288764532104c3b229900a21d914c841070eca8420387635421019bb42a1081cdda150804f0ec6a804273768540213c3b1aa1009e1d8d50840e70eca84203,
      0x210876543143b2a18812a1d950c4814086ecb04288765432105021bb2940a010dd94861070eca842033218706541c3b21a881261d90d448130ec86a04288764352104c3b21a900a21d90d4841070eca84203,
      0x3281076541c3a329881261d194c48130e8ca604288746532104c3a329900a21d194c841070eca8420387365421019bc32a1081cde1950804f0e6ca804273786540213c39b2a1009e1cd950840e70eca84203,
      0x218076543143ab218812a1d590c481408e6cb042887564321050239b2940a011cd94861070eca842033281706541c3a31a881261d18d448130e8c6a04288746352104c3a31a900a21d18d4841070eca84203,
      0x218706543143aa318812a1d518c481408ec6b04288754632105023b1a940a011d8d4861070eca842033287106541c3a1b2881261d0d9448130e86ca04288743652104c3a1b2900a21d0d94841070eca84203,
      0x8076543210bc32a190815e1950c804a06eca90427786543021281bb2a1409c0dd950860e70eca84203218760543143aa1b0812a1d50d8481408eca704288754362105023b29940a011d94c861070eca84203,
      0x3821076541c23b298812611d94c481308eca604288476532104c23b29900a211d94c841070eca8420383765421019c3b2a1081ce1d950804f06eca804273876540213c1bb2a1009e0dd950840e70eca84203,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541c23b1a8812611d8d4481308ec6a04288476352104c23b1a900a211d8d4841070eca84203,
      0x281706543142ba318812a15d18c48140e8c6b0428857463210503a31a940a01d18d4861070eca842033827106541c239b28812611cd94481308e6ca04288473652104c239b2900a211cd94841070eca84203,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543142ba1b0812a15d0d848140e8ca70428857436210503a329940a01d194c861070eca84203,
      0x287106543142a3b18812a151d8c48140ec86b0428854763210503b21a940a01d90d4861070eca842033872106541c21bb28812610dd944813086eca04288437652104c21bb2900a210dd94841070eca84203,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543142a39b0812a151cd848140ec8a70428854736210503b229940a01d914c861070eca84203,
      0x8765043210bb2a4190815d9520c804a0eca690427765483021283b29a1409c1d94d0860e70eca84203287610543142a1bb0812a150dd848140eca870428854376210503b2a1940a01d950c861070eca84203,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210bb2a1c10815d950e0804a0eca870427765438021283b2a19409c1d950c860e70eca84203],
    ![
      0x8765432101c3b2a19080e1d950c84070eca8642038765432101c3b2a19080e1d950c84070eca8642038765432101c3b2a19080e1d950c84070eca8642038765432101c3b2a19080e1d950c84070eca864203,
      0x3210876541a3b2c19082d1d960c80570eca82064c4765830215c3b2a0981321d9504c8190eca80642b4765803215c3b2a1881321d950c48190eca86042b876543210643b2a1900ae1d950c841706420eca83,
      0x3218076541a3b4299082d1da14c80570ec8a2064c4768530215c3b228981321d9144c8190ec8a0642b4768503215c3b229881321d914c48190ec8a6042b876453210643b229900ae1d914c841706420eca83,
      0x210876543110821bb2c248410dda1530eca82064d2104378654c3b2a0981361d9504c81b064208ecac2104387654c3b2a1881361d950c481b06420e8cac8765432106c19083b22b20c841d951906420eca83,
      0x3281076541a3c3299082d1e194c80570e8ca2064c4786530215c3a328981321d1944c8190e8ca0642b4786503215c3a329881321d194c48190e8ca6042b874653210643a329900ae1d194c841706420eca83,
      0x218076543110a01bb2c248500dda1530eac82064d2140378654c3ab20981361d5904c81b062408ecac2140387654c3ab21881361d590c481b06240e8cac8756432106c18903b22b20c481d951906420eca83,
      0x218706543110a183b2c24850c1da1530ea8c2064d2143078654c3aa30981361d5184c81b062048ecac2143087654c3aa31881361d518c481b06204e8cac8754632106c18813b22b20c409d951906420eca83,
      0x8076543210bc32a190819e1950c804c50eca862097865430213143b2a09824a1d95040d2806430ecab7865403213143b28a1824a1d94500d280642f0cab2876510434a0190bb42ad00c85d961706420eca83,
      0x3821076541a43b299082d21d94c805708eca2064c4876530215c23b289813211d944c81908eca0642b4876503215c23b298813211d94c481908eca6042b8476532106423b29900ae11d94c841706420eca83,
      0x281076543112081bb2c249040dda1530aec82064d2410378654c2bb209813615d904c81b026408ecac2410387654c2bb218813615d90c481b02640e8cac8576432106c09903b22b204c81d951906420eca83,
      0x2817065431120983b2c24904c1da1530ae8c2064d2413078654c2ba309813615d184c81b026048ecac2413087654c2ba318813615d18c481b02604e8cac8574632106c09813b22b204c09d951906420eca83,
      0x8706543210bb42a190819da150c804c4f0ca86209768543021313c32a098249e195040d2860430ecab768540321313c328a18249e194500d286042f0cab2786510434a1810bb42ad0c085d961706420eca83,
      0x2871065431121883b2c2490c41da1530a8ec2064d2431078654c2a3b098136151d84c81b020648ecac2431087654c2a3b188136151d8c481b02064e8cac8547632106c08193b22b2040c9d951906420eca83,
      0x8760543210bb2c2190819d9610c804c4ed0a86209765843021313b42a098249da15040d2864030ecab765840321313b428a18249da14500d286402f0cab2768510434a1900bb42ad0c805d961706420eca83,
      0x8765043210bb2a4190819d9520c804c4ecb086209765483021313b2c2098249d961040d2864210ecab765480321313b2c0a18249d960500d286420f0cab2765810434a19083b42ad0c841d961706420eca83,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1808a1d94500c470eca4820328765104311c3b290a00ce1d948410706420eca83],
    ![
      0x1024376584940bb2a181c4090dd9612502eca86077685413025140bb2a181dda1504c094502eca86077685431025140bb2a181dda150c4094502eca8607210654387290832a1c394841950e1ca420ca870e5,
      0x2108765433940bb2a181c8421d950ce502eca86071024763584940bb2a181c4091d8d612502eca86071024736584940bb2a181c4091cd9612502eca86077685143025140bb2a181dda1450c094502eca8607,
      0x2107865433940bb2a181c841e1950ce502eca86071027463584940bb2a181c409d18d612502eca86071027436584940bb2a181c409d0d9612502eca86077681543025140bb2a181dda0550c094502eca8607,
      0x2108765431140bb2a181c8421d950c4502eca86072107658433940bb2a181c841d9610ce502eca86072107685433940bb2a181c841da150ce502eca86071027643584940bb2a181c409d90d612502eca8607,
      0x3281076541c38b2a18125e0d94850162f086ca04987365241019b932c2081de099450c0e2f0a8c604a87365421019b932a4081de099504c0e2f0a86c04a872654310143932a18809a1d50c8408d0ea864204,
      0x2180765431438b2a18128a1c59500ce4e70ca82073281760541c38b21a8125e0d88550162f08ca60493281706541c38b2298125e0d89450162f08c6a04987362541019b9342a081de098550c0e2f0ac8604a,
      0x2187065431438ab218128a1d85500ce4e6d0a82073287160541c38a31a8125e0c98550162f0c8a60493287106541c38a3298125e0c99450162f0c86a04987326541019b9432a081de085950c0e2f0ca8604a,
      0x8076543210bc32a190811e1950c804850eca862022187650431438aa1b0128a1d95040ce4e6ca902072187605431438aa318128a1d94500ce4e6cb082073287610541c38a1b28125e0c85950162f0ca86049,
      0x8127654305140bb2a180a049d90d412460eca90278127645304940bb2a1808c81da1504e460eca90278127654304940bb2a1808c81d96104e460eca90273207654813940bb2a180a085d950c04460eca9027,
      0x7208654312940bb2a180a049d50d814460eca90278127546305140bb2a180a049d0d9412460eca90278127564305140bb2a180a049d18d412460eca90278127465304940bb2a1808c81e19504e460eca9027,
      0x7206854312940bb2a180a0495d0d814460eca90278125746305140bb2a180a0491cd9412460eca90278125764305140bb2a180a0491d8d412460eca90278124765304940bb2a1808c821d9504e460eca9027,
      0x8706543210940bb2a1809c81950e04a460eca90277206548312940bb2a180a04950dd814460eca90277206584312940bb2a180a04951cd814460eca90278125476305140bb2a180a0490dd9412460eca9027,
      0x287106543103410aa1b94e1c85941062f086ca0493872160541c1832920b9a0c9d8550062f0a8c604a3872106541c1832a10b9a0c9d9450062f0a86c04a8327654101c1032a18b96085d950c0450eca86205,
      0x8760543210bb0c2a19010a1c59500c44e70ca8207287165043103412a09b94e1c99441062f08ca60492871605431034128a1b94e1c98541062f08c6a0493872610541c18312a0b9a0c9c5950062f0ac8604a,
      0x8765043210bb0ac219010a1d85500c44e6d0a8207287615043103429209b94e1d89441062f0c8a60492876105431034290a1b94e1d88541062f0c86a0493876210541c18132a0b9a0c85d950062f0ca8604a,
      0x87654321043b2a1908061d950c804250eca862028765430210bb0aa1c1010a1d95040c44e6ca902078765403210bb0aa419010a1d94500c44e6cb0820728765104310342a109b94e1d94841062f0ca86049],
    ![
      0x1024376584940bb2a18204090dd9612502eca86081024376584940bb2a18204090dd9612502eca860876854310253b42a188129da150c4094ed0a86204a76854310253b42a188129da150c4094ed0a86204a,
      0x2108765433940bb2a18208421d950ce502eca86082108765433940bb2a18208421d950ce502eca86081024736584940bb2a18204091cd9612502eca86081024736584940bb2a18204091cd9612502eca8608,
      0x2107865433940bb2a1820841e1950ce502eca86082107865433940bb2a1820841e1950ce502eca86081027436584940bb2a1820409d0d9612502eca86081027436584940bb2a1820409d0d9612502eca8608,
      0x2108765431140bb2a18208421d950c4502eca86082108765431140bb2a18208421d950c4502eca86082107685433940bb2a1820841da150ce502eca86082107685433940bb2a1820841da150ce502eca8608,
      0x3281076541a39b2c1082de0d94850190eca86240e783652410643b2a190839e099450c10e24860cb098736542101c39b2a1080dcc1950a04ee60ca850277306548213b9832a4109da1d50c840ad0ea864205,
      0x218076543110b821b2c24a1c59500d0cf06a8420e287165043433c1aa09038e1c99441186e90ca420b3281706541a39b429082de0d89450190eca68240e783625410643b29a10839e098550c10e24806cb09,
      0x218706543110ba01b2c24a1d85500d0cf0a68420e287615043433c29a09038e1d89441186e8d0a420b3287106541a39c329082de0c99450190ec6a8240e783265410643b1aa10839e085950c10e24086cb09,
      0x8076543210bc32a190815e1950c804a06eca90427786543021281bb2a1409c0dd950860e70eca84203218760543110ba1832c24a1d94500d0cf0a86420e287651043433c2a189038e1d94841186e8cb0420b,
      0x8127654305140bb2a180a049d90d412460eca902781276453049183b2c209cc81da1504e304eca86098127654304940bb2a1808c81d96104e460eca902732076548139183b2c209e085d950c04304eca8609,
      0x7208654312940bb2a180a049d50d814460eca902781275463051183b2c209e049d0d9412304eca86098127564305140bb2a180a049d18d412460eca902781274653049183b2c209cc81e19504e304eca8609,
      0x7206854312940bb2a180a0495d0d814460eca902781257463051183b2c209e0491cd9412304eca86098125764305140bb2a180a0491d8d412460eca902781247653049183b2c209cc821d9504e304eca8609,
      0x8706543210940bb2a1809c81950e04a460eca902772065483129183b2c209e04950dd814304eca86097206584312940bb2a180a04951cd814460eca902781254763051183b2c209e0490dd9412304eca8609,
      0x287106543103410aa1b94e1c85941062f086ca04938721605418bc21b029260c9d855006e24860cb093872106541c1832a10b9a0c9d9450062f0a86c04a83276541018bc2a18312a085d950c0470eca84206,
      0x8760543210bb0c2a19010a1c59500c44e70ca82072871650431139c328a01ce1c99441066e90ca420b2871605431034128a1b94e1c98541062f08c6a04938726105418bc231829260c9c595006e24806cb09,
      0x8765043210bb0ac219010a1d85500c44e6d0a82072876150431139b428a01ce1d89441066e8d0a420b2876105431034290a1b94e1d88541062f0c86a04938762105418bc321829260c85d95006e24086cb09,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210bb0aa419010a1d94500c44e6cb082072876510431139b2c0a01ce1d94841066e8cb0420b],
    ![
      0x8765432101c3b2a19080d0dd960805086ecb04028437658021421bb2c010a10dd960409286ecb020497865432103bc32a19081de1950c840ef0ca8642077865432103bc32a19081de1950c840ef0ca864207,
      0x3210876541a3b2c19082dd95040e09a50a8e6c02e76541083269baa41300b95040c9da1a70eca8420b7865342105b8aa0319435cd50a0581c46a8f0c20e735428610711aa3c0b0395040c9da1a70eca8420b,
      0x3218076541a3b4299082dd94500e09a50ae86c02e76514083269bac21300b9504c09da1a70eca8420b78635421059a8a013b435cd4920581c46ae90c20e735248610711aba40b039504c09da1a70eca8420b,
      0x210876543110821bb2c24861d9500d0c6ea90420e218765043431baa409038ca1d94411870eca8420b281760543393c328a182184d51c821cd0ea86402e6135470287343aa1810b8ca1d94411870eca8420b,
      0x3281076541a3c3299082dd85500e09a50ea86c02e76154083269bc2a1300b950c409da1a70eca8420b78365421059aa0813b435cc9520581c46ea90c20e732548610711baa40b03950c409da1a70eca8420b,
      0x218076543110a01bb2c2485e19500d0c6ae90420e217865043431aba409038c9e194411870eca8420b287160543393b428a1821854d1c821cd0ae86402e6153470287342ba1810b8c9e194411870eca8420b,
      0x218706543110a183b2c2485da1500d0c6a8f0420e217685043431aa3c09038c9da14411870eca8420b287610543393b2c0a18218550dc821cd0a8e6402e6154370287342a39810b8c9da14411870eca8420b,
      0x8076543210bc32a099010861d9500c450eca682072187650431143b298a01cca1d94410670eca8420b7865403212143b28a180809d94e050e48ecb060280276531843923b2c018a0ca1d94410670eca8420b,
      0x3821076541c23b298812611d94c481308eca604288476532104c23b29900a211d94c841070eca842038376542101a43b29908220dd950840690eca642088376542101a43b29908220dd950840690eca64208,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541b8aa03194350dda14805646a8f0c20e437685021591aa3c0b03a05d914c81830eca8640c,
      0x281706543142ba318812a15d18c48140e8c6b0428857463210503a31a940a01d18d4861070eca8420338271065419a8a013b4350de194805646ae90c20e437865021591aba40b03a05d194c81830eca8640c,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543113c328a18209c50c1a152d0ea86402e2714308654b43aa1810ba05d518c81a30eca8640c,
      0x287106543142a3b18812a151d8c48140ec86b0428854763210503b21a940a01d90d4861070eca8420338721065419aa0813b4350e1d94805646ea90c20e438765021591baa40b03a051d94c81830eca8640c,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543113b428a18209d04c1a152d0ae86402e2741308654b42ba1810ba055d18c81a30eca8640c,
      0x8765043210bb2a4190815d9520c804a0eca690427765483021283b29a1409c1d94d0860e70eca84203287610543113b2c0a18209d0c41a152d0a8e6402e2743108654b42a39810ba0551d8c81a30eca8640c,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1809c9952040ca48ecb060287265480132923b2c018a021d94c850e30eca8640c],
    ![
      0x78654132063c32a099031cd5208581ce6a9042c0e735482610739aa41308395040c9da1aa82064ed0d78654321043c32a190821e1950c8410f0ca86420878654321043c32a190821e1950c8410f0ca864208,
      0x3210876541990843b2a0dd95040e09aeca820704d7654108326bb2a08419355040c9da1aa82064ed0d78651432063c328a19031cd50a0581ce6a8502c0e735428610739aa14308395040c9da1aa82064ed0d,
      0x281704653409b3842a13984d5d0821d0eca86240f613574028743b2a19083cca1d944118f06420ca8c382710654639c13288230d9e150049d0ce6a8204e36785410274339aa00938ca1d944118f06420ca8c,
      0x2108765431010c3b2a19c861d9500d02c6ea9004e21876504340b1baa04138ca1d944118f06420ca8c281740653409b3c02a13984d51c821d0eca68240f613547028743b29a1083cca1d944118f06420ca8c,
      0x287104653409bb042a139854dd0821d0eac86240f615374028743ab219083cc9e1944118f06420ca8c387210654639943288230da1d50049d0c6ea8204e3687541027431baa00938c9e1944118f06420ca8c,
      0x21807654310140bb2a19c85e19500d02ce6a9004e21786504340b39aa04138c9e1944118f06420ca8c287140653409bb402a139854d1c821d0eac68240f615347028743ab1a1083cc9e1944118f06420ca8c,
      0x786502431281bb142a09c09d8d6050e26a850ec0e027635184389aa1433838ca1d944106f06420ca8c03762154839c3b10aa00c09d90e05506ea820d04d02764318541baa0843134ca1d944106f06420ca8c,
      0x8076543210bc3290a1814861d9500c450ec86a2082187650431143b218a820ca1d944106f06420ca8c786520431281bb412a09c09d94e050e26a904ec0e027653184389aa4133838ca1d944106f06420ca8c,
      0x3821076541b8aa30194350dd960805646a90ec20e437658021591aa438b03a05d950c81830ec8a640c8376542101b821b290c220dd9508406e086ca43088376542101b821b290c220dd9508406e086ca4308,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541b8aa03194350dda14805646a8f0c20e437685021591aa3c0b03a05d914c81830eca8640c,
      0x281706543113c30aa18209c500da152d0ea68402e2714038654b43a9a010ba05d590c81a30ec8a640c3827106541b9c132882310de19480570ce6a8204e4378650215c339aa0093a05d194c81830eca8640d,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543113c328a18209c50c1a152d0ea86402e2714308654b43aa1810ba05d518c81a30eca8640c,
      0x287106543113b40aa18209d040da152d0ae68402e2741038654b42b9a010ba055d90c81a30ec8a640c3872106541b99432882310e1d9480570c6ea8204e4387650215c31baa0093a051d94c81830eca8640d,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543113b428a18209d04c1a152d0ae86402e2741308654b42ba1810ba055d18c81a30eca8640c,
      0x8765043210943b0aa1809c9961040ca48ed0a60287265840132923b42818a021d8d4850e30ec8a640c28761054311c3b10aa00e0551d808d46ea820d04d81547620351baa084313421d90c855030eca8640d,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1809c9952040ca48ecb060287265480132923b2c018a021d94c850e30eca8640c],
    ![
      0x7465830215ba32c1810add1960c0856e8cb06042b7654108326bb2a0841935d950420c9aeca821064d7865432104bc32a190825e1950c8412f0ca8642097865432104bc32a190825e1950c8412f0ca864209,
      0x3210876541990843b2a0cc8421d950664210eca837654108326bb2a0841935d950420c9aeca821064d7465380215ba329c010add194e00856e8ca70042b7654108326bb2a0841935d950420c9aeca821064d,
      0x2014873654030992ba438184c95e11c62c0f04a8e21876504340b1baa0413858dd500a1c70eca8420d7863542106bb18aa01439d8c550209ce502ca086821876504340b1baa0413858dd500a1c70eca8420d,
      0x2108765431010c3b2a19c0861d94d0e0430eca86821876504340b1baa0413858dd500a1c70eca8420d20147836540309a93a438184d49e11c62c10e4a8e21876504340b1baa0413858dd500a1c70eca8420d,
      0x2041873654031892ba43818c495e11c42c10e6a8e21786504340b39aa0413859cd500a1c70eca8420d7836542106bb09aa01439d84d50209ce430ca086821786504340b39aa0413859cd500a1c70eca8420d,
      0x21807654310140bb2a19c0a05d94d0e0502eca86821786504340b39aa0413859cd500a1c70eca8420d20417836540318a93a43818c549e11c42c0f06a8e21786504340b39aa0413859cd500a1c70eca8420d,
      0x7865034213143b0a29824a1d85140d28064f02cab21876504311021bb0ac20810dd8615070eca8420d2876105434a0193b0c2ad00c9d856170642ec0a8321876504311021bb0ac20810dd8615070eca8420d,
      0x8076543210bc329920819e194c9004c50ec86a20921876504311021bb0ac20810dd8615070eca8420d7865304213143b20a9824a1d90540d280650e2cab21876504311021bb0ac20810dd8615070eca8420d,
      0x3821076541b8aa3019435c55180e09a2ea80d064d437658021591aa438b038c951e0581c68ed0a042b8376542101b821b290c21c10d94a050b0ec86420a8376542101b821b290c21c10d94a050b0ec86420a,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541b8aa0319435c55018e09a2ea8c1064d437685021591aa3c0b038c9521c581c68ecb0042b,
      0x281706543113c30aa18209e185500d06f0c4a820c2714038654b43a9a010b9a1d4d0049c68ed0a042b3827106541b9c13288231ce09945018e502ca08684378650215c339aa0093a19cd50085ce420870ca9,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543113c328a18209e194500d06f0ca4820c2714308654b43aa1810b9a1d50c049c68ecb0042b,
      0x287106543113b40aa18209da05500d06ed04a820c2741038654b42b9a010b9a15cd0049c68ed0a042b3872106541b9943288231cca1945018e430ca08684387650215c31baa0093a18dd50085ce420870ca9,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543113b428a18209da14500d06ed0a4820c2741308654b42ba1810b9a15d0c049c68ecb0042b,
      0x8765043210943b0aa1808a1d85500c470ec4a8203716584032211bb428209c8dda14050e68ed0a042b28761054311c3b10aa00ce1d88541070642ec0a8308652174328c3b219282461d90c8152e420870ca9,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1808a1d94500c470eca48203716548032211bb2c0209c8dd960050e68ecb0042b],
    ![
      0x312807465621b42b8903cc4a01d195886d0ae240f76835241062a18bb40139da0d490418a862ed004e534278601729a13c300b94d09e1805ca684f0c02e534278601729a13c300b94d09e1805ca684f0c02e,
      0x28107463541438b2a183c4d81e1491ca2ec50086f63105278472b38c1201be19c94500dea624c0f08e38217064562431ba9083dce18945018a268ce104e38217064562431ba9083dce18945018a268ce104e,
      0x3218076541881b9432a30c8601d9506206e50ca8c76835241062a18bb40139da0d490418a862ed004e78615430263c30aa18131e18550c098f0c2a8604c58764321072c3b219083961d90c841cb0ec86420e,
      0x210876543110c3b2a1820085e194d0e2c6ae9040e21876504341943b28a03058d5d00a1cf06240c8ac2814706354309aa3940384da1c1491d0ec6a8204f61354708271943b28a031e18d14841ef06240c8ac,
      0x273168543b1a83c210ba1d4d85081a70e2c8a04c3287160541bb18c1282304e1c981158a624c0f08e13526078474229339883cdd86094118e26c500a8c31762805463b18c12823152099cc41ea624c0f08e,
      0x7860524132943832298a00dc9a1450e70e2c8a04c027386154398bc23029304d49e1811ca624c0f08e0372615843892b21c3838e1c9854106e26c500a8c835716240698bc23029305e0d890158a624c0f08e,
      0x218706543110ba4329820851c18e152c6a4f0802e3287160541bb18c1282304e1c981158aec062850e28741063540b42813a1b99d48c5021d08a2ce640f31762805463b18c12823152099cc41eaec062850e,
      0x807654321090c3b2a1809e1894500ca50e8c6a02821876504311943b28a00ca1d18c4150f06240c8ac7862504132813b29c209c0de189450e24ae870c0e02765314839943b28a00c4d610981dcf06240c8ac,
      0x24180736543298ba4103994c5d2009c6f04ca820c186307254739b42a0813dcda150481ee270048cac716845032638b4228193159e0d0481cacf068240e716845032638b4228193159e0d0481cacf068240e,
      0x281076543113c0b2a18209e059500d06f04ca820c07216835438a9b239403854d91c821ce270048cac38217065418b984132a31ce18945018a268ce104e38217065418b984132a31ce18945018a268ce104e,
      0x2817065431120b81b2c24905c0da1530ae2c8064d278615043432bc1a0903995e0d0409c2ed08a064c38271065419c138832a0c60dc819158306e40c8ac17380246560b9c01232b0dda150409e6ed0a8204f,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca842032817605431138a1832c249e194500d0d0ea86420e2714308654c0baa318135a1d50c049c30eca8604c,
      0x726805143283b11aa409c1d88d5060e70e4ca820308732615438ba91a340385d48d1821ce270048cac24780136540ac310239b8dd86094118e26c500a8c625713048740aa3b1183d4a11d84c1ea0ce26490e,
      0x87605432109438b2a1808a1c59500c470e4ca82037268150432923c1b028a091e0d80550e270048cac28716054311238b41a820e1c9854106e26c500a8c2741608354b129c3820b85e0d890158a0ce26490e,
      0x8765043210bb294218815d94a10c04a0ed06a8427287615043113b242898209d921440d02ed08a064c287610543103c310aa19c9d920540d02af06c804e24761805340c3ab1821389591e040dec0430e8a6f,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210b932a409814a1d94500c448ecb062087265480312843b299209c91d96004d030eca8604c]]
  let code (k : Fin 10) (m : Fin (2^8)) :=
    (blocks k (Fin.ofNat 16 (m.val/16))) >>> (41*(m.val%16))
  let choice (k m) := Fin.ofNat 16 ((code k m)%32)
  let lab (k m) (i : Fin 9) := Fin.ofNat 9 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 9,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 9) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

private def adj9 (k : Fin 16) (i j : Fin 9) : Bool :=
  (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i.val+j.val)

private lemma cover_nine :
  ∀ G : SimpleGraph (Fin 9),G.CliqueFree 3 →
    ∃ k : Fin 16,∃ f : Equiv.Perm (Fin 9),∀ i j,G.Adj i j → adj9 k (f i) (f j)=true := by
  let g1 (k : Fin 1) (i j : ℕ) := (0x0 : ℕ).testBit (100*k.val+10*i+j)
  let g2 (k : Fin 1) (i j : ℕ) := (0x402 : ℕ).testBit (100*k.val+10*i+j)
  let g3 (k : Fin 1) (i j : ℕ) := (0x100406 : ℕ).testBit (100*k.val+10*i+j)
  let g4 (k : Fin 2) (i j : ℕ) := (0x180902406000000000000000004010040e : ℕ).testBit (100*k.val+10*i+j)
  let g5 (k : Fin 3) (i j : ℕ) := (0x3018090601400000000000000e044110440e000000000000001004010041e : ℕ).testBit (100*k.val+10*i+j)
  let g6 (k : Fin 4) (i j : ℕ) := (0xc0e044110c02c000000000001c0701c380e038000000000007821084210841e000000000000401004010043e : ℕ).testBit (100*k.val+10*i+j)
  let g7 (k : Fin 6) (i j : ℕ) := (0x901c07118380e0700000000007078210846018058000000000307821084211805c000000000701c0701c781e078000000003e10441104411043e000000000100401004010047e : ℕ).testBit (100*k.val+10*i+j)
  let g8 (k : Fin 10) (i j : ℕ) := (0xa8072502321468340580000006c0701c8421078380e0000000640701c86218781e0e0000000240701c07218781e0f00000001c3e10441104c0300b80000000c3e1044110441300bc0000003c0f03c0f3c0f03c0f00000001c0701c0701cf83e0f8000001f88120481204812047e00000004010040100401004fe : ℕ).testBit (100*k.val+10*i+j)
  let g9 (k : Fin 16) (i j : ℕ) := (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i+j)
  have h1 : ∀ G : SimpleGraph (Fin 1),G.CliqueFree 3 →
    ∃ k : Fin 1,∃ f : Equiv.Perm (Fin 1),∀ i j,G.Adj i j → g1 k (f i).val (f j).val=true := by
    intro G _
    exact ⟨0,Equiv.refl _,fun i j h => False.elim (h.ne (Subsingleton.elim i j))⟩
  have h2 := grow_catalog g1 g2 h1 extensions_1
  have h3 := grow_catalog g2 g3 h2 extensions_2
  have h4 := grow_catalog g3 g4 h3 extensions_3
  have h5 := grow_catalog g4 g5 h4 extensions_4
  have h6 := grow_catalog g5 g6 h5 extensions_5
  have h7 := grow_catalog g6 g7 h6 extensions_6
  have h8 := grow_catalog g7 g8 h7 extensions_7
  have h9 := grow_catalog g8 g9 h8 extensions_8
  simpa only [g9,adj9] using h9



/-- The bipartite graph has at least 17 edges and at most 20 possible
crossing edges. An independent set meeting both sides twice would cost
four missing edges. Count everything in both orientations. -/
theorem bipCharge {V : Type} [Fintype V] (G : SimpleGraph V)
    (cardV : Fintype.card V = 9)
    (dense : 34 ≤ ∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0)
    (c : V → Bool) (hc : ∀ i j, G.Adj i j → c i ≠ c j)
    (I : V → Prop) (hi : ∀ i j, I i → I j → ¬G.Adj i j) :
    min (∑ i, if I i ∧ c i = false then (1:ℕ) else 0)
      (∑ i, if I i ∧ c i = true then (1:ℕ) else 0) ≤ 1 := by
  let a (i : V) : ℕ := if c i = false then 1 else 0
  let b (i : V) : ℕ := if c i = true then 1 else 0
  let x (i : V) : ℕ := if I i ∧ c i = false then 1 else 0
  let y (i : V) : ℕ := if I i ∧ c i = true then 1 else 0
  have split : (∑ i, a i) + (∑ i, b i) = 9 := by
    rw [←sum_add_distrib]
    have h (i : V) : a i + b i = 1 := by cases h : c i <;> simp [a,b,h]
    simp [h,cardV]
  have capacity (r s : ℕ) (hrs : r+s = 9) : r*s ≤ 20 := by
    have hr : r ≤ 9 := by omega
    interval_cases r <;> omega
  have local_bound (i j : V) :
      (if G.Adj i j then (1:ℕ) else 0) + (x i*y j+y i*x j) ≤ a i*b j+b i*a j := by
    by_cases edge : G.Adj i j
    · have diff := hc i j edge
      have disj : ¬ (I i ∧ I j) := fun h => hi i j h.1 h.2 edge
      cases h₁ : c i <;> cases h₂ : c j <;> by_cases hi' : I i <;>
        simp [edge,x,y,a,b,h₁,h₂,hi'] at diff disj ⊢
      all_goals simp [disj]
    · cases h₁ : c i <;> cases h₂ : c j <;> by_cases hi' : I i <;> by_cases hj' : I j <;>
        simp [edge,x,y,a,b,h₁,h₂,hi',hj']
  have total := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => local_bound i j))
  simp only [sum_add_distrib,←mul_sum,←sum_mul] at total
  have cap := capacity _ _ split
  rw [mul_comm (∑ i,b i) (∑ i,a i), mul_comm (∑ i,y i) (∑ i,x i)] at total
  change min (∑ i,x i) (∑ i,y i) ≤ 1
  by_contra! h
  have too : 2*2 ≤ (∑ i,x i)*(∑ i,y i) :=
    Nat.mul_le_mul (h.trans_le (min_le_left _ _)) (h.trans_le (min_le_right _ _))
  omega


private def load {V : Type} [Fintype V] (I : V → Prop) [DecidablePred I]
    (c : V → Bool) : ℕ :=
  min (∑ i, if I i ∧ c i = false then 1 else 0)
      (∑ i, if I i ∧ c i = true then 1 else 0)

private def loss {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) : ℕ :=
  ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0

private def bits (b : ℕ) (i : Fin 9) : Bool := b.testBit i.val
private def leftCut (k : Fin 16) := bits (if k = 11 then 15 else 31)
private def rightCut (k : Fin 16) := bits (if k = 11 then 241 else 240)
private def bipCut (k : Fin 16) := bits (if k = 2 then 7 else 15)

private def cost9 (k : Fin 16) (c : Fin 9 → Bool) : ℕ :=
  ∑ i, ∑ j, if adj9 k i j = true ∧ c i = c j then 1 else 0

/-- The dense nonbipartite templates are 11 and 12 and have exactly 17
edges. In each, two explicit cuts lose four edges altogether. -/
private theorem classify : ∀ k : Fin 16,
    34 ≤ (∑ i, ∑ j, if adj9 k i j then (1:ℕ) else 0) →
    (∀ i j, adj9 k i j = true → bipCut k i ≠ bipCut k j) ∨
    ((k = 11 ∨ k = 12) ∧
     (∑ i, ∑ j, if adj9 k i j then (1:ℕ) else 0) = 34 ∧
     cost9 k (leftCut k) + cost9 k (rightCut k) = 8) := by
  decide +kernel

/- Every independent attachment pays at most one edge in the two cuts combined. -/
set_option maxHeartbeats 6000000 in
private theorem load_table : ∀ k : Fin 16, k = 11 ∨ k = 12 →
    ∀ x : Fin (2^9),
    let I := fun i : Fin 9 => x.val.testBit i.val = true
    (∀ i j, I i → I j → adj9 k i j ≠ true) →
    load I (leftCut k) + load I (rightCut k) ≤ 1 := by
  decide +kernel


private theorem transfer_load {V : Type} [Fintype V] (f : V ≃ Fin 9)
    (I : V → Prop) [DecidablePred I] (J : Fin 9 → Prop) [DecidablePred J]
    (hj : ∀ i, J (f i) ↔ I i) (c : Fin 9 → Bool) :
    load I (c ∘ f) = load J c := by
  have eq (b : Bool) : (∑ i, if I i ∧ (c ∘ f) i = b then (1:ℕ) else 0) =
      ∑ i, if J i ∧ c i = b then 1 else 0 :=
    Fintype.sum_equiv f _ _ (by intro i; simp only [Function.comp_apply, hj])
  exact congrArg₂ min (eq false) (eq true)

private theorem push_sum {V : Type} [Fintype V] (f : V ≃ Fin 9)
    (w : Fin 9 → Fin 9 → ℕ) :
    (∑ i, ∑ j, w (f i) (f j)) = ∑ i, ∑ j, w i j :=
  Fintype.sum_equiv f _ _ (fun _ => Fintype.sum_equiv f _ _ (fun _ => rfl))

private theorem transfer_loss {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V ≃ Fin 9) (k : Fin 16)
    (h : ∀ i j, G.Adj i j ↔ adj9 k (f i) (f j) = true) (c : Fin 9 → Bool) :
    loss G (c ∘ f) = cost9 k c := by
  unfold loss cost9
  rw [← push_sum f (fun i j => if adj9 k i j = true ∧ c i = c j then 1 else 0)]
  simp only [Function.comp_apply, h]

private theorem pair_of_cuts {V : Type} [Fintype V] (G : SimpleGraph V)
    (cardV : Fintype.card V = 9) (tri : G.CliqueFree 3)
    (dense : 34 ≤ ∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) :
    ∃ (c d : V → Bool) (m : ℕ),
      loss G c + loss G d + 22 * m ≤ 44 ∧
      ∀ I : V → Prop, (∀ i j, I i → I j → ¬G.Adj i j) → load I c + load I d ≤ m := by
  let e := Fintype.equivFinOfCardEq cardV
  let T := G.comap e.symm
  have clean : T.CliqueFree 3 := by
    intro S hS
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp hS
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj (e.symm i) (e.symm j) from ij,
        show G.Adj (e.symm i) (e.symm k) from ik,
        show G.Adj (e.symm j) (e.symm k) from jk⟩)
  obtain ⟨k,p,hp⟩ := cover_nine T clean
  let f := e.trans p
  have hom (i j : V) (edge : G.Adj i j) : adj9 k (f i) (f j) = true :=
    hp (e i) (e j) (by simpa [T] using edge)
  let a (i j : V) := if G.Adj i j then (1:ℕ) else 0
  let b (i j : Fin 9) := if adj9 k i j then (1:ℕ) else 0
  have le (i j : V) : a i j ≤ b (f i) (f j) := by
    by_cases h : G.Adj i j
    · simp [a,b,h,hom i j h]
    · simp [a,h]
  have sub (i : V) : (∑ j, a i j) ≤ ∑ j, b (f i) (f j) := sum_le_sum fun j _ => le i j
  have below : 34 ≤ ∑ i, ∑ j, b i j := by
    rw [← push_sum f b]
    exact dense.trans (sum_le_sum fun i _ => sub i)
  rcases classify k below with hc | ⟨hk, hcount, hc⟩
  · let c := bipCut k ∘ f
    have proper (i j : V) (h : G.Adj i j) : c i ≠ c j := hc _ _ (hom i j h)
    have hl : loss G c = 0 := by
      unfold loss
      exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg (fun h => proper i j h.1 h.2)
    refine ⟨c,c,2,by omega,?_⟩
    intro I hi
    have h : load I c ≤ 1 := bipCharge G cardV dense c proper I hi
    exact Nat.add_le_add h h
  · have eq : (∑ i, ∑ j, a i j) = ∑ i, ∑ j, b (f i) (f j) := by
      refine le_antisymm (sum_le_sum fun i _ => sub i) ?_
      rw [push_sum f b]
      exact hcount.le.trans dense
    have full (i j : V) : G.Adj i j ↔ adj9 k (f i) (f j) = true := by
      refine ⟨hom _ _, fun h => ?_⟩
      have row := (sum_eq_sum_iff_of_le (fun i _ => sub i)).mp eq i (mem_univ i)
      have val := (sum_eq_sum_iff_of_le (fun j _ => le i j)).mp row j (mem_univ j)
      simpa [a,b,h] using val
    refine ⟨leftCut k ∘ f, rightCut k ∘ f, 1, ?_, ?_⟩
    · rw [transfer_loss G f k full, transfer_loss G f k full, hc]
      decide
    intro I hi
    obtain ⟨x,hx⟩ := pack_bits (fun i => decide (I (f.symm i)))
    let J := fun i : Fin 9 => x.val.testBit i.val = true
    have hj (i : V) : J (f i) ↔ I i := by simp [J, hx]
    rw [transfer_load f I J hj, transfer_load f I J hj]
    apply load_table k hk x
    intro u v
    obtain ⟨i,rfl⟩ := f.surjective u
    obtain ⟨j,rfl⟩ := f.surjective v
    exact fun hu hv h => hi i j ((hj i).mp hu) ((hj j).mp hv) ((full i j).mpr h)

theorem extension (G : SimpleGraph (Fin 21)) (tri : G.CliqueFree 3) (v : Fin 21)
    (hv : G.degree v = 11) (B : Finset (Fin 21)) (hB : B = (G.neighborFinset v)ᶜ.erase v) (c : ↥B → Bool) :
    ∃ f : Fin 21 → Bool,
      (∑ i,∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) ≤
      (∑ i : ↥B,∑ j : ↥B, if G.Adj i.val j.val ∧ c i = c j then (1:ℕ) else 0) +
      2 * (∑ a ∈ G.neighborFinset v, min
        (∑ i : ↥B, if G.Adj a i.val ∧ c i = false then (1:ℕ) else 0)
        (∑ i : ↥B, if G.Adj a i.val ∧ c i = true then (1:ℕ) else 0)) + 10 := by
  classical
  let N := G.neighborFinset v
  have hn : v ∉ N := G.notMem_neighborFinset_self v
  have hncard : N.card = 11 := (G.card_neighborFinset_eq_degree v).trans hv
  have hnv : v ∈ Nᶜ := mem_compl.mpr hn
  have hout : Nᶜ = insert v B := by rw [hB, insert_erase hnv]
  have hvB : v ∉ B := by rw [hB]; exact notMem_erase _ _
  have hfree (x : Fin 21) (hx : x ∈ B) : ¬ G.Adj v x := by
    rw [hB] at hx
    exact fun h => mem_compl.mp (mem_of_mem_erase hx) ((G.mem_neighborFinset v x).mpr h)
  let charge (a : Fin 21) (b : Bool) :=
    ∑ i : ↥B, if G.Adj a i.val ∧ c i = b then (1:ℕ) else 0
  let selected (a : Fin 21) := if charge a false ≤ charge a true then false else true
  have hmin (a : Fin 21) :
      charge a (selected a) = min (charge a false) (charge a true) := by
    dsimp only [selected]
    split
    · exact (min_eq_left (by assumption)).symm
    · exact (min_eq_right (by omega)).symm
  let tally (b : Bool) := ∑ a ∈ N, if selected a = b then (1:ℕ) else 0
  have ht : tally false + tally true = 11 := by
    dsimp only [tally]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _a ∈ N, (1:ℕ) := by
        apply sum_congr rfl
        intro a _
        cases selected a <;> decide
      _ = 11 := by simp [hncard]
  obtain ⟨root,hr⟩ : ∃ b, tally b ≤ 5 := by
    by_cases h : tally false ≤ 5
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  let f (x : Fin 21) := if h : x ∈ B then c ⟨x,h⟩ else if x = v then root else selected x
  have fB (x : ↥B) : f x.val = c x := by simp [f,x.property]
  have fN (a : Fin 21) (ha : a ∈ N) : f a = selected a := by
    have hh : a ∉ B := fun hb => hfree a hb ((G.mem_neighborFinset v a).mp ha)
    have hne : a ≠ v := fun h => hn (h ▸ ha)
    simp [f,hh,hne]
  have fv : f v = root := by simp [f,hvB]
  let w (a b : Fin 21) := if G.Adj a b ∧ f a = f b then (1:ℕ) else 0
  have flip (a b : Fin 21) : w a b = w b a := by
    unfold w
    exact if_congr ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩ rfl rfl
  have hNN : (∑ a ∈ N, ∑ b ∈ N, w a b) = 0 := by
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg ?_
    intro h
    exact tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v a).mp ha,
      (G.mem_neighborFinset v b).mp hb,h.1⟩)
  have hc : (∑ a ∈ N, ∑ x ∈ Nᶜ, w a x) =
      tally root + ∑ a ∈ N, min (charge a false) (charge a true) := by
    dsimp only [tally]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    rw [hout, sum_insert hvB, ← hmin]
    congr 1
    · have h : G.Adj a v := ((G.mem_neighborFinset v a).mp ha).symm
      simp only [w,fN _ ha,fv,h,true_and]
    · rw [Finset.sum_subtype B (fun _ => Iff.rfl)]
      unfold charge
      apply sum_congr rfl
      intro i _
      simp only [w,fN _ ha,fB,eq_comm]
  have hc' : (∑ x ∈ Nᶜ, ∑ a ∈ N, w x a) = ∑ a ∈ N, ∑ x ∈ Nᶜ, w a x := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => flip x a
  have hoff (x : Fin 21) (hx : x ∈ Nᶜ) : w v x = 0 :=
    if_neg fun h => mem_compl.mp hx ((G.mem_neighborFinset v x).mpr h.1)
  have hin : (∑ x ∈ Nᶜ, ∑ y ∈ Nᶜ, w x y) =
      ∑ i : ↥B, ∑ j : ↥B, if G.Adj i.val j.val ∧ c i = c j then (1:ℕ) else 0 := by
    have hz : (∑ y ∈ Nᶜ, w v y) = 0 := sum_eq_zero hoff
    have reduce (h : Fin 21 → ℕ) : (∑ x ∈ Nᶜ, h x) = h v + ∑ x ∈ B, h x := by
      rw [hout, sum_insert hvB]
    rw [reduce, hz, zero_add, Finset.sum_subtype B (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro i _
    have hv0 : w i.val v = 0 := (flip _ _).trans (if_neg fun h => hfree _ i.property h.1)
    rw [reduce, hv0, zero_add, Finset.sum_subtype B (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro j _
    simp only [w,fB]
  refine ⟨f, ?_⟩
  change (∑ x, ∑ y, w x y) ≤ _ + 2 * (∑ a ∈ N, min (charge a false) (charge a true)) + 10
  rw [← sum_add_sum_compl N]
  simp_rw [← sum_add_sum_compl N (w _), sum_add_distrib]
  rw [hNN,hc',hc,hin]
  omega



-- The induced edge count and neighbourhood cut are adapted from the order-21 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H1.R1.lean#L98-L126
private lemma neighbourhood_induced_loss {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) (c : V → Bool)
    (hspec : ∀ i j, (K.Adj i j ∧ c i = c j) ↔ (i ∈ W ∧ j ∈ W) ∧ K.Adj i j) :
    (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      2 * (K.induce (W : Set V)).edgeFinset.card := by
  classical
  have restricted (i j : V) :
      (if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        if i ∈ W then (if j ∈ W then (if K.Adj i j then 1 else 0) else 0) else 0 := by
    by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;> simp [hspec, hi, hj]
  simp_rw [restricted]
  have restrictRow (i : V) :
      (∑ j, if i ∈ W then (if j ∈ W then (if K.Adj i j then (1 : ℕ) else 0) else 0) else 0) =
        if i ∈ W then ∑ j ∈ W, if K.Adj i j then 1 else 0 else 0 := by
    by_cases hi : i ∈ W <;> simp [hi]
  simp_rw [restrictRow]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, univ_inter]
  let H := K.induce (W : Set V)
  have inner (i : ↥(W : Set V)) :
      (∑ j ∈ W, if K.Adj i.val j then (1 : ℕ) else 0) = H.degree i := by
    rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
    change (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i
    rw [← Finset.sum_filter, ← neighborFinset_eq_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
    simp
  rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
  simp_rw [inner]
  exact H.sum_degrees_eq_twice_card_edges

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H1.R1.lean#L162-L184
theorem sparse (G : SimpleGraph (Fin 21)) (tri : G.CliqueFree 3)
    (v : Fin 21) (B : Finset (Fin 21)) (hB : B = (G.neighborFinset v)ᶜ.erase v)
    (low : (∑ i : ↥B, ∑ j : ↥B, if G.Adj i.val j.val then (1:ℕ) else 0) < 34) :
    ∃ f : Fin 21 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) ≤ 32 := by
  let c (i : Fin 21) : Bool := decide (G.Adj v i)
  refine ⟨c, ?_⟩
  have hspec (i j : Fin 21) : (G.Adj i j ∧ c i = c j) ↔ (i ∈ B ∧ j ∈ B) ∧ G.Adj i j := by
    constructor
    · rintro ⟨ij, same⟩
      have equiv : G.Adj v i ↔ G.Adj v j := by
        by_cases vi : G.Adj v i <;> by_cases vj : G.Adj v j <;> simp [c,vi,vj] at same ⊢
      have ni : ¬ G.Adj v i := fun vi =>
        tri _ (is3Clique_triple_iff.mpr ⟨vi, equiv.mp vi, ij⟩)
      have nj : ¬ G.Adj v j := fun vj => ni (equiv.mpr vj)
      have iv : i ≠ v := fun eq => nj (eq ▸ ij)
      have jv : j ≠ v := fun eq => ni (eq ▸ ij.symm)
      exact ⟨⟨by simp [hB, iv, ni], by simp [hB, jv, nj]⟩, ij⟩
    · rintro ⟨⟨hi, hj⟩, ij⟩
      have hi' : i ≠ v ∧ ¬ G.Adj v i := by simpa [hB] using hi
      have hj' : j ≠ v ∧ ¬ G.Adj v j := by simpa [hB] using hj
      exact ⟨ij, by simp [c, hi'.2, hj'.2]⟩
  rw [neighbourhood_induced_loss G B c hspec]
  let H := G.induce (B : Set (Fin 21))
  have row (i : ↥B) : (∑ j : ↥B, if G.Adj i.val j.val then (1:ℕ) else 0) = H.degree i := by
    change (∑ j, if H.Adj i j then (1:ℕ) else 0) = H.degree i
    rw [←sum_filter,←neighborFinset_eq_filter]
    simp
  simp_rw [row] at low
  have low' : 2 * H.edgeFinset.card < 34 :=
    lt_of_eq_of_lt H.sum_degrees_eq_twice_card_edges.symm low
  change 2 * H.edgeFinset.card ≤ 32
  omega


private theorem degree_eleven (G : SimpleGraph (Fin 21)) (tri : G.CliqueFree 3)
    (v : Fin 21) (hv : G.degree v = 11) :
    ∃ c : Fin 21 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 32 := by
  let B := (G.neighborFinset v)ᶜ.erase v
  let H := G.comap (fun i : ↥B => i.val)
  have nx : v ∈ (G.neighborFinset v)ᶜ := by simp
  have ncard : (G.neighborFinset v).card = 11 := by simp [hv]
  have bcard : Fintype.card ↥B = 9 := by
    rw [Fintype.card_coe]
    unfold B
    rw [card_erase_of_mem nx, card_compl, ncard]
    decide
  have clean : H.CliqueFree 3 := by
    intro S h
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj i.val j.val from ij, show G.Adj i.val k.val from ik,
        show G.Adj j.val k.val from jk⟩)
  by_cases dense : 34 ≤ ∑ i, ∑ j, if H.Adj i j then (1:ℕ) else 0
  swap
  · exact sparse G tri v B rfl (lt_of_not_ge dense)
  obtain ⟨c,d,m,budget,pair⟩ := pair_of_cuts H bcard clean dense
  have hb : loss H c + loss H d + 22 * m ≤ 44 := budget
  clear budget
  let I := fun (a : Fin 21) (i : ↥B) => G.Adj a i.val
  have ind (a : Fin 21) (i j : ↥B) (hi : I a i) (hj : I a j) : ¬ H.Adj i j :=
    fun h => tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj a i.val from hi, show G.Adj a j.val from hj, h⟩)
  have charges : (∑ a ∈ G.neighborFinset v, load (I a) c) +
      (∑ a ∈ G.neighborFinset v, load (I a) d) ≤ 11 * m := by
    rw [← sum_add_distrib, ← ncard]
    simpa using sum_le_sum (s := G.neighborFinset v)
      (fun a _ => pair (I a) (ind a))
  have lift (t : ↥B → Bool) : ∃ f : Fin 21 → Bool, loss G f ≤
      loss H t + 2 * (∑ a ∈ G.neighborFinset v, load (I a) t) + 10 :=
    extension G tri v hv B rfl t
  obtain ⟨f,hf⟩ := lift c
  obtain ⟨g,hg⟩ := lift d
  by_cases h : loss G f ≤ 32
  · exact ⟨f,h⟩
  · exact ⟨g,show loss G g ≤ 32 by omega⟩

end Order21Nine

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H1_R1.H2 := by
  intro K sat _ _ _ _ _ _ _ _ _
  rintro ⟨v,hv⟩
  exact Order21Nine.degree_eleven K sat.1 v hv
