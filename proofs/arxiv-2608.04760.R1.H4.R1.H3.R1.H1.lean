import OMAReductions.R_arxiv_2608_04760_R1_H4_R1_H3_R1

namespace C1

namespace H4ReconstructionCommon
open OMA.S_arxiv_2608_04760

private def unpackWitness (a : List ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, c => if c = 0 then [] else
      (a[c % 16]!, a[c / 16 % 16]!) :: unpackWitness a n (c / 256)
private def sumWitnessValid (n : ℕ) (a : List ℕ) (w : List (ℕ × ℕ)) : Bool :=
  decide (n ≤ w.length) &&
    decide ((w.map (fun p => p.1+p.2)).IsChain (fun x y => x < y)) &&
    w.all (fun p => decide (p.1 < p.2) && a.contains p.1 && a.contains p.2)

private def sumWitnessValid_sound (n : ℕ) (a : List ℕ) (w : List (ℕ × ℕ))
    (hc : sumWitnessValid n a w = true) :
    n ≤ (a.flatMap (fun x => (a.filter (fun y => decide (x<y))).map
      (fun y => x+y))).dedup.length := by
  simp only [sumWitnessValid, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen, hchain⟩, hmem⟩ := hc
  have hnodup : (w.map (fun p => p.1+p.2)).Nodup :=
    (List.isChain_iff_pairwise.mp hchain).imp (fun h => Nat.ne_of_lt h)
  have hcard : n ≤ (w.map (fun p => p.1+p.2)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    exact hlen
  rw [← List.card_toFinset]
  apply hcard.trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  have hh := List.all_eq_true.mp hmem p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff] at hh
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  refine ⟨p.1, hh.1.2, List.mem_map.mpr ⟨p.2, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨hh.2, by simpa using hh.1.1⟩

private def zip_witness (p : List (List ℕ × ℕ)) (w : List (List (ℕ × ℕ)))
    (hlen : p.length ≤ w.length) (q : List ℕ × ℕ) (hq : q ∈ p) :
    ∃ v, (q,v) ∈ p.zip w := by
  induction p generalizing w with
  | nil => simp at hq
  | cons a p ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨b, by simp⟩
      · obtain ⟨v, hv⟩ := ih w hlen hq
        exact ⟨v, List.mem_cons_of_mem _ hv⟩

private def witnessRow (n i : ℕ) (p : List ℕ × ℕ) (table : List (List ℕ × ℕ))
    (w : List (List (ℕ × ℕ))) (gate : (List ℕ × ℕ) → Bool) : Bool :=
  (table.zip w).all (fun qw =>
    let q := qw.1
    let l := p.1[i]!+q.1[6]!
    if gate q && decide (2*n-2 ≤ l ∧ l ≤ p.2 ∧ l ≤ q.2)
    then sumWitnessValid (3*n-7) (p.1 ++ q.1.map (fun x => l-x)) qw.2
    else true)

private def witnessRow_sound (n i : ℕ) (p : List ℕ × ℕ) (table : List (List ℕ × ℕ))
    (w : List (List (ℕ × ℕ))) (gate : (List ℕ × ℕ) → Bool)
    (hlen : table.length ≤ w.length) (hc : witnessRow n i p table w gate = true)
    (q : List ℕ × ℕ) (hq : q ∈ table) (hg : gate q = true)
    (hl : 2*n-2 ≤ p.1[i]!+q.1[6]!)
    (hp : p.1[i]!+q.1[6]! ≤ p.2) (hqc : p.1[i]!+q.1[6]! ≤ q.2) :
    3*n-7 ≤ ((p.1 ++ q.1.map (fun x => p.1[i]!+q.1[6]!-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => p.1[i]!+q.1[6]!-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  obtain ⟨v, hv⟩ := zip_witness table w hlen q hq
  have hh := List.all_eq_true.mp hc (q,v) hv
  dsimp only at hh
  have hvalid : sumWitnessValid (3*n-7) (p.1 ++ q.1.map (fun x => p.1[i]!+q.1[6]!-x)) v = true := by
    simpa only [hg, hl, hp, hqc, and_self, decide_true, Bool.and_self, ite_true] using hh
  exact sumWitnessValid_sound _ _ _ hvalid


private def list_sum_bound (p q : List ℕ) (l n : ℕ)
    (h : n ≤ ((p ++ q.map (fun x => l-x)).flatMap (fun x =>
      ((p ++ q.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length) :
    n ≤ (restrictedSumset (p.toFinset ∪ q.toFinset.image (fun x => l-x))).card := by
  rw [← List.card_toFinset] at h
  apply h.trans (Finset.card_le_card ?_)
  intro z hz
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hz
  obtain ⟨x,hx,y,⟨hy,hxy⟩,rfl⟩ := hz
  apply OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset ?_ ?_ hxy.ne
  · simpa using hx
  · simpa using hy
end H4ReconstructionCommon

namespace H4ReconstructionCommon
open OMA.S_arxiv_2608_04760

private def seven_union (a : ℕ → ℕ) (k l : ℕ) (hk : 7 ≤ k) (hk14 : k ≤ 14)
    (hb : ∀ i, i<k → a i ≤ l) :
    (Finset.range k).image a =
      ((List.range 7).map a).toFinset ∪
      (((List.range 7).map (fun i => l-a (k-1-i))).toFinset.image (fun z => l-z)) := by
  ext z
  simp only [Finset.mem_image,Finset.mem_range,Finset.mem_union,List.mem_toFinset,
    List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hi7 : i<7
    · exact Or.inl ⟨i,hi7,rfl⟩
    · have he : k-1-(k-1-i)=i := by omega
      right
      refine ⟨l-a i,⟨k-1-i,by omega,by rw [he]⟩,?_⟩
      exact Nat.sub_sub_self (hb i hi)
  · rintro (⟨i,hi,rfl⟩ | ⟨w,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨i,by omega,rfl⟩
    · refine ⟨k-1-i,by omega,?_⟩
      exact (Nat.sub_sub_self (hb (k-1-i) (by omega))).symm

private def index_spacing (a : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (i j : ℕ) (hij : i ≤ j) (hjk : j<k) :
    a i+(j-i) ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hprev := ih (by omega)
    have hh := hs j (j+1) (by omega) hjk
    omega

private def generation_prefix_mem (a : ℕ → ℕ) (k m : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (hmk : m<k)
    (hg : ∃ p q, 0 < p ∧ p < q ∧ q < m ∧ a m=a p+a q) :
    a m ∈ (((List.range m).map a).tail.flatMap fun x =>
      (((List.range m).map a).tail.filter fun y => x<y).map fun y => x+y) := by
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg
  have hpM : a p ∈ ((List.range m).map a).tail := by
    simp only [← List.map_tail,List.tail_range,List.mem_map,List.mem_range']
    exact ⟨p,⟨p-1,by omega,by omega⟩,rfl⟩
  have hqM : a q ∈ ((List.range m).map a).tail := by
    simp only [← List.map_tail,List.tail_range,List.mem_map,List.mem_range']
    exact ⟨q,⟨q-1,by omega,by omega⟩,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨a p,hpM,List.mem_map.mpr ⟨a q,?_,he.symm⟩⟩
  exact List.mem_filter.mpr ⟨hqM,by simpa using hs p q hpq (by omega)⟩

end H4ReconstructionCommon
namespace H4ReconstructionCommon

private def five_to_seven (a : ℕ → ℕ) (k b : ℕ) (hk : 7 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j) (hb : a (k-1) ≤ b)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    let extend := fun r : List ℕ × ℕ =>
      ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
        (fun z => r.1.getLast! < z ∧ z+(k-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
    (((List.range 7).map a),b) ∈ (extend (((List.range 5).map a),b)).flatMap extend := by
  dsimp only
  have hfit5 := index_spacing a k hs 5 (k-1) (by omega) (by omega)
  have hfit6 := index_spacing a k hs 6 (k-1) (by omega) (by omega)
  apply List.mem_flatMap.mpr
  refine ⟨(((List.range 6).map a),b),?_,?_⟩
  · apply List.mem_map.mpr
    refine ⟨a 5,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact List.mem_eraseDups.mpr (generation_prefix_mem a k 5 hs (by omega) (hg 5 (by omega) (by omega)))
    · change decide (a 4<a 5 ∧ a 5+(k-5-1) ≤ b)=true
      apply decide_eq_true
      exact ⟨hs 4 5 (by omega) (by omega),by omega⟩
  · apply List.mem_map.mpr
    refine ⟨a 6,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact List.mem_eraseDups.mpr (generation_prefix_mem a k 6 hs (by omega) (hg 6 (by omega) (by omega)))
    · change decide (a 5<a 6 ∧ a 6+(k-6-1) ≤ b)=true
      apply decide_eq_true
      exact ⟨hs 5 6 (by omega) (by omega),by omega⟩

end H4ReconstructionCommon

namespace H4Reconstruction12
open OMA.S_arxiv_2608_04760

private def z0 : ℕ := 49645493691621392
private def z1 : ℕ := 27408970531479568
private def z2 : ℕ := 31930369868603568
private def z3 : ℕ := 34751668972384898
private def z4 : ℕ := 34193142868964467
private def z5 : ℕ := 27109838944215056
private def z6 : ℕ := 41537975470829664
private def z7 : ℕ := 31930369852879280
private def z8 : ℕ := 14198476842770608
private def z9 : ℕ := 50212923868594738
private def z10 : ℕ := 18632604294062096
private def z11 : ℕ := 32231713651450450
private def z12 : ℕ := 18649092421853200
private def z13 : ℕ := 37564211093729648
private def z14 : ℕ := 22573253968011280
private def z15 : ℕ := 33343190265397906
private def z16 : ℕ := 41274233655022146
private def z17 : ℕ := 33060611466367890
private def z18 : ℕ := 42103133070004384
private def z19 : ℕ := 32212875352906646
private def z20 : ℕ := 27111002880352272
private def z21 : ℕ := 40972895483179105
private def z22 : ℕ := 41820554269860016
private def z23 : ℕ := 31666598915249573
private def z24 : ℕ := 33343263296680561
private def z25 : ℕ := 22590846154055696
private def z26 : ℕ := 27109834397589520
private def z27 : ℕ := 46324153897230512
private def z28 : ℕ := 31666598915249556
private def z29 : ℕ := 33343190550671985
private def z30 : ℕ := 22589742095802384
private def z31 : ℕ := 32796728674578560
private def z32 : ℕ := 41255396956987472
private def z33 : ℕ := 41820554555134112
private def z34 : ℕ := 31930370020316821
private def z35 : ℕ := 41538048500998320
private def z36 : ℕ := 41274092680163424
private def z37 : ℕ := 45758996584357968
private def z38 : ℕ := 31667586573902001
private def z39 : ℕ := 39255268599755394
private def z40 : ℕ := 45795090460987970
private def z41 : ℕ := 14198476842770609
private def z42 : ℕ := 41274239275389506
private def z43 : ℕ := 33060611466367650
private def z44 : ℕ := 14198476842832032
private def z45 : ℕ := 41538049051611714
private def z46 : ℕ := 18632811263070368
private def z47 : ℕ := 41556671480303776
private def z48 : ℕ := 40710108194300256
private def z49 : ℕ := 43518217471505812
private def z50 : ℕ := 37564211092615296
private def z51 : ℕ := 43518217471497380
private def z52 : ℕ := 42385785455158419
private def z53 : ℕ := 36198790055962004
private def z54 : ℕ := 50580160752271922
private def z55 : ℕ := 45795086148190770
private def z56 : ℕ := 43794190864585875
private def z57 : ℕ := 42121970041787282
private def z58 : ℕ := 32778032952611490
private def z59 : ℕ := 32495453866072731
private def z60 : ℕ := 32495526896238746
private def z61 : ℕ := 32778032952550067
private def z62 : ℕ := 50580156187816561
private def z63 : ℕ := 32495531478655906
private def z64 : ℕ := 36198790055957668
private def z65 : ℕ := 37281705323757936
private def z66 : ℕ := 33079307760010098
private def z67 : ℕ := 36716474980277142
private def z68 : ℕ := 28539350661874226
private def z69 : ℕ := 32495527468901042
private def z70 : ℕ := 14198549587726496
private def z71 : ℕ := 36752974447530562
private def z72 : ℕ := 22887714293555216
private def z73 : ℕ := 22887709746929680
private def z74 : ℕ := 31948992561586273
private def z75 : ℕ := 31948992562696352
private def z76 : ℕ := 32778032665100672
private def z77 : ℕ := 42385712172208785
private def z78 : ℕ := 43518217470382994
private def z79 : ℕ := 43794190577144465
private def z80 : ℕ := 43794190577144483
private def z81 : ℕ := 32495453866131610
private def z82 : ℕ := 32212875367979675
private def z83 : ℕ := 32232670587093146
private def z84 : ℕ := 45708564032012850
private def z85 : ℕ := 32796728959861394
private def z86 : ℕ := 41274233637192242
private def z87 : ℕ := 32796728959861411

private def witnessTable : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),([0,1,2,3,4,5,7],233),([0,1,2,3,4,5,8],233),([0,1,2,3,4,5,9],233),([0,1,2,3,4,6,7],233),([0,1,2,3,4,6,8],233),([0,1,2,3,4,6,9],233),([0,1,2,3,4,6,10],233),([0,1,2,3,4,7,8],233),([0,1,2,3,4,7,9],233),([0,1,2,3,4,7,10],233),([0,1,2,3,4,7,11],233),([0,1,2,3,5,6,7],233),([0,1,2,3,5,6,8],233),([0,1,2,3,5,6,9],233),([0,1,2,3,5,6,11],233),([0,1,2,3,5,7,8],233),([0,1,2,3,5,7,9],233),([0,1,2,3,5,7,10],233),([0,1,2,3,5,7,12],233),([0,1,2,3,5,8,9],233),([0,1,2,3,5,8,10],233),([0,1,2,3,5,8,11],233),([0,1,2,3,5,8,13],233),([0,1,3,4,5,6,7],233),([0,1,3,4,5,6,8],233),([0,1,3,4,5,6,9],233),([0,1,3,4,5,6,10],233),([0,1,3,4,5,6,11],233),([0,1,3,4,5,7,8],233),([0,1,3,4,5,7,9],233),([0,1,3,4,5,7,10],233),([0,1,3,4,5,7,11],233),([0,1,3,4,5,7,12],233),([0,1,3,4,5,8,9],233),([0,1,3,4,5,8,11],233),([0,1,3,4,5,8,12],233),([0,1,3,4,5,8,13],233),([0,1,3,4,5,9,10],233),([0,1,3,4,5,9,12],233),([0,1,3,4,5,9,13],233),([0,1,3,4,5,9,14],233),([0,1,8,9,10,11,12],22),([0,1,8,9,10,11,17],22),([0,1,9,10,11,12,13],23),([0,1,10,11,12,13,14],24),([0,1,11,12,13,14,15],25),([0,1,12,13,14,15,16],26),([0,1,13,14,15,16,17],27),([0,1,14,15,16,17,18],28),([0,1,15,16,17,18,19],29),([0,1,16,17,18,19,20],30),([0,1,17,18,19,20,21],31),([0,1,18,19,20,21,22],32),([0,1,19,20,21,22,23],33),([0,1,20,21,22,23,24],34),([0,1,21,22,23,24,25],35),([0,1,22,23,24,25,26],36),([0,1,23,24,25,26,27],37),([0,1,24,25,26,27,28],38),([0,1,25,26,27,28,29],39),([0,1,26,27,28,29,30],40),([0,1,27,28,29,30,31],41),([0,1,28,29,30,31,32],42),([0,1,29,30,31,32,33],43),([0,1,30,31,32,33,34],44),([0,1,31,32,33,34,35],45),([0,1,32,33,34,35,36],46),([0,1,33,34,35,36,37],47),([0,1,34,35,36,37,38],48),([0,1,35,36,37,38,39],49),([0,1,36,37,38,39,40],50),([0,1,37,38,39,40,41],51),([0,1,38,39,40,41,42],52),([0,1,39,40,41,42,43],53),([0,1,40,41,42,43,44],54),([0,1,41,42,43,44,45],55),([0,1,42,43,44,45,46],56),([0,1,43,44,45,46,47],57),([0,1,44,45,46,47,48],58),([0,1,45,46,47,48,49],59),([0,1,46,47,48,49,50],60),([0,1,47,48,49,50,51],60),([0,1,48,49,50,51,52],60),([0,1,49,50,51,52,53],60),([0,1,50,51,52,53,54],60),([0,1,51,52,53,54,55],60),([0,2,3,5,7,8,9],233),([0,2,9,11,13,15,17],23),([0,2,11,13,15,17,19],25),([0,2,13,15,17,19,21],27),([0,2,15,17,19,21,23],29),([0,2,17,19,21,23,25],31),([0,2,19,21,23,25,27],33),([0,2,21,23,25,27,29],35),([0,2,23,25,27,29,31],37),([0,2,25,27,29,31,33],39),([0,2,27,29,31,33,35],41),([0,2,29,31,33,35,37],43),([0,2,31,33,35,37,39],45),([0,2,33,35,37,39,41],47),([0,2,35,37,39,41,43],49),([0,2,37,39,41,43,45],51),([0,2,39,41,43,45,47],53),([0,2,41,43,45,47,49],55),([0,2,43,45,47,49,51],57),([0,2,45,47,49,51,53],59),([0,2,47,49,51,53,55],60),([0,3,7,10,13,16,17],22)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_0 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,6],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,6],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,6],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,45776657791955042,36734136204038544,33343190265393520,123]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,6],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,6],233).1[6]!-([0,1,2,3,4,5,6],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,6],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,6],233).1[6]!-([0,1,2,3,4,5,6],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_1 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,7],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z20,z21,31667586656932754,34751668972384881,122],[z20,z21,36451656238666642,33343190265393520,123],[z20,z21,36199868075905938,33060611465244801,118],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,7],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,7],233).1[6]!-([0,1,2,3,4,5,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,7],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,7],233).1[6]!-([0,1,2,3,4,5,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_2 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,8],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,8],233).1[6]!-([0,1,2,3,4,5,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,8],233).1[6]!-([0,1,2,3,4,5,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_3 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,9],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,9],233).1[6]!-([0,1,2,3,4,5,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,9],233).1[6]!-([0,1,2,3,4,5,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_4 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,7],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,7],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,7],233).1[6]!-([0,1,2,3,4,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,7],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,7],233).1[6]!-([0,1,2,3,4,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_5 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z72,z48,36451651926856337,33343190265393520,123],[z72,z48,36194366205956753,33060611465244801,118],[z72,z48,z79,z76,117],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,8],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,8],233).1[6]!-([0,1,2,3,4,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,8],233).1[6]!-([0,1,2,3,4,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_6 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,9],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,9],233).1[6]!-([0,1,2,3,4,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,9],233).1[6]!-([0,1,2,3,4,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_7 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,10],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,10],233).1[6]!-([0,1,2,3,4,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,10],233).1[6]!-([0,1,2,3,4,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_8 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z25,z6,36199868077028756,33079307474727280,118],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,8],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,8],233).1[6]!-([0,1,2,3,4,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,8],233).1[6]!-([0,1,2,3,4,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_9 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,9],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,9],233).1[6]!-([0,1,2,3,4,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,9],233).1[6]!-([0,1,2,3,4,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_10 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,10],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,10],233).1[6]!-([0,1,2,3,4,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,10],233).1[6]!-([0,1,2,3,4,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_11 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,11],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,11],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,11],233).1[6]!-([0,1,2,3,4,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,11],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,11],233).1[6]!-([0,1,2,3,4,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_12 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,7],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,7],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,7],233).1[6]!-([0,1,2,3,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,7],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,7],233).1[6]!-([0,1,2,3,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_13 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z73,z48,36193262684574353,32797828186206337,117],[z73,z48,z77,37563107269181824,116],[z73,z48,z77,32495453866131611,133],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,8],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,8],233).1[6]!-([0,1,2,3,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,8],233).1[6]!-([0,1,2,3,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_14 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,9],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,9],233).1[6]!-([0,1,2,3,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,9],233).1[6]!-([0,1,2,3,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_15 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,11],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,11],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,11],233).1[6]!-([0,1,2,3,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,11],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,11],233).1[6]!-([0,1,2,3,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_16 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z30,z6,36199868077020324,37564284123902320,117],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,8],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,8],233).1[6]!-([0,1,2,3,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,8],233).1[6]!-([0,1,2,3,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_17 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,9],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,9],233).1[6]!-([0,1,2,3,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,9],233).1[6]!-([0,1,2,3,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_18 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,10],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,10],233).1[6]!-([0,1,2,3,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,10],233).1[6]!-([0,1,2,3,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_19 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,12],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,12],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,12],233).1[6]!-([0,1,2,3,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,12],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,12],233).1[6]!-([0,1,2,3,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_20 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z12,z32,36193335967523987,37564284123902320,117],[z12,z32,z52,z31,133],[z12,z32,z52,37281632292470939,116],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,9],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,9],233).1[6]!-([0,1,2,3,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,9],233).1[6]!-([0,1,2,3,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_21 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,10],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,10],233).1[6]!-([0,1,2,3,5,8,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,10],233).1[6]!-([0,1,2,3,5,8,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_22 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,11],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,11],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,11],233).1[6]!-([0,1,2,3,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,11],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,11],233).1[6]!-([0,1,2,3,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_23 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,13],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,13],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,13],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z12,27691614060302672,31666560076656739,33079307760005745,166],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,13],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,13],233).1[6]!-([0,1,2,3,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,13],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,13],233).1[6]!-([0,1,2,3,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_24 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,7],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,7],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,7],233).1[6]!-([0,1,3,4,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,7],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,7],233).1[6]!-([0,1,3,4,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_25 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,8],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z20,z21,36451651926856355,33060611466424688,118],[z20,z21,36194366205956771,32778032967151745,117],[z20,z21,z80,32495531191206272,116],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,8],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,8],233).1[6]!-([0,1,3,4,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,8],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,8],233).1[6]!-([0,1,3,4,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_26 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,9],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,9],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,9],233).1[6]!-([0,1,3,4,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,9],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,9],233).1[6]!-([0,1,3,4,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_27 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,10],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,10],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,10],233).1[6]!-([0,1,3,4,5,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,10],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,10],233).1[6]!-([0,1,3,4,5,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_28 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,11],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,11],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,11],233).1[6]!-([0,1,3,4,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,11],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,11],233).1[6]!-([0,1,3,4,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_29 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,8],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z35,31666603126269332,33079307474731633,118],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,8],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,8],233).1[6]!-([0,1,3,4,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,8],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,8],233).1[6]!-([0,1,3,4,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_30 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,9],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,9],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,9],233).1[6]!-([0,1,3,4,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,9],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,9],233).1[6]!-([0,1,3,4,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_31 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,10],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,10],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,10],233).1[6]!-([0,1,3,4,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,10],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,10],233).1[6]!-([0,1,3,4,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_32 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,11],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,11],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,11],233).1[6]!-([0,1,3,4,5,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,11],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,11],233).1[6]!-([0,1,3,4,5,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_33 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,12],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,12],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,12],233).1[6]!-([0,1,3,4,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,12],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,12],233).1[6]!-([0,1,3,4,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_34 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,9],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z14,z36,31666577610216595,33079307474731633,118],[z14,z36,36194366493398163,z13,117],[z14,z36,z56,32778032950374528,133],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,9],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,9],233).1[6]!-([0,1,3,4,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,9],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,9],233).1[6]!-([0,1,3,4,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_35 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,11],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,11],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,11],233).1[6]!-([0,1,3,4,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,11],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,11],233).1[6]!-([0,1,3,4,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_36 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,12],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,12],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,12],233).1[6]!-([0,1,3,4,5,8,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,12],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,12],233).1[6]!-([0,1,3,4,5,8,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_37 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,13],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,13],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,13],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z14,49647766268498513,36716474979684512,42404270186984306,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,13],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,13],233).1[6]!-([0,1,3,4,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,13],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,13],233).1[6]!-([0,1,3,4,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_38 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,10],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,z37,31666713973265298,33079307474731633,118],[z10,z37,36210995530863506,z13,117],[z10,z37,z57,32778032950374528,133],[z10,z37,z57,32495526896238742,116],[z10,z37,z57,32231571075406742,115],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,10],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,10],233).1[6]!-([0,1,3,4,5,9,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,10],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,10],233).1[6]!-([0,1,3,4,5,9,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_39 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,12],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,12],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,12],233).1[6]!-([0,1,3,4,5,9,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,12],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,12],233).1[6]!-([0,1,3,4,5,9,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_40 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,13],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,13],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,13],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,49647766268432720,36716474979684512,42350463105135474,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,13],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,13],233).1[6]!-([0,1,3,4,5,9,13],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,13],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,13],233).1[6]!-([0,1,3,4,5,9,13],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_41 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,14],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,14],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,14],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,49646662243733840,36716474979623089,33079450047640434,166],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,49646662243733840,36716474979684512,46854062732505970,150],[],[],[],[z10,27691614060302672,z2,33079449225491074,166],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,14],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,14],233).1[6]!-([0,1,3,4,5,9,14],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,14],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,14],233).1[6]!-([0,1,3,4,5,9,14],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_42 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,11,12],22)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,11,12],22).1 ++ q.1.map (fun x => ([0,1,8,9,10,11,12],22).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,8,9,10,11,12],22) witnessTable w (fun q => decide (([0,1,8,9,10,11,12],22).1[6]!-([0,1,8,9,10,11,12],22).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,8,9,10,11,12],22) witnessTable w
    (fun q => decide (([0,1,8,9,10,11,12],22).1[6]!-([0,1,8,9,10,11,12],22).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_43 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,11,17],22)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,11,17],22).1 ++ q.1.map (fun x => ([0,1,8,9,10,11,17],22).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,8,9,10,11,17],22) witnessTable w (fun q => decide (([0,1,8,9,10,11,17],22).1[6]!-([0,1,8,9,10,11,17],22).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,8,9,10,11,17],22) witnessTable w
    (fun q => decide (([0,1,8,9,10,11,17],22).1[6]!-([0,1,8,9,10,11,17],22).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_44 :
    let p : List ℕ × ℕ := ([0,1,9,10,11,12,13],23)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,9,10,11,12,13],23).1 ++ q.1.map (fun x => ([0,1,9,10,11,12,13],23).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z2,36754004976493924,43518079492453234,139],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,9,10,11,12,13],23) witnessTable w (fun q => decide (([0,1,9,10,11,12,13],23).1[6]!-([0,1,9,10,11,12,13],23).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,9,10,11,12,13],23) witnessTable w
    (fun q => decide (([0,1,9,10,11,12,13],23).1[6]!-([0,1,9,10,11,12,13],23).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_45 :
    let p : List ℕ × ℕ := ([0,1,10,11,12,13,14],24)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,10,11,12,13,14],24).1 ++ q.1.map (fun x => ([0,1,10,11,12,13,14],24).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z7,41274239275524962,43758868227125890,139],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z2,41538049051747170,43477393250415234,139],[],[],[],[z1,z2,41538049051812963,43758868227125890,154],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,41275265794597489,33343190265398146,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,10,11,12,13,14],24) witnessTable w (fun q => decide (([0,1,10,11,12,13,14],24).1[6]!-([0,1,10,11,12,13,14],24).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,10,11,12,13,14],24) witnessTable w
    (fun q => decide (([0,1,10,11,12,13,14],24).1[6]!-([0,1,10,11,12,13,14],24).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_46 :
    let p : List ℕ × ℕ := ([0,1,11,12,13,14,15],25)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,11,12,13,14,15],25).1 ++ q.1.map (fun x => ([0,1,11,12,13,14,15],25).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[z1,18702076470141104,41274233671869010,43758868227125890,139],[],[],[],[],[],[],[],[z1,z7,45796524980064834,z15,139],[],[],[],[z1,z7,45796524996911698,z15,155],[],[],[],[],[],[],[],[],[z1,z2,z16,33343190265397907,139],[],[],[],[],[z1,z2,41274233671869010,33343190265397907,154],[],[],[],[z1,z2,41274233688712034,33343190265397907,155],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,46059313879470705,33060611466429074,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,11,12,13,14,15],25) witnessTable w (fun q => decide (([0,1,11,12,13,14,15],25).1[6]!-([0,1,11,12,13,14,15],25).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,11,12,13,14,15],25) witnessTable w
    (fun q => decide (([0,1,11,12,13,14,15],25).1[6]!-([0,1,11,12,13,14,15],25).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_47 :
    let p : List ℕ × ℕ := ([0,1,12,13,14,15,16],26)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,12,13,14,15,16],26).1 ++ q.1.map (fun x => ([0,1,12,13,14,15,16],26).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,50580165065069122,z43,118],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z40,z17,118],[],[],[],[z1,z2,45795094772802130,z17,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,45796524962234993,32778032968274595,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,12,13,14,15,16],26) witnessTable w (fun q => decide (([0,1,12,13,14,15,16],26).1[6]!-([0,1,12,13,14,15,16],26).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,12,13,14,15,16],26) witnessTable w
    (fun q => decide (([0,1,12,13,14,15,16],26).1[6]!-([0,1,12,13,14,15,16],26).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_48 :
    let p : List ℕ × ℕ := ([0,1,13,14,15,16,17],27)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,13,14,15,16,17],27).1 ++ q.1.map (fun x => ([0,1,13,14,15,16,17],27).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,50214027693019714,z58,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,13,14,15,16,17],27) witnessTable w (fun q => decide (([0,1,13,14,15,16,17],27).1[6]!-([0,1,13,14,15,16,17],27).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,13,14,15,16,17],27) witnessTable w
    (fun q => decide (([0,1,13,14,15,16,17],27).1[6]!-([0,1,13,14,15,16,17],27).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_49 :
    let p : List ℕ × ℕ := ([0,1,14,15,16,17,18],28)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,14,15,16,17,18],28).1 ++ q.1.map (fun x => ([0,1,14,15,16,17,18],28).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,14,15,16,17,18],28) witnessTable w (fun q => decide (([0,1,14,15,16,17,18],28).1[6]!-([0,1,14,15,16,17,18],28).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,14,15,16,17,18],28) witnessTable w
    (fun q => decide (([0,1,14,15,16,17,18],28).1[6]!-([0,1,14,15,16,17,18],28).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_50 :
    let p : List ℕ × ℕ := ([0,1,15,16,17,18,19],29)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,15,16,17,18,19],29).1 ++ q.1.map (fun x => ([0,1,15,16,17,18,19],29).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,15,16,17,18,19],29) witnessTable w (fun q => decide (([0,1,15,16,17,18,19],29).1[6]!-([0,1,15,16,17,18,19],29).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,15,16,17,18,19],29) witnessTable w
    (fun q => decide (([0,1,15,16,17,18,19],29).1[6]!-([0,1,15,16,17,18,19],29).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_51 :
    let p : List ℕ × ℕ := ([0,1,16,17,18,19,20],30)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,16,17,18,19,20],30).1 ++ q.1.map (fun x => ([0,1,16,17,18,19,20],30).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,16,17,18,19,20],30) witnessTable w (fun q => decide (([0,1,16,17,18,19,20],30).1[6]!-([0,1,16,17,18,19,20],30).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,16,17,18,19,20],30) witnessTable w
    (fun q => decide (([0,1,16,17,18,19,20],30).1[6]!-([0,1,16,17,18,19,20],30).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_52 :
    let p : List ℕ × ℕ := ([0,1,17,18,19,20,21],31)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,17,18,19,20,21],31).1 ++ q.1.map (fun x => ([0,1,17,18,19,20,21],31).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,17,18,19,20,21],31) witnessTable w (fun q => decide (([0,1,17,18,19,20,21],31).1[6]!-([0,1,17,18,19,20,21],31).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,17,18,19,20,21],31) witnessTable w
    (fun q => decide (([0,1,17,18,19,20,21],31).1[6]!-([0,1,17,18,19,20,21],31).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_53 :
    let p : List ℕ × ℕ := ([0,1,18,19,20,21,22],32)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,18,19,20,21,22],32).1 ++ q.1.map (fun x => ([0,1,18,19,20,21,22],32).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,18,19,20,21,22],32) witnessTable w (fun q => decide (([0,1,18,19,20,21,22],32).1[6]!-([0,1,18,19,20,21,22],32).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,18,19,20,21,22],32) witnessTable w
    (fun q => decide (([0,1,18,19,20,21,22],32).1[6]!-([0,1,18,19,20,21,22],32).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_54 :
    let p : List ℕ × ℕ := ([0,1,19,20,21,22,23],33)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,19,20,21,22,23],33).1 ++ q.1.map (fun x => ([0,1,19,20,21,22,23],33).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,19,20,21,22,23],33) witnessTable w (fun q => decide (([0,1,19,20,21,22,23],33).1[6]!-([0,1,19,20,21,22,23],33).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,19,20,21,22,23],33) witnessTable w
    (fun q => decide (([0,1,19,20,21,22,23],33).1[6]!-([0,1,19,20,21,22,23],33).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_55 :
    let p : List ℕ × ℕ := ([0,1,20,21,22,23,24],34)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,20,21,22,23,24],34).1 ++ q.1.map (fun x => ([0,1,20,21,22,23,24],34).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,20,21,22,23,24],34) witnessTable w (fun q => decide (([0,1,20,21,22,23,24],34).1[6]!-([0,1,20,21,22,23,24],34).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,20,21,22,23,24],34) witnessTable w
    (fun q => decide (([0,1,20,21,22,23,24],34).1[6]!-([0,1,20,21,22,23,24],34).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_56 :
    let p : List ℕ × ℕ := ([0,1,21,22,23,24,25],35)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,21,22,23,24,25],35).1 ++ q.1.map (fun x => ([0,1,21,22,23,24,25],35).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,21,22,23,24,25],35) witnessTable w (fun q => decide (([0,1,21,22,23,24,25],35).1[6]!-([0,1,21,22,23,24,25],35).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,21,22,23,24,25],35) witnessTable w
    (fun q => decide (([0,1,21,22,23,24,25],35).1[6]!-([0,1,21,22,23,24,25],35).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_57 :
    let p : List ℕ × ℕ := ([0,1,22,23,24,25,26],36)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,22,23,24,25,26],36).1 ++ q.1.map (fun x => ([0,1,22,23,24,25,26],36).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,22,23,24,25,26],36) witnessTable w (fun q => decide (([0,1,22,23,24,25,26],36).1[6]!-([0,1,22,23,24,25,26],36).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,22,23,24,25,26],36) witnessTable w
    (fun q => decide (([0,1,22,23,24,25,26],36).1[6]!-([0,1,22,23,24,25,26],36).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_58 :
    let p : List ℕ × ℕ := ([0,1,23,24,25,26,27],37)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,23,24,25,26,27],37).1 ++ q.1.map (fun x => ([0,1,23,24,25,26,27],37).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,23,24,25,26,27],37) witnessTable w (fun q => decide (([0,1,23,24,25,26,27],37).1[6]!-([0,1,23,24,25,26,27],37).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,23,24,25,26,27],37) witnessTable w
    (fun q => decide (([0,1,23,24,25,26,27],37).1[6]!-([0,1,23,24,25,26,27],37).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_59 :
    let p : List ℕ × ℕ := ([0,1,24,25,26,27,28],38)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,24,25,26,27,28],38).1 ++ q.1.map (fun x => ([0,1,24,25,26,27,28],38).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,24,25,26,27,28],38) witnessTable w (fun q => decide (([0,1,24,25,26,27,28],38).1[6]!-([0,1,24,25,26,27,28],38).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,24,25,26,27,28],38) witnessTable w
    (fun q => decide (([0,1,24,25,26,27,28],38).1[6]!-([0,1,24,25,26,27,28],38).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_60 :
    let p : List ℕ × ℕ := ([0,1,25,26,27,28,29],39)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,25,26,27,28,29],39).1 ++ q.1.map (fun x => ([0,1,25,26,27,28,29],39).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,25,26,27,28,29],39) witnessTable w (fun q => decide (([0,1,25,26,27,28,29],39).1[6]!-([0,1,25,26,27,28,29],39).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,25,26,27,28,29],39) witnessTable w
    (fun q => decide (([0,1,25,26,27,28,29],39).1[6]!-([0,1,25,26,27,28,29],39).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_61 :
    let p : List ℕ × ℕ := ([0,1,26,27,28,29,30],40)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,26,27,28,29,30],40).1 ++ q.1.map (fun x => ([0,1,26,27,28,29,30],40).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,26,27,28,29,30],40) witnessTable w (fun q => decide (([0,1,26,27,28,29,30],40).1[6]!-([0,1,26,27,28,29,30],40).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,26,27,28,29,30],40) witnessTable w
    (fun q => decide (([0,1,26,27,28,29,30],40).1[6]!-([0,1,26,27,28,29,30],40).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_62 :
    let p : List ℕ × ℕ := ([0,1,27,28,29,30,31],41)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,27,28,29,30,31],41).1 ++ q.1.map (fun x => ([0,1,27,28,29,30,31],41).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,27,28,29,30,31],41) witnessTable w (fun q => decide (([0,1,27,28,29,30,31],41).1[6]!-([0,1,27,28,29,30,31],41).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,27,28,29,30,31],41) witnessTable w
    (fun q => decide (([0,1,27,28,29,30,31],41).1[6]!-([0,1,27,28,29,30,31],41).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_63 :
    let p : List ℕ × ℕ := ([0,1,28,29,30,31,32],42)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,28,29,30,31,32],42).1 ++ q.1.map (fun x => ([0,1,28,29,30,31,32],42).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,28,29,30,31,32],42) witnessTable w (fun q => decide (([0,1,28,29,30,31,32],42).1[6]!-([0,1,28,29,30,31,32],42).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,28,29,30,31,32],42) witnessTable w
    (fun q => decide (([0,1,28,29,30,31,32],42).1[6]!-([0,1,28,29,30,31,32],42).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_64 :
    let p : List ℕ × ℕ := ([0,1,29,30,31,32,33],43)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,29,30,31,32,33],43).1 ++ q.1.map (fun x => ([0,1,29,30,31,32,33],43).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,29,30,31,32,33],43) witnessTable w (fun q => decide (([0,1,29,30,31,32,33],43).1[6]!-([0,1,29,30,31,32,33],43).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,29,30,31,32,33],43) witnessTable w
    (fun q => decide (([0,1,29,30,31,32,33],43).1[6]!-([0,1,29,30,31,32,33],43).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_65 :
    let p : List ℕ × ℕ := ([0,1,30,31,32,33,34],44)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,30,31,32,33,34],44).1 ++ q.1.map (fun x => ([0,1,30,31,32,33,34],44).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,30,31,32,33,34],44) witnessTable w (fun q => decide (([0,1,30,31,32,33,34],44).1[6]!-([0,1,30,31,32,33,34],44).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,30,31,32,33,34],44) witnessTable w
    (fun q => decide (([0,1,30,31,32,33,34],44).1[6]!-([0,1,30,31,32,33,34],44).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_66 :
    let p : List ℕ × ℕ := ([0,1,31,32,33,34,35],45)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,31,32,33,34,35],45).1 ++ q.1.map (fun x => ([0,1,31,32,33,34,35],45).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,31,32,33,34,35],45) witnessTable w (fun q => decide (([0,1,31,32,33,34,35],45).1[6]!-([0,1,31,32,33,34,35],45).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,31,32,33,34,35],45) witnessTable w
    (fun q => decide (([0,1,31,32,33,34,35],45).1[6]!-([0,1,31,32,33,34,35],45).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_67 :
    let p : List ℕ × ℕ := ([0,1,32,33,34,35,36],46)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,32,33,34,35,36],46).1 ++ q.1.map (fun x => ([0,1,32,33,34,35,36],46).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,32,33,34,35,36],46) witnessTable w (fun q => decide (([0,1,32,33,34,35,36],46).1[6]!-([0,1,32,33,34,35,36],46).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,32,33,34,35,36],46) witnessTable w
    (fun q => decide (([0,1,32,33,34,35,36],46).1[6]!-([0,1,32,33,34,35,36],46).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_68 :
    let p : List ℕ × ℕ := ([0,1,33,34,35,36,37],47)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,33,34,35,36,37],47).1 ++ q.1.map (fun x => ([0,1,33,34,35,36,37],47).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,33,34,35,36,37],47) witnessTable w (fun q => decide (([0,1,33,34,35,36,37],47).1[6]!-([0,1,33,34,35,36,37],47).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,33,34,35,36,37],47) witnessTable w
    (fun q => decide (([0,1,33,34,35,36,37],47).1[6]!-([0,1,33,34,35,36,37],47).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_69 :
    let p : List ℕ × ℕ := ([0,1,34,35,36,37,38],48)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,34,35,36,37,38],48).1 ++ q.1.map (fun x => ([0,1,34,35,36,37,38],48).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,34,35,36,37,38],48) witnessTable w (fun q => decide (([0,1,34,35,36,37,38],48).1[6]!-([0,1,34,35,36,37,38],48).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,34,35,36,37,38],48) witnessTable w
    (fun q => decide (([0,1,34,35,36,37,38],48).1[6]!-([0,1,34,35,36,37,38],48).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_70 :
    let p : List ℕ × ℕ := ([0,1,35,36,37,38,39],49)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,35,36,37,38,39],49).1 ++ q.1.map (fun x => ([0,1,35,36,37,38,39],49).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,35,36,37,38,39],49) witnessTable w (fun q => decide (([0,1,35,36,37,38,39],49).1[6]!-([0,1,35,36,37,38,39],49).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,35,36,37,38,39],49) witnessTable w
    (fun q => decide (([0,1,35,36,37,38,39],49).1[6]!-([0,1,35,36,37,38,39],49).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_71 :
    let p : List ℕ × ℕ := ([0,1,36,37,38,39,40],50)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,36,37,38,39,40],50).1 ++ q.1.map (fun x => ([0,1,36,37,38,39,40],50).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,36,37,38,39,40],50) witnessTable w (fun q => decide (([0,1,36,37,38,39,40],50).1[6]!-([0,1,36,37,38,39,40],50).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,36,37,38,39,40],50) witnessTable w
    (fun q => decide (([0,1,36,37,38,39,40],50).1[6]!-([0,1,36,37,38,39,40],50).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_72 :
    let p : List ℕ × ℕ := ([0,1,37,38,39,40,41],51)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,37,38,39,40,41],51).1 ++ q.1.map (fun x => ([0,1,37,38,39,40,41],51).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,37,38,39,40,41],51) witnessTable w (fun q => decide (([0,1,37,38,39,40,41],51).1[6]!-([0,1,37,38,39,40,41],51).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,37,38,39,40,41],51) witnessTable w
    (fun q => decide (([0,1,37,38,39,40,41],51).1[6]!-([0,1,37,38,39,40,41],51).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_73 :
    let p : List ℕ × ℕ := ([0,1,38,39,40,41,42],52)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,38,39,40,41,42],52).1 ++ q.1.map (fun x => ([0,1,38,39,40,41,42],52).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,38,39,40,41,42],52) witnessTable w (fun q => decide (([0,1,38,39,40,41,42],52).1[6]!-([0,1,38,39,40,41,42],52).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,38,39,40,41,42],52) witnessTable w
    (fun q => decide (([0,1,38,39,40,41,42],52).1[6]!-([0,1,38,39,40,41,42],52).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_74 :
    let p : List ℕ × ℕ := ([0,1,39,40,41,42,43],53)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,39,40,41,42,43],53).1 ++ q.1.map (fun x => ([0,1,39,40,41,42,43],53).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,39,40,41,42,43],53) witnessTable w (fun q => decide (([0,1,39,40,41,42,43],53).1[6]!-([0,1,39,40,41,42,43],53).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,39,40,41,42,43],53) witnessTable w
    (fun q => decide (([0,1,39,40,41,42,43],53).1[6]!-([0,1,39,40,41,42,43],53).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_75 :
    let p : List ℕ × ℕ := ([0,1,40,41,42,43,44],54)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,40,41,42,43,44],54).1 ++ q.1.map (fun x => ([0,1,40,41,42,43,44],54).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,40,41,42,43,44],54) witnessTable w (fun q => decide (([0,1,40,41,42,43,44],54).1[6]!-([0,1,40,41,42,43,44],54).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,40,41,42,43,44],54) witnessTable w
    (fun q => decide (([0,1,40,41,42,43,44],54).1[6]!-([0,1,40,41,42,43,44],54).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_76 :
    let p : List ℕ × ℕ := ([0,1,41,42,43,44,45],55)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,41,42,43,44,45],55).1 ++ q.1.map (fun x => ([0,1,41,42,43,44,45],55).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,41,42,43,44,45],55) witnessTable w (fun q => decide (([0,1,41,42,43,44,45],55).1[6]!-([0,1,41,42,43,44,45],55).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,41,42,43,44,45],55) witnessTable w
    (fun q => decide (([0,1,41,42,43,44,45],55).1[6]!-([0,1,41,42,43,44,45],55).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_77 :
    let p : List ℕ × ℕ := ([0,1,42,43,44,45,46],56)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,42,43,44,45,46],56).1 ++ q.1.map (fun x => ([0,1,42,43,44,45,46],56).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,42,43,44,45,46],56) witnessTable w (fun q => decide (([0,1,42,43,44,45,46],56).1[6]!-([0,1,42,43,44,45,46],56).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,42,43,44,45,46],56) witnessTable w
    (fun q => decide (([0,1,42,43,44,45,46],56).1[6]!-([0,1,42,43,44,45,46],56).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_78 :
    let p : List ℕ × ℕ := ([0,1,43,44,45,46,47],57)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,43,44,45,46,47],57).1 ++ q.1.map (fun x => ([0,1,43,44,45,46,47],57).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,43,44,45,46,47],57) witnessTable w (fun q => decide (([0,1,43,44,45,46,47],57).1[6]!-([0,1,43,44,45,46,47],57).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,43,44,45,46,47],57) witnessTable w
    (fun q => decide (([0,1,43,44,45,46,47],57).1[6]!-([0,1,43,44,45,46,47],57).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_79 :
    let p : List ℕ × ℕ := ([0,1,44,45,46,47,48],58)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,44,45,46,47,48],58).1 ++ q.1.map (fun x => ([0,1,44,45,46,47,48],58).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,44,45,46,47,48],58) witnessTable w (fun q => decide (([0,1,44,45,46,47,48],58).1[6]!-([0,1,44,45,46,47,48],58).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,44,45,46,47,48],58) witnessTable w
    (fun q => decide (([0,1,44,45,46,47,48],58).1[6]!-([0,1,44,45,46,47,48],58).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_80 :
    let p : List ℕ × ℕ := ([0,1,45,46,47,48,49],59)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,45,46,47,48,49],59).1 ++ q.1.map (fun x => ([0,1,45,46,47,48,49],59).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,45,46,47,48,49],59) witnessTable w (fun q => decide (([0,1,45,46,47,48,49],59).1[6]!-([0,1,45,46,47,48,49],59).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,45,46,47,48,49],59) witnessTable w
    (fun q => decide (([0,1,45,46,47,48,49],59).1[6]!-([0,1,45,46,47,48,49],59).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_81 :
    let p : List ℕ × ℕ := ([0,1,46,47,48,49,50],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,46,47,48,49,50],60).1 ++ q.1.map (fun x => ([0,1,46,47,48,49,50],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,46,47,48,49,50],60) witnessTable w (fun q => decide (([0,1,46,47,48,49,50],60).1[6]!-([0,1,46,47,48,49,50],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,46,47,48,49,50],60) witnessTable w
    (fun q => decide (([0,1,46,47,48,49,50],60).1[6]!-([0,1,46,47,48,49,50],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_82 :
    let p : List ℕ × ℕ := ([0,1,47,48,49,50,51],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,47,48,49,50,51],60).1 ++ q.1.map (fun x => ([0,1,47,48,49,50,51],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,47,48,49,50,51],60) witnessTable w (fun q => decide (([0,1,47,48,49,50,51],60).1[6]!-([0,1,47,48,49,50,51],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,47,48,49,50,51],60) witnessTable w
    (fun q => decide (([0,1,47,48,49,50,51],60).1[6]!-([0,1,47,48,49,50,51],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_83 :
    let p : List ℕ × ℕ := ([0,1,48,49,50,51,52],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,48,49,50,51,52],60).1 ++ q.1.map (fun x => ([0,1,48,49,50,51,52],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,48,49,50,51,52],60) witnessTable w (fun q => decide (([0,1,48,49,50,51,52],60).1[6]!-([0,1,48,49,50,51,52],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,48,49,50,51,52],60) witnessTable w
    (fun q => decide (([0,1,48,49,50,51,52],60).1[6]!-([0,1,48,49,50,51,52],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_84 :
    let p : List ℕ × ℕ := ([0,1,49,50,51,52,53],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,49,50,51,52,53],60).1 ++ q.1.map (fun x => ([0,1,49,50,51,52,53],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,49,50,51,52,53],60) witnessTable w (fun q => decide (([0,1,49,50,51,52,53],60).1[6]!-([0,1,49,50,51,52,53],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,49,50,51,52,53],60) witnessTable w
    (fun q => decide (([0,1,49,50,51,52,53],60).1[6]!-([0,1,49,50,51,52,53],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_85 :
    let p : List ℕ × ℕ := ([0,1,50,51,52,53,54],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,50,51,52,53,54],60).1 ++ q.1.map (fun x => ([0,1,50,51,52,53,54],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[],[],[],[],[z0,z41,z42,z3,138],[],[],[],[],[],[],[],[],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,50,51,52,53,54],60) witnessTable w (fun q => decide (([0,1,50,51,52,53,54],60).1[6]!-([0,1,50,51,52,53,54],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,50,51,52,53,54],60) witnessTable w
    (fun q => decide (([0,1,50,51,52,53,54],60).1[6]!-([0,1,50,51,52,53,54],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_86 :
    let p : List ℕ × ℕ := ([0,1,51,52,53,54,55],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,51,52,53,54,55],60).1 ++ q.1.map (fun x => ([0,1,51,52,53,54,55],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,51,52,53,54,55],60) witnessTable w (fun q => decide (([0,1,51,52,53,54,55],60).1[6]!-([0,1,51,52,53,54,55],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,51,52,53,54,55],60) witnessTable w
    (fun q => decide (([0,1,51,52,53,54,55],60).1[6]!-([0,1,51,52,53,54,55],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_87 :
    let p : List ℕ × ℕ := ([0,2,3,5,7,8,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,3,5,7,8,9],233).1 ++ q.1.map (fun x => ([0,2,3,5,7,8,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z47,31948992561910948,33343190550676338,123],[z0,z47,36433969580184740,33060684497646193,118],[z0,z47,31666603126264996,32796728959857025,117],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,3,5,7,8,9],233) witnessTable w (fun q => decide (([0,2,3,5,7,8,9],233).1[6]!-([0,2,3,5,7,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,3,5,7,8,9],233) witnessTable w
    (fun q => decide (([0,2,3,5,7,8,9],233).1[6]!-([0,2,3,5,7,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_88 :
    let p : List ℕ × ℕ := ([0,2,9,11,13,15,17],23)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,9,11,13,15,17],23).1 ++ q.1.map (fun x => ([0,2,9,11,13,15,17],23).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,27709348469837984,32514150161883826,34751742004786308,122],[],[],[],[z0,27709348469837984,32514150161883826,39255341632156804,123],[],[],[],[],[],[],[],[z0,z74,32231713646293602,37846862925165443,118],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,32231786396430946,37846862925165443,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,9,11,13,15,17],23) witnessTable w (fun q => decide (([0,2,9,11,13,15,17],23).1[6]!-([0,2,9,11,13,15,17],23).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,9,11,13,15,17],23) witnessTable w
    (fun q => decide (([0,2,9,11,13,15,17],23).1[6]!-([0,2,9,11,13,15,17],23).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_89 :
    let p : List ℕ × ℕ := ([0,2,11,13,15,17,19],25)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,11,13,15,17,19],25).1 ++ q.1.map (fun x => ([0,2,11,13,15,17,19],25).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,23205748842467488,36999127080546914,33361886560158835,123],[],[],[],[z0,23205748842467488,36999127080546914,33361886560158835,139],[],[],[],[],[],[],[],[z0,z74,36752973127377490,z66,134],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,36771597162537554,z66,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,11,13,15,17,19],25) witnessTable w (fun q => decide (([0,2,11,13,15,17,19],25).1[6]!-([0,2,11,13,15,17,19],25).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,11,13,15,17,19],25) witnessTable w
    (fun q => decide (([0,2,11,13,15,17,19],25).1[6]!-([0,2,11,13,15,17,19],25).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_90 :
    let p : List ℕ × ℕ := ([0,2,13,15,17,19,21],27)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,13,15,17,19,21],27).1 ++ q.1.map (fun x => ([0,2,13,15,17,19,21],27).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,18702149215096992,z11,37846862925165443,118],[],[],[],[z0,18702149215096992,z11,37846862925165443,118],[],[],[],[],[],[],[],[z0,z74,41273895678005826,37564284125016706,117],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,46041648678982210,37564284125016706,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,13,15,17,19,21],27) witnessTable w (fun q => decide (([0,2,13,15,17,19,21],27).1[6]!-([0,2,13,15,17,19,21],27).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,13,15,17,19,21],27) witnessTable w
    (fun q => decide (([0,2,13,15,17,19,21],27).1[6]!-([0,2,13,15,17,19,21],27).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_91 :
    let p : List ℕ × ℕ := ([0,2,15,17,19,21,23],29)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,15,17,19,21,23],29).1 ++ q.1.map (fun x => ([0,2,15,17,19,21,23],29).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,15,17,19,21,23],29) witnessTable w (fun q => decide (([0,2,15,17,19,21,23],29).1[6]!-([0,2,15,17,19,21,23],29).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,15,17,19,21,23],29) witnessTable w
    (fun q => decide (([0,2,15,17,19,21,23],29).1[6]!-([0,2,15,17,19,21,23],29).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_92 :
    let p : List ℕ × ℕ := ([0,2,17,19,21,23,25],31)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,17,19,21,23,25],31).1 ++ q.1.map (fun x => ([0,2,17,19,21,23,25],31).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,17,19,21,23,25],31) witnessTable w (fun q => decide (([0,2,17,19,21,23,25],31).1[6]!-([0,2,17,19,21,23,25],31).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,17,19,21,23,25],31) witnessTable w
    (fun q => decide (([0,2,17,19,21,23,25],31).1[6]!-([0,2,17,19,21,23,25],31).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_93 :
    let p : List ℕ × ℕ := ([0,2,19,21,23,25,27],33)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,19,21,23,25,27],33).1 ++ q.1.map (fun x => ([0,2,19,21,23,25,27],33).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,19,21,23,25,27],33) witnessTable w (fun q => decide (([0,2,19,21,23,25,27],33).1[6]!-([0,2,19,21,23,25,27],33).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,19,21,23,25,27],33) witnessTable w
    (fun q => decide (([0,2,19,21,23,25,27],33).1[6]!-([0,2,19,21,23,25,27],33).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_94 :
    let p : List ℕ × ℕ := ([0,2,21,23,25,27,29],35)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,21,23,25,27,29],35).1 ++ q.1.map (fun x => ([0,2,21,23,25,27,29],35).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,21,23,25,27,29],35) witnessTable w (fun q => decide (([0,2,21,23,25,27,29],35).1[6]!-([0,2,21,23,25,27,29],35).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,21,23,25,27,29],35) witnessTable w
    (fun q => decide (([0,2,21,23,25,27,29],35).1[6]!-([0,2,21,23,25,27,29],35).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_95 :
    let p : List ℕ × ℕ := ([0,2,23,25,27,29,31],37)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,23,25,27,29,31],37).1 ++ q.1.map (fun x => ([0,2,23,25,27,29,31],37).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,23,25,27,29,31],37) witnessTable w (fun q => decide (([0,2,23,25,27,29,31],37).1[6]!-([0,2,23,25,27,29,31],37).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,23,25,27,29,31],37) witnessTable w
    (fun q => decide (([0,2,23,25,27,29,31],37).1[6]!-([0,2,23,25,27,29,31],37).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_96 :
    let p : List ℕ × ℕ := ([0,2,25,27,29,31,33],39)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,25,27,29,31,33],39).1 ++ q.1.map (fun x => ([0,2,25,27,29,31,33],39).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,25,27,29,31,33],39) witnessTable w (fun q => decide (([0,2,25,27,29,31,33],39).1[6]!-([0,2,25,27,29,31,33],39).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,25,27,29,31,33],39) witnessTable w
    (fun q => decide (([0,2,25,27,29,31,33],39).1[6]!-([0,2,25,27,29,31,33],39).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_97 :
    let p : List ℕ × ℕ := ([0,2,27,29,31,33,35],41)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,27,29,31,33,35],41).1 ++ q.1.map (fun x => ([0,2,27,29,31,33,35],41).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,27,29,31,33,35],41) witnessTable w (fun q => decide (([0,2,27,29,31,33,35],41).1[6]!-([0,2,27,29,31,33,35],41).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,27,29,31,33,35],41) witnessTable w
    (fun q => decide (([0,2,27,29,31,33,35],41).1[6]!-([0,2,27,29,31,33,35],41).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_98 :
    let p : List ℕ × ℕ := ([0,2,29,31,33,35,37],43)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,29,31,33,35,37],43).1 ++ q.1.map (fun x => ([0,2,29,31,33,35,37],43).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,29,31,33,35,37],43) witnessTable w (fun q => decide (([0,2,29,31,33,35,37],43).1[6]!-([0,2,29,31,33,35,37],43).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,29,31,33,35,37],43) witnessTable w
    (fun q => decide (([0,2,29,31,33,35,37],43).1[6]!-([0,2,29,31,33,35,37],43).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_99 :
    let p : List ℕ × ℕ := ([0,2,31,33,35,37,39],45)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,31,33,35,37,39],45).1 ++ q.1.map (fun x => ([0,2,31,33,35,37,39],45).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,31,33,35,37,39],45) witnessTable w (fun q => decide (([0,2,31,33,35,37,39],45).1[6]!-([0,2,31,33,35,37,39],45).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,31,33,35,37,39],45) witnessTable w
    (fun q => decide (([0,2,31,33,35,37,39],45).1[6]!-([0,2,31,33,35,37,39],45).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_100 :
    let p : List ℕ × ℕ := ([0,2,33,35,37,39,41],47)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,33,35,37,39,41],47).1 ++ q.1.map (fun x => ([0,2,33,35,37,39,41],47).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,33,35,37,39,41],47) witnessTable w (fun q => decide (([0,2,33,35,37,39,41],47).1[6]!-([0,2,33,35,37,39,41],47).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,33,35,37,39,41],47) witnessTable w
    (fun q => decide (([0,2,33,35,37,39,41],47).1[6]!-([0,2,33,35,37,39,41],47).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_101 :
    let p : List ℕ × ℕ := ([0,2,35,37,39,41,43],49)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,35,37,39,41,43],49).1 ++ q.1.map (fun x => ([0,2,35,37,39,41,43],49).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,35,37,39,41,43],49) witnessTable w (fun q => decide (([0,2,35,37,39,41,43],49).1[6]!-([0,2,35,37,39,41,43],49).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,35,37,39,41,43],49) witnessTable w
    (fun q => decide (([0,2,35,37,39,41,43],49).1[6]!-([0,2,35,37,39,41,43],49).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_102 :
    let p : List ℕ × ℕ := ([0,2,37,39,41,43,45],51)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,37,39,41,43,45],51).1 ++ q.1.map (fun x => ([0,2,37,39,41,43,45],51).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,37,39,41,43,45],51) witnessTable w (fun q => decide (([0,2,37,39,41,43,45],51).1[6]!-([0,2,37,39,41,43,45],51).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,37,39,41,43,45],51) witnessTable w
    (fun q => decide (([0,2,37,39,41,43,45],51).1[6]!-([0,2,37,39,41,43,45],51).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_103 :
    let p : List ℕ × ℕ := ([0,2,39,41,43,45,47],53)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,39,41,43,45,47],53).1 ++ q.1.map (fun x => ([0,2,39,41,43,45,47],53).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,39,41,43,45,47],53) witnessTable w (fun q => decide (([0,2,39,41,43,45,47],53).1[6]!-([0,2,39,41,43,45,47],53).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,39,41,43,45,47],53) witnessTable w
    (fun q => decide (([0,2,39,41,43,45,47],53).1[6]!-([0,2,39,41,43,45,47],53).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_104 :
    let p : List ℕ × ℕ := ([0,2,41,43,45,47,49],55)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,41,43,45,47,49],55).1 ++ q.1.map (fun x => ([0,2,41,43,45,47,49],55).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,41,43,45,47,49],55) witnessTable w (fun q => decide (([0,2,41,43,45,47,49],55).1[6]!-([0,2,41,43,45,47,49],55).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,41,43,45,47,49],55) witnessTable w
    (fun q => decide (([0,2,41,43,45,47,49],55).1[6]!-([0,2,41,43,45,47,49],55).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_105 :
    let p : List ℕ × ℕ := ([0,2,43,45,47,49,51],57)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,43,45,47,49,51],57).1 ++ q.1.map (fun x => ([0,2,43,45,47,49,51],57).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,43,45,47,49,51],57) witnessTable w (fun q => decide (([0,2,43,45,47,49,51],57).1[6]!-([0,2,43,45,47,49,51],57).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,43,45,47,49,51],57) witnessTable w
    (fun q => decide (([0,2,43,45,47,49,51],57).1[6]!-([0,2,43,45,47,49,51],57).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_106 :
    let p : List ℕ × ℕ := ([0,2,45,47,49,51,53],59)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,45,47,49,51,53],59).1 ++ q.1.map (fun x => ([0,2,45,47,49,51,53],59).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,45,47,49,51,53],59) witnessTable w (fun q => decide (([0,2,45,47,49,51,53],59).1[6]!-([0,2,45,47,49,51,53],59).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,45,47,49,51,53],59) witnessTable w
    (fun q => decide (([0,2,45,47,49,51,53],59).1[6]!-([0,2,45,47,49,51,53],59).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_107 :
    let p : List ℕ × ℕ := ([0,2,47,49,51,53,55],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,47,49,51,53,55],60).1 ++ q.1.map (fun x => ([0,2,47,49,51,53,55],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,47,49,51,53,55],60) witnessTable w (fun q => decide (([0,2,47,49,51,53,55],60).1[6]!-([0,2,47,49,51,53,55],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,47,49,51,53,55],60) witnessTable w
    (fun q => decide (([0,2,47,49,51,53,55],60).1[6]!-([0,2,47,49,51,53,55],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_108 :
    let p : List ℕ × ℕ := ([0,3,7,10,13,16,17],22)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,3,7,10,13,16,17],22).1 ++ q.1.map (fun x => ([0,3,7,10,13,16,17],22).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,31949134026018976,32514291626316450,33343263850398868,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,3,7,10,13,16,17],22) witnessTable w (fun q => decide (([0,3,7,10,13,16,17],22).1[6]!-([0,3,7,10,13,16,17],22).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,3,7,10,13,16,17],22) witnessTable w
    (fun q => decide (([0,3,7,10,13,16,17],22).1[6]!-([0,3,7,10,13,16,17],22).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc








set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessAll :
    ∀ p ∈ witnessTable, ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]! + q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  exact (List.forall_mem_cons.mpr ⟨witnessRow_0, (List.forall_mem_cons.mpr ⟨witnessRow_1, (List.forall_mem_cons.mpr ⟨witnessRow_2, (List.forall_mem_cons.mpr ⟨witnessRow_3, (List.forall_mem_cons.mpr ⟨witnessRow_4, (List.forall_mem_cons.mpr ⟨witnessRow_5, (List.forall_mem_cons.mpr ⟨witnessRow_6, (List.forall_mem_cons.mpr ⟨witnessRow_7, (List.forall_mem_cons.mpr ⟨witnessRow_8, (List.forall_mem_cons.mpr ⟨witnessRow_9, (List.forall_mem_cons.mpr ⟨witnessRow_10, (List.forall_mem_cons.mpr ⟨witnessRow_11, (List.forall_mem_cons.mpr ⟨witnessRow_12, (List.forall_mem_cons.mpr ⟨witnessRow_13, (List.forall_mem_cons.mpr ⟨witnessRow_14, (List.forall_mem_cons.mpr ⟨witnessRow_15, (List.forall_mem_cons.mpr ⟨witnessRow_16, (List.forall_mem_cons.mpr ⟨witnessRow_17, (List.forall_mem_cons.mpr ⟨witnessRow_18, (List.forall_mem_cons.mpr ⟨witnessRow_19, (List.forall_mem_cons.mpr ⟨witnessRow_20, (List.forall_mem_cons.mpr ⟨witnessRow_21, (List.forall_mem_cons.mpr ⟨witnessRow_22, (List.forall_mem_cons.mpr ⟨witnessRow_23, (List.forall_mem_cons.mpr ⟨witnessRow_24, (List.forall_mem_cons.mpr ⟨witnessRow_25, (List.forall_mem_cons.mpr ⟨witnessRow_26, (List.forall_mem_cons.mpr ⟨witnessRow_27, (List.forall_mem_cons.mpr ⟨witnessRow_28, (List.forall_mem_cons.mpr ⟨witnessRow_29, (List.forall_mem_cons.mpr ⟨witnessRow_30, (List.forall_mem_cons.mpr ⟨witnessRow_31, (List.forall_mem_cons.mpr ⟨witnessRow_32, (List.forall_mem_cons.mpr ⟨witnessRow_33, (List.forall_mem_cons.mpr ⟨witnessRow_34, (List.forall_mem_cons.mpr ⟨witnessRow_35, (List.forall_mem_cons.mpr ⟨witnessRow_36, (List.forall_mem_cons.mpr ⟨witnessRow_37, (List.forall_mem_cons.mpr ⟨witnessRow_38, (List.forall_mem_cons.mpr ⟨witnessRow_39, (List.forall_mem_cons.mpr ⟨witnessRow_40, (List.forall_mem_cons.mpr ⟨witnessRow_41, (List.forall_mem_cons.mpr ⟨witnessRow_42, (List.forall_mem_cons.mpr ⟨witnessRow_43, (List.forall_mem_cons.mpr ⟨witnessRow_44, (List.forall_mem_cons.mpr ⟨witnessRow_45, (List.forall_mem_cons.mpr ⟨witnessRow_46, (List.forall_mem_cons.mpr ⟨witnessRow_47, (List.forall_mem_cons.mpr ⟨witnessRow_48, (List.forall_mem_cons.mpr ⟨witnessRow_49, (List.forall_mem_cons.mpr ⟨witnessRow_50, (List.forall_mem_cons.mpr ⟨witnessRow_51, (List.forall_mem_cons.mpr ⟨witnessRow_52, (List.forall_mem_cons.mpr ⟨witnessRow_53, (List.forall_mem_cons.mpr ⟨witnessRow_54, (List.forall_mem_cons.mpr ⟨witnessRow_55, (List.forall_mem_cons.mpr ⟨witnessRow_56, (List.forall_mem_cons.mpr ⟨witnessRow_57, (List.forall_mem_cons.mpr ⟨witnessRow_58, (List.forall_mem_cons.mpr ⟨witnessRow_59, (List.forall_mem_cons.mpr ⟨witnessRow_60, (List.forall_mem_cons.mpr ⟨witnessRow_61, (List.forall_mem_cons.mpr ⟨witnessRow_62, (List.forall_mem_cons.mpr ⟨witnessRow_63, (List.forall_mem_cons.mpr ⟨witnessRow_64, (List.forall_mem_cons.mpr ⟨witnessRow_65, (List.forall_mem_cons.mpr ⟨witnessRow_66, (List.forall_mem_cons.mpr ⟨witnessRow_67, (List.forall_mem_cons.mpr ⟨witnessRow_68, (List.forall_mem_cons.mpr ⟨witnessRow_69, (List.forall_mem_cons.mpr ⟨witnessRow_70, (List.forall_mem_cons.mpr ⟨witnessRow_71, (List.forall_mem_cons.mpr ⟨witnessRow_72, (List.forall_mem_cons.mpr ⟨witnessRow_73, (List.forall_mem_cons.mpr ⟨witnessRow_74, (List.forall_mem_cons.mpr ⟨witnessRow_75, (List.forall_mem_cons.mpr ⟨witnessRow_76, (List.forall_mem_cons.mpr ⟨witnessRow_77, (List.forall_mem_cons.mpr ⟨witnessRow_78, (List.forall_mem_cons.mpr ⟨witnessRow_79, (List.forall_mem_cons.mpr ⟨witnessRow_80, (List.forall_mem_cons.mpr ⟨witnessRow_81, (List.forall_mem_cons.mpr ⟨witnessRow_82, (List.forall_mem_cons.mpr ⟨witnessRow_83, (List.forall_mem_cons.mpr ⟨witnessRow_84, (List.forall_mem_cons.mpr ⟨witnessRow_85, (List.forall_mem_cons.mpr ⟨witnessRow_86, (List.forall_mem_cons.mpr ⟨witnessRow_87, (List.forall_mem_cons.mpr ⟨witnessRow_88, (List.forall_mem_cons.mpr ⟨witnessRow_89, (List.forall_mem_cons.mpr ⟨witnessRow_90, (List.forall_mem_cons.mpr ⟨witnessRow_91, (List.forall_mem_cons.mpr ⟨witnessRow_92, (List.forall_mem_cons.mpr ⟨witnessRow_93, (List.forall_mem_cons.mpr ⟨witnessRow_94, (List.forall_mem_cons.mpr ⟨witnessRow_95, (List.forall_mem_cons.mpr ⟨witnessRow_96, (List.forall_mem_cons.mpr ⟨witnessRow_97, (List.forall_mem_cons.mpr ⟨witnessRow_98, (List.forall_mem_cons.mpr ⟨witnessRow_99, (List.forall_mem_cons.mpr ⟨witnessRow_100, (List.forall_mem_cons.mpr ⟨witnessRow_101, (List.forall_mem_cons.mpr ⟨witnessRow_102, (List.forall_mem_cons.mpr ⟨witnessRow_103, (List.forall_mem_cons.mpr ⟨witnessRow_104, (List.forall_mem_cons.mpr ⟨witnessRow_105, (List.forall_mem_cons.mpr ⟨witnessRow_106, (List.forall_mem_cons.mpr ⟨witnessRow_107, (List.forall_mem_cons.mpr ⟨witnessRow_108, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def capped_pairs :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),([0,1,2,3,4,5,7],233),([0,1,2,3,4,5,8],233),([0,1,2,3,4,5,9],233),([0,1,2,3,4,6,7],233),([0,1,2,3,4,6,8],233),([0,1,2,3,4,6,9],233),([0,1,2,3,4,6,10],233),([0,1,2,3,4,7,8],233),([0,1,2,3,4,7,9],233),([0,1,2,3,4,7,10],233),([0,1,2,3,4,7,11],233),([0,1,2,3,5,6,7],233),([0,1,2,3,5,6,8],233),([0,1,2,3,5,6,9],233),([0,1,2,3,5,6,11],233),([0,1,2,3,5,7,8],233),([0,1,2,3,5,7,9],233),([0,1,2,3,5,7,10],233),([0,1,2,3,5,7,12],233),([0,1,2,3,5,8,9],233),([0,1,2,3,5,8,10],233),([0,1,2,3,5,8,11],233),([0,1,2,3,5,8,13],233),([0,1,3,4,5,6,7],233),([0,1,3,4,5,6,8],233),([0,1,3,4,5,6,9],233),([0,1,3,4,5,6,10],233),([0,1,3,4,5,6,11],233),([0,1,3,4,5,7,8],233),([0,1,3,4,5,7,9],233),([0,1,3,4,5,7,10],233),([0,1,3,4,5,7,11],233),([0,1,3,4,5,7,12],233),([0,1,3,4,5,8,9],233),([0,1,3,4,5,8,11],233),([0,1,3,4,5,8,12],233),([0,1,3,4,5,8,13],233),([0,1,3,4,5,9,10],233),([0,1,3,4,5,9,12],233),([0,1,3,4,5,9,13],233),([0,1,3,4,5,9,14],233),([0,1,8,9,10,11,12],22),([0,1,8,9,10,11,17],22),([0,1,9,10,11,12,13],23),([0,1,10,11,12,13,14],24),([0,1,11,12,13,14,15],25),([0,1,12,13,14,15,16],26),([0,1,13,14,15,16,17],27),([0,1,14,15,16,17,18],28),([0,1,15,16,17,18,19],29),([0,1,16,17,18,19,20],30),([0,1,17,18,19,20,21],31),([0,1,18,19,20,21,22],32),([0,1,19,20,21,22,23],33),([0,1,20,21,22,23,24],34),([0,1,21,22,23,24,25],35),([0,1,22,23,24,25,26],36),([0,1,23,24,25,26,27],37),([0,1,24,25,26,27,28],38),([0,1,25,26,27,28,29],39),([0,1,26,27,28,29,30],40),([0,1,27,28,29,30,31],41),([0,1,28,29,30,31,32],42),([0,1,29,30,31,32,33],43),([0,1,30,31,32,33,34],44),([0,1,31,32,33,34,35],45),([0,1,32,33,34,35,36],46),([0,1,33,34,35,36,37],47),([0,1,34,35,36,37,38],48),([0,1,35,36,37,38,39],49),([0,1,36,37,38,39,40],50),([0,1,37,38,39,40,41],51),([0,1,38,39,40,41,42],52),([0,1,39,40,41,42,43],53),([0,1,40,41,42,43,44],54),([0,1,41,42,43,44,45],55),([0,1,42,43,44,45,46],56),([0,1,43,44,45,46,47],57),([0,1,44,45,46,47,48],58),([0,1,45,46,47,48,49],59),([0,1,46,47,48,49,50],60),([0,1,47,48,49,50,51],60),([0,1,48,49,50,51,52],60),([0,1,49,50,51,52,53],60),([0,1,50,51,52,53,54],60),([0,1,51,52,53,54,55],60),([0,2,3,5,7,8,9],233),([0,2,9,11,13,15,17],23),([0,2,11,13,15,17,19],25),([0,2,13,15,17,19,21],27),([0,2,15,17,19,21,23],29),([0,2,17,19,21,23,25],31),([0,2,19,21,23,25,27],33),([0,2,21,23,25,27,29],35),([0,2,23,25,27,29,31],37),([0,2,25,27,29,31,33],39),([0,2,27,29,31,33,35],41),([0,2,29,31,33,35,37],43),([0,2,31,33,35,37,39],45),([0,2,33,35,37,39,41],47),([0,2,35,37,39,41,43],49),([0,2,37,39,41,43,45],51),([0,2,39,41,43,45,47],53),([0,2,41,43,45,47,49],55),([0,2,43,45,47,49,51],57),([0,2,45,47,49,51,53],59),([0,2,47,49,51,53,55],60),([0,3,7,10,13,16,17],22)]
  ∀ p ∈ P, ∀ q ∈ P,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]! + q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ (restrictedSumset
      (p.1.toFinset ∪ q.1.toFinset.image (fun x => l-x))).card := by
  dsimp only
  intro p hp q hq hg hl hpc hqc
  apply H4ReconstructionCommon.list_sum_bound
  exact witnessAll p hp q hq hg hl hpc hqc
end H4Reconstruction12

namespace H4Reconstruction12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixExtend : (List ℕ × ℕ) → List (List ℕ × ℕ) :=
    fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(12-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))

private def prefixRoots (x y : ℕ) : List (List ℕ × ℕ) :=
    if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 60 (max (y+2*12-10) (x+y+2*12-12))),
          ([0,x,y,x+y,x+2*y],min 60 (y+2*12-10))].filter
          fun r => 2*12-2 ≤ r.2 ∧ r.1.getLast!+(12-5) ≤ r.2)
      else []

private def prefixCheck (r : List ℕ × ℕ) : Bool :=
  (if r.1.length = 7 then [r] else (prefixExtend r).flatMap prefixExtend).all
    (fun p => witnessTable.any (fun q => decide (p.1=q.1 ∧ p.2 ≤ q.2)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixSpecial : ([([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] : List (List ℕ × ℕ)).all prefixCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_0 : (List.range 60).all (fun y => (prefixRoots 0 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_1 : (List.range 60).all (fun y => (prefixRoots 1 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_2 : (List.range 60).all (fun y => (prefixRoots 2 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_3 : (List.range 60).all (fun y => (prefixRoots 3 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_4 : (List.range 60).all (fun y => (prefixRoots 4 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_5 : (List.range 60).all (fun y => (prefixRoots 5 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_6 : (List.range 60).all (fun y => (prefixRoots 6 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_7 : (List.range 60).all (fun y => (prefixRoots 7 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_8 : (List.range 60).all (fun y => (prefixRoots 8 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_9 : (List.range 60).all (fun y => (prefixRoots 9 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_10 : (List.range 60).all (fun y => (prefixRoots 10 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_11 : (List.range 60).all (fun y => (prefixRoots 11 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_12 : (List.range 60).all (fun y => (prefixRoots 12 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_13 : (List.range 60).all (fun y => (prefixRoots 13 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_14 : (List.range 60).all (fun y => (prefixRoots 14 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_15 : (List.range 60).all (fun y => (prefixRoots 15 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_16 : (List.range 60).all (fun y => (prefixRoots 16 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_17 : (List.range 60).all (fun y => (prefixRoots 17 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_18 : (List.range 60).all (fun y => (prefixRoots 18 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_19 : (List.range 60).all (fun y => (prefixRoots 19 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_20 : (List.range 60).all (fun y => (prefixRoots 20 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_21 : (List.range 60).all (fun y => (prefixRoots 21 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_22 : (List.range 60).all (fun y => (prefixRoots 22 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_23 : (List.range 60).all (fun y => (prefixRoots 23 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_24 : (List.range 60).all (fun y => (prefixRoots 24 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_25 : (List.range 60).all (fun y => (prefixRoots 25 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_26 : (List.range 60).all (fun y => (prefixRoots 26 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_27 : (List.range 60).all (fun y => (prefixRoots 27 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_28 : (List.range 60).all (fun y => (prefixRoots 28 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_29 : (List.range 60).all (fun y => (prefixRoots 29 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_30 : (List.range 60).all (fun y => (prefixRoots 30 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_31 : (List.range 60).all (fun y => (prefixRoots 31 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_32 : (List.range 60).all (fun y => (prefixRoots 32 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_33 : (List.range 60).all (fun y => (prefixRoots 33 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_34 : (List.range 60).all (fun y => (prefixRoots 34 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_35 : (List.range 60).all (fun y => (prefixRoots 35 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_36 : (List.range 60).all (fun y => (prefixRoots 36 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_37 : (List.range 60).all (fun y => (prefixRoots 37 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_38 : (List.range 60).all (fun y => (prefixRoots 38 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_39 : (List.range 60).all (fun y => (prefixRoots 39 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_40 : (List.range 60).all (fun y => (prefixRoots 40 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_41 : (List.range 60).all (fun y => (prefixRoots 41 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_42 : (List.range 60).all (fun y => (prefixRoots 42 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_43 : (List.range 60).all (fun y => (prefixRoots 43 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_44 : (List.range 60).all (fun y => (prefixRoots 44 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_45 : (List.range 60).all (fun y => (prefixRoots 45 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_46 : (List.range 60).all (fun y => (prefixRoots 46 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_47 : (List.range 60).all (fun y => (prefixRoots 47 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_48 : (List.range 60).all (fun y => (prefixRoots 48 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_49 : (List.range 60).all (fun y => (prefixRoots 49 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_50 : (List.range 60).all (fun y => (prefixRoots 50 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_51 : (List.range 60).all (fun y => (prefixRoots 51 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_52 : (List.range 60).all (fun y => (prefixRoots 52 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_53 : (List.range 60).all (fun y => (prefixRoots 53 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_54 : (List.range 60).all (fun y => (prefixRoots 54 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_55 : (List.range 60).all (fun y => (prefixRoots 55 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_56 : (List.range 60).all (fun y => (prefixRoots 56 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_57 : (List.range 60).all (fun y => (prefixRoots 57 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_58 : (List.range 60).all (fun y => (prefixRoots 58 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_59 : (List.range 60).all (fun y => (prefixRoots 59 y).all prefixCheck) = true := by
  decide +kernel

private def prefixRows (x : ℕ) (hx : x < 60) :
    (List.range 60).all (fun y => (prefixRoots x y).all prefixCheck) = true := by
  interval_cases x
  · exact prefixRow_0
  · exact prefixRow_1
  · exact prefixRow_2
  · exact prefixRow_3
  · exact prefixRow_4
  · exact prefixRow_5
  · exact prefixRow_6
  · exact prefixRow_7
  · exact prefixRow_8
  · exact prefixRow_9
  · exact prefixRow_10
  · exact prefixRow_11
  · exact prefixRow_12
  · exact prefixRow_13
  · exact prefixRow_14
  · exact prefixRow_15
  · exact prefixRow_16
  · exact prefixRow_17
  · exact prefixRow_18
  · exact prefixRow_19
  · exact prefixRow_20
  · exact prefixRow_21
  · exact prefixRow_22
  · exact prefixRow_23
  · exact prefixRow_24
  · exact prefixRow_25
  · exact prefixRow_26
  · exact prefixRow_27
  · exact prefixRow_28
  · exact prefixRow_29
  · exact prefixRow_30
  · exact prefixRow_31
  · exact prefixRow_32
  · exact prefixRow_33
  · exact prefixRow_34
  · exact prefixRow_35
  · exact prefixRow_36
  · exact prefixRow_37
  · exact prefixRow_38
  · exact prefixRow_39
  · exact prefixRow_40
  · exact prefixRow_41
  · exact prefixRow_42
  · exact prefixRow_43
  · exact prefixRow_44
  · exact prefixRow_45
  · exact prefixRow_46
  · exact prefixRow_47
  · exact prefixRow_48
  · exact prefixRow_49
  · exact prefixRow_50
  · exact prefixRow_51
  · exact prefixRow_52
  · exact prefixRow_53
  · exact prefixRow_54
  · exact prefixRow_55
  · exact prefixRow_56
  · exact prefixRow_57
  · exact prefixRow_58
  · exact prefixRow_59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefix_table :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
  let extend := fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(12-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
  let roots : List (List ℕ × ℕ) :=
    [([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] ++
    ((List.range 60).flatMap fun x => (List.range 60).flatMap fun y =>
      if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 60 (max (y+2*12-10) (x+y+2*12-12))),
          ([0,x,y,x+y,x+2*y],min 60 (y+2*12-10))].filter
          fun r => 2*12-2 ≤ r.2 ∧ r.1.getLast!+(12-5) ≤ r.2)
      else [])
  ∀ r ∈ roots, ∀ p ∈ (if r.1.length=7 then [r] else (extend r).flatMap extend),
    ∃ q ∈ P, p.1=q.1 ∧ p.2 ≤ q.2 := by
  dsimp only
  intro r hr p hp
  have hgood : prefixCheck r = true := by
    rcases List.mem_append.mp hr with hs | hg
    · exact List.all_eq_true.mp prefixSpecial r hs
    · obtain ⟨x, hx, hr⟩ := List.mem_flatMap.mp hg
      obtain ⟨y, hy, hr⟩ := List.mem_flatMap.mp hr
      have hrow := prefixRows x (List.mem_range.mp hx)
      exact List.all_eq_true.mp (List.all_eq_true.mp hrow y hy) r hr
  have hh := List.all_eq_true.mp hgood p hp
  simpa only [List.any_eq_true, decide_eq_true_eq, witnessTable] using hh

end H4Reconstruction12

namespace H4Reconstruction12
open OMA.S_arxiv_2608_04760

end H4Reconstruction12

namespace H4Reconstruction12
open OMA.S_arxiv_2608_04760
private def indexed_bound :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
  ∀ (a : ℕ → ℕ) (l : ℕ),
    (∀ i j, i<j → j<12 → a i<a j) →
    (∀ i, i<12 → a i ≤ l) → 2*12-2 ≤ l →
    (∃ b, (((List.range 7).map a),b) ∈ P ∧ l ≤ b) →
    (∃ b, (((List.range 7).map (fun i => l-a (12-1-i))),b) ∈ P ∧ l ≤ b) →
    3*12-7 ≤ (restrictedSumset ((Finset.range 12).image a)).card := by
  dsimp only
  intro a l hs hb hd hp hq
  obtain ⟨bp,hp,hbp⟩ := hp
  obtain ⟨bq,hq,hbq⟩ := hq
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h56 := hs 5 6 (by omega) (by omega)
  have hh := capped_pairs (((List.range 7).map a),bp) hp
    (((List.range 7).map (fun i => l-a (12-1-i))),bq) hq
  dsimp only [List.range, List.range.loop, List.map, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at hh
  norm_num only [List.getElem!_cons_succ,List.getElem!_cons_zero] at hh
  have hh := hh (by omega)
  have he : a 5+(l-a 5)=l := by omega
  rw [he] at hh
  have h := hh hd hbp hbq
  have hu := H4ReconstructionCommon.seven_union a 12 l (by omega) (by omega) hb
  rw [hu]
  exact h
end H4Reconstruction12

namespace H4Reconstruction12
open H4ReconstructionCommon
private def prefix_of_residual (a : ℕ → ℕ)
    (h0 : a 0=0) (hs : ∀ i j, i<j → j<12 → a i<a j)
    (hgen : ∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hcop : Nat.gcd (a 1) (a 2)=1) (h3 : a 3=a 1+a 2)
    (h4 : a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2)
    (hshortA : a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (12-1)-a 2 ≤ 2*12-10)
    (hshortB : a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (12-1)-a 2 ≤ 2*12-10 ∨ a (12-1)-a 1-a 2 ≤ 2*12-12)
    (hl : 2*12-2 ≤ a (12-1)) (hdiam : a (12-1) ≤ 233)
    (hnonspecial : (a 1,a 2) ≠ (1,2) → (a 1,a 2) ≠ (1,3) → (a 1,a 2) ≠ (2,3) →
      a (12-1) ≤ 60) :
    let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
    ∃ b, (((List.range 7).map a),b) ∈ P ∧ a (12-1) ≤ b := by
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
  let extend := fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(12-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
  let roots : List (List ℕ × ℕ) :=
    [([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] ++
    ((List.range 60).flatMap fun x => (List.range 60).flatMap fun y =>
      if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 60 (max (y+2*12-10) (x+y+2*12-12))),
          ([0,x,y,x+y,x+2*y],min 60 (y+2*12-10))].filter
          fun r => 2*12-2 ≤ r.2 ∧ r.1.getLast!+(12-5) ≤ r.2)
      else [])

  change ∃ b, (((List.range 7).map a),b) ∈ P ∧ a (12-1) ≤ b
  have cover : ∀ r ∈ roots, ∀ p ∈ (if r.1.length=7 then [r] else (extend r).flatMap extend),
      ∃ q ∈ P, p.1=q.1 ∧ p.2 ≤ q.2 := prefix_table
  have five (b : ℕ) (hr : (((List.range 5).map a),b) ∈ roots) (hb : a (12-1) ≤ b) :
      ∃ c, (((List.range 7).map a),c) ∈ P ∧ a (12-1) ≤ c := by
    have hext := five_to_seven a 12 b (by omega) hs hb hgen
    have hp : (((List.range 7).map a),b) ∈
        (if (((List.range 5).map a),b).1.length=7 then [(((List.range 5).map a),b)]
          else (extend (((List.range 5).map a),b)).flatMap extend) := by
      change (((List.range 7).map a),b) ∈ (extend (((List.range 5).map a),b)).flatMap extend
      exact hext
    obtain ⟨q,hq,he,hbq⟩ := cover _ hr _ hp
    refine ⟨q.2,?_,hb.trans hbq⟩
    have he' : (((List.range 7).map a),q.2)=q := Prod.ext he rfl
    rwa [he']
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have hyL := hs 2 (12-1) (by omega) (by omega)
  have fit := index_spacing a 12 hs 4 (12-1) (by omega) (by omega)
  by_cases hn12 : (a 1,a 2)=(1,2)
  · have hseed := Prod.mk.inj hn12
    rcases h4 with h4 | h4
    · apply five 233 ?_ hdiam
      dsimp only [roots]
      apply List.mem_append_left
      simp [List.range,List.range.loop,h0,hseed.1,hseed.2,h3,h4]
    · apply five 233 ?_ hdiam
      dsimp only [roots]
      apply List.mem_append_left
      simp [List.range,List.range.loop,h0,hseed.1,hseed.2,h3,h4]
  by_cases hn13 : (a 1,a 2)=(1,3)
  · have hseed := Prod.mk.inj hn13
    have h4' : a 4=5 := by
      rcases h4 with h | h
      · omega
      · have hh := hshortA h (by omega)
        omega
    apply five 233 ?_ hdiam
    dsimp only [roots]
    apply List.mem_append_left
    simp [List.range,List.range.loop,h0,hseed.1,hseed.2,h3,h4']
  by_cases hn23 : (a 1,a 2)=(2,3)
  · have hseed := Prod.mk.inj hn23
    have h4' : a 4=7 := by
      rcases h4 with h | h
      · omega
      · have hh := hshortA h (by omega)
        omega
    have hh := hshortB (by omega) (by omega) (by omega)
    have h5 : a 5=8 := by omega
    have h6 : a 6=9 := by omega
    have he : ((List.range 7).map a)=[0,2,3,5,7,8,9] := by
      simp [List.range,List.range.loop,h0,hseed.1,hseed.2,h3,h4',h5,h6]
    have hr : ([0,2,3,5,7,8,9],233) ∈ roots := by
      dsimp only [roots]
      exact List.mem_append_left _ (by simp)
    have hp : ([0,2,3,5,7,8,9],233) ∈
        (if ([0,2,3,5,7,8,9],233).1.length=7 then [([0,2,3,5,7,8,9],233)]
          else (extend ([0,2,3,5,7,8,9],233)).flatMap extend) := by simp
    obtain ⟨q,hq,heq,hbq⟩ := cover _ hr _ hp
    refine ⟨q.2,?_,hdiam.trans hbq⟩
    have hpair : (((List.range 7).map a),q.2)=q := Prod.ext (he.trans heq) rfl
    rwa [hpair]
  have hn12' : a 1 ≠ 1 ∨ a 2 ≠ 2 := by by_contra hn; push Not at hn; exact hn12 (Prod.ext hn.1 hn.2)
  have hn13' : a 1 ≠ 1 ∨ a 2 ≠ 3 := by by_contra hn; push Not at hn; exact hn13 (Prod.ext hn.1 hn.2)
  have hcap := hnonspecial hn12 hn13 hn23
  have generic (b z : ℕ) (hz : a 4=z) (hb : a (12-1) ≤ b)
      (hr : ([0,a 1,a 2,a 1+a 2,z],b) ∈
        [([0,a 1,a 2,a 1+a 2,2*a 1+a 2],min 60 (max (a 2+2*12-10) (a 1+a 2+2*12-12))),
         ([0,a 1,a 2,a 1+a 2,a 1+2*a 2],min 60 (a 2+2*12-10))]) :
      ∃ c, (((List.range 7).map a),c) ∈ P ∧ a (12-1) ≤ c := by
    apply five b ?_ hb
    have he : ((List.range 5).map a)=[0,a 1,a 2,a 1+a 2,z] := by
      simp [List.range,List.range.loop,h0,h3,hz]
    rw [he]
    dsimp only [roots]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨a 1,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨a 2,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos ⟨hx,hxy,hcop,hn12,hn13,hn23⟩]
    apply List.mem_filter.mpr
    refine ⟨hr,?_⟩
    change decide (2*12-2 ≤ b ∧ z+(12-5) ≤ b)=true
    apply decide_eq_true
    constructor <;> omega
  rcases h4 with h4 | h4
  · have hh := hshortB h4 hn12' hn13'
    have hc : a (12-1)-a 2 ≤ 2*12-10 ∨ a (12-1)-a 1-a 2 ≤ 2*12-12 := by
      rcases hh with hh | hh
      · exact False.elim (hn23 (Prod.ext hh.1 hh.2.1))
      · exact hh
    apply generic (min 60 (max (a 2+2*12-10) (a 1+a 2+2*12-12))) (2*a 1+a 2) h4
    · omega
    · simp
  · have hh := hshortA h4 hn12'
    apply generic (min 60 (a 2+2*12-10)) (a 1+2*a 2) h4
    · omega
    · simp
end H4Reconstruction12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proved :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 12).image a)).card := by
  intro a hl hall
  let r := fun i : ℕ => a (12-1)-a (12-1-i)
  obtain ⟨h0,hs,hgen,hcop,h3,h4,hshortA,hshortB,hdiam,hcap⟩ := hall a (Or.inl rfl)
  obtain ⟨hr0,hrs,hrgen,hrcop,hr3,hr4,hrA,hrB,hrdiam,hrcap⟩ := hall r (Or.inr rfl)
  have hrl : r (12-1)=a (12-1) := by simp [r,h0]
  have hp := H4Reconstruction12.prefix_of_residual a h0 hs hgen hcop h3 h4 hshortA hshortB hl hdiam hcap
  have hq := H4Reconstruction12.prefix_of_residual r hr0 hrs hrgen hrcop hr3 hr4 hrA hrB (by omega) hrdiam hrcap
  rw [hrl] at hq
  have hb : ∀ i, i<12 → a i ≤ a (12-1) := by
    intro i hi
    by_cases he : i=12-1
    · rw [he]
    · exact Nat.le_of_lt (hs i (12-1) (by omega) (by omega))
  exact H4Reconstruction12.indexed_bound a (a (12-1)) hs hb hl hp hq

end C1

theorem OMA.solution : OMA.R_arxiv_2608_04760_R1_H4_R1_H3_R1.H1 := C1.proved
