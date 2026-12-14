import OMAReductions.R_arxiv_2608_04760_R1_H4_R1_H3_R1

namespace C2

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

namespace H4Reconstruction13
open OMA.S_arxiv_2608_04760

private def z0 : ℕ := 27408970531479568
private def z1 : ℕ := 54149093318991888
private def z2 : ℕ := 1970566002
private def z3 : ℕ := 27974128131797360
private def z4 : ℕ := 28256771609080433
private def z5 : ℕ := 22887714293555216
private def z6 : ℕ := 36188847376220608
private def z7 : ℕ := 1987409011
private def z8 : ℕ := 31666556051177920
private def z9 : ℕ := 31930370020318358
private def z10 : ℕ := 1936879984
private def z11 : ℕ := 36198790156691126
private def z12 : ℕ := 36187816869282240
private def z13 : ℕ := 41255396957012064
private def z14 : ℕ := 1903198362
private def z15 : ℕ := 32495453866072731
private def z16 : ℕ := 55101348001231473
private def z17 : ℕ := 22589742095802384
private def z18 : ℕ := 22590846154055696
private def z19 : ℕ := 54715419419882097
private def z20 : ℕ := 31666560076656832
private def z21 : ℕ := 2239001458
private def z22 : ℕ := 1953723010
private def z23 : ℕ := 1971680388
private def z24 : ℕ := 22887709746929680
private def z25 : ℕ := 22573253968011280
private def z26 : ℕ := 18649092421853200
private def z27 : ℕ := 43800792246175381
private def z28 : ℕ := 33060611466367650
private def z29 : ℕ := 31666560076656833
private def z30 : ℕ := 27111002880352272
private def z31 : ℕ := 18666753579032592
private def z32 : ℕ := 2356573556
private def z33 : ℕ := 27109838944215056
private def z34 : ℕ := 31666556051239104
private def z35 : ℕ := 31930369852879040
private def z36 : ℕ := 41537975470829760
private def z37 : ℕ := 40972891457609810
private def z38 : ℕ := 40709077648560978
private def z39 : ℕ := 40972891457609809
private def z40 : ℕ := 40709077648560721
private def z41 : ℕ := 45758996584382560
private def z42 : ℕ := 18632604294062096
private def z43 : ℕ := 1954837362
private def z44 : ℕ := 36716474980277148
private def z45 : ℕ := 1936884337
private def z46 : ℕ := 1936884371
private def z47 : ℕ := 45494156285558881
private def z48 : ℕ := 23170353206403088
private def z49 : ℕ := 45231368996675936
private def z50 : ℕ := 45795494170083890
private def z51 : ℕ := 2088138100
private def z52 : ℕ := 2071754357
private def z53 : ℕ := 32495527468901042
private def z54 : ℕ := 1988523380
private def z55 : ℕ := 32495527453176754
private def z56 : ℕ := 31666556051239105
private def z57 : ℕ := 32778032952550066
private def z58 : ℕ := 1987413364
private def z59 : ℕ := 31930369852879041
private def z60 : ℕ := 2054913142
private def z61 : ℕ := 2021227131
private def z62 : ℕ := 45230336569987665
private def z63 : ℕ := 40972891457609808
private def z64 : ℕ := 40709077648560464
private def z65 : ℕ := 41274092680163520
private def z66 : ℕ := 32495526896238746
private def z67 : ℕ := 31666598915643029
private def z68 : ℕ := 31666598915643046
private def z69 : ℕ := 1921151344
private def z70 : ℕ := 1988523397
private def z71 : ℕ := 36754004976517733
private def z72 : ℕ := 43800792246162853
private def z73 : ℕ := 31667586741279894
private def z74 : ℕ := 1936884370
private def z75 : ℕ := 41274235271931236
private def z76 : ℕ := 50316273397150321
private def z77 : ℕ := 1921160082
private def z78 : ℕ := 2255848820
private def z79 : ℕ := 27109834397589520
private def z80 : ℕ := 31948992561586352
private def z81 : ℕ := 32796728674578560
private def z82 : ℕ := 32796728959861394
private def z83 : ℕ := 33060611466367890
private def z84 : ℕ := 2071754374
private def z85 : ℕ := 2359064181
private def z86 : ℕ := 2071759990
private def z87 : ℕ := 33060611466359152
private def z88 : ℕ := 2893444468
private def z89 : ℕ := 41274235248857666
private def z90 : ℕ := 33060611465244800
private def z91 : ℕ := 37564211092615296
private def z92 : ℕ := 2255844484
private def z93 : ℕ := 31930369868603568
private def z94 : ℕ := 2608625269
private def z95 : ℕ := 32495527453176515
private def z96 : ℕ := 41820554269860016
private def z97 : ℕ := 35033143949095537
private def z98 : ℕ := 40710108194324928
private def z99 : ℕ := 43518243258144148
private def z100 : ℕ := 44075739138856083
private def z101 : ℕ := 40972891457609811
private def z102 : ℕ := 46925810163291026
private def z103 : ℕ := 43518243257034132
private def z104 : ℕ := 44075738586256531
private def z105 : ℕ := 46925599978328978
private def z106 : ℕ := 55896583783551633
private def z107 : ℕ := 44075665841296531
private def z108 : ℕ := 46889385082524562
private def z109 : ℕ := 42121970830250641
private def z110 : ℕ := 46643020892901776
private def z111 : ℕ := 43518243257029796
private def z112 : ℕ := 44075738585146515
private def z113 : ℕ := 46925599694164882
private def z114 : ℕ := 44075665839137939
private def z115 : ℕ := 46889384529925010
private def z116 : ℕ := 42121829364765329
private def z117 : ℕ := 46606805728661904
private def z118 : ℕ := 42121970831365010
private def z119 : ℕ := 46643021178180241
private def z120 : ℕ := 45230336569921872
private def z121 : ℕ := 51110405356032400
private def z122 : ℕ := 41538048500998320
private def z123 : ℕ := 36198790156686740
private def z124 : ℕ := 43800792243999891
private def z125 : ℕ := 42404549630399378
private def z126 : ℕ := 51446791506465442
private def z127 : ℕ := 43800791959835795
private def z128 : ℕ := 42404408164914066
private def z129 : ℕ := 40972891457609795
private def z130 : ℕ := 51392984156181154
private def z131 : ℕ := 40709077648560707
private def z132 : ℕ := 42121829079491217
private def z133 : ℕ := 45230336569987651
private def z134 : ℕ := 46606732698489232
private def z135 : ℕ := 42385785455154066
private def z136 : ℕ := 46643231363142306
private def z137 : ℕ := 36451630670983600
private def z138 : ℕ := 50316277961605682
private def z139 : ℕ := 50317785495126578
private def z140 : ℕ := 2072738934
private def z141 : ℕ := 31930369852879280
private def z142 : ℕ := 50580568774165042
private def z143 : ℕ := 2323348598
private def z144 : ℕ := 14198476842770608
private def z145 : ℕ := 35033143949095554
private def z146 : ℕ := 36754004976518082
private def z147 : ℕ := 46041575382360240
private def z148 : ℕ := 36433969480249441
private def z149 : ℕ := 36433969480253872
private def z150 : ℕ := 36433969764409520
private def z151 : ℕ := 42103133070004385
private def z152 : ℕ := 1970570355
private def z153 : ℕ := 55896511037543057
private def z154 : ℕ := 55896510752268945
private def z155 : ℕ := 42121970830250658
private def z156 : ℕ := 46643020892906129
private def z157 : ℕ := 51164212706321041
private def z158 : ℕ := 54716523495965234
private def z159 : ℕ := 55384335075918386
private def z160 : ℕ := 32231713651536580
private def z161 : ℕ := 32231717676954308
private def z162 : ℕ := 32231713651475651
private def z163 : ℕ := 36752974469579714
private def z164 : ℕ := 32231717676954306
private def z165 : ℕ := 1953722993
private def z166 : ℕ := 32231713651475394
private def z167 : ℕ := 32231713651536578
private def z168 : ℕ := 43800791958725779
private def z169 : ℕ := 28539350661874226
private def z170 : ℕ := 32495527453176514
private def z171 : ℕ := 54714250919309680
private def z172 : ℕ := 37016788271281074
private def z173 : ℕ := 36999053777600666
private def z174 : ℕ := 2188472448
private def z175 : ℕ := 36754004976518596
private def z176 : ℕ := 36752974453982146
private def z177 : ℕ := 41274239281841090
private def z178 : ℕ := 36198790156691093
private def z179 : ℕ := 36752974453916261
private def z180 : ℕ := 41274239281775204
private def z181 : ℕ := 41538049057997412
private def z182 : ℕ := 41274235288797797
private def z183 : ℕ := 31930373879012252
private def z184 : ℕ := 43518243258152646
private def z185 : ℕ := 36752974469579365
private def z186 : ℕ := 45796526613840484
private def z187 : ℕ := 41274235288797796
private def z188 : ℕ := 32514150161883826
private def z189 : ℕ := 32514150162993826
private def z190 : ℕ := 28079750237008497
private def z191 : ℕ := 32514150161883843
private def z192 : ℕ := 36198790156686758
private def z193 : ℕ := 1920036993
private def z194 : ℕ := 36451673519724181
private def z195 : ℕ := 45796526596973924
private def z196 : ℕ := 45795504394757476
private def z197 : ℕ := 45795508706591332
private def z198 : ℕ := 54714250919309697
private def z199 : ℕ := 1954837379
private def z200 : ℕ := 32778032950374528
private def z201 : ℕ := 2239005811
private def z202 : ℕ := 27691614060302672
private def z203 : ℕ := 42385711870153104
private def z204 : ℕ := 42122928591114640
private def z205 : ℕ := 42103210396258704
private def z206 : ℕ := 44075665553855121
private def z207 : ℕ := 46606732697374881
private def z208 : ℕ := 41840349790965921
private def z209 : ℕ := 41859041488638113
private def z210 : ℕ := 42385711870157713
private def z211 : ℕ := 42103133071184272
private def z212 : ℕ := 46888207675265424
private def z213 : ℕ := 36433969480249536
private def z214 : ℕ := 31666556051177825
private def z215 : ℕ := 31666628796133473
private def z216 : ℕ := 1953723011
private def z217 : ℕ := 32212875367979675
private def z218 : ℕ := 2238935665
private def z219 : ℕ := 2527491461
private def z220 : ℕ := 1936884593
private def z221 : ℕ := 36451673519724198
private def z222 : ℕ := 1921216880
private def z223 : ℕ := 32231713651475299
private def z224 : ℕ := 36999127080527026
private def z225 : ℕ := 32231786396430947
private def z226 : ℕ := 27974193061778001
private def z227 : ℕ := 2258019957
private def z228 : ℕ := 42067810721100144
private def z229 : ℕ := 2088142453
private def z230 : ℕ := 1971680371
private def z231 : ℕ := 32778032952611490
private def z232 : ℕ := 2089580149
private def z233 : ℕ := 2792719765
private def z234 : ℕ := 27974193061712208
private def z235 : ℕ := 37564211093729648
private def z236 : ℕ := 37564284125016706
private def z237 : ℕ := 32778032952550067
private def z238 : ℕ := 33079307760010098
private def z239 : ℕ := 36188847376220865
private def z240 : ℕ := 33079307474731633
private def z241 : ℕ := 37600499288146545
private def z242 : ℕ := 33343190265397906
private def z243 : ℕ := 28256771609096560
private def z244 : ℕ := 40709077705343424
private def z245 : ℕ := 40972891457765824
private def z246 : ℕ := 33343190265397907
private def z247 : ℕ := 54152469720093522
private def z248 : ℕ := 37281632292470929
private def z249 : ℕ := 46571410348470640
private def z250 : ℕ := 54150261871104336
private def z251 : ℕ := 32495453866073238
private def z252 : ℕ := 32212875352972438
private def z253 : ℕ := 31930370053547702
private def z254 : ℕ := 31666603226998454
private def z255 : ℕ := 54152469720093265
private def z256 : ℕ := 42121691101561457
private def z257 : ℕ := 37281705324876450
private def z258 : ℕ := 40972891457831617
private def z259 : ℕ := 54151365895869009
private def z260 : ℕ := 31666560076656834
private def z261 : ℕ := 27974193061777987
private def z262 : ℕ := 27974137244832080
private def z263 : ℕ := 55101356878492016
private def z264 : ℕ := 54717627320390257
private def z265 : ℕ := 54716523495977328
private def z266 : ℕ := 28539350661874289

private def witnessTable : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],377),([0,1,2,3,4,5,7],377),([0,1,2,3,4,5,8],377),([0,1,2,3,4,5,9],377),([0,1,2,3,4,6,7],377),([0,1,2,3,4,6,8],377),([0,1,2,3,4,6,9],377),([0,1,2,3,4,6,10],377),([0,1,2,3,4,7,8],377),([0,1,2,3,4,7,9],377),([0,1,2,3,4,7,10],377),([0,1,2,3,4,7,11],377),([0,1,2,3,5,6,7],377),([0,1,2,3,5,6,8],377),([0,1,2,3,5,6,9],377),([0,1,2,3,5,6,11],377),([0,1,2,3,5,7,8],377),([0,1,2,3,5,7,9],377),([0,1,2,3,5,7,10],377),([0,1,2,3,5,7,12],377),([0,1,2,3,5,8,9],377),([0,1,2,3,5,8,10],377),([0,1,2,3,5,8,11],377),([0,1,2,3,5,8,13],377),([0,1,3,4,5,6,7],377),([0,1,3,4,5,6,8],377),([0,1,3,4,5,6,9],377),([0,1,3,4,5,6,10],377),([0,1,3,4,5,6,11],377),([0,1,3,4,5,7,8],377),([0,1,3,4,5,7,9],377),([0,1,3,4,5,7,10],377),([0,1,3,4,5,7,11],377),([0,1,3,4,5,7,12],377),([0,1,3,4,5,8,9],377),([0,1,3,4,5,8,11],377),([0,1,3,4,5,8,12],377),([0,1,3,4,5,8,13],377),([0,1,3,4,5,9,10],377),([0,1,3,4,5,9,12],377),([0,1,3,4,5,9,13],377),([0,1,3,4,5,9,14],377),([0,1,8,9,10,11,12],24),([0,1,8,9,10,11,17],24),([0,1,8,9,10,11,18],24),([0,1,8,9,10,17,18],24),([0,1,9,10,11,12,13],25),([0,1,9,10,11,12,19],25),([0,1,10,11,12,13,14],26),([0,1,11,12,13,14,15],27),([0,1,12,13,14,15,16],28),([0,1,13,14,15,16,17],29),([0,1,14,15,16,17,18],30),([0,1,15,16,17,18,19],31),([0,1,16,17,18,19,20],32),([0,1,17,18,19,20,21],33),([0,1,18,19,20,21,22],34),([0,1,19,20,21,22,23],35),([0,1,20,21,22,23,24],36),([0,1,21,22,23,24,25],37),([0,1,22,23,24,25,26],38),([0,1,23,24,25,26,27],39),([0,1,24,25,26,27,28],40),([0,1,25,26,27,28,29],41),([0,1,26,27,28,29,30],42),([0,1,27,28,29,30,31],43),([0,1,28,29,30,31,32],44),([0,1,29,30,31,32,33],45),([0,1,30,31,32,33,34],46),([0,1,31,32,33,34,35],47),([0,1,32,33,34,35,36],48),([0,1,33,34,35,36,37],49),([0,1,34,35,36,37,38],50),([0,1,35,36,37,38,39],51),([0,1,36,37,38,39,40],52),([0,1,37,38,39,40,41],53),([0,1,38,39,40,41,42],54),([0,1,39,40,41,42,43],55),([0,1,40,41,42,43,44],56),([0,1,41,42,43,44,45],57),([0,1,42,43,44,45,46],58),([0,1,43,44,45,46,47],59),([0,1,44,45,46,47,48],60),([0,1,45,46,47,48,49],61),([0,1,46,47,48,49,50],62),([0,1,47,48,49,50,51],63),([0,1,48,49,50,51,52],64),([0,1,49,50,51,52,53],65),([0,1,50,51,52,53,54],66),([0,1,51,52,53,54,55],67),([0,1,52,53,54,55,56],68),([0,1,53,54,55,56,57],69),([0,1,54,55,56,57,58],70),([0,1,55,56,57,58,59],70),([0,1,56,57,58,59,60],70),([0,1,57,58,59,60,61],70),([0,1,58,59,60,61,62],70),([0,1,59,60,61,62,63],70),([0,1,60,61,62,63,64],70),([0,2,3,5,7,8,9],377),([0,2,9,11,13,15,17],25),([0,2,11,13,15,17,19],27),([0,2,13,15,17,19,21],29),([0,2,15,17,19,21,23],31),([0,2,17,19,21,23,25],33),([0,2,19,21,23,25,27],35),([0,2,21,23,25,27,29],37),([0,2,23,25,27,29,31],39),([0,2,25,27,29,31,33],41),([0,2,27,29,31,33,35],43),([0,2,29,31,33,35,37],45),([0,2,31,33,35,37,39],47),([0,2,33,35,37,39,41],49),([0,2,35,37,39,41,43],51),([0,2,37,39,41,43,45],53),([0,2,39,41,43,45,47],55),([0,2,41,43,45,47,49],57),([0,2,43,45,47,49,51],59),([0,2,45,47,49,51,53],61),([0,2,47,49,51,53,55],63),([0,2,49,51,53,55,57],65),([0,2,51,53,55,57,59],67),([0,2,53,55,57,59,61],69),([0,2,55,57,59,61,63],70),([0,3,7,10,13,16,17],24),([0,3,8,11,14,17,19],25),([0,4,7,11,15,18,19],25)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_0 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,6],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,6],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,6],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,45230336654992226,z203,z90,2089589366],[z1,49758148613096129,42103133070004384,32778032665100438,2340189813],[],[z0,45230336654992226,z203,z90,z86],[],[],[],[],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[z1,z96,z67,z97,z61],[],[],[z0,z98,z206,32778032665100672,z52],[z0,z98,z206,32495453866131611,z51],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[z0,z98,z206,z217,z7],[],[z0,45232472518214080,41820554269860513,32495453866197376,z51],[z1,45233576340406977,36189950913520289,32495453866263169,z51]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,5,6],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,5,6],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_1 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,7],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,7],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,7],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z30,49751137609540193,42103133070004384,32778032665100454,2356577909],[],[],[],[],[],[],[],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[z30,z36,z99,z90,z84],[],[],[z30,z47,36193262382518672,33060611465244801,z60],[z30,z47,z203,32778032665100672,z52],[z30,z47,z203,32495453866131612,z51],[z30,z47,z203,32212875367979932,z7],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,z47,z203,z183,z2],[z30,45232472518214080,36191054735647393,32778032665100929,z52],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,5,7],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,5,7],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_2 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,8],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,8],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,8],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z48,z13,z100,32778032665100443,z229],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[z48,z13,z100,z15,z54],[],[],[],[z48,z49,z151,32495453866131622,z54],[z48,z49,z151,32212875367978662,2255844467],[z48,z49,z151,31930373879142054,z2],[z48,z49,z151,31667586758121126,z165],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[z48,z49,z151,z221,z10],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,5,8],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,5,8],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_3 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,9],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z48,z101,z102,32778032665100438,z229],[z48,z101,z102,z251,z54],[z48,z101,z102,z252,2255844467],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[z48,z101,z102,z9,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,5,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,5,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_4 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,7],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,7],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,7],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z33,45230336638149217,42121829079486864,z91,z232],[],[],[],[],[],[],[],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[z33,z36,z103,z91,z52],[],[],[z33,z47,z204,32778032665100672,2088138118],[z33,z47,z204,32495453866131606,1987413620],[z33,z47,z204,32212875367980182,1971745907],[z33,z47,z204,31930373879078038,2255778674],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,z47,z204,z73,z165],[z33,45232472518214080,36191054735647393,32778032665100929,2088138124],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,6,7],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,6,7],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_5 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,8],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,8],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,8],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z13,z104,32778032665100443,z70],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[z5,z13,z104,z15,z78],[],[],[],[z5,z49,z151,32778032665100672,2088138138],[z5,z49,z151,32495453866131606,z51],[z5,z49,z151,32212875367980182,z7],[z5,z49,z151,31930373879078038,z2],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[z5,z49,z151,z73,z165],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,6,8],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,6,8],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_6 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,9],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z37,z105,32778032665100438,z70],[z5,z37,z105,z251,z78],[z5,z37,z105,z252,z230],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[z5,z37,z105,z9,z21],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,6,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,6,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_7 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,10],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,10],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,10],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,28256771862713170,z244,32778032665100433,2258007429],[],[],[],[],[],[],[z5,z38,z106,32778032665100470,z70],[z5,z38,z106,32495453866075830,z78],[z5,z38,z106,32212875352647350,z230],[z5,z38,z106,z253,z21],[z5,z38,z106,z254,z165],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[z5,z38,z106,z11,z10],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,6,10],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,6,10],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_8 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,8],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,8],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,8],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z18,z13,z107,32778032665100443,2088138117],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[z18,z13,z107,z15,z58],[],[],[],[z18,z49,z207,32495453866131622,1971750260],[z18,z49,z207,31930373878748582,z21],[z18,z49,z207,31667586774504870,z165],[z18,z49,z207,36451677831075238,z10],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[z18,z49,z207,z192,z193],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,7,8],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,7,8],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_9 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,9],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z18,z39,z108,32778032665100438,z70],[z18,z39,z108,z251,z78],[z18,z39,z108,z252,z230],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[z18,z39,z108,z9,z21],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,7,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,7,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_10 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,10],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,10],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,10],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z18,28256771862712913,z244,32778032665100433,2255848886],[],[],[],[],[],[],[z18,z40,z109,32778032665100470,z70],[z18,z40,z109,32495453866075830,z78],[z18,z40,z109,32212875352647350,z230],[z18,z40,z109,z253,z21],[z18,z40,z109,z254,z165],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[z18,z40,z109,z11,z10],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,7,10],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,7,10],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_11 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,11],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,11],377).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,11],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z18,z226,45231369013543012,32778032665100432,z233],[],[],[],[],[],[],[],[],[],[],[],[],[],[z18,z226,40709077688500324,32778032665100433,2258007429],[],[],[z18,z226,z244,32778032665100433,2258007429],[z18,z226,45230351106293860,32495453866070416,2524284276],[],[],[],[],[z18,z62,z110,32778032665100437,2255848858],[],[z18,z62,z110,32495453866083989,z78],[z18,z62,z110,32212875354752661,z230],[z18,z62,z110,31930370223425173,z21],[z18,z62,z110,31666581922039445,z165],[z18,z62,z110,36200967874987669,z10],[z18,z62,z110,z27,1920036992],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[z18,z62,z110,z27,z14],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,4,7,11],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,4,7,11],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_12 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,7],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,7],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,7],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z79,49751133046137441,41839250279338144,37281632292470933,z32],[],[],[],[],[],[],[],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[z79,z36,z111,z81,z52],[],[],[z79,z47,z205,37563107269181824,z51],[z79,z47,z205,32495453866131606,1987409029],[z79,z47,z205,32212875367980182,1970570611],[z79,z47,z205,31930373879078038,1954902898],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,z47,z205,z73,z218],[z79,45232472518214080,36191054735647393,37844582245892737,z51],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,6,7],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,6,7],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_13 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,8],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,8],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,8],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z24,z13,z112,37281632292470939,z54],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[z24,z13,z112,z15,z92],[],[],[],[z24,z49,z208,32495453866131605,1987409029],[z24,z49,z208,32212875367978645,1970570611],[z24,z49,z208,31930373879142037,1954902898],[z24,z49,z208,31667586758121109,z218],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[z24,z49,z208,z194,z10],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,6,8],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,6,8],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_14 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,9],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z24,z37,z113,37281632292470934,z54],[z24,z37,z113,z251,z92],[z24,z37,z113,z252,z152],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[z24,z37,z113,z9,z43],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,6,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,6,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_15 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,11],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,11],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,11],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z24,z247,36187816869282497,33060684496531824,1988531878],[],[],[],[],[],[],[],[],[],[],[],[],[],[z24,z247,z239,33060684496531824,1988531878],[],[],[z24,z247,z258,z81,z227],[z24,z247,z258,z81,z227],[],[],[],[],[z24,z38,36193262667797137,33060684496531824,z84],[],[z24,z38,z153,z81,z229],[z24,z38,z153,37281632292470966,z54],[z24,z38,z153,32495453866075830,z92],[z24,z38,z153,32212875352647350,z152],[z24,z38,z153,z253,z43],[z24,z38,z153,z254,2222158449],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[z24,z38,z153,z11,z10],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,6,11],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,6,11],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_16 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,8],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,8],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,8],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z17,z13,z114,37281632292470939,z58],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[z17,z13,z114,z15,z23],[],[],[],[z17,z49,z209,32495453866131622,1987413620],[z17,z49,z209,31930373878748582,2255778674],[z17,z49,z209,31667586774504870,z165],[z17,z49,z209,36451677831075238,z10],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[z17,z49,z209,z192,z193],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,7,8],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,7,8],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_17 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,9],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z17,z39,z115,37281632292470934,z78],[z17,z39,z115,z251,z23],[z17,z39,z115,z252,z201],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[z17,z39,z115,z9,z43],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,7,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,7,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_18 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,10],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,10],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,10],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z17,z255,z258,z81,z70],[],[],[],[],[],[],[z17,z40,z116,37281632292470966,z78],[z17,z40,z116,32495453866075830,z23],[z17,z40,z116,32212875352647350,z201],[z17,z40,z116,z253,z43],[z17,z40,z116,z254,2222158449],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[z17,z40,z116,z11,z10],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,7,10],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,7,10],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_19 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,12],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,12],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,12],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z17,z226,z12,37564284123902320,z227],[],[],[],[z17,z226,40709081681543616,z81,z219],[],[],[],[],[],[],[],[],[],[z17,z226,z6,37564284123902320,z227],[],[],[z17,z226,z245,z81,z219],[z17,z226,z245,z81,z219],[],[z17,z259,z258,z81,z219],[z17,z226,z244,z248,2792719732],[z17,z226,z244,z248,2792719732],[z17,z62,z117,z81,z70],[],[],[],[z17,z62,z117,37281632292470933,z78],[],[z17,z62,z117,37281632292470933,z78],[z17,z62,z117,32495453866083989,z23],[z17,z62,z117,32212875354752661,z201],[z17,z62,z117,31930370223425173,z43],[z17,z62,z117,31666581922039445,2222158449],[z17,z62,z117,36200967874987669,z10],[z17,z62,z117,z27,1920036992],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[z17,z62,z117,z27,z14],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,7,12],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,7,12],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_20 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,9],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z26,z63,z118,37281632292470934,z58],[z26,z63,z118,z251,z23],[z26,z63,z118,z252,z201],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[z26,z63,z118,z9,z43],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,8,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,8,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_21 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,10],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,10],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,10],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z26,54152469720093008,z258,z81,2255848870],[],[],[],[],[],[],[z26,z64,z119,37281632292470933,z78],[z26,z64,z119,32495453866075797,z23],[z26,z64,z119,32212875352647317,z201],[z26,z64,z119,31930370053547669,z43],[z26,z64,z119,31666603226998421,2222158449],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[z26,z64,z119,z178,z10],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,8,10],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,8,10],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_22 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,11],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,11],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,11],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z26,z234,40709081681543616,z81,2524284309],[],[],[],[],[],[],[],[],[],[],[],[],[],[z26,z234,z245,z81,2255848886],[],[],[z26,z234,z244,z248,1971697268],[z26,z234,z244,z248,1971697268],[],[],[],[],[z26,z120,z121,37281632292470949,z78],[],[z26,z120,z121,32495453866071461,z23],[z26,z120,z121,32212875354740133,z201],[z26,z120,z121,31930370223412645,z43],[z26,z120,z121,31666581922026917,2222158449],[z26,z120,z121,36200967874975141,z10],[z26,z120,z121,z72,1920036992],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[z26,z120,z121,z72,z14],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,8,11],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,8,11],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_23 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,13],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,13],377).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,13],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[z26,z202,40709077688500323,z81,3061155221],[],[],[],[z26,z202,36187816869281891,42067883751272816,z219],[],[],[],[z26,z202,40709081681477731,z81,z233],[],[],[z26,z202,40709081681543616,z81,z233],[z26,z202,45231369013543011,37281632292470928,1971688820],[],[],[],[],[z26,z202,36188847376220259,37564284123902320,z227],[],[],[],[z26,z202,40972891457699939,z81,2792719814],[z26,z202,40972891457699939,z81,2792719814],[],[z26,z202,z245,z81,z219],[z26,z202,40709077688500323,z248,2792719732],[z26,z202,40709077688500323,z248,2792719732],[],[z26,z202,z244,z248,2792719732],[z26,z202,45230351106293859,32495453866070416,z23],[z26,z202,45230351106293859,32495453866070416,z23],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,2,3,5,8,13],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,2,3,5,8,13],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_24 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,7],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,7],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,7],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,45230336638149202,42103133071118736,z200,z232],[],[],[],[],[],[],[],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[z1,z122,z123,z87,z60],[],[],[z0,z98,36193262382523281,32778032967151745,z52],[z0,z98,z210,32495531191206272,z51],[z0,z98,z210,32232670587093148,z7],[z0,z98,z210,36997949972061084,z2],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z0,z98,z210,z183,z216],[z1,45494237905576641,36451639310258356,32778032983928981,z52],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,6,7],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,6,7],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_25 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,8],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,8],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,8],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z30,z65,z124,z200,z229],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[z30,z65,z124,z66,z54],[],[],[],[z30,z47,z211,32495531191206272,z51],[z30,z47,z211,32232670587093142,z7],[z30,z47,z211,36997949972061334,z2],[z30,z47,z211,31930373879078038,z216],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[z30,z47,z211,z73,z220],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,6,8],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,6,8],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_26 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,9],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z31,z41,z125,z200,z229],[z31,z41,z125,32495526896238748,z54],[z31,z41,z125,32231571075406748,2255844467],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[z31,z41,z125,z44,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,6,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,6,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_27 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,10],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,10],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,10],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z31,54536203590000722,z260,42350389520138865,2628548230],[],[],[],[],[],[],[z31,z37,z126,z200,z229],[z31,z37,z126,32495526896238758,z54],[z31,z37,z126,32231571075405478,2255844467],[z31,z37,z126,36716474980406950,z2],[z31,z37,z126,31930370037159590,z22],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[z31,z37,z126,z68,z45],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,6,10],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,6,10],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_28 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,11],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,11],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,11],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z31,z247,z56,46853989147509361,2893448854],[],[],[],[],[],[],[],[],[],[],[],[],[],[z31,z247,z29,46853989147509361,2893448854],[],[],[z31,54536199278187346,36188847376220773,z87,1988531878],[z31,z247,z239,z87,1988531878],[],[],[],[],[z31,z38,36193262382523025,z87,z84],[],[z31,z38,z154,z200,z229],[z31,z38,z154,32495526896238774,z54],[z31,z38,z154,32231571075409590,2255844467],[z31,z38,z154,36716474980017846,z2],[z31,z38,z154,z253,z22],[z31,z38,z154,z254,z45],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[z31,z38,z154,z11,z69],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,6,11],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,6,11],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_29 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,8],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,8],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,8],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z33,z65,z127,z200,2088138117],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[z33,z65,z127,z66,z58],[],[],[],[z33,z47,z212,32495531191206272,1987413620],[z33,z47,z212,36997949972059797,2255778674],[z33,z47,z212,31930373879142037,z216],[z33,z47,z212,31667586758121109,z220],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[z33,z47,z212,z194,z222],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,7,8],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,7,8],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_30 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,9],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z41,z128,z200,z70],[z5,z41,z128,32495526896238748,z78],[z5,z41,z128,32231571075406748,z230],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[z5,z41,z128,z44,z21],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,7,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,7,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_31 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,10],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,10],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,10],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,54152469502058563,40972891457742273,z200,z70],[],[],[],[],[],[],[z5,z129,z130,z200,z70],[z5,z129,z130,32495526896238758,z78],[z5,z129,z130,32231571075405478,z230],[z5,z129,z130,36716474980406950,z21],[z5,z129,z130,31930370037159590,z22],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[z5,z129,z130,z68,z45],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,7,10],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,7,10],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_32 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,11],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,11],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,11],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,54152469720093251,36187816869258689,z235,z227],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,54152469720093251,36188847376197057,z235,1988531829],[],[],[z5,54536199278187075,z260,z240,2625013398],[z5,54152469720093251,40972891457742273,z200,2258007429],[],[],[],[],[z5,z131,z132,z200,z70],[],[z5,z131,z132,32495526896238790,z78],[z5,z131,z132,32231571075413702,z230],[z5,z131,z132,36716474981070534,z21],[z5,z131,z132,31930369953937094,z22],[z5,z131,z132,31666607422355142,z45],[z5,z131,z132,36199893863675590,z69],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[z5,z131,z132,z184,z174],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,7,11],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,7,11],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_33 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,12],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,12],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,12],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z261,z12,z235,z227],[],[],[],[z5,z261,40709081675448768,z200,z219],[],[],[],[],[],[],[],[],[],[z5,z261,z6,z235,z227],[],[],[z5,54151365895868995,z29,z240,1988531878],[z5,z261,40972891451670976,z200,z219],[],[z5,54536194965590595,36188847376220772,z235,3163989621],[z5,54151365895868995,z239,z235,z227],[z5,z261,40709077682471360,32495526896238737,2792719732],[z5,z133,z134,z200,z70],[],[],[],[z5,z133,z134,32495526896238741,z78],[],[z5,z133,z134,32495526896238741,z78],[z5,z133,z134,32231571075417749,z230],[z5,z133,z134,36716474982123157,z21],[z5,z133,z134,31930370223425173,z22],[z5,z133,z134,31666581922039445,z45],[z5,z133,z134,36200967874987669,z69],[z5,z133,z134,z27,z174],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[z5,z133,z134,z27,z14],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,7,12],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,7,12],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_34 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,9],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z25,z41,z135,z200,2088138117],[z25,z41,z135,32495526896238748,z58],[z25,z41,z135,32231571075406748,z230],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[z25,z41,z135,z44,z21],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,8,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,8,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_35 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,11],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,11],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,11],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z25,54152469502058577,z56,z241,1988531829],[],[],[],[],[],[],[],[],[],[],[],[],[],[z25,54152469502058577,z29,37636783171863153,2893448821],[],[],[z25,54536199060152401,z260,37636783171863153,2625013365],[z25,54152469502058577,z239,51356484952551792,z70],[],[],[],[],[z25,z39,36210996319326882,z235,z229],[],[z25,z39,z155,z200,z70],[z25,z39,z155,32495526896238774,z78],[z25,z39,z155,32231571075409590,z230],[z25,z39,z155,36716474980017846,z21],[z25,z39,z155,z253,z22],[z25,z39,z155,z254,z45],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[z25,z39,z155,z11,z69],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,8,11],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,8,11],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_36 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,12],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,12],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,12],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z25,z255,z56,z241,z227],[],[],[],[z25,z255,z56,z241,z227],[],[],[],[],[],[],[],[],[],[z25,z255,z29,z240,2893448854],[],[],[z25,54536199278187089,z93,42350462551421570,2359064198],[z25,z255,z29,z240,2893448854],[],[z25,28360529682649681,z260,z240,1988541590],[z25,54536199278187089,z260,z240,2625013398],[z25,z255,z239,z235,1988531829],[z25,z40,36228446754611857,43756660581364080,z70],[],[],[],[z25,z40,z156,z200,2255848858],[],[z25,z40,z156,32495526896238741,z78],[z25,z40,z156,32231571075417749,z230],[z25,z40,z156,36716474982123157,z21],[z25,z40,z156,31930370223425173,z22],[z25,z40,z156,31666581922039445,z45],[z25,z40,z156,36200967874987669,z69],[z25,z40,z156,z27,z174],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[z25,z40,z156,z27,z14],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,8,12],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,8,12],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_37 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,13],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,13],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,13],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[z25,z259,z59,33079449225491074,2258020022],[],[],[],[z25,z226,z34,z241,z227],[],[],[],[z25,z226,z12,z228,z219],[],[],[z25,54536194965590609,31666556051239012,z241,z227],[z25,z226,z12,z228,z219],[],[],[],[],[z25,z226,z20,z240,1988531878],[],[],[],[z25,z259,z29,37654375357907569,z227],[z25,z226,z6,55860084579922288,z219],[],[z25,54536194965590609,31666560076656740,z240,2260506278],[z25,z259,z29,z240,1988531878],[z25,z226,z6,z235,z227],[],[z25,54536194965590609,36188847376220772,z235,3163989621],[z25,z259,z239,z235,z227],[z25,z226,z245,z200,z219],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,8,13],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,8,13],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_38 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,10],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,10],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,10],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z42,54152469468504144,z239,z228,1987413398],[],[],[],[],[],[],[z42,z63,z136,z200,2088138117],[z42,z63,z136,32495526896238741,z58],[z42,z63,z136,32231571075405461,z230],[z42,z63,z136,36716474980406933,z21],[z42,z63,z136,31930370037159573,z22],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[z42,z63,z136,z67,z45],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,9,10],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,9,10],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_39 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,12],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,12],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,12],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z42,z262,z12,z249,2524284309],[],[],[],[z42,z262,z12,z249,2524284309],[],[],[],[],[],[],[],[],[],[z42,z262,z6,z228,2255848886],[],[],[z42,54151310078923088,z29,51392773146968689,z70],[z42,z262,z6,z228,2255848886],[],[z42,54536139148644688,36188847376220772,z228,3161818550],[z42,54151310078923088,z239,z228,2255848886],[z42,z262,z245,z200,1971697301],[z42,z64,36246038940656273,43756660581364080,2255848858],[],[],[],[z42,z64,z157,z200,2255848858],[],[z42,z64,z157,32495526896238757,z78],[z42,z64,z157,32231571075405221,z230],[z42,z64,z157,36716474982110629,z21],[z42,z64,z157,31930370223412645,z22],[z42,z64,z157,31666581922026917,z45],[z42,z64,z157,36200967874975141,z69],[z42,z64,z157,z72,z174],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[z42,z64,z157,z72,z14],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,9,12],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,9,12],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_40 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,13],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,13],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,13],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[z42,54151365895803216,z59,37600709758382722,z227],[],[],[],[z42,z234,z34,z256,z219],[],[],[],[z42,z234,z12,z249,z233],[],[],[z42,54536194965524816,31666556051239012,z256,z219],[z42,z234,z12,z249,z233],[],[],[],[],[z42,z234,z20,55896372774339185,2258007429],[],[],[],[z42,54151365895803216,z29,z241,1988531829],[z42,z234,z6,z228,2258007429],[],[z42,54536194965524816,31666560076656740,z241,2260506229],[z42,54151365895803216,z29,z241,1988531829],[z42,z234,z6,z228,2258007429],[],[z42,54536194965524816,36188847376220772,z228,3163977093],[z42,54151365895803216,z239,z228,2258007429],[z42,z234,z245,z200,2524284309],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,9,13],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,9,13],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_41 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,14],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,14],377).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,14],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[z42,z202,z8,z256,2796975493],[],[],[z42,z250,31666556051154113,z256,2796975493],[z42,z202,z8,z256,2796975493],[],[],[],[z42,z202,36187816869281891,z249,z233],[],[],[z42,z250,z56,z256,z219],[z42,z202,40709081681477731,z200,1971688869],[],[z42,z250,36187816869258177,z249,z233],[z42,z250,36187816869258433,z249,z233],[z42,z202,40709081681477731,z200,1971688869],[],[],[],[z42,z202,z20,z241,z227],[z42,z202,36188847376220259,z228,z219],[],[],[z42,z250,z29,55896372774339185,z219],[z42,z202,z6,z228,2792719814],[z42,z202,40972891457699939,z200,1971701397],[],[z42,z250,36188847376196801,z228,z219],[z42,z202,z6,z228,z219],[z42,z202,40972891457699939,z200,z233],[z42,54536190452453712,36188847376220770,z228,z219],[z42,z250,40972891457742017,z200,z233],[z42,z202,z245,z200,z233],[z42,z202,40709077688500323,32495526896238737,1971688820],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,3,4,5,9,14],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,3,4,5,9,14],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_42 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,11,12],24)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,11,12],24).1 ++ q.1.map (fun x => ([0,1,8,9,10,11,12],24).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z12,41274239281754480,48543942831207042,2340195484],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z6,41538049057976688,48543942831207042,2089593756],[],[],[z0,40972891449377216,41274235283402880,z246,2591853724],[],[],[z0,40709075531645376,45795507308626065,z83,2608630902],[],[],[z1,27674993581138096,42102986469585602,32778032953138326,z52],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,8,9,10,11,12],24) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,8,9,10,11,12],24) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_43 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,11,17],24)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,11,17],24).1 ++ q.1.map (fun x => ([0,1,8,9,10,11,17],24).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[z30,31666556051177569,36752974453826417,46925809624314738,2356577942],[],[],[z30,z8,36752974453916273,42404549091423090,2340189830],[],[],[],[],[],[],[],[z30,z34,36752974469579377,46932337974604658,2088142486],[],[],[],[],[],[],[],[],[],[],[],[z30,z20,36754004976517745,42404549091423090,2088142492],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,8,9,10,11,17],24) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,8,9,10,11,17],24) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_44 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,11,18],24)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,11,18],24).1 ++ q.1.map (fun x => ([0,1,8,9,10,11,18],24).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[14163153951662096,31666556051177568,36752974453826161,46925809624314738,2088142486],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,8,9,10,11,18],24) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,8,9,10,11,18],24) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_45 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,17,18],24)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,17,18],24).1 ++ q.1.map (fun x => ([0,1,8,9,10,17,18],24).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z33,z35,32231713651475042,42121971649311859,2088138117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,8,9,10,17,18],24) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,8,9,10,17,18],24) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_46 :
    let p : List ℕ × ℕ := ([0,1,9,10,11,12,13],25)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,9,10,11,12,13],25).1 ++ q.1.map (fun x => ([0,1,9,10,11,12,13],25).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[z0,36187816844247488,45795504394760560,z242,2089589932],[],[],[],[z0,z34,36752974469579377,44099721143546738,2323348620],[],[],[],[z0,z12,45796526596977008,z242,2089589932],[],[],[z0,z12,45796526613819760,z242,2608630940],[],[],[],[],[],[z0,z20,36754004976517745,44099721143546738,2071760027],[],[],[],[z0,z6,41274235271934320,z246,2089593756],[z0,z6,41274235271934320,z246,2360057004],[],[z0,z6,41274235288777072,z246,2342157452],[z0,40972891448328640,45795504389451904,z83,2089589878],[],[],[z0,40972891448328640,45795508701196416,z83,2608630902],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,9,10,11,12,13],25) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,9,10,11,12,13],25) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_47 :
    let p : List ℕ × ℕ := ([0,1,9,10,11,12,19],25)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,9,10,11,12,19],25).1 ++ q.1.map (fun x => ([0,1,9,10,11,12,19],25).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z30,z35,32231713651475042,42404550450443379,z84],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,9,10,11,12,19],25) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,9,10,11,12,19],25) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_48 :
    let p : List ℕ × ℕ := ([0,1,10,11,12,13,14],26)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,10,11,12,13,14],26).1 ++ q.1.map (fun x => ([0,1,10,11,12,13,14],26).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[z0,z8,45795500076917873,z242,2089589932],[],[],[z0,z8,45795504394757233,z242,2608630940],[z0,z8,45795504394757489,z242,2089589932],[],[],[],[z0,z34,41274239281685873,48543942831207042,2071760028],[],[],[z0,z12,50580574680936816,z28,2089589878],[z0,z12,45796526596977008,z242,2089589932],[],[z0,z12,50580578998841712,z28,2608630902],[z0,z12,50580578998841712,z28,2089589878],[],[],[],[],[z0,z20,41274235249058929,z246,2089589660],[z0,z20,41538049057908081,48543942831207042,2089589660],[],[],[z0,z6,45795500076855664,z83,2089593718],[z0,z6,45795500076921200,z83,2360056950],[z0,z6,41274235271934320,z246,2360057004],[],[z0,z6,45795504394760560,z83,2591853686],[z0,z6,45795504394760560,z83,2089589878],[],[z1,z29,41274235305640817,z246,2342165372],[z0,z6,45795508706570608,z83,2608630902],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,10,11,12,13,14],26) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,10,11,12,13,14],26) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_49 :
    let p : List ℕ × ℕ := ([0,1,11,12,13,14,15],27)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,11,12,13,14,15],27).1 ++ q.1.map (fun x => ([0,1,11,12,13,14,15],27).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[z0,z35,45795494221603682,z242,2089589932],[],[],[z0,z8,50317785529803377,z28,2089589878],[z0,z8,50317785546646385,z28,2359078006],[],[z0,z8,50318890913456753,z28,2608630902],[z0,z8,50318890913522545,z28,2089589878],[z0,z8,50318890913588337,z28,2359078006],[],[],[z0,z34,50580568808841841,z28,2089589878],[z0,z34,45796526574101617,z242,2089589932],[],[z0,z12,50317785512964464,z237,z232],[z0,z12,50317785529807216,z237,z85],[z0,z12,50580574681002352,z28,2359078006],[z1,z56,50580578998837873,z28,2342222966],[z0,z12,50318890913460592,z237,z232],[z0,z12,50318890913526128,z237,z85],[],[],[],[z0,z20,45795494204760689,z83,2089589622],[z0,z20,45795494221603697,z83,2359008374],[z0,z20,41274235249058929,z246,2359008428],[],[z0,z6,50317785512964464,z231,z232],[z0,z6,50317785529807216,z231,2360047221],[z0,z6,50317785546649968,z231,2879157877],[z0,z6,45795500076921200,z83,2879171702],[z1,z29,45795504394756721,z83,2342157430],[z0,z6,50318890913526128,z231,z232],[z0,z6,50318890913591664,z231,z85],[],[z1,z29,45795508706591345,z83,2593881206],[z0,z6,50319994743058800,z231,z232],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,45796526573908336,32778032968274595,z52],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,11,12,13,14,15],27) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,11,12,13,14,15],27) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_50 :
    let p : List ℕ × ℕ := ([0,1,12,13,14,15,16],28)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,12,13,14,15,16],28).1 ++ q.1.map (fun x => ([0,1,12,13,14,15,16],28).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[z0,z35,50316282274402882,z28,2089589878],[z0,z35,50316286586217042,z28,2359078006],[],[z0,z8,55101352565686897,z57,z232],[z0,z8,55101356878484081,z57,z85],[z0,z8,55101361190298225,z57,2628548213],[z1,z59,50318890913387074,z28,2342222966],[z0,z8,55384335093748337,z57,z232],[z0,z8,55384335110595185,z57,z85],[z0,z8,55384335127438193,z57,2628548213],[],[z0,z34,50316277961605745,z237,z232],[z0,z34,50316282274402929,z237,z85],[z0,z34,50580568825684849,z28,2359078006],[z1,z56,50317785495126641,z237,2340189813],[z0,z12,55101352565698928,z55,z32],[z0,z12,z263,z55,2625009012],[z0,z12,50317785546649968,z237,2628548213],[z1,z56,50318890913387121,z237,z94],[z0,z12,55384335093756272,z55,z32],[z0,z12,55384335110599024,z55,2625009012],[],[],[z0,z20,50316277961605745,z231,z232],[z0,z20,50316282274402929,z231,2358998645],[z0,z20,50316286586217073,z231,2610722421],[z0,z20,45795494221603697,z83,2610736246],[z1,z29,50317785495126641,z231,2340189813],[z0,z6,55101352565698928,z53,z32],[z0,z6,z263,z53,2876667252],[z0,z6,55101361190302064,z53,2625009012],[z0,z6,50317785546649968,z231,2628548213],[z1,z29,50318890913387121,z231,2591848053],[z0,z6,55384335110599024,z53,z32],[z0,z6,55384335127441776,z53,2625009012],[],[z1,z29,50319994743054961,z231,z94],[z0,z6,55666915471028592,z53,z32],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,50580568774177136,32495531478655906,z51],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,12,13,14,15,16],28) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,12,13,14,15,16],28) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_51 :
    let p : List ℕ × ℕ := ([0,1,13,14,15,16,17],29)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,13,14,15,16,17],29).1 ++ q.1.map (fun x => ([0,1,13,14,15,16,17],29).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,54717627320390210,z57,2628548213],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,54716523495965297,z95,2625009012],[z0,z8,z264,z95,z88],[z1,z59,z159,z57,z94],[z0,z8,55101352565686897,32495527453176516,z32],[z0,z8,55101356878484081,32495527453176516,2625009012],[z0,z8,55101361190298225,32495527453176516,z88],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,54716523495965297,z55,2625009012],[z0,z34,50316286586217073,z237,2628548213],[z1,z56,z16,z55,z51],[z0,z12,54715419419898224,32231713651536579,z7],[z0,z12,z265,32231713651536579,z7],[z0,z12,55101361190302064,z55,z88],[z1,z56,55384335075918449,z55,z51],[z0,z12,55101352565698928,z160,z7],[z0,z12,z263,z160,z7],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,54716523495965297,z53,2608231796],[z0,z20,z264,z53,2625009012],[z0,z20,50316286586217073,z231,2628548213],[z1,z29,z16,z53,z51],[z0,z6,54715419419898224,32231717676954307,z7],[z0,z6,z265,32231717676954307,z7],[z0,z6,54717627320398192,32231717676954307,z7],[z0,z6,55101361190302064,z53,z88],[z1,z29,55384335075918449,z53,z51],[z0,z6,z263,z161,z7],[z0,z6,55101361190302064,z161,z7],[],[z1,z29,55666915470889585,z53,z51],[z0,z6,55384335110599024,32231717676954309,z7],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,50316273397166448,32232744174199475,z7],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,13,14,15,16,17],29) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,13,14,15,16,17],29) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_52 :
    let p : List ℕ × ℕ := ([0,1,14,15,16,17,18],30)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,14,15,16,17,18],30).1 ++ q.1.map (fun x => ([0,1,14,15,16,17,18],30).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z266,z166,z7],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,54716523495965297,z162,z7],[z0,z8,z264,z162,z7],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z264,z55,z88],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z243,z163,z2],[z0,z12,54717627320398192,32231713651536579,z7],[z1,z56,z16,z160,z7],[z0,z12,54715419419898224,36752974469579971,z2],[z0,z12,z265,36752974469579971,z2],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z266,z164,z7],[z0,z20,z264,z53,z88],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z243,z146,z2],[z0,z6,28539350661886320,z146,z2],[z0,z6,54717627320398192,32231717676954307,z7],[z1,z29,z16,z161,z7],[z0,z6,z265,36754004976518339,z2],[z0,z6,54717627320398192,36754004976518339,z2],[],[z1,z29,55384335075918449,32231717676954309,z7],[z0,z6,z263,z175,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,14,15,16,17,18],30) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,14,15,16,17,18],30) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_53 :
    let p : List ℕ × ℕ := ([0,1,15,16,17,18,19],31)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,15,16,17,18,19],31).1 ++ q.1.map (fun x => ([0,1,15,16,17,18,19],31).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z266,z176,z2],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z266,z167,z7],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,28539350661886320,z163,z2],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z243,z177,z22],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z266,z164,z7],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z243,41538049057997413,z22],[z0,z6,28539350661886320,z146,z2],[z1,z29,z16,z161,z7],[z0,z6,z243,41538049058063298,z22],[z0,z6,28539350661886320,41538049058063298,z22],[],[z1,z29,z16,z175,z2],[z0,z6,z265,41538049058129091,z22],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,15,16,17,18,19],31) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,15,16,17,18,19],31) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_54 :
    let p : List ℕ × ℕ := ([0,1,16,17,18,19,20],32)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,16,17,18,19,20],32).1 ++ q.1.map (fun x => ([0,1,16,17,18,19,20],32).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z243,41274239281775205,z22],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z243,41538049057997413,z22],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z243,z182,z46],[],[z1,z29,z16,z175,z2],[z0,z6,z243,41274235305640898,z46],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,16,17,18,19,20],32) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,16,17,18,19,20],32) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_55 :
    let p : List ℕ × ℕ := ([0,1,17,18,19,20,21],33)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,17,18,19,20,21],33).1 ++ q.1.map (fun x => ([0,1,17,18,19,20,21],33).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,17,18,19,20,21],33) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,17,18,19,20,21],33) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_56 :
    let p : List ℕ × ℕ := ([0,1,18,19,20,21,22],34)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,18,19,20,21,22],34).1 ++ q.1.map (fun x => ([0,1,18,19,20,21,22],34).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,18,19,20,21,22],34) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,18,19,20,21,22],34) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_57 :
    let p : List ℕ × ℕ := ([0,1,19,20,21,22,23],35)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,19,20,21,22,23],35).1 ++ q.1.map (fun x => ([0,1,19,20,21,22,23],35).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,19,20,21,22,23],35) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,19,20,21,22,23],35) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_58 :
    let p : List ℕ × ℕ := ([0,1,20,21,22,23,24],36)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,20,21,22,23,24],36).1 ++ q.1.map (fun x => ([0,1,20,21,22,23,24],36).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,20,21,22,23,24],36) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,20,21,22,23,24],36) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_59 :
    let p : List ℕ × ℕ := ([0,1,21,22,23,24,25],37)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,21,22,23,24,25],37).1 ++ q.1.map (fun x => ([0,1,21,22,23,24,25],37).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,21,22,23,24,25],37) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,21,22,23,24,25],37) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_60 :
    let p : List ℕ × ℕ := ([0,1,22,23,24,25,26],38)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,22,23,24,25,26],38).1 ++ q.1.map (fun x => ([0,1,22,23,24,25,26],38).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,22,23,24,25,26],38) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,22,23,24,25,26],38) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_61 :
    let p : List ℕ × ℕ := ([0,1,23,24,25,26,27],39)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,23,24,25,26,27],39).1 ++ q.1.map (fun x => ([0,1,23,24,25,26,27],39).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,23,24,25,26,27],39) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,23,24,25,26,27],39) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_62 :
    let p : List ℕ × ℕ := ([0,1,24,25,26,27,28],40)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,24,25,26,27,28],40).1 ++ q.1.map (fun x => ([0,1,24,25,26,27,28],40).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,24,25,26,27,28],40) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,24,25,26,27,28],40) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_63 :
    let p : List ℕ × ℕ := ([0,1,25,26,27,28,29],41)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,25,26,27,28,29],41).1 ++ q.1.map (fun x => ([0,1,25,26,27,28,29],41).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,25,26,27,28,29],41) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,25,26,27,28,29],41) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_64 :
    let p : List ℕ × ℕ := ([0,1,26,27,28,29,30],42)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,26,27,28,29,30],42).1 ++ q.1.map (fun x => ([0,1,26,27,28,29,30],42).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,26,27,28,29,30],42) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,26,27,28,29,30],42) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_65 :
    let p : List ℕ × ℕ := ([0,1,27,28,29,30,31],43)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,27,28,29,30,31],43).1 ++ q.1.map (fun x => ([0,1,27,28,29,30,31],43).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,27,28,29,30,31],43) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,27,28,29,30,31],43) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_66 :
    let p : List ℕ × ℕ := ([0,1,28,29,30,31,32],44)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,28,29,30,31,32],44).1 ++ q.1.map (fun x => ([0,1,28,29,30,31,32],44).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,28,29,30,31,32],44) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,28,29,30,31,32],44) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_67 :
    let p : List ℕ × ℕ := ([0,1,29,30,31,32,33],45)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,29,30,31,32,33],45).1 ++ q.1.map (fun x => ([0,1,29,30,31,32,33],45).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,29,30,31,32,33],45) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,29,30,31,32,33],45) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_68 :
    let p : List ℕ × ℕ := ([0,1,30,31,32,33,34],46)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,30,31,32,33,34],46).1 ++ q.1.map (fun x => ([0,1,30,31,32,33,34],46).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,30,31,32,33,34],46) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,30,31,32,33,34],46) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_69 :
    let p : List ℕ × ℕ := ([0,1,31,32,33,34,35],47)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,31,32,33,34,35],47).1 ++ q.1.map (fun x => ([0,1,31,32,33,34,35],47).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,31,32,33,34,35],47) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,31,32,33,34,35],47) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_70 :
    let p : List ℕ × ℕ := ([0,1,32,33,34,35,36],48)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,32,33,34,35,36],48).1 ++ q.1.map (fun x => ([0,1,32,33,34,35,36],48).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,32,33,34,35,36],48) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,32,33,34,35,36],48) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_71 :
    let p : List ℕ × ℕ := ([0,1,33,34,35,36,37],49)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,33,34,35,36,37],49).1 ++ q.1.map (fun x => ([0,1,33,34,35,36,37],49).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,33,34,35,36,37],49) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,33,34,35,36,37],49) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_72 :
    let p : List ℕ × ℕ := ([0,1,34,35,36,37,38],50)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,34,35,36,37,38],50).1 ++ q.1.map (fun x => ([0,1,34,35,36,37,38],50).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,34,35,36,37,38],50) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,34,35,36,37,38],50) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_73 :
    let p : List ℕ × ℕ := ([0,1,35,36,37,38,39],51)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,35,36,37,38,39],51).1 ++ q.1.map (fun x => ([0,1,35,36,37,38,39],51).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,35,36,37,38,39],51) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,35,36,37,38,39],51) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_74 :
    let p : List ℕ × ℕ := ([0,1,36,37,38,39,40],52)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,36,37,38,39,40],52).1 ++ q.1.map (fun x => ([0,1,36,37,38,39,40],52).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,36,37,38,39,40],52) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,36,37,38,39,40],52) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_75 :
    let p : List ℕ × ℕ := ([0,1,37,38,39,40,41],53)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,37,38,39,40,41],53).1 ++ q.1.map (fun x => ([0,1,37,38,39,40,41],53).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,37,38,39,40,41],53) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,37,38,39,40,41],53) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_76 :
    let p : List ℕ × ℕ := ([0,1,38,39,40,41,42],54)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,38,39,40,41,42],54).1 ++ q.1.map (fun x => ([0,1,38,39,40,41,42],54).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,38,39,40,41,42],54) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,38,39,40,41,42],54) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_77 :
    let p : List ℕ × ℕ := ([0,1,39,40,41,42,43],55)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,39,40,41,42,43],55).1 ++ q.1.map (fun x => ([0,1,39,40,41,42,43],55).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,39,40,41,42,43],55) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,39,40,41,42,43],55) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_78 :
    let p : List ℕ × ℕ := ([0,1,40,41,42,43,44],56)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,40,41,42,43,44],56).1 ++ q.1.map (fun x => ([0,1,40,41,42,43,44],56).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,40,41,42,43,44],56) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,40,41,42,43,44],56) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_79 :
    let p : List ℕ × ℕ := ([0,1,41,42,43,44,45],57)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,41,42,43,44,45],57).1 ++ q.1.map (fun x => ([0,1,41,42,43,44,45],57).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,41,42,43,44,45],57) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,41,42,43,44,45],57) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_80 :
    let p : List ℕ × ℕ := ([0,1,42,43,44,45,46],58)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,42,43,44,45,46],58).1 ++ q.1.map (fun x => ([0,1,42,43,44,45,46],58).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,42,43,44,45,46],58) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,42,43,44,45,46],58) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_81 :
    let p : List ℕ × ℕ := ([0,1,43,44,45,46,47],59)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,43,44,45,46,47],59).1 ++ q.1.map (fun x => ([0,1,43,44,45,46,47],59).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,43,44,45,46,47],59) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,43,44,45,46,47],59) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_82 :
    let p : List ℕ × ℕ := ([0,1,44,45,46,47,48],60)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,44,45,46,47,48],60).1 ++ q.1.map (fun x => ([0,1,44,45,46,47,48],60).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,44,45,46,47,48],60) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,44,45,46,47,48],60) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_83 :
    let p : List ℕ × ℕ := ([0,1,45,46,47,48,49],61)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,45,46,47,48,49],61).1 ++ q.1.map (fun x => ([0,1,45,46,47,48,49],61).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,45,46,47,48,49],61) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,45,46,47,48,49],61) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_84 :
    let p : List ℕ × ℕ := ([0,1,46,47,48,49,50],62)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,46,47,48,49,50],62).1 ++ q.1.map (fun x => ([0,1,46,47,48,49,50],62).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,46,47,48,49,50],62) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,46,47,48,49,50],62) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_85 :
    let p : List ℕ × ℕ := ([0,1,47,48,49,50,51],63)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,47,48,49,50,51],63).1 ++ q.1.map (fun x => ([0,1,47,48,49,50,51],63).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,47,48,49,50,51],63) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,47,48,49,50,51],63) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_86 :
    let p : List ℕ × ℕ := ([0,1,48,49,50,51,52],64)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,48,49,50,51,52],64).1 ++ q.1.map (fun x => ([0,1,48,49,50,51,52],64).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,48,49,50,51,52],64) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,48,49,50,51,52],64) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_87 :
    let p : List ℕ × ℕ := ([0,1,49,50,51,52,53],65)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,49,50,51,52,53],65).1 ++ q.1.map (fun x => ([0,1,49,50,51,52,53],65).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,49,50,51,52,53],65) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,49,50,51,52,53],65) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_88 :
    let p : List ℕ × ℕ := ([0,1,50,51,52,53,54],66)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,50,51,52,53,54],66).1 ++ q.1.map (fun x => ([0,1,50,51,52,53,54],66).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,50,51,52,53,54],66) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,50,51,52,53,54],66) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_89 :
    let p : List ℕ × ℕ := ([0,1,51,52,53,54,55],67)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,51,52,53,54,55],67).1 ++ q.1.map (fun x => ([0,1,51,52,53,54,55],67).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,51,52,53,54,55],67) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,51,52,53,54,55],67) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_90 :
    let p : List ℕ × ℕ := ([0,1,52,53,54,55,56],68)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,52,53,54,55,56],68).1 ++ q.1.map (fun x => ([0,1,52,53,54,55,56],68).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,52,53,54,55,56],68) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,52,53,54,55,56],68) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_91 :
    let p : List ℕ × ℕ := ([0,1,53,54,55,56,57],69)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,53,54,55,56,57],69).1 ++ q.1.map (fun x => ([0,1,53,54,55,56,57],69).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,53,54,55,56,57],69) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,53,54,55,56,57],69) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_92 :
    let p : List ℕ × ℕ := ([0,1,54,55,56,57,58],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,54,55,56,57,58],70).1 ++ q.1.map (fun x => ([0,1,54,55,56,57,58],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[z0,z12,z3,z195,z74],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[z0,z6,z3,z75,z46],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[z0,z6,z3,z196,z77],[],[z1,z29,z16,z175,z2],[z0,z6,z3,z197,z77],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,54,55,56,57,58],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,54,55,56,57,58],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_93 :
    let p : List ℕ × ℕ := ([0,1,55,56,57,58,59],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,55,56,57,58,59],70).1 ++ q.1.map (fun x => ([0,1,55,56,57,58,59],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[z0,z8,z4,z182,z22],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[z0,z34,z4,z185,z2],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[z0,z12,z3,z186,z74],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[z0,z20,z4,z71,z2],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[z0,z6,z3,z75,z46],[],[z1,z29,z16,z161,z7],[z0,z6,z3,z187,z46],[],[],[z1,z29,z16,z175,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,55,56,57,58,59],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,55,56,57,58,59],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_94 :
    let p : List ℕ × ℕ := ([0,1,56,57,58,59,60],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,56,57,58,59,60],70).1 ++ q.1.map (fun x => ([0,1,56,57,58,59,60],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[z0,z8,z4,z179,z2],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[z0,z8,z4,z176,z2],[],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[z0,z12,z3,z180,z22],[],[z1,z56,z16,z160,z7],[z0,z12,z3,z177,z22],[],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[z0,z20,z4,z71,z2],[],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[z0,z6,z3,z181,z22],[],[],[z1,z29,z16,z161,z7],[],[],[],[z1,z29,z16,z175,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,56,57,58,59,60],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,56,57,58,59,60],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_95 :
    let p : List ℕ × ℕ := ([0,1,57,58,59,60,61],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,57,58,59,60,61],70).1 ++ q.1.map (fun x => ([0,1,57,58,59,60,61],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[z0,z35,z169,z170,z88],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[z0,z8,z4,z166,z7],[],[z1,z59,z159,z57,z94],[z0,z8,z19,z162,z7],[],[],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[z0,z34,z4,z167,z7],[],[z1,z56,z16,z55,z51],[z0,z12,z3,z163,z2],[],[],[z1,z56,z16,z160,z7],[],[],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[z0,z20,z4,z164,z7],[],[],[z1,z29,z16,z53,z51],[z0,z6,z3,z146,z2],[],[],[],[z1,z29,z16,z161,z7],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z137,z171,z172,z2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,57,58,59,60,61],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,57,58,59,60,61],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_96 :
    let p : List ℕ × ℕ := ([0,1,58,59,60,61,62],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,58,59,60,61,62],70).1 ++ q.1.map (fun x => ([0,1,58,59,60,61,62],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[z0,z35,z158,z57,z85],[],[z1,z59,z139,z28,z140],[z0,z8,z19,z95,z32],[],[],[z1,z59,z159,z57,z94],[],[],[],[z1,z141,z142,z28,z143],[z0,z34,z19,z55,z32],[],[],[z1,z56,z16,z55,z51],[],[],[],[],[],[],[],[z1,z93,z50,z83,z60],[z0,z20,z19,z53,z32],[],[],[],[z1,z29,z16,z53,z51],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,58,59,60,61,62],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,58,59,60,61,62],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_97 :
    let p : List ℕ × ℕ := ([0,1,59,60,61,62,63],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,59,60,61,62,63],70).1 ++ q.1.map (fun x => ([0,1,59,60,61,62,63],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[z0,z35,z138,z28,z86],[],[],[z1,z59,z139,z28,z140],[],[],[],[],[],[],[],[z1,z141,z142,z28,z143],[],[],[],[],[],[],[],[],[],[],[],[z1,z93,z50,z83,z60],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,59,60,61,62,63],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,59,60,61,62,63],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_98 :
    let p : List ℕ × ℕ := ([0,1,60,61,62,63,64],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,60,61,62,63,64],70).1 ++ q.1.map (fun x => ([0,1,60,61,62,63,64],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z144,z89,z145,z61],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,1,60,61,62,63,64],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,1,60,61,62,63,64],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_99 :
    let p : List ℕ × ℕ := ([0,2,3,5,7,8,9],377)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,3,5,7,8,9],377).1 ++ q.1.map (fun x => ([0,2,3,5,7,8,9],377).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z147,31666581634589843,32796728959857025,z52],[z1,z147,36200967587538067,37281705323757936,z51],[z1,z147,z168,32514149875544192,1987409028],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[z1,z147,z168,z173,z152],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,3,5,7,8,9],377) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,3,5,7,8,9],377) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_100 :
    let p : List ℕ × ℕ := ([0,2,9,11,13,15,17],25)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,9,11,13,15,17],25).1 ++ q.1.map (fun x => ([0,2,9,11,13,15,17],25).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[z1,z80,36999127080547010,33361886560158835,2054913164],[z0,z213,36752974453826417,z238,2359064198],[],[z1,z148,36752974447624817,z238,2340189830],[z1,36433969480249394,32231713651475057,37846862925165443,2340195446],[],[],[z1,z214,41274235265708417,z236,z229],[],[],[],[z1,z149,36752974738014833,z238,z84],[z1,z149,36752974738014833,z238,2089580166],[],[],[z1,z148,36752973144154993,z238,2340189830],[],[],[],[],[],[],[],[z1,z150,36771597162562161,z238,z84],[z1,z150,36771597162562161,z238,2089580166],[],[],[],[z1,z215,46041648679055745,z236,z229],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,9,11,13,15,17],25) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,9,11,13,15,17],25) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_101 :
    let p : List ℕ × ℕ := ([0,2,11,13,15,17,19],27)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,11,13,15,17,19],27).1 ++ q.1.map (fun x => ([0,2,11,13,15,17,19],27).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,36752974453826130,z238,z84],[z1,z80,32231713651475042,37846862925165443,z86],[z0,z213,41274235248927345,z236,2625013365],[],[z1,z148,41274233661317745,z236,z229],[z1,z80,32231713651475042,37846862925165443,2340195446],[],[],[z1,z214,50317379084906881,z257,z78],[],[],[],[z1,z149,41274308001161841,z236,z229],[z1,z149,41274308001161841,z236,2356577909],[],[],[z1,z148,45709663567766129,z82,z70],[],[],[],[],[],[],[],[z1,z150,46041648685277809,z236,z229],[z1,z150,46041648685277809,z236,2356577909],[],[],[],[z1,z215,45795087759864193,37281705324880786,z78],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,11,13,15,17,19],27) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,11,13,15,17,19],27) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_102 :
    let p : List ℕ × ℕ := ([0,2,13,15,17,19,21],29)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,13,15,17,19,21],29).1 ++ q.1.map (fun x => ([0,2,13,15,17,19,21],29).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z89,z236,z229],[z1,z80,36752974453826130,z238,2089580166],[z0,z213,45795494187913841,z82,z70],[],[z1,z148,45795087759856241,z82,z70],[z1,z80,36752974453826130,z238,2089580166],[],[],[z1,z214,54997306982953345,z188,z23],[],[],[],[z1,z149,45814118759944817,z82,z70],[z1,z149,45814118759944817,z82,z70],[],[],[z1,z148,28343639203795569,z257,z78],[],[],[],[],[],[],[],[z1,z150,41274235248857713,32796728959861411,z70],[z1,z150,41274235248857713,32796728959861411,z70],[],[],[],[z1,z215,50212232378872193,z189,z23],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,13,15,17,19,21],29) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,13,15,17,19,21],29) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_103 :
    let p : List ℕ × ℕ := ([0,2,15,17,19,21,23],31)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,15,17,19,21,23],31).1 ++ q.1.map (fun x => ([0,2,15,17,19,21,23],31).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z89,z236,2356577909],[z0,z213,50316277961605745,z257,z78],[],[z1,z148,50212232378860145,z257,z78],[z1,z80,z89,z236,2356577909],[],[],[z1,z214,28079750237024641,36999127080547011,z201],[],[],[],[z1,z149,55084168401535601,z257,z78],[z1,z149,55084168401535601,z257,z78],[],[],[z1,z148,50212232378860145,32514150161883748,z23],[],[],[],[],[],[],[],[z1,z150,45795494170083953,37281705324880786,z78],[z1,z150,45795494170083953,37281705324880786,z78],[],[],[],[z1,z215,28079750237024641,36999127364706994,z201],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,15,17,19,21,23],31) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,15,17,19,21,23],31) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_104 :
    let p : List ℕ × ℕ := ([0,2,17,19,21,23,25],33)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,17,19,21,23,25],33).1 ++ q.1.map (fun x => ([0,2,17,19,21,23,25],33).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,17,19,21,23,25],33) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,17,19,21,23,25],33) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_105 :
    let p : List ℕ × ℕ := ([0,2,19,21,23,25,27],35)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,19,21,23,25,27],35).1 ++ q.1.map (fun x => ([0,2,19,21,23,25,27],35).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,19,21,23,25,27],35) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,19,21,23,25,27],35) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_106 :
    let p : List ℕ × ℕ := ([0,2,21,23,25,27,29],37)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,21,23,25,27,29],37).1 ++ q.1.map (fun x => ([0,2,21,23,25,27,29],37).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,21,23,25,27,29],37) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,21,23,25,27,29],37) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_107 :
    let p : List ℕ × ℕ := ([0,2,23,25,27,29,31],39)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,23,25,27,29,31],39).1 ++ q.1.map (fun x => ([0,2,23,25,27,29,31],39).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,23,25,27,29,31],39) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,23,25,27,29,31],39) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_108 :
    let p : List ℕ × ℕ := ([0,2,25,27,29,31,33],41)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,25,27,29,31,33],41).1 ++ q.1.map (fun x => ([0,2,25,27,29,31,33],41).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,25,27,29,31,33],41) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,25,27,29,31,33],41) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_109 :
    let p : List ℕ × ℕ := ([0,2,27,29,31,33,35],43)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,27,29,31,33,35],43).1 ++ q.1.map (fun x => ([0,2,27,29,31,33,35],43).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,27,29,31,33,35],43) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,27,29,31,33,35],43) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_110 :
    let p : List ℕ × ℕ := ([0,2,29,31,33,35,37],45)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,29,31,33,35,37],45).1 ++ q.1.map (fun x => ([0,2,29,31,33,35,37],45).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,29,31,33,35,37],45) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,29,31,33,35,37],45) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_111 :
    let p : List ℕ × ℕ := ([0,2,31,33,35,37,39],47)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,31,33,35,37,39],47).1 ++ q.1.map (fun x => ([0,2,31,33,35,37,39],47).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,31,33,35,37,39],47) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,31,33,35,37,39],47) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_112 :
    let p : List ℕ × ℕ := ([0,2,33,35,37,39,41],49)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,33,35,37,39,41],49).1 ++ q.1.map (fun x => ([0,2,33,35,37,39,41],49).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,33,35,37,39,41],49) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,33,35,37,39,41],49) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_113 :
    let p : List ℕ × ℕ := ([0,2,35,37,39,41,43],51)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,35,37,39,41,43],51).1 ++ q.1.map (fun x => ([0,2,35,37,39,41,43],51).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,35,37,39,41,43],51) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,35,37,39,41,43],51) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_114 :
    let p : List ℕ × ℕ := ([0,2,37,39,41,43,45],53)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,37,39,41,43,45],53).1 ++ q.1.map (fun x => ([0,2,37,39,41,43,45],53).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,37,39,41,43,45],53) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,37,39,41,43,45],53) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_115 :
    let p : List ℕ × ℕ := ([0,2,39,41,43,45,47],55)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,39,41,43,45,47],55).1 ++ q.1.map (fun x => ([0,2,39,41,43,45,47],55).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,39,41,43,45,47],55) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,39,41,43,45,47],55) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_116 :
    let p : List ℕ × ℕ := ([0,2,41,43,45,47,49],57)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,41,43,45,47,49],57).1 ++ q.1.map (fun x => ([0,2,41,43,45,47,49],57).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,41,43,45,47,49],57) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,41,43,45,47,49],57) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_117 :
    let p : List ℕ × ℕ := ([0,2,43,45,47,49,51],59)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,43,45,47,49,51],59).1 ++ q.1.map (fun x => ([0,2,43,45,47,49,51],59).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,43,45,47,49,51],59) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,43,45,47,49,51],59) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_118 :
    let p : List ℕ × ℕ := ([0,2,45,47,49,51,53],61)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,45,47,49,51,53],61).1 ++ q.1.map (fun x => ([0,2,45,47,49,51,53],61).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,45,47,49,51,53],61) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,45,47,49,51,53],61) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_119 :
    let p : List ℕ × ℕ := ([0,2,47,49,51,53,55],63)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,47,49,51,53,55],63).1 ++ q.1.map (fun x => ([0,2,47,49,51,53,55],63).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,47,49,51,53,55],63) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,47,49,51,53,55],63) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_120 :
    let p : List ℕ × ℕ := ([0,2,49,51,53,55,57],65)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,49,51,53,55,57],65).1 ++ q.1.map (fun x => ([0,2,49,51,53,55,57],65).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,49,51,53,55,57],65) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,49,51,53,55,57],65) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_121 :
    let p : List ℕ × ℕ := ([0,2,51,53,55,57,59],67)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,51,53,55,57,59],67).1 ++ q.1.map (fun x => ([0,2,51,53,55,57,59],67).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,51,53,55,57,59],67) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,51,53,55,57,59],67) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_122 :
    let p : List ℕ × ℕ := ([0,2,53,55,57,59,61],69)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,53,55,57,59,61],69).1 ++ q.1.map (fun x => ([0,2,53,55,57,59,61],69).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[z0,z213,z19,z188,z23],[],[z1,z148,z190,z188,z23],[z1,z80,z50,z82,z70],[],[],[z1,z214,z198,z223,z199],[],[],[],[z1,z149,z76,z191,z23],[z1,z149,z76,z191,z23],[],[],[z1,z148,z190,z224,z201],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[z1,z150,z76,z189,z23],[],[],[],[z1,z215,z198,z225,z199],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,53,55,57,59,61],69) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,53,55,57,59,61],69) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_123 :
    let p : List ℕ × ℕ := ([0,2,55,57,59,61,63],70)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,55,57,59,61,63],70).1 ++ q.1.map (fun x => ([0,2,55,57,59,61,63],70).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,z80,z50,z82,z70],[z1,z80,z50,z82,z70],[],[],[z1,z148,z190,z188,z23],[],[],[],[],[],[],[],[z1,z149,z76,z191,z23],[],[],[],[],[],[],[],[],[],[],[],[z1,z150,z76,z189,z23],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,2,55,57,59,61,63],70) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,2,55,57,59,61,63],70) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_124 :
    let p : List ℕ × ℕ := ([0,3,7,10,13,16,17],24)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,3,7,10,13,16,17],24).1 ++ q.1.map (fun x => ([0,3,7,10,13,16,17],24).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[],[z1,36470184375001264,37035341975298673,33079449226613875,z86],[],[],[z1,40937569107619921,41502726707900801,37600499575583619,2340189813],[],[],[],[],[],[],[],[z1,40937569107599792,41502726707900801,37600499575583619,z52],[],[],[],[],[],[],[],[],[],[],[],[z1,54729843519037616,50791401491952001,37601599089374083,z52],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,3,7,10,13,16,17],24) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,3,7,10,13,16,17],24) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_125 :
    let p : List ℕ × ℕ := ([0,3,8,11,14,17,19],25)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,3,8,11,14,17,19],25).1 ++ q.1.map (fun x => ([0,3,8,11,14,17,19],25).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,36470184375001264,41502726707917425,37600499575583619,z229],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,3,8,11,14,17,19],25) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,3,8,11,14,17,19],25) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_126 :
    let p : List ℕ × ℕ := ([0,4,7,11,15,18,19],25)
    ∀ q ∈ witnessTable,
    let l := p.1[6]!+q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := List.zipWith (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,4,7,11,15,18,19],25).1 ++ q.1.map (fun x => ([0,4,7,11,15,18,19],25).1[6]!+q.1[6]!-x)) 7)) witnessTable ([[z1,40991376188416176,41556533788701057,42067884308198275,2088138117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 13 6 ([0,4,7,11,15,18,19],25) witnessTable w (fun _ => true) = true := by
    decide +kernel
  dsimp only
  intro q hq hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 13 6 ([0,4,7,11,15,18,19],25) witnessTable w
    (fun _ => true) (by decide) hc q hq rfl hl hp hqc









set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessAll :
    ∀ p ∈ witnessTable, ∀ q ∈ witnessTable,
    
    let l := p.1[6]! + q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  exact (List.forall_mem_cons.mpr ⟨witnessRow_0, (List.forall_mem_cons.mpr ⟨witnessRow_1, (List.forall_mem_cons.mpr ⟨witnessRow_2, (List.forall_mem_cons.mpr ⟨witnessRow_3, (List.forall_mem_cons.mpr ⟨witnessRow_4, (List.forall_mem_cons.mpr ⟨witnessRow_5, (List.forall_mem_cons.mpr ⟨witnessRow_6, (List.forall_mem_cons.mpr ⟨witnessRow_7, (List.forall_mem_cons.mpr ⟨witnessRow_8, (List.forall_mem_cons.mpr ⟨witnessRow_9, (List.forall_mem_cons.mpr ⟨witnessRow_10, (List.forall_mem_cons.mpr ⟨witnessRow_11, (List.forall_mem_cons.mpr ⟨witnessRow_12, (List.forall_mem_cons.mpr ⟨witnessRow_13, (List.forall_mem_cons.mpr ⟨witnessRow_14, (List.forall_mem_cons.mpr ⟨witnessRow_15, (List.forall_mem_cons.mpr ⟨witnessRow_16, (List.forall_mem_cons.mpr ⟨witnessRow_17, (List.forall_mem_cons.mpr ⟨witnessRow_18, (List.forall_mem_cons.mpr ⟨witnessRow_19, (List.forall_mem_cons.mpr ⟨witnessRow_20, (List.forall_mem_cons.mpr ⟨witnessRow_21, (List.forall_mem_cons.mpr ⟨witnessRow_22, (List.forall_mem_cons.mpr ⟨witnessRow_23, (List.forall_mem_cons.mpr ⟨witnessRow_24, (List.forall_mem_cons.mpr ⟨witnessRow_25, (List.forall_mem_cons.mpr ⟨witnessRow_26, (List.forall_mem_cons.mpr ⟨witnessRow_27, (List.forall_mem_cons.mpr ⟨witnessRow_28, (List.forall_mem_cons.mpr ⟨witnessRow_29, (List.forall_mem_cons.mpr ⟨witnessRow_30, (List.forall_mem_cons.mpr ⟨witnessRow_31, (List.forall_mem_cons.mpr ⟨witnessRow_32, (List.forall_mem_cons.mpr ⟨witnessRow_33, (List.forall_mem_cons.mpr ⟨witnessRow_34, (List.forall_mem_cons.mpr ⟨witnessRow_35, (List.forall_mem_cons.mpr ⟨witnessRow_36, (List.forall_mem_cons.mpr ⟨witnessRow_37, (List.forall_mem_cons.mpr ⟨witnessRow_38, (List.forall_mem_cons.mpr ⟨witnessRow_39, (List.forall_mem_cons.mpr ⟨witnessRow_40, (List.forall_mem_cons.mpr ⟨witnessRow_41, (List.forall_mem_cons.mpr ⟨witnessRow_42, (List.forall_mem_cons.mpr ⟨witnessRow_43, (List.forall_mem_cons.mpr ⟨witnessRow_44, (List.forall_mem_cons.mpr ⟨witnessRow_45, (List.forall_mem_cons.mpr ⟨witnessRow_46, (List.forall_mem_cons.mpr ⟨witnessRow_47, (List.forall_mem_cons.mpr ⟨witnessRow_48, (List.forall_mem_cons.mpr ⟨witnessRow_49, (List.forall_mem_cons.mpr ⟨witnessRow_50, (List.forall_mem_cons.mpr ⟨witnessRow_51, (List.forall_mem_cons.mpr ⟨witnessRow_52, (List.forall_mem_cons.mpr ⟨witnessRow_53, (List.forall_mem_cons.mpr ⟨witnessRow_54, (List.forall_mem_cons.mpr ⟨witnessRow_55, (List.forall_mem_cons.mpr ⟨witnessRow_56, (List.forall_mem_cons.mpr ⟨witnessRow_57, (List.forall_mem_cons.mpr ⟨witnessRow_58, (List.forall_mem_cons.mpr ⟨witnessRow_59, (List.forall_mem_cons.mpr ⟨witnessRow_60, (List.forall_mem_cons.mpr ⟨witnessRow_61, (List.forall_mem_cons.mpr ⟨witnessRow_62, (List.forall_mem_cons.mpr ⟨witnessRow_63, (List.forall_mem_cons.mpr ⟨witnessRow_64, (List.forall_mem_cons.mpr ⟨witnessRow_65, (List.forall_mem_cons.mpr ⟨witnessRow_66, (List.forall_mem_cons.mpr ⟨witnessRow_67, (List.forall_mem_cons.mpr ⟨witnessRow_68, (List.forall_mem_cons.mpr ⟨witnessRow_69, (List.forall_mem_cons.mpr ⟨witnessRow_70, (List.forall_mem_cons.mpr ⟨witnessRow_71, (List.forall_mem_cons.mpr ⟨witnessRow_72, (List.forall_mem_cons.mpr ⟨witnessRow_73, (List.forall_mem_cons.mpr ⟨witnessRow_74, (List.forall_mem_cons.mpr ⟨witnessRow_75, (List.forall_mem_cons.mpr ⟨witnessRow_76, (List.forall_mem_cons.mpr ⟨witnessRow_77, (List.forall_mem_cons.mpr ⟨witnessRow_78, (List.forall_mem_cons.mpr ⟨witnessRow_79, (List.forall_mem_cons.mpr ⟨witnessRow_80, (List.forall_mem_cons.mpr ⟨witnessRow_81, (List.forall_mem_cons.mpr ⟨witnessRow_82, (List.forall_mem_cons.mpr ⟨witnessRow_83, (List.forall_mem_cons.mpr ⟨witnessRow_84, (List.forall_mem_cons.mpr ⟨witnessRow_85, (List.forall_mem_cons.mpr ⟨witnessRow_86, (List.forall_mem_cons.mpr ⟨witnessRow_87, (List.forall_mem_cons.mpr ⟨witnessRow_88, (List.forall_mem_cons.mpr ⟨witnessRow_89, (List.forall_mem_cons.mpr ⟨witnessRow_90, (List.forall_mem_cons.mpr ⟨witnessRow_91, (List.forall_mem_cons.mpr ⟨witnessRow_92, (List.forall_mem_cons.mpr ⟨witnessRow_93, (List.forall_mem_cons.mpr ⟨witnessRow_94, (List.forall_mem_cons.mpr ⟨witnessRow_95, (List.forall_mem_cons.mpr ⟨witnessRow_96, (List.forall_mem_cons.mpr ⟨witnessRow_97, (List.forall_mem_cons.mpr ⟨witnessRow_98, (List.forall_mem_cons.mpr ⟨witnessRow_99, (List.forall_mem_cons.mpr ⟨witnessRow_100, (List.forall_mem_cons.mpr ⟨witnessRow_101, (List.forall_mem_cons.mpr ⟨witnessRow_102, (List.forall_mem_cons.mpr ⟨witnessRow_103, (List.forall_mem_cons.mpr ⟨witnessRow_104, (List.forall_mem_cons.mpr ⟨witnessRow_105, (List.forall_mem_cons.mpr ⟨witnessRow_106, (List.forall_mem_cons.mpr ⟨witnessRow_107, (List.forall_mem_cons.mpr ⟨witnessRow_108, (List.forall_mem_cons.mpr ⟨witnessRow_109, (List.forall_mem_cons.mpr ⟨witnessRow_110, (List.forall_mem_cons.mpr ⟨witnessRow_111, (List.forall_mem_cons.mpr ⟨witnessRow_112, (List.forall_mem_cons.mpr ⟨witnessRow_113, (List.forall_mem_cons.mpr ⟨witnessRow_114, (List.forall_mem_cons.mpr ⟨witnessRow_115, (List.forall_mem_cons.mpr ⟨witnessRow_116, (List.forall_mem_cons.mpr ⟨witnessRow_117, (List.forall_mem_cons.mpr ⟨witnessRow_118, (List.forall_mem_cons.mpr ⟨witnessRow_119, (List.forall_mem_cons.mpr ⟨witnessRow_120, (List.forall_mem_cons.mpr ⟨witnessRow_121, (List.forall_mem_cons.mpr ⟨witnessRow_122, (List.forall_mem_cons.mpr ⟨witnessRow_123, (List.forall_mem_cons.mpr ⟨witnessRow_124, (List.forall_mem_cons.mpr ⟨witnessRow_125, (List.forall_mem_cons.mpr ⟨witnessRow_126, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def capped_pairs :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],377),([0,1,2,3,4,5,7],377),([0,1,2,3,4,5,8],377),([0,1,2,3,4,5,9],377),([0,1,2,3,4,6,7],377),([0,1,2,3,4,6,8],377),([0,1,2,3,4,6,9],377),([0,1,2,3,4,6,10],377),([0,1,2,3,4,7,8],377),([0,1,2,3,4,7,9],377),([0,1,2,3,4,7,10],377),([0,1,2,3,4,7,11],377),([0,1,2,3,5,6,7],377),([0,1,2,3,5,6,8],377),([0,1,2,3,5,6,9],377),([0,1,2,3,5,6,11],377),([0,1,2,3,5,7,8],377),([0,1,2,3,5,7,9],377),([0,1,2,3,5,7,10],377),([0,1,2,3,5,7,12],377),([0,1,2,3,5,8,9],377),([0,1,2,3,5,8,10],377),([0,1,2,3,5,8,11],377),([0,1,2,3,5,8,13],377),([0,1,3,4,5,6,7],377),([0,1,3,4,5,6,8],377),([0,1,3,4,5,6,9],377),([0,1,3,4,5,6,10],377),([0,1,3,4,5,6,11],377),([0,1,3,4,5,7,8],377),([0,1,3,4,5,7,9],377),([0,1,3,4,5,7,10],377),([0,1,3,4,5,7,11],377),([0,1,3,4,5,7,12],377),([0,1,3,4,5,8,9],377),([0,1,3,4,5,8,11],377),([0,1,3,4,5,8,12],377),([0,1,3,4,5,8,13],377),([0,1,3,4,5,9,10],377),([0,1,3,4,5,9,12],377),([0,1,3,4,5,9,13],377),([0,1,3,4,5,9,14],377),([0,1,8,9,10,11,12],24),([0,1,8,9,10,11,17],24),([0,1,8,9,10,11,18],24),([0,1,8,9,10,17,18],24),([0,1,9,10,11,12,13],25),([0,1,9,10,11,12,19],25),([0,1,10,11,12,13,14],26),([0,1,11,12,13,14,15],27),([0,1,12,13,14,15,16],28),([0,1,13,14,15,16,17],29),([0,1,14,15,16,17,18],30),([0,1,15,16,17,18,19],31),([0,1,16,17,18,19,20],32),([0,1,17,18,19,20,21],33),([0,1,18,19,20,21,22],34),([0,1,19,20,21,22,23],35),([0,1,20,21,22,23,24],36),([0,1,21,22,23,24,25],37),([0,1,22,23,24,25,26],38),([0,1,23,24,25,26,27],39),([0,1,24,25,26,27,28],40),([0,1,25,26,27,28,29],41),([0,1,26,27,28,29,30],42),([0,1,27,28,29,30,31],43),([0,1,28,29,30,31,32],44),([0,1,29,30,31,32,33],45),([0,1,30,31,32,33,34],46),([0,1,31,32,33,34,35],47),([0,1,32,33,34,35,36],48),([0,1,33,34,35,36,37],49),([0,1,34,35,36,37,38],50),([0,1,35,36,37,38,39],51),([0,1,36,37,38,39,40],52),([0,1,37,38,39,40,41],53),([0,1,38,39,40,41,42],54),([0,1,39,40,41,42,43],55),([0,1,40,41,42,43,44],56),([0,1,41,42,43,44,45],57),([0,1,42,43,44,45,46],58),([0,1,43,44,45,46,47],59),([0,1,44,45,46,47,48],60),([0,1,45,46,47,48,49],61),([0,1,46,47,48,49,50],62),([0,1,47,48,49,50,51],63),([0,1,48,49,50,51,52],64),([0,1,49,50,51,52,53],65),([0,1,50,51,52,53,54],66),([0,1,51,52,53,54,55],67),([0,1,52,53,54,55,56],68),([0,1,53,54,55,56,57],69),([0,1,54,55,56,57,58],70),([0,1,55,56,57,58,59],70),([0,1,56,57,58,59,60],70),([0,1,57,58,59,60,61],70),([0,1,58,59,60,61,62],70),([0,1,59,60,61,62,63],70),([0,1,60,61,62,63,64],70),([0,2,3,5,7,8,9],377),([0,2,9,11,13,15,17],25),([0,2,11,13,15,17,19],27),([0,2,13,15,17,19,21],29),([0,2,15,17,19,21,23],31),([0,2,17,19,21,23,25],33),([0,2,19,21,23,25,27],35),([0,2,21,23,25,27,29],37),([0,2,23,25,27,29,31],39),([0,2,25,27,29,31,33],41),([0,2,27,29,31,33,35],43),([0,2,29,31,33,35,37],45),([0,2,31,33,35,37,39],47),([0,2,33,35,37,39,41],49),([0,2,35,37,39,41,43],51),([0,2,37,39,41,43,45],53),([0,2,39,41,43,45,47],55),([0,2,41,43,45,47,49],57),([0,2,43,45,47,49,51],59),([0,2,45,47,49,51,53],61),([0,2,47,49,51,53,55],63),([0,2,49,51,53,55,57],65),([0,2,51,53,55,57,59],67),([0,2,53,55,57,59,61],69),([0,2,55,57,59,61,63],70),([0,3,7,10,13,16,17],24),([0,3,8,11,14,17,19],25),([0,4,7,11,15,18,19],25)]
  ∀ p ∈ P, ∀ q ∈ P,
    
    let l := p.1[6]! + q.1[6]!
    2*13-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*13-7 ≤ (restrictedSumset
      (p.1.toFinset ∪ q.1.toFinset.image (fun x => l-x))).card := by
  dsimp only
  intro p hp q hq hl hpc hqc
  apply H4ReconstructionCommon.list_sum_bound
  exact witnessAll p hp q hq hl hpc hqc
end H4Reconstruction13

namespace H4Reconstruction13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixExtend : (List ℕ × ℕ) → List (List ℕ × ℕ) :=
    fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(13-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))

private def prefixRoots (x y : ℕ) : List (List ℕ × ℕ) :=
    if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 70 (max (y+2*13-10) (x+y+2*13-12))),
          ([0,x,y,x+y,x+2*y],min 70 (y+2*13-10))].filter
          fun r => 2*13-2 ≤ r.2 ∧ r.1.getLast!+(13-5) ≤ r.2)
      else []

private def prefixCheck (r : List ℕ × ℕ) : Bool :=
  (if r.1.length = 7 then [r] else (prefixExtend r).flatMap prefixExtend).all
    (fun p => witnessTable.any (fun q => decide (p.1=q.1 ∧ p.2 ≤ q.2)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixSpecial : ([([0,1,2,3,4],377),([0,1,2,3,5],377),([0,1,3,4,5],377),([0,2,3,5,7,8,9],377)] : List (List ℕ × ℕ)).all prefixCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_0 : (List.range 70).all (fun y => (prefixRoots 0 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_1 : (List.range 70).all (fun y => (prefixRoots 1 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_2 : (List.range 70).all (fun y => (prefixRoots 2 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_3 : (List.range 70).all (fun y => (prefixRoots 3 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_4 : (List.range 70).all (fun y => (prefixRoots 4 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_5 : (List.range 70).all (fun y => (prefixRoots 5 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_6 : (List.range 70).all (fun y => (prefixRoots 6 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_7 : (List.range 70).all (fun y => (prefixRoots 7 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_8 : (List.range 70).all (fun y => (prefixRoots 8 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_9 : (List.range 70).all (fun y => (prefixRoots 9 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_10 : (List.range 70).all (fun y => (prefixRoots 10 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_11 : (List.range 70).all (fun y => (prefixRoots 11 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_12 : (List.range 70).all (fun y => (prefixRoots 12 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_13 : (List.range 70).all (fun y => (prefixRoots 13 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_14 : (List.range 70).all (fun y => (prefixRoots 14 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_15 : (List.range 70).all (fun y => (prefixRoots 15 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_16 : (List.range 70).all (fun y => (prefixRoots 16 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_17 : (List.range 70).all (fun y => (prefixRoots 17 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_18 : (List.range 70).all (fun y => (prefixRoots 18 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_19 : (List.range 70).all (fun y => (prefixRoots 19 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_20 : (List.range 70).all (fun y => (prefixRoots 20 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_21 : (List.range 70).all (fun y => (prefixRoots 21 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_22 : (List.range 70).all (fun y => (prefixRoots 22 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_23 : (List.range 70).all (fun y => (prefixRoots 23 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_24 : (List.range 70).all (fun y => (prefixRoots 24 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_25 : (List.range 70).all (fun y => (prefixRoots 25 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_26 : (List.range 70).all (fun y => (prefixRoots 26 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_27 : (List.range 70).all (fun y => (prefixRoots 27 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_28 : (List.range 70).all (fun y => (prefixRoots 28 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_29 : (List.range 70).all (fun y => (prefixRoots 29 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_30 : (List.range 70).all (fun y => (prefixRoots 30 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_31 : (List.range 70).all (fun y => (prefixRoots 31 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_32 : (List.range 70).all (fun y => (prefixRoots 32 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_33 : (List.range 70).all (fun y => (prefixRoots 33 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_34 : (List.range 70).all (fun y => (prefixRoots 34 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_35 : (List.range 70).all (fun y => (prefixRoots 35 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_36 : (List.range 70).all (fun y => (prefixRoots 36 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_37 : (List.range 70).all (fun y => (prefixRoots 37 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_38 : (List.range 70).all (fun y => (prefixRoots 38 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_39 : (List.range 70).all (fun y => (prefixRoots 39 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_40 : (List.range 70).all (fun y => (prefixRoots 40 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_41 : (List.range 70).all (fun y => (prefixRoots 41 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_42 : (List.range 70).all (fun y => (prefixRoots 42 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_43 : (List.range 70).all (fun y => (prefixRoots 43 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_44 : (List.range 70).all (fun y => (prefixRoots 44 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_45 : (List.range 70).all (fun y => (prefixRoots 45 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_46 : (List.range 70).all (fun y => (prefixRoots 46 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_47 : (List.range 70).all (fun y => (prefixRoots 47 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_48 : (List.range 70).all (fun y => (prefixRoots 48 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_49 : (List.range 70).all (fun y => (prefixRoots 49 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_50 : (List.range 70).all (fun y => (prefixRoots 50 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_51 : (List.range 70).all (fun y => (prefixRoots 51 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_52 : (List.range 70).all (fun y => (prefixRoots 52 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_53 : (List.range 70).all (fun y => (prefixRoots 53 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_54 : (List.range 70).all (fun y => (prefixRoots 54 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_55 : (List.range 70).all (fun y => (prefixRoots 55 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_56 : (List.range 70).all (fun y => (prefixRoots 56 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_57 : (List.range 70).all (fun y => (prefixRoots 57 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_58 : (List.range 70).all (fun y => (prefixRoots 58 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_59 : (List.range 70).all (fun y => (prefixRoots 59 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_60 : (List.range 70).all (fun y => (prefixRoots 60 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_61 : (List.range 70).all (fun y => (prefixRoots 61 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_62 : (List.range 70).all (fun y => (prefixRoots 62 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_63 : (List.range 70).all (fun y => (prefixRoots 63 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_64 : (List.range 70).all (fun y => (prefixRoots 64 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_65 : (List.range 70).all (fun y => (prefixRoots 65 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_66 : (List.range 70).all (fun y => (prefixRoots 66 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_67 : (List.range 70).all (fun y => (prefixRoots 67 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_68 : (List.range 70).all (fun y => (prefixRoots 68 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_69 : (List.range 70).all (fun y => (prefixRoots 69 y).all prefixCheck) = true := by
  decide +kernel

private def prefixRows (x : ℕ) (hx : x < 70) :
    (List.range 70).all (fun y => (prefixRoots x y).all prefixCheck) = true := by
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
  · exact prefixRow_60
  · exact prefixRow_61
  · exact prefixRow_62
  · exact prefixRow_63
  · exact prefixRow_64
  · exact prefixRow_65
  · exact prefixRow_66
  · exact prefixRow_67
  · exact prefixRow_68
  · exact prefixRow_69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefix_table :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],377),
    ([0,1,2,3,4,5,7],377),
    ([0,1,2,3,4,5,8],377),
    ([0,1,2,3,4,5,9],377),
    ([0,1,2,3,4,6,7],377),
    ([0,1,2,3,4,6,8],377),
    ([0,1,2,3,4,6,9],377),
    ([0,1,2,3,4,6,10],377),
    ([0,1,2,3,4,7,8],377),
    ([0,1,2,3,4,7,9],377),
    ([0,1,2,3,4,7,10],377),
    ([0,1,2,3,4,7,11],377),
    ([0,1,2,3,5,6,7],377),
    ([0,1,2,3,5,6,8],377),
    ([0,1,2,3,5,6,9],377),
    ([0,1,2,3,5,6,11],377),
    ([0,1,2,3,5,7,8],377),
    ([0,1,2,3,5,7,9],377),
    ([0,1,2,3,5,7,10],377),
    ([0,1,2,3,5,7,12],377),
    ([0,1,2,3,5,8,9],377),
    ([0,1,2,3,5,8,10],377),
    ([0,1,2,3,5,8,11],377),
    ([0,1,2,3,5,8,13],377),
    ([0,1,3,4,5,6,7],377),
    ([0,1,3,4,5,6,8],377),
    ([0,1,3,4,5,6,9],377),
    ([0,1,3,4,5,6,10],377),
    ([0,1,3,4,5,6,11],377),
    ([0,1,3,4,5,7,8],377),
    ([0,1,3,4,5,7,9],377),
    ([0,1,3,4,5,7,10],377),
    ([0,1,3,4,5,7,11],377),
    ([0,1,3,4,5,7,12],377),
    ([0,1,3,4,5,8,9],377),
    ([0,1,3,4,5,8,11],377),
    ([0,1,3,4,5,8,12],377),
    ([0,1,3,4,5,8,13],377),
    ([0,1,3,4,5,9,10],377),
    ([0,1,3,4,5,9,12],377),
    ([0,1,3,4,5,9,13],377),
    ([0,1,3,4,5,9,14],377),
    ([0,1,8,9,10,11,12],24),
    ([0,1,8,9,10,11,17],24),
    ([0,1,8,9,10,11,18],24),
    ([0,1,8,9,10,17,18],24),
    ([0,1,9,10,11,12,13],25),
    ([0,1,9,10,11,12,19],25),
    ([0,1,10,11,12,13,14],26),
    ([0,1,11,12,13,14,15],27),
    ([0,1,12,13,14,15,16],28),
    ([0,1,13,14,15,16,17],29),
    ([0,1,14,15,16,17,18],30),
    ([0,1,15,16,17,18,19],31),
    ([0,1,16,17,18,19,20],32),
    ([0,1,17,18,19,20,21],33),
    ([0,1,18,19,20,21,22],34),
    ([0,1,19,20,21,22,23],35),
    ([0,1,20,21,22,23,24],36),
    ([0,1,21,22,23,24,25],37),
    ([0,1,22,23,24,25,26],38),
    ([0,1,23,24,25,26,27],39),
    ([0,1,24,25,26,27,28],40),
    ([0,1,25,26,27,28,29],41),
    ([0,1,26,27,28,29,30],42),
    ([0,1,27,28,29,30,31],43),
    ([0,1,28,29,30,31,32],44),
    ([0,1,29,30,31,32,33],45),
    ([0,1,30,31,32,33,34],46),
    ([0,1,31,32,33,34,35],47),
    ([0,1,32,33,34,35,36],48),
    ([0,1,33,34,35,36,37],49),
    ([0,1,34,35,36,37,38],50),
    ([0,1,35,36,37,38,39],51),
    ([0,1,36,37,38,39,40],52),
    ([0,1,37,38,39,40,41],53),
    ([0,1,38,39,40,41,42],54),
    ([0,1,39,40,41,42,43],55),
    ([0,1,40,41,42,43,44],56),
    ([0,1,41,42,43,44,45],57),
    ([0,1,42,43,44,45,46],58),
    ([0,1,43,44,45,46,47],59),
    ([0,1,44,45,46,47,48],60),
    ([0,1,45,46,47,48,49],61),
    ([0,1,46,47,48,49,50],62),
    ([0,1,47,48,49,50,51],63),
    ([0,1,48,49,50,51,52],64),
    ([0,1,49,50,51,52,53],65),
    ([0,1,50,51,52,53,54],66),
    ([0,1,51,52,53,54,55],67),
    ([0,1,52,53,54,55,56],68),
    ([0,1,53,54,55,56,57],69),
    ([0,1,54,55,56,57,58],70),
    ([0,1,55,56,57,58,59],70),
    ([0,1,56,57,58,59,60],70),
    ([0,1,57,58,59,60,61],70),
    ([0,1,58,59,60,61,62],70),
    ([0,1,59,60,61,62,63],70),
    ([0,1,60,61,62,63,64],70),
    ([0,2,3,5,7,8,9],377),
    ([0,2,9,11,13,15,17],25),
    ([0,2,11,13,15,17,19],27),
    ([0,2,13,15,17,19,21],29),
    ([0,2,15,17,19,21,23],31),
    ([0,2,17,19,21,23,25],33),
    ([0,2,19,21,23,25,27],35),
    ([0,2,21,23,25,27,29],37),
    ([0,2,23,25,27,29,31],39),
    ([0,2,25,27,29,31,33],41),
    ([0,2,27,29,31,33,35],43),
    ([0,2,29,31,33,35,37],45),
    ([0,2,31,33,35,37,39],47),
    ([0,2,33,35,37,39,41],49),
    ([0,2,35,37,39,41,43],51),
    ([0,2,37,39,41,43,45],53),
    ([0,2,39,41,43,45,47],55),
    ([0,2,41,43,45,47,49],57),
    ([0,2,43,45,47,49,51],59),
    ([0,2,45,47,49,51,53],61),
    ([0,2,47,49,51,53,55],63),
    ([0,2,49,51,53,55,57],65),
    ([0,2,51,53,55,57,59],67),
    ([0,2,53,55,57,59,61],69),
    ([0,2,55,57,59,61,63],70),
    ([0,3,7,10,13,16,17],24),
    ([0,3,8,11,14,17,19],25),
    ([0,4,7,11,15,18,19],25)]
  let extend := fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(13-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
  let roots : List (List ℕ × ℕ) :=
    [([0,1,2,3,4],377),([0,1,2,3,5],377),([0,1,3,4,5],377),([0,2,3,5,7,8,9],377)] ++
    ((List.range 70).flatMap fun x => (List.range 70).flatMap fun y =>
      if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 70 (max (y+2*13-10) (x+y+2*13-12))),
          ([0,x,y,x+y,x+2*y],min 70 (y+2*13-10))].filter
          fun r => 2*13-2 ≤ r.2 ∧ r.1.getLast!+(13-5) ≤ r.2)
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

end H4Reconstruction13

namespace H4Reconstruction13
open OMA.S_arxiv_2608_04760

end H4Reconstruction13

namespace H4Reconstruction13
open OMA.S_arxiv_2608_04760
private def indexed_bound :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],377),
    ([0,1,2,3,4,5,7],377),
    ([0,1,2,3,4,5,8],377),
    ([0,1,2,3,4,5,9],377),
    ([0,1,2,3,4,6,7],377),
    ([0,1,2,3,4,6,8],377),
    ([0,1,2,3,4,6,9],377),
    ([0,1,2,3,4,6,10],377),
    ([0,1,2,3,4,7,8],377),
    ([0,1,2,3,4,7,9],377),
    ([0,1,2,3,4,7,10],377),
    ([0,1,2,3,4,7,11],377),
    ([0,1,2,3,5,6,7],377),
    ([0,1,2,3,5,6,8],377),
    ([0,1,2,3,5,6,9],377),
    ([0,1,2,3,5,6,11],377),
    ([0,1,2,3,5,7,8],377),
    ([0,1,2,3,5,7,9],377),
    ([0,1,2,3,5,7,10],377),
    ([0,1,2,3,5,7,12],377),
    ([0,1,2,3,5,8,9],377),
    ([0,1,2,3,5,8,10],377),
    ([0,1,2,3,5,8,11],377),
    ([0,1,2,3,5,8,13],377),
    ([0,1,3,4,5,6,7],377),
    ([0,1,3,4,5,6,8],377),
    ([0,1,3,4,5,6,9],377),
    ([0,1,3,4,5,6,10],377),
    ([0,1,3,4,5,6,11],377),
    ([0,1,3,4,5,7,8],377),
    ([0,1,3,4,5,7,9],377),
    ([0,1,3,4,5,7,10],377),
    ([0,1,3,4,5,7,11],377),
    ([0,1,3,4,5,7,12],377),
    ([0,1,3,4,5,8,9],377),
    ([0,1,3,4,5,8,11],377),
    ([0,1,3,4,5,8,12],377),
    ([0,1,3,4,5,8,13],377),
    ([0,1,3,4,5,9,10],377),
    ([0,1,3,4,5,9,12],377),
    ([0,1,3,4,5,9,13],377),
    ([0,1,3,4,5,9,14],377),
    ([0,1,8,9,10,11,12],24),
    ([0,1,8,9,10,11,17],24),
    ([0,1,8,9,10,11,18],24),
    ([0,1,8,9,10,17,18],24),
    ([0,1,9,10,11,12,13],25),
    ([0,1,9,10,11,12,19],25),
    ([0,1,10,11,12,13,14],26),
    ([0,1,11,12,13,14,15],27),
    ([0,1,12,13,14,15,16],28),
    ([0,1,13,14,15,16,17],29),
    ([0,1,14,15,16,17,18],30),
    ([0,1,15,16,17,18,19],31),
    ([0,1,16,17,18,19,20],32),
    ([0,1,17,18,19,20,21],33),
    ([0,1,18,19,20,21,22],34),
    ([0,1,19,20,21,22,23],35),
    ([0,1,20,21,22,23,24],36),
    ([0,1,21,22,23,24,25],37),
    ([0,1,22,23,24,25,26],38),
    ([0,1,23,24,25,26,27],39),
    ([0,1,24,25,26,27,28],40),
    ([0,1,25,26,27,28,29],41),
    ([0,1,26,27,28,29,30],42),
    ([0,1,27,28,29,30,31],43),
    ([0,1,28,29,30,31,32],44),
    ([0,1,29,30,31,32,33],45),
    ([0,1,30,31,32,33,34],46),
    ([0,1,31,32,33,34,35],47),
    ([0,1,32,33,34,35,36],48),
    ([0,1,33,34,35,36,37],49),
    ([0,1,34,35,36,37,38],50),
    ([0,1,35,36,37,38,39],51),
    ([0,1,36,37,38,39,40],52),
    ([0,1,37,38,39,40,41],53),
    ([0,1,38,39,40,41,42],54),
    ([0,1,39,40,41,42,43],55),
    ([0,1,40,41,42,43,44],56),
    ([0,1,41,42,43,44,45],57),
    ([0,1,42,43,44,45,46],58),
    ([0,1,43,44,45,46,47],59),
    ([0,1,44,45,46,47,48],60),
    ([0,1,45,46,47,48,49],61),
    ([0,1,46,47,48,49,50],62),
    ([0,1,47,48,49,50,51],63),
    ([0,1,48,49,50,51,52],64),
    ([0,1,49,50,51,52,53],65),
    ([0,1,50,51,52,53,54],66),
    ([0,1,51,52,53,54,55],67),
    ([0,1,52,53,54,55,56],68),
    ([0,1,53,54,55,56,57],69),
    ([0,1,54,55,56,57,58],70),
    ([0,1,55,56,57,58,59],70),
    ([0,1,56,57,58,59,60],70),
    ([0,1,57,58,59,60,61],70),
    ([0,1,58,59,60,61,62],70),
    ([0,1,59,60,61,62,63],70),
    ([0,1,60,61,62,63,64],70),
    ([0,2,3,5,7,8,9],377),
    ([0,2,9,11,13,15,17],25),
    ([0,2,11,13,15,17,19],27),
    ([0,2,13,15,17,19,21],29),
    ([0,2,15,17,19,21,23],31),
    ([0,2,17,19,21,23,25],33),
    ([0,2,19,21,23,25,27],35),
    ([0,2,21,23,25,27,29],37),
    ([0,2,23,25,27,29,31],39),
    ([0,2,25,27,29,31,33],41),
    ([0,2,27,29,31,33,35],43),
    ([0,2,29,31,33,35,37],45),
    ([0,2,31,33,35,37,39],47),
    ([0,2,33,35,37,39,41],49),
    ([0,2,35,37,39,41,43],51),
    ([0,2,37,39,41,43,45],53),
    ([0,2,39,41,43,45,47],55),
    ([0,2,41,43,45,47,49],57),
    ([0,2,43,45,47,49,51],59),
    ([0,2,45,47,49,51,53],61),
    ([0,2,47,49,51,53,55],63),
    ([0,2,49,51,53,55,57],65),
    ([0,2,51,53,55,57,59],67),
    ([0,2,53,55,57,59,61],69),
    ([0,2,55,57,59,61,63],70),
    ([0,3,7,10,13,16,17],24),
    ([0,3,8,11,14,17,19],25),
    ([0,4,7,11,15,18,19],25)]
  ∀ (a : ℕ → ℕ) (l : ℕ),
    (∀ i j, i<j → j<13 → a i<a j) →
    (∀ i, i<13 → a i ≤ l) → 2*13-2 ≤ l →
    (∃ b, (((List.range 7).map a),b) ∈ P ∧ l ≤ b) →
    (∃ b, (((List.range 7).map (fun i => l-a (13-1-i))),b) ∈ P ∧ l ≤ b) →
    3*13-7 ≤ (restrictedSumset ((Finset.range 13).image a)).card := by
  dsimp only
  intro a l hs hb hd hp hq
  obtain ⟨bp,hp,hbp⟩ := hp
  obtain ⟨bq,hq,hbq⟩ := hq
  have h5 := hb 6 (by omega)
  have h6 := hb 6 (by omega)
  have h56 := hs 5 6 (by omega) (by omega)
  have hh := capped_pairs (((List.range 7).map a),bp) hp
    (((List.range 7).map (fun i => l-a (13-1-i))),bq) hq
  dsimp only [List.range, List.range.loop, List.map, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at hh
  norm_num only [List.getElem!_cons_succ,List.getElem!_cons_zero] at hh
  
  have he : a 6+(l-a 6)=l := by omega
  rw [he] at hh
  have h := hh hd hbp hbq
  have hu := H4ReconstructionCommon.seven_union a 13 l (by omega) (by omega) hb
  rw [hu]
  exact h
end H4Reconstruction13

namespace H4Reconstruction13
open H4ReconstructionCommon
private def prefix_of_residual (a : ℕ → ℕ)
    (h0 : a 0=0) (hs : ∀ i j, i<j → j<13 → a i<a j)
    (hgen : ∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hcop : Nat.gcd (a 1) (a 2)=1) (h3 : a 3=a 1+a 2)
    (h4 : a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2)
    (hshortA : a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (13-1)-a 2 ≤ 2*13-10)
    (hshortB : a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (13-1)-a 2 ≤ 2*13-10 ∨ a (13-1)-a 1-a 2 ≤ 2*13-12)
    (hl : 2*13-2 ≤ a (13-1)) (hdiam : a (13-1) ≤ 377)
    (hnonspecial : (a 1,a 2) ≠ (1,2) → (a 1,a 2) ≠ (1,3) → (a 1,a 2) ≠ (2,3) →
      a (13-1) ≤ 70) :
    let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],377),
    ([0,1,2,3,4,5,7],377),
    ([0,1,2,3,4,5,8],377),
    ([0,1,2,3,4,5,9],377),
    ([0,1,2,3,4,6,7],377),
    ([0,1,2,3,4,6,8],377),
    ([0,1,2,3,4,6,9],377),
    ([0,1,2,3,4,6,10],377),
    ([0,1,2,3,4,7,8],377),
    ([0,1,2,3,4,7,9],377),
    ([0,1,2,3,4,7,10],377),
    ([0,1,2,3,4,7,11],377),
    ([0,1,2,3,5,6,7],377),
    ([0,1,2,3,5,6,8],377),
    ([0,1,2,3,5,6,9],377),
    ([0,1,2,3,5,6,11],377),
    ([0,1,2,3,5,7,8],377),
    ([0,1,2,3,5,7,9],377),
    ([0,1,2,3,5,7,10],377),
    ([0,1,2,3,5,7,12],377),
    ([0,1,2,3,5,8,9],377),
    ([0,1,2,3,5,8,10],377),
    ([0,1,2,3,5,8,11],377),
    ([0,1,2,3,5,8,13],377),
    ([0,1,3,4,5,6,7],377),
    ([0,1,3,4,5,6,8],377),
    ([0,1,3,4,5,6,9],377),
    ([0,1,3,4,5,6,10],377),
    ([0,1,3,4,5,6,11],377),
    ([0,1,3,4,5,7,8],377),
    ([0,1,3,4,5,7,9],377),
    ([0,1,3,4,5,7,10],377),
    ([0,1,3,4,5,7,11],377),
    ([0,1,3,4,5,7,12],377),
    ([0,1,3,4,5,8,9],377),
    ([0,1,3,4,5,8,11],377),
    ([0,1,3,4,5,8,12],377),
    ([0,1,3,4,5,8,13],377),
    ([0,1,3,4,5,9,10],377),
    ([0,1,3,4,5,9,12],377),
    ([0,1,3,4,5,9,13],377),
    ([0,1,3,4,5,9,14],377),
    ([0,1,8,9,10,11,12],24),
    ([0,1,8,9,10,11,17],24),
    ([0,1,8,9,10,11,18],24),
    ([0,1,8,9,10,17,18],24),
    ([0,1,9,10,11,12,13],25),
    ([0,1,9,10,11,12,19],25),
    ([0,1,10,11,12,13,14],26),
    ([0,1,11,12,13,14,15],27),
    ([0,1,12,13,14,15,16],28),
    ([0,1,13,14,15,16,17],29),
    ([0,1,14,15,16,17,18],30),
    ([0,1,15,16,17,18,19],31),
    ([0,1,16,17,18,19,20],32),
    ([0,1,17,18,19,20,21],33),
    ([0,1,18,19,20,21,22],34),
    ([0,1,19,20,21,22,23],35),
    ([0,1,20,21,22,23,24],36),
    ([0,1,21,22,23,24,25],37),
    ([0,1,22,23,24,25,26],38),
    ([0,1,23,24,25,26,27],39),
    ([0,1,24,25,26,27,28],40),
    ([0,1,25,26,27,28,29],41),
    ([0,1,26,27,28,29,30],42),
    ([0,1,27,28,29,30,31],43),
    ([0,1,28,29,30,31,32],44),
    ([0,1,29,30,31,32,33],45),
    ([0,1,30,31,32,33,34],46),
    ([0,1,31,32,33,34,35],47),
    ([0,1,32,33,34,35,36],48),
    ([0,1,33,34,35,36,37],49),
    ([0,1,34,35,36,37,38],50),
    ([0,1,35,36,37,38,39],51),
    ([0,1,36,37,38,39,40],52),
    ([0,1,37,38,39,40,41],53),
    ([0,1,38,39,40,41,42],54),
    ([0,1,39,40,41,42,43],55),
    ([0,1,40,41,42,43,44],56),
    ([0,1,41,42,43,44,45],57),
    ([0,1,42,43,44,45,46],58),
    ([0,1,43,44,45,46,47],59),
    ([0,1,44,45,46,47,48],60),
    ([0,1,45,46,47,48,49],61),
    ([0,1,46,47,48,49,50],62),
    ([0,1,47,48,49,50,51],63),
    ([0,1,48,49,50,51,52],64),
    ([0,1,49,50,51,52,53],65),
    ([0,1,50,51,52,53,54],66),
    ([0,1,51,52,53,54,55],67),
    ([0,1,52,53,54,55,56],68),
    ([0,1,53,54,55,56,57],69),
    ([0,1,54,55,56,57,58],70),
    ([0,1,55,56,57,58,59],70),
    ([0,1,56,57,58,59,60],70),
    ([0,1,57,58,59,60,61],70),
    ([0,1,58,59,60,61,62],70),
    ([0,1,59,60,61,62,63],70),
    ([0,1,60,61,62,63,64],70),
    ([0,2,3,5,7,8,9],377),
    ([0,2,9,11,13,15,17],25),
    ([0,2,11,13,15,17,19],27),
    ([0,2,13,15,17,19,21],29),
    ([0,2,15,17,19,21,23],31),
    ([0,2,17,19,21,23,25],33),
    ([0,2,19,21,23,25,27],35),
    ([0,2,21,23,25,27,29],37),
    ([0,2,23,25,27,29,31],39),
    ([0,2,25,27,29,31,33],41),
    ([0,2,27,29,31,33,35],43),
    ([0,2,29,31,33,35,37],45),
    ([0,2,31,33,35,37,39],47),
    ([0,2,33,35,37,39,41],49),
    ([0,2,35,37,39,41,43],51),
    ([0,2,37,39,41,43,45],53),
    ([0,2,39,41,43,45,47],55),
    ([0,2,41,43,45,47,49],57),
    ([0,2,43,45,47,49,51],59),
    ([0,2,45,47,49,51,53],61),
    ([0,2,47,49,51,53,55],63),
    ([0,2,49,51,53,55,57],65),
    ([0,2,51,53,55,57,59],67),
    ([0,2,53,55,57,59,61],69),
    ([0,2,55,57,59,61,63],70),
    ([0,3,7,10,13,16,17],24),
    ([0,3,8,11,14,17,19],25),
    ([0,4,7,11,15,18,19],25)]
    ∃ b, (((List.range 7).map a),b) ∈ P ∧ a (13-1) ≤ b := by
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],377),
    ([0,1,2,3,4,5,7],377),
    ([0,1,2,3,4,5,8],377),
    ([0,1,2,3,4,5,9],377),
    ([0,1,2,3,4,6,7],377),
    ([0,1,2,3,4,6,8],377),
    ([0,1,2,3,4,6,9],377),
    ([0,1,2,3,4,6,10],377),
    ([0,1,2,3,4,7,8],377),
    ([0,1,2,3,4,7,9],377),
    ([0,1,2,3,4,7,10],377),
    ([0,1,2,3,4,7,11],377),
    ([0,1,2,3,5,6,7],377),
    ([0,1,2,3,5,6,8],377),
    ([0,1,2,3,5,6,9],377),
    ([0,1,2,3,5,6,11],377),
    ([0,1,2,3,5,7,8],377),
    ([0,1,2,3,5,7,9],377),
    ([0,1,2,3,5,7,10],377),
    ([0,1,2,3,5,7,12],377),
    ([0,1,2,3,5,8,9],377),
    ([0,1,2,3,5,8,10],377),
    ([0,1,2,3,5,8,11],377),
    ([0,1,2,3,5,8,13],377),
    ([0,1,3,4,5,6,7],377),
    ([0,1,3,4,5,6,8],377),
    ([0,1,3,4,5,6,9],377),
    ([0,1,3,4,5,6,10],377),
    ([0,1,3,4,5,6,11],377),
    ([0,1,3,4,5,7,8],377),
    ([0,1,3,4,5,7,9],377),
    ([0,1,3,4,5,7,10],377),
    ([0,1,3,4,5,7,11],377),
    ([0,1,3,4,5,7,12],377),
    ([0,1,3,4,5,8,9],377),
    ([0,1,3,4,5,8,11],377),
    ([0,1,3,4,5,8,12],377),
    ([0,1,3,4,5,8,13],377),
    ([0,1,3,4,5,9,10],377),
    ([0,1,3,4,5,9,12],377),
    ([0,1,3,4,5,9,13],377),
    ([0,1,3,4,5,9,14],377),
    ([0,1,8,9,10,11,12],24),
    ([0,1,8,9,10,11,17],24),
    ([0,1,8,9,10,11,18],24),
    ([0,1,8,9,10,17,18],24),
    ([0,1,9,10,11,12,13],25),
    ([0,1,9,10,11,12,19],25),
    ([0,1,10,11,12,13,14],26),
    ([0,1,11,12,13,14,15],27),
    ([0,1,12,13,14,15,16],28),
    ([0,1,13,14,15,16,17],29),
    ([0,1,14,15,16,17,18],30),
    ([0,1,15,16,17,18,19],31),
    ([0,1,16,17,18,19,20],32),
    ([0,1,17,18,19,20,21],33),
    ([0,1,18,19,20,21,22],34),
    ([0,1,19,20,21,22,23],35),
    ([0,1,20,21,22,23,24],36),
    ([0,1,21,22,23,24,25],37),
    ([0,1,22,23,24,25,26],38),
    ([0,1,23,24,25,26,27],39),
    ([0,1,24,25,26,27,28],40),
    ([0,1,25,26,27,28,29],41),
    ([0,1,26,27,28,29,30],42),
    ([0,1,27,28,29,30,31],43),
    ([0,1,28,29,30,31,32],44),
    ([0,1,29,30,31,32,33],45),
    ([0,1,30,31,32,33,34],46),
    ([0,1,31,32,33,34,35],47),
    ([0,1,32,33,34,35,36],48),
    ([0,1,33,34,35,36,37],49),
    ([0,1,34,35,36,37,38],50),
    ([0,1,35,36,37,38,39],51),
    ([0,1,36,37,38,39,40],52),
    ([0,1,37,38,39,40,41],53),
    ([0,1,38,39,40,41,42],54),
    ([0,1,39,40,41,42,43],55),
    ([0,1,40,41,42,43,44],56),
    ([0,1,41,42,43,44,45],57),
    ([0,1,42,43,44,45,46],58),
    ([0,1,43,44,45,46,47],59),
    ([0,1,44,45,46,47,48],60),
    ([0,1,45,46,47,48,49],61),
    ([0,1,46,47,48,49,50],62),
    ([0,1,47,48,49,50,51],63),
    ([0,1,48,49,50,51,52],64),
    ([0,1,49,50,51,52,53],65),
    ([0,1,50,51,52,53,54],66),
    ([0,1,51,52,53,54,55],67),
    ([0,1,52,53,54,55,56],68),
    ([0,1,53,54,55,56,57],69),
    ([0,1,54,55,56,57,58],70),
    ([0,1,55,56,57,58,59],70),
    ([0,1,56,57,58,59,60],70),
    ([0,1,57,58,59,60,61],70),
    ([0,1,58,59,60,61,62],70),
    ([0,1,59,60,61,62,63],70),
    ([0,1,60,61,62,63,64],70),
    ([0,2,3,5,7,8,9],377),
    ([0,2,9,11,13,15,17],25),
    ([0,2,11,13,15,17,19],27),
    ([0,2,13,15,17,19,21],29),
    ([0,2,15,17,19,21,23],31),
    ([0,2,17,19,21,23,25],33),
    ([0,2,19,21,23,25,27],35),
    ([0,2,21,23,25,27,29],37),
    ([0,2,23,25,27,29,31],39),
    ([0,2,25,27,29,31,33],41),
    ([0,2,27,29,31,33,35],43),
    ([0,2,29,31,33,35,37],45),
    ([0,2,31,33,35,37,39],47),
    ([0,2,33,35,37,39,41],49),
    ([0,2,35,37,39,41,43],51),
    ([0,2,37,39,41,43,45],53),
    ([0,2,39,41,43,45,47],55),
    ([0,2,41,43,45,47,49],57),
    ([0,2,43,45,47,49,51],59),
    ([0,2,45,47,49,51,53],61),
    ([0,2,47,49,51,53,55],63),
    ([0,2,49,51,53,55,57],65),
    ([0,2,51,53,55,57,59],67),
    ([0,2,53,55,57,59,61],69),
    ([0,2,55,57,59,61,63],70),
    ([0,3,7,10,13,16,17],24),
    ([0,3,8,11,14,17,19],25),
    ([0,4,7,11,15,18,19],25)]
  let extend := fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(13-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
  let roots : List (List ℕ × ℕ) :=
    [([0,1,2,3,4],377),([0,1,2,3,5],377),([0,1,3,4,5],377),([0,2,3,5,7,8,9],377)] ++
    ((List.range 70).flatMap fun x => (List.range 70).flatMap fun y =>
      if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 70 (max (y+2*13-10) (x+y+2*13-12))),
          ([0,x,y,x+y,x+2*y],min 70 (y+2*13-10))].filter
          fun r => 2*13-2 ≤ r.2 ∧ r.1.getLast!+(13-5) ≤ r.2)
      else [])

  change ∃ b, (((List.range 7).map a),b) ∈ P ∧ a (13-1) ≤ b
  have cover : ∀ r ∈ roots, ∀ p ∈ (if r.1.length=7 then [r] else (extend r).flatMap extend),
      ∃ q ∈ P, p.1=q.1 ∧ p.2 ≤ q.2 := prefix_table
  have five (b : ℕ) (hr : (((List.range 5).map a),b) ∈ roots) (hb : a (13-1) ≤ b) :
      ∃ c, (((List.range 7).map a),c) ∈ P ∧ a (13-1) ≤ c := by
    have hext := five_to_seven a 13 b (by omega) hs hb hgen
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
  have hyL := hs 2 (13-1) (by omega) (by omega)
  have fit := index_spacing a 13 hs 4 (13-1) (by omega) (by omega)
  by_cases hn12 : (a 1,a 2)=(1,2)
  · have hseed := Prod.mk.inj hn12
    rcases h4 with h4 | h4
    · apply five 377 ?_ hdiam
      dsimp only [roots]
      apply List.mem_append_left
      simp [List.range,List.range.loop,h0,hseed.1,hseed.2,h3,h4]
    · apply five 377 ?_ hdiam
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
    apply five 377 ?_ hdiam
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
    have hr : ([0,2,3,5,7,8,9],377) ∈ roots := by
      dsimp only [roots]
      exact List.mem_append_left _ (by simp)
    have hp : ([0,2,3,5,7,8,9],377) ∈
        (if ([0,2,3,5,7,8,9],377).1.length=7 then [([0,2,3,5,7,8,9],377)]
          else (extend ([0,2,3,5,7,8,9],377)).flatMap extend) := by simp
    obtain ⟨q,hq,heq,hbq⟩ := cover _ hr _ hp
    refine ⟨q.2,?_,hdiam.trans hbq⟩
    have hpair : (((List.range 7).map a),q.2)=q := Prod.ext (he.trans heq) rfl
    rwa [hpair]
  have hn12' : a 1 ≠ 1 ∨ a 2 ≠ 2 := by by_contra hn; push Not at hn; exact hn12 (Prod.ext hn.1 hn.2)
  have hn13' : a 1 ≠ 1 ∨ a 2 ≠ 3 := by by_contra hn; push Not at hn; exact hn13 (Prod.ext hn.1 hn.2)
  have hcap := hnonspecial hn12 hn13 hn23
  have generic (b z : ℕ) (hz : a 4=z) (hb : a (13-1) ≤ b)
      (hr : ([0,a 1,a 2,a 1+a 2,z],b) ∈
        [([0,a 1,a 2,a 1+a 2,2*a 1+a 2],min 70 (max (a 2+2*13-10) (a 1+a 2+2*13-12))),
         ([0,a 1,a 2,a 1+a 2,a 1+2*a 2],min 70 (a 2+2*13-10))]) :
      ∃ c, (((List.range 7).map a),c) ∈ P ∧ a (13-1) ≤ c := by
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
    change decide (2*13-2 ≤ b ∧ z+(13-5) ≤ b)=true
    apply decide_eq_true
    constructor <;> omega
  rcases h4 with h4 | h4
  · have hh := hshortB h4 hn12' hn13'
    have hc : a (13-1)-a 2 ≤ 2*13-10 ∨ a (13-1)-a 1-a 2 ≤ 2*13-12 := by
      rcases hh with hh | hh
      · exact False.elim (hn23 (Prod.ext hh.1 hh.2.1))
      · exact hh
    apply generic (min 70 (max (a 2+2*13-10) (a 1+a 2+2*13-12))) (2*a 1+a 2) h4
    · omega
    · simp
  · have hh := hshortA h4 hn12'
    apply generic (min 70 (a 2+2*13-10)) (a 1+2*a 2) h4
    · omega
    · simp
end H4Reconstruction13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proved :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 13).image a)).card := by
  intro a hl hall
  let r := fun i : ℕ => a (13-1)-a (13-1-i)
  obtain ⟨h0,hs,hgen,hcop,h3,h4,hshortA,hshortB,hdiam,hcap⟩ := hall a (Or.inl rfl)
  obtain ⟨hr0,hrs,hrgen,hrcop,hr3,hr4,hrA,hrB,hrdiam,hrcap⟩ := hall r (Or.inr rfl)
  have hrl : r (13-1)=a (13-1) := by simp [r,h0]
  have hp := H4Reconstruction13.prefix_of_residual a h0 hs hgen hcop h3 h4 hshortA hshortB hl hdiam hcap
  have hq := H4Reconstruction13.prefix_of_residual r hr0 hrs hrgen hrcop hr3 hr4 hrA hrB (by omega) hrdiam hrcap
  rw [hrl] at hq
  have hb : ∀ i, i<13 → a i ≤ a (13-1) := by
    intro i hi
    by_cases he : i=13-1
    · rw [he]
    · exact Nat.le_of_lt (hs i (13-1) (by omega) (by omega))
  exact H4Reconstruction13.indexed_bound a (a (13-1)) hs hb hl hp hq

end C2

theorem OMA.solution : OMA.R_arxiv_2608_04760_R1_H4_R1_H3_R1.H2 := C2.proved
