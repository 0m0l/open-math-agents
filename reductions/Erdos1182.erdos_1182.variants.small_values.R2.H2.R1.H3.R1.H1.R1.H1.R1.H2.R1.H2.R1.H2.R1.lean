import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Eliminate exterior six-cycles using the rigid nine-point attachment
pattern, then close six exterior branch vertices using twenty forests
and private-leaf certificates. Two remaining branches distinguish
minimum seven and at least eight exterior branching vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_cycle_masks :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_1 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_2 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_encodeS (p : Fin 9→Bool) : Fin 512 :=
    Fin.ofNat 512 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+
      (if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0))
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  (∀ (p : Fin 6→Bool)
    (hp : ∀ i j, c6_cyc i j=true → ¬(p i=true ∧ p j=true)), (univ.filter (fun i=>p i=true)).card≤3 ∧
      ((univ.filter (fun i=>p i=true)).card=3 →
        (∀ i, p i=c6_side i) ∨ (∀ i, p i=(!c6_side i)))) ∧
  (∀ (p : Fin 9→Bool) (j : Fin 9), c6_memS (c6_encodeS p) j=p j) ∧
  (∀ (i j : Fin 6), i≠j→((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j)).card≤3 ∨
      ∃ k : Fin 6,((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j))=c6_coreSet k) ∧
  (∀ (i : Fin 6), (c6_coreSet i).card=4) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_cycle_maps :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_3 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_4 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows0 : List (Fin 512×Nat) := [(408,12818391615216774),(424,11693591220001926),(432,10567692386901126)]
  let c6_certRows1 : List (Fin 512×Nat) := [(323,9472677590968489),(325,8347877195753641),(326,7221978362652841)]
  let c6_certRows2 : List (Fin 512×Nat) := [(216,12888760358411270),(232,11763959963196422),(240,10638061130095622)]
  let c6_certRows3 : List (Fin 512×Nat) := [(387,9437493217896489),(389,8312692822681641),(390,7186793989580841)]
  let c6_certRows4 : List (Fin 512×Nat) := [(344,12853575988288582),(360,11728775593073734),(368,10602876759972934)]
  let c6_certRows5 : List (Fin 512×Nat) := [(195,9507861960894569),(197,8383061565679721),(198,7257162732578921)]
  let c6_certRows6 : List (Fin 512×Nat) := [(15,11592361992861708),(23,10501646458107916),(27,9505590897319398),(29,8379690990477798),(30,7253791083635175),(31,12846902647204329),(39,10536830829148172),(43,9505590897319398),(45,8379690990477798),(46,7253791083635175),(47,11721002740362729),(51,9505625257057766),(53,8379725350216166),(54,7253825443373543),(55,10595102833520106),(57,8109213339464748),(58,7018497804710956),(59,9505590897319398),(60,7053682175751212),(61,8379690990477798),(62,7253791083635175),(75,9505588777163244),(77,8379688871369196),(78,7253788964527596),(79,11721002739312108),(83,9505623136901612),(85,8379723231107564),(86,7253823324265964),(87,10595102832470508),(89,8379688871369196),(90,7253788964527596),(91,9505588777163244),(92,7253788963480044),(93,8379688871369196),(94,7253788964527596),(95,12846902645106156),(99,9505657496639980),(101,8379757590845932),(102,7253857684004332),(103,10595102831422956),(105,8379688871369196),(106,7253788964527596),(107,9505588777163244),(108,7253788963480044),(109,8379688871369196),(110,7253788964527596),(111,11721002739312108),(113,8379723231107564),(114,7253823324265964),(115,9505623136901612),(116,7253823323218412),(117,8379723231107564),(118,7253823324265964),(119,10595102832470508),(121,8379688871369196),(122,7253788964527596),(123,9505588777163244),(124,7253788963480044),(125,8379688871369196),(126,7253788964527596),(139,9505590891026925),(141,8379690985232877),(142,7253791078391277),(143,11753985873683949),(147,9505625250765293),(149,8379725344971245),(150,7253825438129645),(151,10628085966842349),(153,8379690985232877),(154,7253791078391277),(155,9505590891026925),(156,7253791077343725),(157,8379690985232877),(158,7253791078391277),(159,12879885779477997),(163,9505659610503661),(165,8379759704709613),(166,7253859797868013),(167,10628085965794797),(169,8379690985232877),(170,7253791078391277),(171,9505590891026925),(172,7253791077343725),(173,8379690985232877),(174,7253791078391277),(175,11753985873683949),(177,8379725344971245),(178,7253825438129645),(179,9505625250765293),(180,7253825437082093),(181,8379725344971245),(182,7253825438129645),(183,10628085966842349),(185,8379690985232877),(186,7253791078391277),(187,9505590891026925),(188,7253791077343725),(189,8379690985232877),(190,7253791078391277),(267,9433021009795566),(269,8307121104001518),(270,7181221197159918),(271,11721000524785134),(275,9433055369533934),(277,8307155463739886),(278,7181255556898286),(279,10595100617943534),(281,8307121104001518),(282,7181221197159918),(283,9433021009795566),(284,7181221196112366),(285,8307121104001518),(286,7181221197159918),(287,12846900430579182),(291,9433089729272302),(293,8307189823478254),(294,7181289916636654),(295,10595100616895982),(297,8307121104001518),(298,7181221197159918),(299,9433021009795566),(300,7181221196112366),(301,8307121104001518),(302,7181221197159918),(303,11721000524785134),(305,8307155463739886),(306,7181255556898286),(307,9433055369533934),(308,7181255555850734),(309,8307155463739886),(310,7181255556898286),(311,10595100617943534),(313,8307121104001518),(314,7181221197159918),(315,9433021009795566),(316,7181221196112366),(317,8307121104001518),(318,7181221197159918)]
  (c6_certOK 0 c6_certRows0) ∧
  (c6_certOK 1 c6_certRows1) ∧
  (c6_certOK 2 c6_certRows2) ∧
  (c6_certOK 3 c6_certRows3) ∧
  (c6_certOK 4 c6_certRows4) ∧
  (c6_certOK 5 c6_certRows5) ∧
  (c6_certOK 6 c6_certRows6) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_cycle_twin_crown :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_5 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_6 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  let c6_twinMap (k : Fin 6) (i : Fin 11) : Fin 17 :=
    Fin.ofNat 17 ((![7044755784941999,10531136466207183,7044620562645391,10531203979887023,7044688076227023,10531274909729167] k : Nat)/32^i.val%32)
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  let c6_crownMap (i : Fin 11) : Fin 12 := Fin.ofNat 12 (7302406699041/16^i.val%16)
  (∀ (k : Fin 6), Function.Injective (c6_twinMap k)) ∧
  (∀ (k : Fin 6) (i j : Fin 11), c6_edgeTwin k (c6_twinMap k i) (c6_twinMap k j)=true → f5_mask i j=true) ∧
  (∀ (k : Fin 6) (i j : Fin 15), c6_edgeTwin k (Fin.castAdd 2 i) (Fin.castAdd 2 j)=c6_baseEdge i j) ∧
  (∀ (k i : Fin 6) (j : Fin 2), c6_edgeTwin k (Fin.castAdd 2 (Fin.castAdd 9 i)) (Fin.natAdd 15 j)=true ↔ i=k) ∧
  (∀ (k : Fin 6) (i : Fin 9) (j : Fin 2), c6_edgeTwin k (Fin.castAdd 2 (Fin.natAdd 6 i)) (Fin.natAdd 15 j)=true ↔ c6_coreS k i=false) ∧
  (Function.Injective c6_crownMap) ∧
  (∀ (i j : Fin 11), c6_edgeCrown (c6_crownMap i) (c6_crownMap j)=true→f5_mask i j=true) ∧
  (∀ (i j : Fin 6), c6_edgeCrown (Fin.castAdd 6 i) (Fin.castAdd 6 j)=c6_cyc i j) ∧
  (∀ (i j : Fin 6), c6_edgeCrown (Fin.castAdd 6 i) (Fin.natAdd 6 j)=true↔i=j) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_pair_order :
  ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z), ∃ l : List (Fin 21), l.Nodup ∧ l.toFinset=T ∧
        ∀ i j : Nat, (hi : i<l.length) → (hj : j<l.length) →
          C.Adj l[i] l[j] → i/2=j/2 := by
  have pair_order (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z) :
      ∃ l : List (Fin 21), l.Nodup ∧ l.toFinset=T ∧
        ∀ i j : Nat, (hi : i<l.length) → (hj : j<l.length) →
          C.Adj l[i] l[j] → i/2=j/2 := by
    classical
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases hE : ∃ x∈T, ∃ y∈T, C.Adj x y
      · obtain ⟨x,hx,y,hy,hxy⟩ := hE
        let U := (T.erase x).erase y
        have hus : U⊂T := by
          apply Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
        have hu : U⊆T := hus.subset
        obtain ⟨l,hn,hl,hord⟩ := ih U hus (fun a b c ha hb hc hab hac =>
          hm a b c (hu ha) (hu hb) (hu hc) hab hac)
        have hxn : x∉l := by
          intro h
          have h' : x∈U := hl ▸ List.mem_toFinset.mpr h
          simp [U] at h'
        have hyn : y∉l := by
          intro h
          have h' : y∈U := hl ▸ List.mem_toFinset.mpr h
          simp [U] at h'
        refine ⟨x::y::l, by simp [hxn,hyn,hxy.ne,hn], ?_,?_⟩
        · rw [List.toFinset_cons,List.toFinset_cons,hl]
          ext a
          simp only [mem_insert,U,mem_erase]
          by_cases hax : a=x <;> by_cases hay : a=y <;> simp_all
        · intro i j hi hj hAdj
          have hlen : (x::y::l).length=l.length+2 := by simp
          have hmember (i : Nat) (hi : i<l.length) : l[i]∈U := by
            rw [←hl]
            simp
          have hnotx (i : Nat) (hi : i<l.length) : l[i]≠x := by
            have hh := hmember i hi
            simp [U] at hh
            exact hh.2.1
          have hnoty (i : Nat) (hi : i<l.length) : l[i]≠y := by
            have hh := hmember i hi
            simp [U] at hh
            exact hh.1
          have splitNat (n : Nat) : n=0 ∨ n=1 ∨ ∃ k, n=k+2 := by
            by_cases h : n<2
            · omega
            · exact Or.inr (Or.inr ⟨n-2,by omega⟩)
          obtain rfl | rfl | ⟨i,rfl⟩ := splitNat i
          · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
            · rfl
            · decide
            · have hj' : j<l.length := by omega
              have hh : C.Adj x l[j] := by simpa using hAdj
              exact (hnoty j hj' (hm x y l[j] hx hy (hu (hmember j hj')) hxy hh).symm).elim
          · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
            · decide
            · rfl
            · have hj' : j<l.length := by omega
              have hh : C.Adj y l[j] := by simpa using hAdj
              exact (hnotx j hj' (hm y x l[j] hy hx (hu (hmember j hj')) hxy.symm hh).symm).elim
          · have hi' : i<l.length := by omega
            obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
            · have hh : C.Adj x l[i] := by simpa using hAdj.symm
              exact (hnoty i hi' (hm x y l[i] hx hy (hu (hmember i hi')) hxy hh).symm).elim
            · have hh : C.Adj y l[i] := by simpa using hAdj.symm
              exact (hnotx i hi' (hm y x l[i] hy hx (hu (hmember i hi')) hxy.symm hh).symm).elim
            · have hj' : j<l.length := by omega
              have hh : C.Adj l[i] l[j] := by simpa using hAdj
              have he := hord i j hi' hj' hh
              omega
      · refine ⟨T.toList,T.nodup_toList,by simp,?_⟩
        intro i j hi hj ha
        exact (hE ⟨_,Finset.mem_toList.mp (List.getElem_mem hi),_,Finset.mem_toList.mp (List.getElem_mem hj),ha⟩).elim
  exact pair_order

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_no_branch :
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
      (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c), b=c := by
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  have no_branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
      (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
    by_contra h
    exact hn ⟨b,hb,c,hc,h,hab,hac⟩
  exact no_branch

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_large_attachment_not_branch :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ graphGate C S a b)
      (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card), ¬ branch C ((univ : Finset (Fin 21)) \ S) x := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  have large_attachment_not_branch (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ graphGate C S a b)
      (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card) :
      ¬ branch C ((univ : Finset (Fin 21)) \ S) x := by
    classical
    rintro ⟨y,hy,z,hz,hyz,hxy,hxz⟩
    have hyn : y∉S := (mem_sdiff.mp hy).2
    have hzn : z∉S := (mem_sdiff.mp hz).2
    have hnyz : ¬C.Adj y z := (C.isIndepSet_neighborSet_of_triangleFree ht x) hxy hxz hyz
    let A := S.filter (C.Adj x)
    let B := S.filter (C.Adj y)
    let D := S.filter (C.Adj z)
    have hsub (v : Fin 21) (hv : C.Adj x v) : S.filter (C.Adj v)⊆S\A := by
      intro u hu
      obtain ⟨huS,hvu⟩:=mem_filter.mp hu
      apply mem_sdiff.mpr
      refine ⟨huS,?_⟩
      intro huA
      exact (C.isIndepSet_neighborSet_of_triangleFree ht u) (mem_filter.mp huA).2.symm hvu.symm hv.ne hv
    have hc : (S\A).card ≤4 := by
      rw [card_sdiff_of_subset (filter_subset _ _),hS]
      omega
    have hBD : (B∪D).card≤4 := (card_le_card (union_subset (hsub y hxy) (hsub z hxz))).trans hc
    have hB : B.card≤4 := (card_le_card (subset_union_left : B⊆B∪D)).trans hBD
    have hD : D.card≤4 := (card_le_card (subset_union_right : D⊆B∪D)).trans hBD
    have hsum := card_union_add_card_inter B D
    have hIle : (B∩D).card≤B.card := card_le_card inter_subset_left
    have hI : S.filter (fun u=>C.Adj y u ∧ C.Adj z u)=B∩D  := by
      ext u
      constructor
      · intro h
        obtain ⟨hs,h1,h2⟩:=mem_filter.mp h
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,h1⟩,mem_filter.mpr ⟨hs,h2⟩⟩
      · intro h
        obtain ⟨h1,h2⟩:=mem_inter.mp h
        exact mem_filter.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
    apply hgate y z hyn hzn hyz
    unfold graphGate gate
    rw [hI]
    change (B.card≤3 ∧ D.card≤3) ∨ (decide (C.Adj y z)=false ∧ _) 
    simp only [decide_eq_false_iff_not.mpr hnyz,true_and]
    change (B.card≤3 ∧ D.card≤3) ∨ ((B.card≤2 ∧ D.card≤4) ∨ (D.card≤2 ∧ B.card≤4) ∨
      (B.card=3 ∧ D.card=4 ∧ 1≤(B∩D).card) ∨ (B.card=4 ∧ D.card=3 ∧ 1≤(B∩D).card) ∨
      (B.card=4 ∧ D.card=4 ∧ (B∩D).card=4))
    omega
  exact large_attachment_not_branch

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_adj_attach_disjoint :
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := by
  have adj_attach_disjoint (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b) :
      Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (C.isIndepSet_neighborSet_of_triangleFree ht u)
      (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hab.ne hab
  exact adj_attach_disjoint

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_nonempty_attachment :
  ∀ (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21)))
      (a : Fin 21) (ha : a∉S), 1≤(S.filter (C.Adj a)).card := by
  have nonempty_attachment (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21)))
      (a : Fin 21) (ha : a∉S) : 1≤(S.filter (C.Adj a)).card := by
    by_contra h
    have he : (S.filter (C.Adj a)).card=0 := by omega
    have hnone (b : Fin 21) (hb : b∈S) : ¬C.Adj a b := by
      intro hab
      have hpos : 0<(S.filter (C.Adj a)).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hab⟩⟩
      omega
    have hind : C.IsIndepSet ((insert a S : Finset (Fin 21)) : Set (Fin 21)) := by
      intro b hb c hc hne had
      simp only [Finset.mem_coe,mem_insert] at hb hc
      rcases hb with rfl|hb <;> rcases hc with rfl|hc
      · exact hne rfl
      · exact hnone _ hc had
      · exact hnone _ hb had.symm
      · exact hi hb hc hne had
    have hbound := hα _ hind
    rw [card_insert_of_notMem ha,hS] at hbound
    omega
  exact nonempty_attachment

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_pair_attachment_union_five :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y), 5≤(S.filter (C.Adj x)∪S.filter (C.Adj y)).card := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  have large_attachment_not_branch : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ graphGate C S a b)
      (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card), ¬ branch C ((univ : Finset (Fin 21)) \ S) x := packed_large_attachment_not_branch
  have adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := packed_adj_attach_disjoint
  have nonempty_attachment : ∀ (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21)))
      (a : Fin 21) (ha : a∉S), 1≤(S.filter (C.Adj a)).card := packed_nonempty_attachment
  have pair_attachment_union_five (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y) :
      5≤(S.filter (C.Adj x)∪S.filter (C.Adj y)).card := by
    classical
    let A := S.filter (C.Adj x)
    let B := S.filter (C.Adj y)
    have ha : A.card≤4 := by
      by_contra hh
      exact large_attachment_not_branch C ht S hS hg x hx (by change 5≤A.card; omega) hbx
    have hb : B.card≤4 := by
      by_contra hh
      exact large_attachment_not_branch C ht S hS hg y hy (by change 5≤B.card; omega) hby
    have ha1 : 1≤A.card := nonempty_attachment C hα S hS hI x hx
    have hb1 : 1≤B.card := nonempty_attachment C hα S hS hI y hy
    have hIeq : S.filter (fun u=>C.Adj x u ∧ C.Adj y u)=A∩B  := by
      ext u
      constructor
      · intro h
        obtain ⟨hs,h1,h2⟩:=mem_filter.mp h
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,h1⟩,mem_filter.mpr ⟨hs,h2⟩⟩
      · intro h
        obtain ⟨h1,h2⟩:=mem_inter.mp h
        exact mem_filter.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
    have hsum:=card_union_add_card_inter A B
    have hunA:=card_le_card (subset_union_left : A⊆A∪B)
    have hunB:=card_le_card (subset_union_right : B⊆A∪B)
    change 5≤(A∪B).card
    by_contra hh
    apply hg x y hx hy hxy
    unfold graphGate gate
    rw [hIeq]
    change (A.card≤3 ∧ B.card≤3) ∨ (decide (C.Adj x y)=false ∧ _)
    by_cases hadj : C.Adj x y
    · have hds := adj_attach_disjoint C ht S x y hadj
      change Disjoint A B at hds
      rw [card_union_of_disjoint hds] at hh
      exact Or.inl ⟨by omega,by omega⟩
    · simp only [decide_eq_false_iff_not.mpr hadj,true_and]
      change (A.card≤3 ∧ B.card≤3) ∨ ((A.card≤2 ∧ B.card≤4) ∨ (B.card≤2 ∧ A.card≤4) ∨
        (A.card=3 ∧ B.card=4 ∧ 1≤(A∩B).card) ∨ (A.card=4 ∧ B.card=3 ∧ 1≤(A∩B).card) ∨
        (A.card=4 ∧ B.card=4 ∧ (A∩B).card=4))
      omega
  exact pair_attachment_union_five

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_no_branch_square :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x), False := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  have adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := packed_adj_attach_disjoint
  have pair_attachment_union_five : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y), 5≤(S.filter (C.Adj x)∪S.filter (C.Adj y)).card := packed_pair_attachment_union_five
  have no_branch_square (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x) : False := by
    classical
    let A := S.filter (C.Adj x)∪S.filter (C.Adj z)
    let B := S.filter (C.Adj y)∪S.filter (C.Adj w)
    have hA : 5≤A.card := pair_attachment_union_five C ht hα S hS hI hg x z hx hz hxz hbx hbz
    have hB : 5≤B.card := pair_attachment_union_five C ht hα S hS hI hg y w hy hw hyw hby hbw
    have hdis : Disjoint A B := by
      apply Finset.disjoint_union_left.mpr
      refine ⟨Finset.disjoint_union_right.mpr ⟨adj_attach_disjoint C ht S x y hxy,
        adj_attach_disjoint C ht S x w hwx.symm⟩,Finset.disjoint_union_right.mpr ⟨
        adj_attach_disjoint C ht S z y hyz.symm,adj_attach_disjoint C ht S z w hzw⟩⟩
    have hsub : A∪B⊆S := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (union_subset (filter_subset _ _) (filter_subset _ _))
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis,hS] at h
    omega
  exact no_branch_square

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_all_four :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21)
      (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j, c6_cyc i j=true → C.Adj (x i) (x j)), ∀ i, (S.filter (C.Adj (x i))).card=4 := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  have large_attachment_not_branch : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ graphGate C S a b)
      (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card), ¬ branch C ((univ : Finset (Fin 21)) \ S) x := packed_large_attachment_not_branch
  have adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := packed_adj_attach_disjoint
  have c6_all_four (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21)
      (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j, c6_cyc i j=true → C.Adj (x i) (x j)) :
      ∀ i, (S.filter (C.Adj (x i))).card=4 := by
    classical
    let A := fun i : Fin 6=>S.filter (C.Adj (x i))
    have hhi (i : Fin 6) : (A i).card≤4 := by
      by_contra hh
      exact large_attachment_not_branch C ht S hS hg (x i) (hx i).1 (by change 5≤(A i).card; omega) (hx i).2
    have hp (i j : Fin 6) (hne : i≠j) : 4≤(A i).card ∨ 4≤(A j).card := by
      by_contra hh
      apply hg (x i) (x j) (hx i).1 (hx j).1 (x.injective.ne hne)
      unfold graphGate gate
      exact Or.inl ⟨by change (A i).card≤3; omega,by change (A j).card≤3; omega⟩
    have hlo (i : Fin 6) : 3≤(A i).card := by
      by_contra hh
      let j := i+2
      have hij : i≠j := by fin_cases i <;> decide
      have hnj : ¬ C.Adj (x i) (x j) := by
        intro hij'
        let k := i+1
        have hki : c6_cyc k i=true := by fin_cases i <;> decide
        have hkj : c6_cyc k j=true := by fin_cases i <;> decide
        exact (C.isIndepSet_neighborSet_of_triangleFree ht (x k)) (hc k i hki) (hc k j hkj) (x.injective.ne hij) hij'
      apply hg (x i) (x j) (hx i).1 (hx j).1 (x.injective.ne hij)
      unfold graphGate gate
      exact Or.inr ⟨by simp [hnj],Or.inl ⟨by change (A i).card≤2; omega,hhi j⟩⟩
    intro i
    change (A i).card=4
    by_contra hne
    have hi : (A i).card=3 := by have h1:=hhi i;have h2:=hlo i;omega
    have hdis (j : Fin 6) (hij : i≠j) : Disjoint (A i) (A j) := by
      have hj : (A j).card=4 := by have hh:=hp i j hij;have hj:=hhi j;omega
      by_cases hadj : C.Adj (x i) (x j)
      · exact adj_attach_disjoint C ht S _ _ hadj
      · by_contra h
        have hd : 1≤(A i∩A j).card := by
          by_contra hh
          have hz : (A i∩A j).card=0 := by omega
          exact h (Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz))
        apply hg (x i) (x j) (hx i).1 (hx j).1 (x.injective.ne hij)
        unfold graphGate gate
        have he : S.filter (fun u=>C.Adj (x i) u ∧ C.Adj (x j) u)=A i∩A j := by ext u; simp only [A,mem_filter,mem_inter]; exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩,fun h=>⟨h.1.1,h.1.2,h.2.2⟩⟩
        rw [he]
        exact Or.inr ⟨by simp [hadj],Or.inr (Or.inr (Or.inl ⟨hi,hj,hd⟩))⟩
    let j := i+1
    let k := i+2
    have hij : i≠j := by fin_cases i <;> decide
    have hik : i≠k := by fin_cases i <;> decide
    have hjk : c6_cyc j k=true := by fin_cases i <;> decide
    have hj : (A j).card=4 := by have hh:=hp i j hij;have hh2:=hhi j;omega
    have hk : (A k).card=4 := by have hh:=hp i k hik;have hh2:=hhi k;omega
    have hds := Finset.disjoint_union_right.mpr ⟨hdis j hij,hdis k hik⟩
    have hds' : Disjoint (A j) (A k) := adj_attach_disjoint C ht S _ _ (hc j k hjk)
    have h := card_le_card (show A i∪(A j∪A k)⊆S from union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))
    rw [card_union_of_disjoint hds,card_union_of_disjoint hds',hi,hj,hk,hS] at h
    omega
  exact c6_all_four

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_independent_pattern :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  ∀ (p : Fin 6→Bool)
    (hp : ∀ i j, c6_cyc i j=true → ¬(p i=true ∧ p j=true)), (univ.filter (fun i=>p i=true)).card≤3 ∧
      ((univ.filter (fun i=>p i=true)).card=3 →
        (∀ i, p i=c6_side i) ∨ (∀ i, p i=(!c6_side i))) := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  have c6_independent_pattern (p : Fin 6→Bool)
    (hp : ∀ i j, c6_cyc i j=true → ¬(p i=true ∧ p j=true)) : (univ.filter (fun i=>p i=true)).card≤3 ∧
      ((univ.filter (fun i=>p i=true)).card=3 →
        (∀ i, p i=c6_side i) ∨ (∀ i, p i=(!c6_side i))) := closed_cycle_masks.1 p hp
  exact c6_independent_pattern

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_attachment_distinct :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i, x i∉S)
      (h4 : ∀ i, (S.filter (C.Adj (x i))).card=4), ∀ i j, i≠j → S.filter (C.Adj (x i))≠S.filter (C.Adj (x j)) := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  have adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := packed_adj_attach_disjoint
  have c6_attachment_distinct (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i, x i∉S)
      (h4 : ∀ i, (S.filter (C.Adj (x i))).card=4) :
      ∀ i j, i≠j → S.filter (C.Adj (x i))≠S.filter (C.Adj (x j)) := by
    classical
    intro i j hij he
    by_cases hadj : C.Adj (x i) (x j)
    · have h := adj_attach_disjoint C ht S _ _ hadj
      obtain ⟨s,hs⟩:=card_pos.mp (show 0<(S.filter (C.Adj (x i))).card by rw [h4 i]; decide)
      exact Finset.disjoint_left.mp h hs (he ▸ hs)
    · apply hg (x i) (x j) (hx i) (hx j) (x.injective.ne hij)
      unfold graphGate gate
      have hI : S.filter (fun u=>C.Adj (x i) u ∧ C.Adj (x j) u)=
          S.filter (C.Adj (x i)) ∩ S.filter (C.Adj (x j)) := by ext u; simp only [mem_filter,mem_inter]; exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩,fun h=>⟨h.1.1,h.1.2,h.2.2⟩⟩
      rw [hI,←he,inter_self,h4 i]
      exact Or.inr ⟨by simp [hadj],Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))⟩
  exact c6_attachment_distinct

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_rigid_counts :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S)
      (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j → A i≠A j)
      (hdis : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=true)
      let O := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=false)
      let R := S\(E∪O)
      E.card=3 ∧ O.card=3 ∧ Disjoint E O ∧ R.card=3 ∧
        (∀ s∈R,(c6_tag A s).card=2) := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  have c6_independent_pattern : ∀ (p : Fin 6→Bool)
    (hp : ∀ i j, c6_cyc i j=true → ¬(p i=true ∧ p j=true)), (univ.filter (fun i=>p i=true)).card≤3 ∧
      ((univ.filter (fun i=>p i=true)).card=3 →
        (∀ i, p i=c6_side i) ∨ (∀ i, p i=(!c6_side i))) := packed_c6_independent_pattern
  have c6_rigid_counts (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S)
      (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j → A i≠A j)
      (hdis : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)) :
      let E := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=true)
      let O := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=false)
      let R := S\(E∪O)
      E.card=3 ∧ O.card=3 ∧ Disjoint E O ∧ R.card=3 ∧
        (∀ s∈R,(c6_tag A s).card=2) := by
    classical
    dsimp
    let E := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=true)
    let O := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=false)
    let V := E∪O
    let R := S\V
    have hE (i : Fin 6) (hi : c6_side i=true) : E⊆A i := by
      intro s hs
      exact ((mem_filter.mp hs).2 i).mpr hi
    have hO (i : Fin 6) (hi : c6_side i=false) : O⊆A i := by
      intro s hs
      exact ((mem_filter.mp hs).2 i).mpr hi
    have e0 := hE 0 (by decide)
    have e2 := hE 2 (by decide)
    have o1 := hO 1 (by decide)
    have o3 := hO 3 (by decide)
    have e3 : E.card≤3 := by
      by_contra h
      have h0 := card_le_card e0
      have h2 := card_le_card e2
      rw [h4] at h0 h2
      have he0 : E=A 0 := eq_of_subset_of_card_le e0 (by rw [h4];omega)
      have he2 : E=A 2 := eq_of_subset_of_card_le e2 (by rw [h4];omega)
      exact hneq 0 2 (by decide) (he0.symm.trans he2)
    have o3' : O.card≤3 := by
      by_contra h
      have h1 := card_le_card o1
      have h3 := card_le_card o3
      rw [h4] at h1 h3
      have ho1 : O=A 1 := eq_of_subset_of_card_le o1 (by rw [h4];omega)
      have ho3 : O=A 3 := eq_of_subset_of_card_le o3 (by rw [h4];omega)
      exact hneq 1 3 (by decide) (ho1.symm.trans ho3)
    have heo : Disjoint E O := (hdis 0 1 (by decide)).mono e0 o1
    have hv : V⊆S := union_subset (filter_subset _ _) (filter_subset _ _)
    have hvcard : V.card=E.card+O.card := card_union_of_disjoint heo
    have hsum : ∑ s∈S,(c6_tag A s).card=24 := by
      calc
        _ = ∑ i : Fin 6, ∑ s∈S, if s∈A i then 1 else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro s hs
          rw [←sum_filter]
          simp [c6_tag]
        _ = ∑ i : Fin 6, (A i).card := by
          apply sum_congr rfl
          intro i _
          rw [←sum_filter]
          have he : S.filter (fun s=>s∈A i)=A i := by ext s;simp;exact fun hm=>hsub i hm
          simp [he]
        _ = 24 := by simp [h4]
    have hpattern (s : Fin 21) : (c6_tag A s).card≤3 ∧
        ((c6_tag A s).card=3 → (∀ i,s∈A i ↔ c6_side i=true) ∨ (∀ i,s∈A i ↔ c6_side i=false)) := by
      have hh := c6_independent_pattern (fun i=>decide (s∈A i)) (by
        intro i j hij h
        exact Finset.disjoint_left.mp (hdis i j hij) (of_decide_eq_true h.1) (of_decide_eq_true h.2))
      simp only [decide_eq_true_eq] at hh
      refine ⟨hh.1,fun hc=>?_⟩
      rcases hh.2 hc with h|h
      · exact Or.inl (fun i=>by rw [←h i,decide_eq_true_eq])
      · exact Or.inr (fun i=>by have hh:=h i; cases he : c6_side i <;> simp [he] at hh ⊢ <;> assumption)
    have hupper (s : Fin 21) (hs : s∈S) : (c6_tag A s).card≤2+(if s∈V then 1 else 0) := by
      by_cases h : s∈V
      · simpa [h] using (hpattern s).1
      · simp only [h,if_false,add_zero]
        by_contra hh
        have he : (c6_tag A s).card=3 := by have hp:=(hpattern s).1;omega
        rcases (hpattern s).2 he with p|p
        · exact h (mem_union_left _ (mem_filter.mpr ⟨hs,p⟩))
        · exact h (mem_union_right _ (mem_filter.mpr ⟨hs,p⟩))
    have hbound : ∑ s∈S,(2+(if s∈V then 1 else 0))=18+V.card := by
      rw [sum_add_distrib,←sum_filter]
      have hF : S.filter (fun s=>s∈V)=V := by ext s;simp;exact fun hs=>hv hs
      simp [hF,hS]
    have h := sum_le_sum hupper
    rw [hsum,hbound,hvcard] at h
    have he3 : E.card=3 := by omega
    have ho3 : O.card=3 := by omega
    have hv6 : V.card=6 := by omega
    have hR : R.card=3 := by rw [card_sdiff_of_subset hv,hS,hv6]
    refine ⟨he3,ho3,heo,hR,?_⟩
    intro s hs
    obtain ⟨hsS,hsV⟩:=mem_sdiff.mp hs
    have hh:=hupper s hsS
    change s∉V at hsV
    simp only [if_neg hsV,add_zero] at hh
    by_contra hne
    have hlt : (c6_tag A s).card < 2+(if s∈V then 1 else 0) := by simp [hsV];omega
    have hsumlt := sum_lt_sum hupper ⟨s,hsS,hlt⟩
    rw [hsum,hbound,hv6] at hsumlt
    omega
  exact c6_rigid_counts

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_same_side_private_impossible :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∀ s∈R,∀ i j : Fin 6,s∈A i→s∈A j→i≠j→c6_side i≠c6_side j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  have c6_rigid_counts : ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S)
      (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j → A i≠A j)
      (hdis : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=true)
      let O := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=false)
      let R := S\(E∪O)
      E.card=3 ∧ O.card=3 ∧ Disjoint E O ∧ R.card=3 ∧
        (∀ s∈R,(c6_tag A s).card=2) := packed_c6_rigid_counts
  have c6_same_side_private_impossible (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)) :
      let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∀ s∈R,∀ i j : Fin 6,s∈A i→s∈A j→i≠j→c6_side i≠c6_side j := by
    classical
    dsimp
    let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
    let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
    let R := S\(E∪O)
    obtain ⟨he,ho,heo,hr,hcount⟩:=c6_rigid_counts A S hS hsub h4 hneq hd
    intro s hs i j hi hj hij hside
    have hsE : s∉E := fun h=>(mem_sdiff.mp hs).2 (mem_union_left _ h)
    have hsO : s∉O := fun h=>(mem_sdiff.mp hs).2 (mem_union_right _ h)
    have h (D : Finset (Fin 21)) (hD : D.card=3) (hsD : s∉D) (hDi : D⊆A i) (hDj : D⊆A j) : False := by
      have hsi : insert s D⊆A i := insert_subset hi hDi
      have hsj : insert s D⊆A j := insert_subset hj hDj
      have hc : (insert s D).card=4 := by rw [card_insert_of_notMem hsD,hD]
      have hei : insert s D=A i := eq_of_subset_of_card_le hsi (by rw [hc,h4])
      have hej : insert s D=A j := eq_of_subset_of_card_le hsj (by rw [hc,h4])
      exact hneq i j hij (hei.symm.trans hej)
    cases hsi : c6_side i
    · have hsj : c6_side j=false := hside.symm.trans hsi
      exact h O ho hsO (fun _ hs=>((mem_filter.mp hs).2 i).mpr hsi)
        (fun _ hs=>((mem_filter.mp hs).2 j).mpr hsj)
    · have hsj : c6_side j=true := hside.symm.trans hsi
      exact h E he hsE (fun _ hs=>((mem_filter.mp hs).2 i).mpr hsi)
        (fun _ hs=>((mem_filter.mp hs).2 j).mpr hsj)
  exact c6_same_side_private_impossible

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_residual_antipodal :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∀ s∈R,∃ i : Fin 6, c6_tag A s={i,c6_opp i} := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  have c6_rigid_counts : ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S)
      (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j → A i≠A j)
      (hdis : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=true)
      let O := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=false)
      let R := S\(E∪O)
      E.card=3 ∧ O.card=3 ∧ Disjoint E O ∧ R.card=3 ∧
        (∀ s∈R,(c6_tag A s).card=2) := packed_c6_rigid_counts
  have c6_same_side_private_impossible : ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∀ s∈R,∀ i j : Fin 6,s∈A i→s∈A j→i≠j→c6_side i≠c6_side j := packed_c6_same_side_private_impossible
  have c6_residual_antipodal (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)) :
      let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∀ s∈R,∃ i : Fin 6, c6_tag A s={i,c6_opp i} := by
    classical
    dsimp
    obtain ⟨he,ho,heo,hr,hcount⟩:=c6_rigid_counts A S hS hsub h4 hneq hd
    intro s hs
    obtain ⟨i,j,hij,heq⟩:=card_eq_two.mp (hcount s hs)
    have hi : s∈A i := by
      have h : i∈c6_tag A s := by rw [heq];simp
      exact (mem_filter.mp h).2
    have hj : s∈A j := by
      have h : j∈c6_tag A s := by rw [heq];simp
      exact (mem_filter.mp h).2
    have hn:=c6_same_side_private_impossible A S hS hsub h4 hneq hd s hs i j hi hj hij
    have hnot : c6_cyc i j=false := by
      by_contra h
      exact Finset.disjoint_left.mp (hd i j (by cases e:c6_cyc i j <;> simp_all)) hi hj
    have hf : ∀ i j : Fin 6,c6_side i≠c6_side j→c6_cyc i j=false→j=c6_opp i := by decide
    exact ⟨i,by rw [←hf i j hn hnot];exact heq⟩
  exact c6_residual_antipodal

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_private_unique :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∃ z : Fin 3 ↪ Fin 21, (∀ i,z i∈R) ∧
        (∀ i : Fin 3,c6_tag A (z i)={Fin.ofNat 6 i.val,c6_opp (Fin.ofNat 6 i.val)}) := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  have c6_rigid_counts : ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S)
      (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j → A i≠A j)
      (hdis : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=true)
      let O := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=false)
      let R := S\(E∪O)
      E.card=3 ∧ O.card=3 ∧ Disjoint E O ∧ R.card=3 ∧
        (∀ s∈R,(c6_tag A s).card=2) := packed_c6_rigid_counts
  have c6_residual_antipodal : ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∀ s∈R,∃ i : Fin 6, c6_tag A s={i,c6_opp i} := packed_c6_residual_antipodal
  have c6_private_unique (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)) :
      let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∃ z : Fin 3 ↪ Fin 21, (∀ i,z i∈R) ∧
        (∀ i : Fin 3,c6_tag A (z i)={Fin.ofNat 6 i.val,c6_opp (Fin.ofNat 6 i.val)}) := by
    classical
    dsimp
    let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
    let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
    let R := S\(E∪O)
    obtain ⟨hE,hO,hdis,hR,hcount⟩:=c6_rigid_counts A S hS hsub h4 hneq hd
    have hex (i : Fin 3) : ∃ s∈R,c6_tag A s={Fin.ofNat 6 i.val,c6_opp (Fin.ofNat 6 i.val)} := by
      let j : Fin 6 := Fin.ofNat 6 i.val
      let D := if c6_side j then E else O
      have hD : D.card=3 := by dsimp [D]; split <;> assumption
      have hDA : D⊆A j := by
        intro s hs
        dsimp [D] at hs
        split at hs
        next h => exact ((mem_filter.mp hs).2 j).mpr (by simpa using h)
        next h => exact ((mem_filter.mp hs).2 j).mpr (by simpa using h)
      have ha : (A j\D).card=1 := by rw [card_sdiff_of_subset hDA,h4,hD]
      obtain ⟨s,hs⟩:=card_pos.mp (by rw [ha];decide)
      have hsa := (mem_sdiff.mp hs).1
      have hsd := (mem_sdiff.mp hs).2
      have hsr : s∈R := by
        apply mem_sdiff.mpr
        refine ⟨hsub j hsa,?_⟩
        intro hu
        rcases mem_union.mp hu with h|h
        · have he := (mem_filter.mp h).2 j
          have hh := he.mp hsa
          exact hsd (by simp [D,hh];exact h)
        · have he := (mem_filter.mp h).2 j
          have hh := he.mp hsa
          exact hsd (by simp [D,hh];exact h)
      obtain ⟨t,ht⟩:=c6_residual_antipodal A S hS hsub h4 hneq hd s hsr
      have hj : j∈c6_tag A s := mem_filter.mpr ⟨mem_univ _,hsa⟩
      rw [ht] at hj
      have hsame : ∀ a b : Fin 6,a∈({b,c6_opp b}:Finset (Fin 6)) → ({a,c6_opp a}:Finset (Fin 6))={b,c6_opp b} := by decide
      exact ⟨s,hsr,ht.trans (hsame j t hj).symm⟩
    choose z hzR hzTag using hex
    refine ⟨⟨z,?_⟩,hzR,hzTag⟩
    intro i j h
    have he : ({Fin.ofNat 6 i.val,c6_opp (Fin.ofNat 6 i.val)}:Finset (Fin 6))={Fin.ofNat 6 j.val,c6_opp (Fin.ofNat 6 j.val)} := by rw [←hzTag i,←hzTag j,h]
    have hh : ∀ i j : Fin 3,({Fin.ofNat 6 i.val,c6_opp (Fin.ofNat 6 i.val)}:Finset (Fin 6))={Fin.ofNat 6 j.val,c6_opp (Fin.ofNat 6 j.val)} → i=j := by decide
    exact hh i j he
  exact c6_private_unique

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_join_left :
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin a), c6_joinEmb x y hd (Fin.castAdd b i)=x i := by
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  have c6_join_left {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin a) : c6_joinEmb x y hd (Fin.castAdd b i)=x i := by
    change Fin.addCases (motive:=fun _=>Fin 21) x y _ = _
    first | exact Fin.addCases_left _ | exact Fin.addCases_right _
  exact @c6_join_left

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_join_right :
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin b), c6_joinEmb x y hd (Fin.natAdd a i)=y i := by
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  have c6_join_right {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin b) : c6_joinEmb x y hd (Fin.natAdd a i)=y i := by
    change Fin.addCases (motive:=fun _=>Fin 21) x y _ = _
    first | exact Fin.addCases_left _ | exact Fin.addCases_right _
  exact @c6_join_right

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_core_exact :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)), ∀ i j,c6_cyc i j=true ↔ C.Adj (x i) (x j) := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  have no_branch_square : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x), False := packed_no_branch_square
  have c6_core_exact (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)) :
      ∀ i j,c6_cyc i j=true ↔ C.Adj (x i) (x j) := by
    intro i j
    refine ⟨hc i j,?_⟩
    intro hadj
    by_contra hnot
    have hij : i≠j := fun h=>hadj.ne (congrArg x h)
    have hh : ∀ i j : Fin 6,i≠j→c6_cyc i j≠true→
        (∃ k,c6_cyc k i=true ∧ c6_cyc k j=true) ∨
        (∃ k l, i≠l ∧ k≠j ∧ c6_cyc i k=true ∧ c6_cyc k l=true ∧ c6_cyc l j=true) := by decide
    rcases hh i j hij hnot with ⟨k,hi,hj⟩|⟨k,l,hil,hkj,hik,hkl,hlj⟩
    · exact (C.isIndepSet_neighborSet_of_triangleFree ht (x k)) (hc k i hi) (hc k j hj) (x.injective.ne hij) hadj
    · exact no_branch_square C ht hα S hS hI hg (x i) (x k) (x l) (x j)
        (hx i).1 (hx k).1 (hx l).1 (hx j).1 (x.injective.ne hil) (x.injective.ne hkj)
        (hx i).2 (hx k).2 (hx l).2 (hx j).2 (hc i k hik) (hc k l hkl) (hc l j hlj) hadj.symm
  exact c6_core_exact

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_actual_base :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)), ∃ g : Fin 15 ↪ Fin 21, (∀ i : Fin 6,g (Fin.castAdd 9 i)=x i) ∧
        (∀ i : Fin 9,g (Fin.natAdd 6 i)∈S) ∧
        ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j) := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_opp (i : Fin 6) : Fin 6 := i+3
  let c6_tag (A : Fin 6 → Finset (Fin 21)) (s : Fin 21) : Finset (Fin 6) :=
    univ.filter (fun i=>s∈A i)
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  have adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := packed_adj_attach_disjoint
  have c6_all_four : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21)
      (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j, c6_cyc i j=true → C.Adj (x i) (x j)), ∀ i, (S.filter (C.Adj (x i))).card=4 := packed_c6_all_four
  have c6_attachment_distinct : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i, x i∉S)
      (h4 : ∀ i, (S.filter (C.Adj (x i))).card=4), ∀ i j, i≠j → S.filter (C.Adj (x i))≠S.filter (C.Adj (x j)) := packed_c6_attachment_distinct
  have c6_rigid_counts : ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S)
      (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j → A i≠A j)
      (hdis : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=true)
      let O := S.filter (fun s=>∀ i, s∈A i ↔ c6_side i=false)
      let R := S\(E∪O)
      E.card=3 ∧ O.card=3 ∧ Disjoint E O ∧ R.card=3 ∧
        (∀ s∈R,(c6_tag A s).card=2) := packed_c6_rigid_counts
  have c6_private_unique : ∀ (A : Fin 6→Finset (Fin 21)) (S : Finset (Fin 21))
      (hS : S.card=9) (hsub : ∀ i,A i⊆S) (h4 : ∀ i,(A i).card=4)
      (hneq : ∀ i j,i≠j→A i≠A j)
      (hd : ∀ i j,c6_cyc i j=true→Disjoint (A i) (A j)), let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
      let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
      let R := S\(E∪O)
      ∃ z : Fin 3 ↪ Fin 21, (∀ i,z i∈R) ∧
        (∀ i : Fin 3,c6_tag A (z i)={Fin.ofNat 6 i.val,c6_opp (Fin.ofNat 6 i.val)}) := packed_c6_private_unique
  have c6_join_left : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin a), c6_joinEmb x y hd (Fin.castAdd b i)=x i := packed_c6_join_left
  have c6_join_right : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin b), c6_joinEmb x y hd (Fin.natAdd a i)=y i := packed_c6_join_right
  have c6_core_exact : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)), ∀ i j,c6_cyc i j=true ↔ C.Adj (x i) (x j) := packed_c6_core_exact
  have c6_actual_base (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)) :
      ∃ g : Fin 15 ↪ Fin 21, (∀ i : Fin 6,g (Fin.castAdd 9 i)=x i) ∧
        (∀ i : Fin 9,g (Fin.natAdd 6 i)∈S) ∧
        ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j) := by
    classical
    let A := fun i : Fin 6=>S.filter (C.Adj (x i))
    let E := S.filter (fun s=>∀ i,s∈A i↔c6_side i=true)
    let O := S.filter (fun s=>∀ i,s∈A i↔c6_side i=false)
    let R := S\(E∪O)
    have h4 : ∀ i,(A i).card=4 := c6_all_four C ht S hS hg x hx hc
    have hneq : ∀ i j,i≠j→A i≠A j := c6_attachment_distinct C ht S hg x (fun i=>(hx i).1) h4
    have hd (i j : Fin 6) (h : c6_cyc i j=true) : Disjoint (A i) (A j) := adj_attach_disjoint C ht S _ _ (hc i j h)
    have hsub (i : Fin 6) : A i⊆S := filter_subset _ _
    obtain ⟨hE,hO,hdis,hR,hcount⟩:=c6_rigid_counts A S hS hsub h4 hneq hd
    obtain ⟨z,hz,htag⟩:=c6_private_unique A S hS hsub h4 hneq hd
    let pe : Fin 3 ≃ E := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe];exact hE.symm)
    let po : Fin 3 ≃ O := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe];exact hO.symm)
    let e : Fin 3 ↪ Fin 21 := pe.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let o : Fin 3 ↪ Fin 21 := po.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have he (i : Fin 3) : e i∈E := (pe i).property
    have ho (i : Fin 3) : o i∈O := (po i).property
    have heS (i : Fin 3) : e i∈S := (mem_filter.mp (he i)).1
    have hoS (i : Fin 3) : o i∈S := (mem_filter.mp (ho i)).1
    have hzS (i : Fin 3) : z i∈S := (mem_sdiff.mp (hz i)).1
    have hEo (i j : Fin 3) : e i≠o j := fun h=>Finset.disjoint_left.mp hdis (he i) (h.symm ▸ ho j)
    have hEz (i j : Fin 3) : e i≠z j := fun h=>(mem_sdiff.mp (hz j)).2 (mem_union_left _ (h ▸ he i))
    have hOz (i j : Fin 3) : o i≠z j := fun h=>(mem_sdiff.mp (hz j)).2 (mem_union_right _ (h ▸ ho i))
    let eo := c6_joinEmb e o hEo
    have heoz (i : Fin 6) (j : Fin 3) : eo i≠z j := by
      refine Fin.addCases (motive:=fun i=>eo i≠z j) ?_ ?_ i
      · intro a
        change c6_joinEmb e o hEo _≠_
        rw [c6_join_left e o hEo];exact hEz a j
      · intro a
        change c6_joinEmb e o hEo _≠_
        rw [c6_join_right e o hEo];exact hOz a j
    let y := c6_joinEmb eo z heoz
    have hY (i : Fin 9) : y i∈S := by
      refine Fin.addCases (motive:=fun i=>y i∈S) ?_ ?_ i
      · intro a
        change c6_joinEmb eo z heoz _∈S
        rw [c6_join_left eo z heoz]
        refine Fin.addCases (motive:=fun a=>eo a∈S) ?_ ?_ a
        · intro t;change c6_joinEmb e o hEo _∈S;rw [c6_join_left e o hEo];exact heS t
        · intro t;change c6_joinEmb e o hEo _∈S;rw [c6_join_right e o hEo];exact hoS t
      · intro a;change c6_joinEmb eo z heoz _∈S;rw [c6_join_right eo z heoz];exact hzS a
    have hxy (i : Fin 6) (j : Fin 9) : x i≠y j := fun h=>(hx i).1 (h.symm ▸ hY j)
    let g := c6_joinEmb x y hxy
    refine ⟨g,c6_join_left x y hxy,?_ ,?_⟩
    · intro i;change c6_joinEmb x y hxy _∈S;rw [c6_join_right x y hxy];exact hY i
    have hce := c6_core_exact C ht hα S hS hI hg x hx hc
    have hEadj (i : Fin 6) (j : Fin 3) : C.Adj (x i) (e j) ↔ c6_side i=true := by
      have hh := (mem_filter.mp (he j)).2 i
      simpa [A,heS j] using hh
    have hOadj (i : Fin 6) (j : Fin 3) : C.Adj (x i) (o j) ↔ c6_side i=false := by
      have hh := (mem_filter.mp (ho j)).2 i
      simpa [A,hoS j] using hh
    have hZadj (i : Fin 6) (j : Fin 3) : C.Adj (x i) (z j) ↔ i.val%3=j.val := by
      have hh : i∈c6_tag A (z j) ↔ i=Fin.ofNat 6 j.val ∨ i=c6_opp (Fin.ofNat 6 j.val) := by rw [htag];simp
      have hf : ∀ i : Fin 6,∀ j : Fin 3,(i=Fin.ofNat 6 j.val ∨ i=c6_opp (Fin.ofNat 6 j.val)) ↔ i.val%3=j.val := by decide
      rw [hf] at hh
      simpa [c6_tag,A,hzS j] using hh
    have hleft (a : Fin 6) (j : Fin 15) : c6_baseEdge (Fin.castAdd 9 a) j=true ↔ C.Adj (g (Fin.castAdd 9 a)) (g j) := by
      refine Fin.addCases (motive:=fun j=>c6_baseEdge (Fin.castAdd 9 a) j=true ↔ C.Adj (g (Fin.castAdd 9 a)) (g j)) ?_ ?_ j
      · intro b
        rw [show g (Fin.castAdd 9 a)=x a from c6_join_left x y hxy _,show g (Fin.castAdd 9 b)=x b from c6_join_left x y hxy _]
        have hf : ∀ a b : Fin 6,c6_baseEdge (Fin.castAdd 9 a) (Fin.castAdd 9 b)=c6_cyc a b := by decide
        rw [hf];exact hce a b
      · intro b
        rw [show g (Fin.castAdd 9 a)=x a from c6_join_left x y hxy _,show g (Fin.natAdd 6 b)=y b from c6_join_right x y hxy _]
        refine Fin.addCases (motive:=fun b=>c6_baseEdge (Fin.castAdd 9 a) (Fin.natAdd 6 b)=true ↔ C.Adj (x a) (y b)) ?_ ?_ b
        · intro t
          change _ ↔ C.Adj (x a) (c6_joinEmb eo z heoz (Fin.castAdd 3 t))
          rw [c6_join_left eo z heoz]
          refine Fin.addCases (motive:=fun t=>c6_baseEdge (Fin.castAdd 9 a) (Fin.natAdd 6 (Fin.castAdd 3 t))=true ↔ C.Adj (x a) (eo t)) ?_ ?_ t
          · intro q;change _ ↔ C.Adj (x a) (c6_joinEmb e o hEo (Fin.castAdd 3 q));rw [c6_join_left e o hEo,hEadj]
            have hf : ∀ a : Fin 6,∀ q : Fin 3,c6_baseEdge (Fin.castAdd 9 a) (Fin.natAdd 6 (Fin.castAdd 3 (Fin.castAdd 3 q)))=c6_side a := by decide
            rw [hf]
          · intro q;change _ ↔ C.Adj (x a) (c6_joinEmb e o hEo (Fin.natAdd 3 q));rw [c6_join_right e o hEo,hOadj]
            have hf : ∀ a : Fin 6,∀ q : Fin 3,c6_baseEdge (Fin.castAdd 9 a) (Fin.natAdd 6 (Fin.castAdd 3 (Fin.natAdd 3 q)))= !c6_side a := by decide
            rw [hf];cases c6_side a <;> decide
        · intro t;change _ ↔ C.Adj (x a) (c6_joinEmb eo z heoz (Fin.natAdd 6 t));rw [c6_join_right eo z heoz,hZadj]
          have hf : ∀ a : Fin 6,∀ q : Fin 3,c6_baseEdge (Fin.castAdd 9 a) (Fin.natAdd 6 (Fin.natAdd 6 q))=true ↔ a.val%3=q.val := by decide
          exact hf a t
    intro i j
    refine Fin.addCases (motive:=fun i=>c6_baseEdge i j=true ↔ C.Adj (g i) (g j)) ?_ ?_ i
    · exact fun a=>hleft a j
    · intro a
      refine Fin.addCases (motive:=fun j=>c6_baseEdge (Fin.natAdd 6 a) j=true ↔ C.Adj (g (Fin.natAdd 6 a)) (g j)) ?_ ?_ j
      · intro b
        have hs : ∀ i j : Fin 15,c6_baseEdge i j=c6_baseEdge j i := by decide
        rw [hs,adj_comm];exact hleft b (Fin.natAdd 6 a)
      · intro b
        rw [show g (Fin.natAdd 6 a)=y a from c6_join_right x y hxy _,show g (Fin.natAdd 6 b)=y b from c6_join_right x y hxy _]
        have hf : ∀ a b : Fin 9,c6_baseEdge (Fin.natAdd 6 a) (Fin.natAdd 6 b)=false := by decide
        rw [hf]
        simp only [Bool.false_eq_true]
        exact ⟨False.elim,fun h=>hI (hY a) (hY b) h.ne h⟩
  exact c6_actual_base

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_cert_complete :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  ∀ (k : Fin 7) (m : Fin 512) (h : c6_gate k m=true) (rows : List (Fin 512×Nat))
      (ok : c6_certOK k rows), ∃ n, c6_goodOne k m n := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  have c6_cert_complete (k : Fin 7) (m : Fin 512) (h : c6_gate k m=true) (rows : List (Fin 512×Nat))
      (ok : c6_certOK k rows) : ∃ n, c6_goodOne k m n := by
    obtain ⟨he,ha⟩:=ok
    have hm : m∈(List.finRange 512).filter (c6_gate k) := List.mem_filter.mpr ⟨List.mem_finRange m,h⟩
    rw [←he] at hm
    obtain ⟨r,hr,her⟩:=List.mem_map.mp hm
    exact ⟨r.2,by simpa only [her] using (of_decide_eq_true (List.all_eq_true.mp ha r hr) : c6_goodOne k r.1 r.2)⟩
  exact c6_cert_complete

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_check0 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows0 : List (Fin 512×Nat) := [(408,12818391615216774),(424,11693591220001926),(432,10567692386901126)]
  c6_certOK 0 c6_certRows0 := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows0 : List (Fin 512×Nat) := [(408,12818391615216774),(424,11693591220001926),(432,10567692386901126)]
  have c6_check0 : c6_certOK 0 c6_certRows0 := closed_cycle_maps.1
  exact c6_check0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_check1 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows1 : List (Fin 512×Nat) := [(323,9472677590968489),(325,8347877195753641),(326,7221978362652841)]
  c6_certOK 1 c6_certRows1 := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows1 : List (Fin 512×Nat) := [(323,9472677590968489),(325,8347877195753641),(326,7221978362652841)]
  have c6_check1 : c6_certOK 1 c6_certRows1 := closed_cycle_maps.2.1
  exact c6_check1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_check2 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows2 : List (Fin 512×Nat) := [(216,12888760358411270),(232,11763959963196422),(240,10638061130095622)]
  c6_certOK 2 c6_certRows2 := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows2 : List (Fin 512×Nat) := [(216,12888760358411270),(232,11763959963196422),(240,10638061130095622)]
  have c6_check2 : c6_certOK 2 c6_certRows2 := closed_cycle_maps.2.2.1
  exact c6_check2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_check3 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows3 : List (Fin 512×Nat) := [(387,9437493217896489),(389,8312692822681641),(390,7186793989580841)]
  c6_certOK 3 c6_certRows3 := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows3 : List (Fin 512×Nat) := [(387,9437493217896489),(389,8312692822681641),(390,7186793989580841)]
  have c6_check3 : c6_certOK 3 c6_certRows3 := closed_cycle_maps.2.2.2.1
  exact c6_check3

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_check4 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows4 : List (Fin 512×Nat) := [(344,12853575988288582),(360,11728775593073734),(368,10602876759972934)]
  c6_certOK 4 c6_certRows4 := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows4 : List (Fin 512×Nat) := [(344,12853575988288582),(360,11728775593073734),(368,10602876759972934)]
  have c6_check4 : c6_certOK 4 c6_certRows4 := closed_cycle_maps.2.2.2.2.1
  exact c6_check4

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_check5 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows5 : List (Fin 512×Nat) := [(195,9507861960894569),(197,8383061565679721),(198,7257162732578921)]
  c6_certOK 5 c6_certRows5 := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows5 : List (Fin 512×Nat) := [(195,9507861960894569),(197,8383061565679721),(198,7257162732578921)]
  have c6_check5 : c6_certOK 5 c6_certRows5 := closed_cycle_maps.2.2.2.2.2.1
  exact c6_check5

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_check6 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows6 : List (Fin 512×Nat) := [(15,11592361992861708),(23,10501646458107916),(27,9505590897319398),(29,8379690990477798),(30,7253791083635175),(31,12846902647204329),(39,10536830829148172),(43,9505590897319398),(45,8379690990477798),(46,7253791083635175),(47,11721002740362729),(51,9505625257057766),(53,8379725350216166),(54,7253825443373543),(55,10595102833520106),(57,8109213339464748),(58,7018497804710956),(59,9505590897319398),(60,7053682175751212),(61,8379690990477798),(62,7253791083635175),(75,9505588777163244),(77,8379688871369196),(78,7253788964527596),(79,11721002739312108),(83,9505623136901612),(85,8379723231107564),(86,7253823324265964),(87,10595102832470508),(89,8379688871369196),(90,7253788964527596),(91,9505588777163244),(92,7253788963480044),(93,8379688871369196),(94,7253788964527596),(95,12846902645106156),(99,9505657496639980),(101,8379757590845932),(102,7253857684004332),(103,10595102831422956),(105,8379688871369196),(106,7253788964527596),(107,9505588777163244),(108,7253788963480044),(109,8379688871369196),(110,7253788964527596),(111,11721002739312108),(113,8379723231107564),(114,7253823324265964),(115,9505623136901612),(116,7253823323218412),(117,8379723231107564),(118,7253823324265964),(119,10595102832470508),(121,8379688871369196),(122,7253788964527596),(123,9505588777163244),(124,7253788963480044),(125,8379688871369196),(126,7253788964527596),(139,9505590891026925),(141,8379690985232877),(142,7253791078391277),(143,11753985873683949),(147,9505625250765293),(149,8379725344971245),(150,7253825438129645),(151,10628085966842349),(153,8379690985232877),(154,7253791078391277),(155,9505590891026925),(156,7253791077343725),(157,8379690985232877),(158,7253791078391277),(159,12879885779477997),(163,9505659610503661),(165,8379759704709613),(166,7253859797868013),(167,10628085965794797),(169,8379690985232877),(170,7253791078391277),(171,9505590891026925),(172,7253791077343725),(173,8379690985232877),(174,7253791078391277),(175,11753985873683949),(177,8379725344971245),(178,7253825438129645),(179,9505625250765293),(180,7253825437082093),(181,8379725344971245),(182,7253825438129645),(183,10628085966842349),(185,8379690985232877),(186,7253791078391277),(187,9505590891026925),(188,7253791077343725),(189,8379690985232877),(190,7253791078391277),(267,9433021009795566),(269,8307121104001518),(270,7181221197159918),(271,11721000524785134),(275,9433055369533934),(277,8307155463739886),(278,7181255556898286),(279,10595100617943534),(281,8307121104001518),(282,7181221197159918),(283,9433021009795566),(284,7181221196112366),(285,8307121104001518),(286,7181221197159918),(287,12846900430579182),(291,9433089729272302),(293,8307189823478254),(294,7181289916636654),(295,10595100616895982),(297,8307121104001518),(298,7181221197159918),(299,9433021009795566),(300,7181221196112366),(301,8307121104001518),(302,7181221197159918),(303,11721000524785134),(305,8307155463739886),(306,7181255556898286),(307,9433055369533934),(308,7181255555850734),(309,8307155463739886),(310,7181255556898286),(311,10595100617943534),(313,8307121104001518),(314,7181221197159918),(315,9433021009795566),(316,7181221196112366),(317,8307121104001518),(318,7181221197159918)]
  c6_certOK 6 c6_certRows6 := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows6 : List (Fin 512×Nat) := [(15,11592361992861708),(23,10501646458107916),(27,9505590897319398),(29,8379690990477798),(30,7253791083635175),(31,12846902647204329),(39,10536830829148172),(43,9505590897319398),(45,8379690990477798),(46,7253791083635175),(47,11721002740362729),(51,9505625257057766),(53,8379725350216166),(54,7253825443373543),(55,10595102833520106),(57,8109213339464748),(58,7018497804710956),(59,9505590897319398),(60,7053682175751212),(61,8379690990477798),(62,7253791083635175),(75,9505588777163244),(77,8379688871369196),(78,7253788964527596),(79,11721002739312108),(83,9505623136901612),(85,8379723231107564),(86,7253823324265964),(87,10595102832470508),(89,8379688871369196),(90,7253788964527596),(91,9505588777163244),(92,7253788963480044),(93,8379688871369196),(94,7253788964527596),(95,12846902645106156),(99,9505657496639980),(101,8379757590845932),(102,7253857684004332),(103,10595102831422956),(105,8379688871369196),(106,7253788964527596),(107,9505588777163244),(108,7253788963480044),(109,8379688871369196),(110,7253788964527596),(111,11721002739312108),(113,8379723231107564),(114,7253823324265964),(115,9505623136901612),(116,7253823323218412),(117,8379723231107564),(118,7253823324265964),(119,10595102832470508),(121,8379688871369196),(122,7253788964527596),(123,9505588777163244),(124,7253788963480044),(125,8379688871369196),(126,7253788964527596),(139,9505590891026925),(141,8379690985232877),(142,7253791078391277),(143,11753985873683949),(147,9505625250765293),(149,8379725344971245),(150,7253825438129645),(151,10628085966842349),(153,8379690985232877),(154,7253791078391277),(155,9505590891026925),(156,7253791077343725),(157,8379690985232877),(158,7253791078391277),(159,12879885779477997),(163,9505659610503661),(165,8379759704709613),(166,7253859797868013),(167,10628085965794797),(169,8379690985232877),(170,7253791078391277),(171,9505590891026925),(172,7253791077343725),(173,8379690985232877),(174,7253791078391277),(175,11753985873683949),(177,8379725344971245),(178,7253825438129645),(179,9505625250765293),(180,7253825437082093),(181,8379725344971245),(182,7253825438129645),(183,10628085966842349),(185,8379690985232877),(186,7253791078391277),(187,9505590891026925),(188,7253791077343725),(189,8379690985232877),(190,7253791078391277),(267,9433021009795566),(269,8307121104001518),(270,7181221197159918),(271,11721000524785134),(275,9433055369533934),(277,8307155463739886),(278,7181255556898286),(279,10595100617943534),(281,8307121104001518),(282,7181221197159918),(283,9433021009795566),(284,7181221196112366),(285,8307121104001518),(286,7181221197159918),(287,12846900430579182),(291,9433089729272302),(293,8307189823478254),(294,7181289916636654),(295,10595100616895982),(297,8307121104001518),(298,7181221197159918),(299,9433021009795566),(300,7181221196112366),(301,8307121104001518),(302,7181221197159918),(303,11721000524785134),(305,8307155463739886),(306,7181255556898286),(307,9433055369533934),(308,7181255555850734),(309,8307155463739886),(310,7181255556898286),(311,10595100617943534),(313,8307121104001518),(314,7181221197159918),(315,9433021009795566),(316,7181221196112366),(317,8307121104001518),(318,7181221197159918)]
  have c6_check6 : c6_certOK 6 c6_certRows6 := closed_cycle_maps.2.2.2.2.2.2
  exact c6_check6

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_one_complete :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  ∀ (k : Fin 7) (m : Fin 512) (h : c6_gate k m=true), ∃ n,c6_goodOne k m n := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  let c6_certOK (k : Fin 7) (rows : List (Fin 512×Nat)) : Prop :=
    rows.map Prod.fst = (List.finRange 512).filter (c6_gate k) ∧ rows.all (fun p=>decide (c6_goodOne k p.1 p.2))=true
  letI inst_8 (k : Fin 7) (rows : List (Fin 512×Nat)) : Decidable (c6_certOK k rows) := by unfold c6_certOK;infer_instance
  let c6_certRows0 : List (Fin 512×Nat) := [(408,12818391615216774),(424,11693591220001926),(432,10567692386901126)]
  let c6_certRows1 : List (Fin 512×Nat) := [(323,9472677590968489),(325,8347877195753641),(326,7221978362652841)]
  let c6_certRows2 : List (Fin 512×Nat) := [(216,12888760358411270),(232,11763959963196422),(240,10638061130095622)]
  let c6_certRows3 : List (Fin 512×Nat) := [(387,9437493217896489),(389,8312692822681641),(390,7186793989580841)]
  let c6_certRows4 : List (Fin 512×Nat) := [(344,12853575988288582),(360,11728775593073734),(368,10602876759972934)]
  let c6_certRows5 : List (Fin 512×Nat) := [(195,9507861960894569),(197,8383061565679721),(198,7257162732578921)]
  let c6_certRows6 : List (Fin 512×Nat) := [(15,11592361992861708),(23,10501646458107916),(27,9505590897319398),(29,8379690990477798),(30,7253791083635175),(31,12846902647204329),(39,10536830829148172),(43,9505590897319398),(45,8379690990477798),(46,7253791083635175),(47,11721002740362729),(51,9505625257057766),(53,8379725350216166),(54,7253825443373543),(55,10595102833520106),(57,8109213339464748),(58,7018497804710956),(59,9505590897319398),(60,7053682175751212),(61,8379690990477798),(62,7253791083635175),(75,9505588777163244),(77,8379688871369196),(78,7253788964527596),(79,11721002739312108),(83,9505623136901612),(85,8379723231107564),(86,7253823324265964),(87,10595102832470508),(89,8379688871369196),(90,7253788964527596),(91,9505588777163244),(92,7253788963480044),(93,8379688871369196),(94,7253788964527596),(95,12846902645106156),(99,9505657496639980),(101,8379757590845932),(102,7253857684004332),(103,10595102831422956),(105,8379688871369196),(106,7253788964527596),(107,9505588777163244),(108,7253788963480044),(109,8379688871369196),(110,7253788964527596),(111,11721002739312108),(113,8379723231107564),(114,7253823324265964),(115,9505623136901612),(116,7253823323218412),(117,8379723231107564),(118,7253823324265964),(119,10595102832470508),(121,8379688871369196),(122,7253788964527596),(123,9505588777163244),(124,7253788963480044),(125,8379688871369196),(126,7253788964527596),(139,9505590891026925),(141,8379690985232877),(142,7253791078391277),(143,11753985873683949),(147,9505625250765293),(149,8379725344971245),(150,7253825438129645),(151,10628085966842349),(153,8379690985232877),(154,7253791078391277),(155,9505590891026925),(156,7253791077343725),(157,8379690985232877),(158,7253791078391277),(159,12879885779477997),(163,9505659610503661),(165,8379759704709613),(166,7253859797868013),(167,10628085965794797),(169,8379690985232877),(170,7253791078391277),(171,9505590891026925),(172,7253791077343725),(173,8379690985232877),(174,7253791078391277),(175,11753985873683949),(177,8379725344971245),(178,7253825438129645),(179,9505625250765293),(180,7253825437082093),(181,8379725344971245),(182,7253825438129645),(183,10628085966842349),(185,8379690985232877),(186,7253791078391277),(187,9505590891026925),(188,7253791077343725),(189,8379690985232877),(190,7253791078391277),(267,9433021009795566),(269,8307121104001518),(270,7181221197159918),(271,11721000524785134),(275,9433055369533934),(277,8307155463739886),(278,7181255556898286),(279,10595100617943534),(281,8307121104001518),(282,7181221197159918),(283,9433021009795566),(284,7181221196112366),(285,8307121104001518),(286,7181221197159918),(287,12846900430579182),(291,9433089729272302),(293,8307189823478254),(294,7181289916636654),(295,10595100616895982),(297,8307121104001518),(298,7181221197159918),(299,9433021009795566),(300,7181221196112366),(301,8307121104001518),(302,7181221197159918),(303,11721000524785134),(305,8307155463739886),(306,7181255556898286),(307,9433055369533934),(308,7181255555850734),(309,8307155463739886),(310,7181255556898286),(311,10595100617943534),(313,8307121104001518),(314,7181221197159918),(315,9433021009795566),(316,7181221196112366),(317,8307121104001518),(318,7181221197159918)]
  have c6_cert_complete : ∀ (k : Fin 7) (m : Fin 512) (h : c6_gate k m=true) (rows : List (Fin 512×Nat))
      (ok : c6_certOK k rows), ∃ n, c6_goodOne k m n := packed_c6_cert_complete
  have c6_check0 : c6_certOK 0 c6_certRows0 := packed_c6_check0
  have c6_check1 : c6_certOK 1 c6_certRows1 := packed_c6_check1
  have c6_check2 : c6_certOK 2 c6_certRows2 := packed_c6_check2
  have c6_check3 : c6_certOK 3 c6_certRows3 := packed_c6_check3
  have c6_check4 : c6_certOK 4 c6_certRows4 := packed_c6_check4
  have c6_check5 : c6_certOK 5 c6_certRows5 := packed_c6_check5
  have c6_check6 : c6_certOK 6 c6_certRows6 := packed_c6_check6
  have c6_one_complete (k : Fin 7) (m : Fin 512) (h : c6_gate k m=true) : ∃ n,c6_goodOne k m n := by
    fin_cases k
    · exact c6_cert_complete 0 m h c6_certRows0 c6_check0
    · exact c6_cert_complete 1 m h c6_certRows1 c6_check1
    · exact c6_cert_complete 2 m h c6_certRows2 c6_check2
    · exact c6_cert_complete 3 m h c6_certRows3 c6_check3
    · exact c6_cert_complete 4 m h c6_certRows4 c6_check4
    · exact c6_cert_complete 5 m h c6_certRows5 c6_check5
    · exact c6_cert_complete 6 m h c6_certRows6 c6_check6
  exact c6_one_complete

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_encode_spec :
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_encodeS (p : Fin 9→Bool) : Fin 512 :=
    Fin.ofNat 512 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+
      (if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0))
  ∀ (p : Fin 9→Bool) (j : Fin 9), c6_memS (c6_encodeS p) j=p j := by
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_encodeS (p : Fin 9→Bool) : Fin 512 :=
    Fin.ofNat 512 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+
      (if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0))
  have c6_encode_spec (p : Fin 9→Bool) (j : Fin 9) : c6_memS (c6_encodeS p) j=p j := closed_cycle_masks.2.1 p j
  exact c6_encode_spec

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_failure_none :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  ∀ (m : Fin 512) (ha : c6_admissible m=true) (hg : c6_gate 6 m=false), 2≤c6_antiSize m ∨ c6_allCommon m=true := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  have c6_failure_none (m : Fin 512) (ha : c6_admissible m=true) (hg : c6_gate 6 m=false) :
      2≤c6_antiSize m ∨ c6_allCommon m=true := by
    unfold c6_gate at hg
    simp only [ha,Fin.val_last,show (6:Fin 7).val=6 by decide,if_true,Bool.true_and,Bool.and_eq_false_iff] at hg
    rcases hg with h|h
    · exact Or.inl (by have hh:=of_decide_eq_false h;omega)
    · exact Or.inr (by simpa using h)
  exact c6_failure_none

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_coreSet_card :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  ∀ (i : Fin 6), (c6_coreSet i).card=4 := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have c6_coreSet_card (i : Fin 6) : (c6_coreSet i).card=4 := closed_cycle_masks.2.2.2 i
  exact c6_coreSet_card

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_allCommon_card :
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  ∀ (m : Fin 512) (h : c6_allCommon m=true), 6≤(c6_setS m).card := by
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  have c6_allCommon_card (m : Fin 512) (h : c6_allCommon m=true) :
      6≤(c6_setS m).card := by
    have hh : ∀ j : Fin 6, Fin.castAdd 3 j∈c6_setS m := by
      intro j
      apply mem_filter.mpr
      exact ⟨mem_univ _,of_decide_eq_true h j⟩
    have hs : univ.image (Fin.castAdd 3 : Fin 6→Fin 9)⊆c6_setS m := by
      intro j hj;obtain ⟨i,_,rfl⟩:=mem_image.mp hj;exact hh i
    have hcard := card_le_card hs
    rw [card_image_of_injective _ (Fin.castAdd_injective 6 3),card_univ,Fintype.card_fin] at hcard
    exact hcard
  exact c6_allCommon_card

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_admissible_size :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  ∀ (m : Fin 512) (h : c6_admissible m=true), 4≤(c6_setS m).card := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  have c6_admissible_size (m : Fin 512) (h : c6_admissible m=true) : 4≤(c6_setS m).card :=
    by simp only [c6_admissible,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1
  exact c6_admissible_size

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_compat_disjoint :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  ∀ (m : Fin 512) (i : Fin 6) (h : c6_compatible m i=true), Disjoint (c6_setS m) (c6_coreSet i) := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have c6_compat_disjoint (m : Fin 512) (i : Fin 6) (h : c6_compatible m i=true) :
      Disjoint (c6_setS m) (c6_coreSet i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have he : ∀ j : Fin 9,c6_memS m j=true→c6_coreS i j=false := of_decide_eq_true h
    have hf := he j (mem_filter.mp hj).2
    exact Bool.noConfusion (hf.symm.trans (mem_filter.mp hk).2)
  exact c6_compat_disjoint

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_distinct_profile :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  ∀ (m : Fin 512) (i : Fin 6) (h : c6_admissible m=true), c6_setS m≠c6_coreSet i := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have c6_distinct_profile (m : Fin 512) (i : Fin 6) (h : c6_admissible m=true) :
      c6_setS m≠c6_coreSet i := by
    intro he
    simp only [c6_admissible,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨j,hj⟩:=h.2 i
    have hh : j∈c6_setS m↔j∈c6_coreSet i := by rw [he]
    simp only [c6_setS,c6_coreSet,mem_filter,mem_univ,true_and] at hh
    apply hj
    cases hm:c6_memS m j <;> cases hi:c6_coreS i j <;> simp_all
  exact c6_distinct_profile

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_core_pair_compl :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  ∀ (i j : Fin 6), i≠j→((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j)).card≤3 ∨
      ∃ k : Fin 6,((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j))=c6_coreSet k := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have c6_core_pair_compl (i j : Fin 6) : i≠j→((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j)).card≤3 ∨
      ∃ k : Fin 6,((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j))=c6_coreSet k := closed_cycle_masks.2.2.1 i j
  exact c6_core_pair_compl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_compatible_unique_card :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  ∀ (m : Fin 512) (i j : Fin 6), c6_admissible m=true → c6_compatible m i=true → c6_compatible m j=true → i=j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have c6_coreSet_card : ∀ (i : Fin 6), (c6_coreSet i).card=4 := packed_c6_coreSet_card
  have c6_admissible_size : ∀ (m : Fin 512) (h : c6_admissible m=true), 4≤(c6_setS m).card := packed_c6_admissible_size
  have c6_compat_disjoint : ∀ (m : Fin 512) (i : Fin 6) (h : c6_compatible m i=true), Disjoint (c6_setS m) (c6_coreSet i) := packed_c6_compat_disjoint
  have c6_distinct_profile : ∀ (m : Fin 512) (i : Fin 6) (h : c6_admissible m=true), c6_setS m≠c6_coreSet i := packed_c6_distinct_profile
  have c6_core_pair_compl : ∀ (i j : Fin 6), i≠j→((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j)).card≤3 ∨
      ∃ k : Fin 6,((univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j))=c6_coreSet k := packed_c6_core_pair_compl
  have c6_compatible_unique_card (m : Fin 512) (i j : Fin 6) :
      c6_admissible m=true → c6_compatible m i=true → c6_compatible m j=true → i=j := by
    intro ha hi hj
    by_contra hne
    let D := (univ : Finset (Fin 9))\(c6_coreSet i∪c6_coreSet j)
    have hs : c6_setS m⊆D := by
      intro a ha
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hu
      rcases mem_union.mp hu with h|h
      · exact Finset.disjoint_left.mp (c6_compat_disjoint m i hi) ha h
      · exact Finset.disjoint_left.mp (c6_compat_disjoint m j hj) ha h
    have hsize:=c6_admissible_size m ha
    rcases c6_core_pair_compl i j hne with hc|⟨k,hk⟩
    · have hb:=card_le_card hs
      change D.card≤3 at hc
      omega
    · change D=c6_coreSet k at hk
      rw [hk] at hs
      exact c6_distinct_profile m k ha (eq_of_subset_of_card_le hs (by rw [c6_coreSet_card];exact hsize))
  exact c6_compatible_unique_card

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_failure_leaf_card :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  ∀ (m : Fin 512) (i : Fin 6), c6_admissible m=true → c6_compatible m i=true → c6_gate (Fin.castAdd 1 i) m=false →
        ∀ j : Fin 9,c6_memS m j= !c6_coreS i j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have c6_coreSet_card : ∀ (i : Fin 6), (c6_coreSet i).card=4 := packed_c6_coreSet_card
  have c6_admissible_size : ∀ (m : Fin 512) (h : c6_admissible m=true), 4≤(c6_setS m).card := packed_c6_admissible_size
  have c6_compat_disjoint : ∀ (m : Fin 512) (i : Fin 6) (h : c6_compatible m i=true), Disjoint (c6_setS m) (c6_coreSet i) := packed_c6_compat_disjoint
  have c6_failure_leaf_card (m : Fin 512) (i : Fin 6) :
      c6_admissible m=true → c6_compatible m i=true → c6_gate (Fin.castAdd 1 i) m=false →
        ∀ j : Fin 9,c6_memS m j= !c6_coreS i j := by
    intro ha hi hg j
    let D := (univ : Finset (Fin 9))\c6_coreSet i
    have hd : D.card=5 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c6_coreSet_card]
    have hs : c6_setS m⊆D := fun a ha=>mem_sdiff.mpr ⟨mem_univ _,fun h=>Finset.disjoint_left.mp (c6_compat_disjoint m i hi) ha h⟩
    have hsize:=c6_admissible_size m ha
    have hh:=card_le_card hs
    have hn4 : (c6_setS m).card≠4 := by
      intro h
      have hz : c6_size m=4 := h
      have hi' : (Fin.castAdd 1 i).val≠6 := by change i.val≠6;omega
      have he : Fin.ofNat 6 (Fin.castAdd 1 i).val=i := by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
      unfold c6_gate at hg
      rw [ha,if_neg hi',hz,he,hi] at hg
      contradiction
    have he : c6_setS m=D := eq_of_subset_of_card_le hs (by omega)
    have hj : j∈c6_setS m↔j∉c6_coreSet i := by rw [he];simp [D]
    simp only [c6_setS,c6_coreSet,mem_filter,mem_univ,true_and] at hj
    cases hmj:c6_memS m j <;> cases hij:c6_coreS i j <;> simp_all
  exact c6_failure_leaf_card

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_fail_none_pair :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  ∀ (m n : Fin 512) (hm : c6_admissible m=true) (hn : c6_admissible n=true)
      (hmf : c6_gate 6 m=false) (hnf : c6_gate 6 n=false), ¬Disjoint (c6_setS m) (c6_setS n) := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  have c6_failure_none : ∀ (m : Fin 512) (ha : c6_admissible m=true) (hg : c6_gate 6 m=false), 2≤c6_antiSize m ∨ c6_allCommon m=true := packed_c6_failure_none
  have c6_allCommon_card : ∀ (m : Fin 512) (h : c6_allCommon m=true), 6≤(c6_setS m).card := packed_c6_allCommon_card
  have c6_admissible_size : ∀ (m : Fin 512) (h : c6_admissible m=true), 4≤(c6_setS m).card := packed_c6_admissible_size
  have c6_fail_none_pair (m n : Fin 512) (hm : c6_admissible m=true) (hn : c6_admissible n=true)
      (hmf : c6_gate 6 m=false) (hnf : c6_gate 6 n=false) :
      ¬Disjoint (c6_setS m) (c6_setS n) := by
    intro hd
    have h := card_le_card (subset_univ (c6_setS m∪c6_setS n))
    rw [card_union_of_disjoint hd,card_univ,Fintype.card_fin] at h
    rcases c6_failure_none m hm hmf with hm'|hm'
    · rcases c6_failure_none n hn hnf with hn'|hn'
      · let A := (univ : Finset (Fin 3)).filter (fun j=>c6_memS m (Fin.natAdd 6 j)=true)
        let B := (univ : Finset (Fin 3)).filter (fun j=>c6_memS n (Fin.natAdd 6 j)=true)
        have hab : Disjoint A B := by
          apply Finset.disjoint_left.mpr
          intro j hj hk
          exact Finset.disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
            (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩)
        have hu:=card_le_card (subset_univ (A∪B))
        rw [card_union_of_disjoint hab,card_univ,Fintype.card_fin] at hu
        change 2≤A.card at hm'
        change 2≤B.card at hn'
        omega
      · have h1:=c6_allCommon_card n hn';have h2:=c6_admissible_size m hm;omega
    · have h1:=c6_allCommon_card m hm';have h2:=c6_admissible_size n hn;omega
  exact c6_fail_none_pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_fail_leaf_pair :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  ∀ (m n : Fin 512) (i : Fin 6) (hm : c6_admissible m=true)
      (hmi : c6_compatible m i=true) (hmf : c6_gate (Fin.castAdd 1 i) m=false)
      (hn : c6_admissible n=true), ¬Disjoint (c6_setS m) (c6_setS n) := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have c6_coreSet_card : ∀ (i : Fin 6), (c6_coreSet i).card=4 := packed_c6_coreSet_card
  have c6_admissible_size : ∀ (m : Fin 512) (h : c6_admissible m=true), 4≤(c6_setS m).card := packed_c6_admissible_size
  have c6_failure_leaf_card : ∀ (m : Fin 512) (i : Fin 6), c6_admissible m=true → c6_compatible m i=true → c6_gate (Fin.castAdd 1 i) m=false →
        ∀ j : Fin 9,c6_memS m j= !c6_coreS i j := packed_c6_failure_leaf_card
  have c6_fail_leaf_pair (m n : Fin 512) (i : Fin 6) (hm : c6_admissible m=true)
      (hmi : c6_compatible m i=true) (hmf : c6_gate (Fin.castAdd 1 i) m=false)
      (hn : c6_admissible n=true) : ¬Disjoint (c6_setS m) (c6_setS n) := by
    intro hd
    have hc := c6_failure_leaf_card m i hm hmi hmf
    have hs : c6_setS n⊆c6_coreSet i := by
      intro j hj
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_contra h
      have hv : c6_memS m j=true := by rw [hc];cases he:c6_coreS i j <;> simp_all
      exact Finset.disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _,hv⟩) hj
    have he : c6_setS n=c6_coreSet i := eq_of_subset_of_card_le hs (by rw [c6_coreSet_card];exact c6_admissible_size n hn)
    have hh : ∀ k : Fin 6,∃ j : Fin 9,c6_memS n j≠c6_coreS k j := by
      simp only [c6_admissible,Bool.and_eq_true,decide_eq_true_eq] at hn
      exact hn.2
    obtain ⟨j,hj⟩:=hh i
    apply hj
    have heq : c6_memS n j=true ↔ c6_coreS i j=true := by
      have h : j∈c6_setS n↔j∈c6_coreSet i := by rw [he]
      simpa [c6_setS,c6_coreSet] using h
    cases hmj:c6_memS n j <;> cases hij:c6_coreS i j <;> simp_all
  exact c6_fail_leaf_pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_outside_profile :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (g : Fin 15 ↪ Fin 21) (hcore : ∀ i : Fin 6,g (Fin.castAdd 9 i)∉S)
      (hSg : ∀ i : Fin 9,g (Fin.natAdd 6 i)∈S)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (y : Fin 21) (hy : y∉S) (hyc : ∀ i : Fin 6,y≠g (Fin.castAdd 9 i)), ∃ (k : Fin 7) (m : Fin 512), c6_admissible m=true ∧
        (∀ j : Fin 9,c6_memS m j=true ↔ C.Adj y (g (Fin.natAdd 6 j))) ∧
        (∀ i : Fin 6,C.Adj y (g (Fin.castAdd 9 i)) ↔ i.val=k.val) ∧
        (∀ i : Fin 6,k.val=i.val→c6_compatible m i=true) := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_encodeS (p : Fin 9→Bool) : Fin 512 :=
    Fin.ofNat 512 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+
      (if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0))
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  let c6_coreSet (i : Fin 6) : Finset (Fin 9) := univ.filter (fun j=>c6_coreS i j=true)
  have adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := packed_adj_attach_disjoint
  have nonempty_attachment : ∀ (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21)))
      (a : Fin 21) (ha : a∉S), 1≤(S.filter (C.Adj a)).card := packed_nonempty_attachment
  have c6_encode_spec : ∀ (p : Fin 9→Bool) (j : Fin 9), c6_memS (c6_encodeS p) j=p j := packed_c6_encode_spec
  have c6_coreSet_card : ∀ (i : Fin 6), (c6_coreSet i).card=4 := packed_c6_coreSet_card
  have c6_compatible_unique_card : ∀ (m : Fin 512) (i j : Fin 6), c6_admissible m=true → c6_compatible m i=true → c6_compatible m j=true → i=j := packed_c6_compatible_unique_card
  have c6_outside_profile (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (g : Fin 15 ↪ Fin 21) (hcore : ∀ i : Fin 6,g (Fin.castAdd 9 i)∉S)
      (hSg : ∀ i : Fin 9,g (Fin.natAdd 6 i)∈S)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (y : Fin 21) (hy : y∉S) (hyc : ∀ i : Fin 6,y≠g (Fin.castAdd 9 i)) :
      ∃ (k : Fin 7) (m : Fin 512), c6_admissible m=true ∧
        (∀ j : Fin 9,c6_memS m j=true ↔ C.Adj y (g (Fin.natAdd 6 j))) ∧
        (∀ i : Fin 6,C.Adj y (g (Fin.castAdd 9 i)) ↔ i.val=k.val) ∧
        (∀ i : Fin 6,k.val=i.val→c6_compatible m i=true) := by
    classical
    let f (j : Fin 9) := g (Fin.natAdd 6 j)
    let x (i : Fin 6) := g (Fin.castAdd 9 i)
    let m := c6_encodeS (fun j=>decide (C.Adj y (f j)))
    have hm (j : Fin 9) : c6_memS m j=true ↔ C.Adj y (f j) := by rw [show c6_memS m j=decide (C.Adj y (f j)) from c6_encode_spec (fun j=>decide (C.Adj y (f j))) j,decide_eq_true_eq]
    have hf : Function.Injective f := g.injective.comp (Fin.natAdd_injective 9 6)
    have hfs : univ.image f=S := by
      apply eq_of_subset_of_card_le
      · intro s hs;obtain ⟨j,_,rfl⟩:=mem_image.mp hs;exact hSg j
      · rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin,hS]
    let A := S.filter (C.Adj y)
    let B := fun i : Fin 6=>S.filter (C.Adj (x i))
    have hfm : (c6_setS m).image f=A := by
      ext s
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩:=mem_image.mp h
        exact mem_filter.mpr ⟨hSg j,(hm j).mp (mem_filter.mp hj).2⟩
      · intro h
        obtain ⟨hs,hadj⟩:=mem_filter.mp h
        rw [←hfs] at hs
        obtain ⟨j,_,rfl⟩:=mem_image.mp hs
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hm j).mpr hadj⟩,rfl⟩
    have hfB (i : Fin 6) : (c6_coreSet i).image f=B i := by
      ext s
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩:=mem_image.mp h
        exact mem_filter.mpr ⟨hSg j,(hbase _ _).mp (mem_filter.mp hj).2⟩
      · intro h
        obtain ⟨hs,hadj⟩:=mem_filter.mp h
        rw [←hfs] at hs
        obtain ⟨j,_,rfl⟩:=mem_image.mp hs
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hbase _ _).mpr hadj⟩,rfl⟩
    have hB (i : Fin 6) : (B i).card=4 := by rw [←hfB,card_image_of_injective _ hf,c6_coreSet_card]
    have hsize : c6_size m=A.card := by rw [←hfm,card_image_of_injective _ hf]
    have hmin : 4≤A.card := by
      by_contra hh
      have hdis (i : Fin 6) : Disjoint A (B i) := by
        by_cases hadj : C.Adj y (x i)
        · exact adj_attach_disjoint C ht S _ _ hadj
        · by_contra hnd
          have hIeq : S.filter (fun u=>C.Adj y u ∧ C.Adj (x i) u)=A∩B i := by ext u; simp only [A,B,mem_filter,mem_inter]; exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩,fun h=>⟨h.1.1,h.1.2,h.2.2⟩⟩
          have hIpos : 1≤(A∩B i).card := by
            by_contra hzero
            exact hnd (Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
          apply hg y (x i) hy (hcore i) (hyc i)
          unfold graphGate gate
          rw [hIeq]
          change A.card≤3 ∧ (B i).card≤3 ∨ (decide (C.Adj y (x i))=false ∧ _)
          refine Or.inr ⟨by simp [hadj],?_⟩
          by_cases hsmall : A.card≤2
          · exact Or.inl ⟨hsmall,by rw [hB]⟩
          · have ha3 : A.card=3 := by omega
            exact Or.inr (Or.inr (Or.inl ⟨ha3,hB i,hIpos⟩))
      have hn : 1≤A.card := nonempty_attachment C hα S hS hI y hy
      obtain ⟨s,hs⟩:=card_pos.mp (by omega : 0<A.card)
      have hsS := (mem_filter.mp hs).1
      rw [←hfs] at hsS
      obtain ⟨j,_,rfl⟩:=mem_image.mp hsS
      have hcov : ∀ j : Fin 9,∃ i : Fin 6,c6_coreS i j=true := by decide
      obtain ⟨i,hi⟩:=hcov j
      exact Finset.disjoint_left.mp (hdis i) hs (mem_filter.mpr ⟨hSg j,(hbase _ _).mp hi⟩)
    have hneq (i : Fin 6) : A≠B i := by
      intro he
      by_cases hadj : C.Adj y (x i)
      · have hd : Disjoint A (B i) := adj_attach_disjoint C ht S _ _ hadj
        obtain ⟨s,hs⟩:=card_pos.mp (by omega : 0<A.card)
        exact Finset.disjoint_left.mp hd hs (he ▸ hs)
      · apply hg y (x i) hy (hcore i) (hyc i)
        unfold graphGate gate
        have hIeq : S.filter (fun u=>C.Adj y u ∧ C.Adj (x i) u)=A∩B i := by ext u; simp only [A,B,mem_filter,mem_inter]; exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩,fun h=>⟨h.1.1,h.1.2,h.2.2⟩⟩
        rw [hIeq]
        change A.card≤3 ∧ (B i).card≤3 ∨ (decide (C.Adj y (x i))=false ∧ _)
        have ha4 : A.card=4 := by rw [he,hB]
        have hi4 : (A∩B i).card=4 := by rw [he,inter_self,hB]
        exact Or.inr ⟨by simp [hadj],Or.inr (Or.inr (Or.inr (Or.inr ⟨ha4,hB i,hi4⟩)))⟩
    have hAdm : c6_admissible m=true := by
      unfold c6_admissible
      simp only [Bool.and_eq_true]
      refine ⟨by rw [decide_eq_true_eq,hsize];exact hmin,?_⟩
      apply decide_eq_true
      intro i
      by_contra hh
      push_neg at hh
      have he : c6_setS m=c6_coreSet i := by ext j;simp [c6_setS,c6_coreSet,hh j]
      exact hneq i (by rw [←hfm,←hfB,he])
    have hcompat (i : Fin 6) (hi : C.Adj y (x i)) : c6_compatible m i=true := by
      apply decide_eq_true
      intro j hj
      by_contra hh
      have hb : c6_coreS i j=true := by cases he:c6_coreS i j <;> simp_all
      exact (C.isIndepSet_neighborSet_of_triangleFree ht (f j))
        ((hm j).mp hj).symm ((hbase _ _).mp hb).symm (hyc i) hi
    by_cases h : ∃ i : Fin 6,C.Adj y (x i)
    · obtain ⟨i,hi⟩:=h
      refine ⟨Fin.castAdd 1 i,m,hAdm,hm,?_,?_⟩
      · intro j
        constructor
        · intro hj
          exact congrArg Fin.val (c6_compatible_unique_card m j i hAdm (hcompat j hj) (hcompat i hi))
        · intro hj
          have he : j=i := Fin.ext hj
          simpa [he] using hi
      · intro j hj
        have he : j=i := Fin.ext hj.symm
        simpa [he] using hcompat i hi
    · refine ⟨6,m,hAdm,hm,?_,?_⟩
      · intro i;exact ⟨fun hi=>(h ⟨i,hi⟩).elim,fun hh=>by omega⟩
      · intro i hi;omega
  exact c6_outside_profile

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_edgeOne_symm :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  ∀ (k : Fin 7) (m : Fin 512) (i j : Fin 16), c6_edgeOne k m i j=c6_edgeOne k m j i := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  have c6_edgeOne_symm (k : Fin 7) (m : Fin 512) (i j : Fin 16) :
      c6_edgeOne k m i j=c6_edgeOne k m j i := by unfold c6_edgeOne; rw [min_comm i j,max_comm i j]
  exact c6_edgeOne_symm

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_edgeOne_base :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  ∀ (k : Fin 7) (m : Fin 512) (i j : Fin 15), c6_edgeOne k m (Fin.castAdd 1 i) (Fin.castAdd 1 j)=c6_baseEdge i j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  have c6_edgeOne_base (k : Fin 7) (m : Fin 512) (i j : Fin 15) :
      c6_edgeOne k m (Fin.castAdd 1 i) (Fin.castAdd 1 j)=c6_baseEdge i j := by
    fin_cases i <;> fin_cases j <;> rfl
  exact c6_edgeOne_base

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_edgeOne_core :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  ∀ (k : Fin 7) (m : Fin 512) (i : Fin 6), c6_edgeOne k m (Fin.castAdd 1 (Fin.castAdd 9 i)) 15=true ↔ i.val=k.val := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  have c6_edgeOne_core (k : Fin 7) (m : Fin 512) (i : Fin 6) :
      c6_edgeOne k m (Fin.castAdd 1 (Fin.castAdd 9 i)) 15=true ↔ i.val=k.val := by
    fin_cases i <;> simp [c6_edgeOne,Fin.castAdd,Fin.ofNat]
  exact c6_edgeOne_core

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_edgeOne_S :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  ∀ (k : Fin 7) (m : Fin 512) (j : Fin 9), c6_edgeOne k m (Fin.castAdd 1 (Fin.natAdd 6 j)) 15=c6_memS m j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  have c6_edgeOne_S (k : Fin 7) (m : Fin 512) (j : Fin 9) :
      c6_edgeOne k m (Fin.castAdd 1 (Fin.natAdd 6 j)) 15=c6_memS m j := by
    fin_cases j <;> rfl
  exact c6_edgeOne_S

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_lift_one :
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  ∀ (C : SimpleGraph (Fin 21)) (g : Fin 15 ↪ Fin 21)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (y : Fin 21) (hy : ∀ i : Fin 15,g i≠y)
      (k : Fin 7) (m : Fin 512)
      (hm : ∀ j : Fin 9,c6_memS m j=true ↔ C.Adj y (g (Fin.natAdd 6 j)))
      (hk : ∀ i : Fin 6,C.Adj y (g (Fin.castAdd 9 i)) ↔ i.val=k.val)
      (hgate : c6_gate k m=true), target ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_edgeOne (k : Fin 7) (m : Fin 512) (i j : Fin 16) : Bool :=
    let a := (min i j).val; let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then c6_memS m (Fin.ofNat 9 (a-6))
    else false
  let c6_decodeOne (n : Nat) (i : Nat) : Fin 16 := Fin.ofNat 16 (n/32^i%32)
  let c6_goodOne (k : Fin 7) (m : Fin 512) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>c6_decodeOne n i.val) ∧
      ∀ i j : Fin 11, c6_edgeOne k m (c6_decodeOne n i.val) (c6_decodeOne n j.val)=true → f5_mask i j=true
  letI inst_7 (k : Fin 7) (m : Fin 512) (n : Nat) : Decidable (c6_goodOne k m n) := by unfold c6_goodOne; infer_instance
  have c6_join_left : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin a), c6_joinEmb x y hd (Fin.castAdd b i)=x i := packed_c6_join_left
  have c6_join_right : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin b), c6_joinEmb x y hd (Fin.natAdd a i)=y i := packed_c6_join_right
  have c6_one_complete : ∀ (k : Fin 7) (m : Fin 512) (h : c6_gate k m=true), ∃ n,c6_goodOne k m n := packed_c6_one_complete
  have c6_edgeOne_symm : ∀ (k : Fin 7) (m : Fin 512) (i j : Fin 16), c6_edgeOne k m i j=c6_edgeOne k m j i := packed_c6_edgeOne_symm
  have c6_edgeOne_base : ∀ (k : Fin 7) (m : Fin 512) (i j : Fin 15), c6_edgeOne k m (Fin.castAdd 1 i) (Fin.castAdd 1 j)=c6_baseEdge i j := packed_c6_edgeOne_base
  have c6_edgeOne_core : ∀ (k : Fin 7) (m : Fin 512) (i : Fin 6), c6_edgeOne k m (Fin.castAdd 1 (Fin.castAdd 9 i)) 15=true ↔ i.val=k.val := packed_c6_edgeOne_core
  have c6_edgeOne_S : ∀ (k : Fin 7) (m : Fin 512) (j : Fin 9), c6_edgeOne k m (Fin.castAdd 1 (Fin.natAdd 6 j)) 15=c6_memS m j := packed_c6_edgeOne_S
  have c6_lift_one (C : SimpleGraph (Fin 21)) (g : Fin 15 ↪ Fin 21)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (y : Fin 21) (hy : ∀ i : Fin 15,g i≠y)
      (k : Fin 7) (m : Fin 512)
      (hm : ∀ j : Fin 9,c6_memS m j=true ↔ C.Adj y (g (Fin.natAdd 6 j)))
      (hk : ∀ i : Fin 6,C.Adj y (g (Fin.castAdd 9 i)) ↔ i.val=k.val)
      (hgate : c6_gate k m=true) : target ⊑ Cᶜ := by
    classical
    let z : Fin 1 ↪ Fin 21 := ⟨fun _=>y,fun _ _ _=>Subsingleton.elim _ _⟩
    have hz (i : Fin 15) (j : Fin 1) : g i≠z j := hy i
    let w := c6_joinEmb g z hz
    have hwL (i : Fin 15) : w (Fin.castAdd 1 i)=g i := c6_join_left g z hz i
    have hwR (i : Fin 1) : w (Fin.natAdd 15 i)=y := c6_join_right g z hz i
    have h15 : w 15=y := hwR 0
    have hL (a : Fin 15) (j : Fin 16) : C.Adj (w (Fin.castAdd 1 a)) (w j) →
        c6_edgeOne k m (Fin.castAdd 1 a) j=true := by
      refine Fin.addCases (motive:=fun j=>C.Adj (w (Fin.castAdd 1 a)) (w j)→c6_edgeOne k m (Fin.castAdd 1 a) j=true) ?_ ?_ j
      · intro b h
        rw [hwL,hwL] at h
        rw [c6_edgeOne_base]
        exact (hbase _ _).mpr h
      · intro b
        have hb : Fin.natAdd 15 b=(15:Fin 16) := by fin_cases b;decide
        rw [hb,hwL,h15]
        refine Fin.addCases (m:=6) (n:=9) (motive:=fun a=>C.Adj (g a) y→c6_edgeOne k m (Fin.castAdd 1 a) 15=true) ?_ ?_ a
        · intro i h
          exact (c6_edgeOne_core k m i).mpr ((hk i).mp h.symm)
        · intro j h
          rw [c6_edgeOne_S]
          exact (hm j).mpr h.symm
    have hEdge (i j : Fin 16) : C.Adj (w i) (w j)→c6_edgeOne k m i j=true := by
      refine Fin.addCases (motive:=fun i=>C.Adj (w i) (w j)→c6_edgeOne k m i j=true) ?_ ?_ i
      · exact fun a=>hL a j
      · intro a
        refine Fin.addCases (motive:=fun j=>C.Adj (w (Fin.natAdd 15 a)) (w j)→c6_edgeOne k m (Fin.natAdd 15 a) j=true) ?_ ?_ j
        · intro b h
          rw [c6_edgeOne_symm]
          exact hL b _ h.symm
        · intro b h
          rw [hwR,hwR] at h
          exact (h.ne rfl).elim
    obtain ⟨n,hi,hm'⟩:=c6_one_complete k m hgate
    let f (i : Fin 11) := w (c6_decodeOne n i.val)
    have hf : Function.Injective f := w.injective.comp hi
    refine ⟨⟨⟨f,?_⟩,hf⟩⟩
    intro i j hij
    refine (compl_adj C _ _).mpr ⟨fun hh=>hij.1 (hf hh),?_⟩
    intro hadj
    exact Bool.noConfusion (hij.2.symm.trans (hm' i j (hEdge _ _ hadj)))
  exact c6_lift_one

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_lift_mask :
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  ∀ {n : Nat} (C : SimpleGraph (Fin 21)) (g : Fin n ↪ Fin 21)
      (ed : Fin n→Fin n→Bool) (f : Fin 11→Fin n) (hi : Function.Injective f)
      (hm : ∀ i j : Fin 11, ed (f i) (f j)=true→f5_mask i j=true)
      (he : ∀ i j,C.Adj (g i) (g j)→ed i j=true), target ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  have c6_lift_mask {n : Nat} (C : SimpleGraph (Fin 21)) (g : Fin n ↪ Fin 21)
      (ed : Fin n→Fin n→Bool) (f : Fin 11→Fin n) (hi : Function.Injective f)
      (hm : ∀ i j : Fin 11, ed (f i) (f j)=true→f5_mask i j=true)
      (he : ∀ i j,C.Adj (g i) (g j)→ed i j=true) : target ⊑ Cᶜ := by
    let p := g ∘ f
    have hp : Function.Injective p := g.injective.comp hi
    refine ⟨⟨⟨p,?_⟩,hp⟩⟩
    intro i j hij
    refine (compl_adj C _ _).mpr ⟨fun h=>hij.1 (hp h),?_⟩
    intro hadj
    exact Bool.noConfusion (hij.2.symm.trans (hm i j (he _ _ hadj)))
  exact @c6_lift_mask

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_twin_inj :
  let c6_twinMap (k : Fin 6) (i : Fin 11) : Fin 17 :=
    Fin.ofNat 17 ((![7044755784941999,10531136466207183,7044620562645391,10531203979887023,7044688076227023,10531274909729167] k : Nat)/32^i.val%32)
  ∀ (k : Fin 6), Function.Injective (c6_twinMap k) := by
  let c6_twinMap (k : Fin 6) (i : Fin 11) : Fin 17 :=
    Fin.ofNat 17 ((![7044755784941999,10531136466207183,7044620562645391,10531203979887023,7044688076227023,10531274909729167] k : Nat)/32^i.val%32)
  have c6_twin_inj (k : Fin 6) : Function.Injective (c6_twinMap k) := closed_cycle_twin_crown.1 k
  exact c6_twin_inj

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_twin_ok :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  let c6_twinMap (k : Fin 6) (i : Fin 11) : Fin 17 :=
    Fin.ofNat 17 ((![7044755784941999,10531136466207183,7044620562645391,10531203979887023,7044688076227023,10531274909729167] k : Nat)/32^i.val%32)
  ∀ (k : Fin 6) (i j : Fin 11), c6_edgeTwin k (c6_twinMap k i) (c6_twinMap k j)=true → f5_mask i j=true := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  let c6_twinMap (k : Fin 6) (i : Fin 11) : Fin 17 :=
    Fin.ofNat 17 ((![7044755784941999,10531136466207183,7044620562645391,10531203979887023,7044688076227023,10531274909729167] k : Nat)/32^i.val%32)
  have c6_twin_ok (k : Fin 6) (i j : Fin 11) : c6_edgeTwin k (c6_twinMap k i) (c6_twinMap k j)=true → f5_mask i j=true := closed_cycle_twin_crown.2.1 k i j
  exact c6_twin_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_twin_symm :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  ∀ (k : Fin 6) (i j : Fin 17), c6_edgeTwin k i j=c6_edgeTwin k j i := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  have c6_twin_symm (k : Fin 6) (i j : Fin 17) : c6_edgeTwin k i j=c6_edgeTwin k j i := by unfold c6_edgeTwin; rw [min_comm i j,max_comm i j]
  exact c6_twin_symm

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_twin_base :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  ∀ (k : Fin 6) (i j : Fin 15), c6_edgeTwin k (Fin.castAdd 2 i) (Fin.castAdd 2 j)=c6_baseEdge i j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  have c6_twin_base (k : Fin 6) (i j : Fin 15) : c6_edgeTwin k (Fin.castAdd 2 i) (Fin.castAdd 2 j)=c6_baseEdge i j := closed_cycle_twin_crown.2.2.1 k i j
  exact c6_twin_base

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_twin_core :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  ∀ (k i : Fin 6) (j : Fin 2), c6_edgeTwin k (Fin.castAdd 2 (Fin.castAdd 9 i)) (Fin.natAdd 15 j)=true ↔ i=k := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  have c6_twin_core (k i : Fin 6) (j : Fin 2) : c6_edgeTwin k (Fin.castAdd 2 (Fin.castAdd 9 i)) (Fin.natAdd 15 j)=true ↔ i=k := closed_cycle_twin_crown.2.2.2.1 k i j
  exact c6_twin_core

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_twin_S :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  ∀ (k : Fin 6) (i : Fin 9) (j : Fin 2), c6_edgeTwin k (Fin.castAdd 2 (Fin.natAdd 6 i)) (Fin.natAdd 15 j)=true ↔ c6_coreS k i=false := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  have c6_twin_S (k : Fin 6) (i : Fin 9) (j : Fin 2) : c6_edgeTwin k (Fin.castAdd 2 (Fin.natAdd 6 i)) (Fin.natAdd 15 j)=true ↔ c6_coreS k i=false := closed_cycle_twin_crown.2.2.2.2.1 k i j
  exact c6_twin_S

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_lift_twins :
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  ∀ (C : SimpleGraph (Fin 21)) (g : Fin 15 ↪ Fin 21)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (z : Fin 2 ↪ Fin 21) (hz : ∀ i j,g i≠z j)
      (k : Fin 6)
      (hcore : ∀ i : Fin 6,∀ j : Fin 2,C.Adj (z j) (g (Fin.castAdd 9 i))→i=k)
      (hS : ∀ i : Fin 9,∀ j : Fin 2,C.Adj (z j) (g (Fin.natAdd 6 i))→c6_coreS k i=false)
      (hZ : ∀ i j : Fin 2,¬ C.Adj (z i) (z j)), target ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_edgeTwin (k : Fin 6) (i j : Fin 17) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<15 then c6_baseEdge (Fin.ofNat 15 a) (Fin.ofNat 15 b)
    else if a<6 then decide (a=k.val)
    else if a<15 then !c6_coreS k (Fin.ofNat 9 (a-6))
    else false
  let c6_twinMap (k : Fin 6) (i : Fin 11) : Fin 17 :=
    Fin.ofNat 17 ((![7044755784941999,10531136466207183,7044620562645391,10531203979887023,7044688076227023,10531274909729167] k : Nat)/32^i.val%32)
  have c6_join_left : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin a), c6_joinEmb x y hd (Fin.castAdd b i)=x i := packed_c6_join_left
  have c6_join_right : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin b), c6_joinEmb x y hd (Fin.natAdd a i)=y i := packed_c6_join_right
  have c6_lift_mask : ∀ {n : Nat} (C : SimpleGraph (Fin 21)) (g : Fin n ↪ Fin 21)
      (ed : Fin n→Fin n→Bool) (f : Fin 11→Fin n) (hi : Function.Injective f)
      (hm : ∀ i j : Fin 11, ed (f i) (f j)=true→f5_mask i j=true)
      (he : ∀ i j,C.Adj (g i) (g j)→ed i j=true), target ⊑ Cᶜ := packed_c6_lift_mask
  have c6_twin_inj : ∀ (k : Fin 6), Function.Injective (c6_twinMap k) := packed_c6_twin_inj
  have c6_twin_ok : ∀ (k : Fin 6) (i j : Fin 11), c6_edgeTwin k (c6_twinMap k i) (c6_twinMap k j)=true → f5_mask i j=true := packed_c6_twin_ok
  have c6_twin_symm : ∀ (k : Fin 6) (i j : Fin 17), c6_edgeTwin k i j=c6_edgeTwin k j i := packed_c6_twin_symm
  have c6_twin_base : ∀ (k : Fin 6) (i j : Fin 15), c6_edgeTwin k (Fin.castAdd 2 i) (Fin.castAdd 2 j)=c6_baseEdge i j := packed_c6_twin_base
  have c6_twin_core : ∀ (k i : Fin 6) (j : Fin 2), c6_edgeTwin k (Fin.castAdd 2 (Fin.castAdd 9 i)) (Fin.natAdd 15 j)=true ↔ i=k := packed_c6_twin_core
  have c6_twin_S : ∀ (k : Fin 6) (i : Fin 9) (j : Fin 2), c6_edgeTwin k (Fin.castAdd 2 (Fin.natAdd 6 i)) (Fin.natAdd 15 j)=true ↔ c6_coreS k i=false := packed_c6_twin_S
  have c6_lift_twins (C : SimpleGraph (Fin 21)) (g : Fin 15 ↪ Fin 21)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (z : Fin 2 ↪ Fin 21) (hz : ∀ i j,g i≠z j)
      (k : Fin 6)
      (hcore : ∀ i : Fin 6,∀ j : Fin 2,C.Adj (z j) (g (Fin.castAdd 9 i))→i=k)
      (hS : ∀ i : Fin 9,∀ j : Fin 2,C.Adj (z j) (g (Fin.natAdd 6 i))→c6_coreS k i=false)
      (hZ : ∀ i j : Fin 2,¬ C.Adj (z i) (z j)) : target ⊑ Cᶜ := by
    let w := c6_joinEmb g z hz
    have hL (i : Fin 15) : w (Fin.castAdd 2 i)=g i := c6_join_left g z hz i
    have hR (i : Fin 2) : w (Fin.natAdd 15 i)=z i := c6_join_right g z hz i
    have he (i : Fin 15) (j : Fin 17) : C.Adj (w (Fin.castAdd 2 i)) (w j)→c6_edgeTwin k (Fin.castAdd 2 i) j=true := by
      refine Fin.addCases (motive:=fun j=>C.Adj (w (Fin.castAdd 2 i)) (w j)→c6_edgeTwin k (Fin.castAdd 2 i) j=true) ?_ ?_ j
      · intro a h
        rw [hL,hL] at h
        rw [c6_twin_base]
        exact (hbase _ _).mpr h
      · intro b
        rw [hL,hR]
        refine Fin.addCases (m:=6) (n:=9) (motive:=fun i=>C.Adj (g i) (z b)→c6_edgeTwin k (Fin.castAdd 2 i) (Fin.natAdd 15 b)=true) ?_ ?_ i
        · intro a ha;exact (c6_twin_core k a b).mpr (hcore a b ha.symm)
        · intro a ha;exact (c6_twin_S k a b).mpr (hS a b ha.symm)
    apply c6_lift_mask C w (c6_edgeTwin k) (c6_twinMap k) (c6_twin_inj k) (c6_twin_ok k)
    intro i j
    refine Fin.addCases (motive:=fun i=>C.Adj (w i) (w j)→c6_edgeTwin k i j=true) ?_ ?_ i
    · exact fun a=>he a j
    · intro a
      refine Fin.addCases (motive:=fun j=>C.Adj (w (Fin.natAdd 15 a)) (w j)→c6_edgeTwin k (Fin.natAdd 15 a) j=true) ?_ ?_ j
      · intro b h;rw [c6_twin_symm];exact he b _ h.symm
      · intro b h;rw [hR,hR] at h;exact (hZ a b h).elim
  exact c6_lift_twins

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_extend_matching :
  ∀ (R : Fin 6→Fin 6→Prop)
      (hleft : ∀ i j k,R i j→R i k→j=k)
      (hright : ∀ i j k,R i k→R j k→i=j), ∃ p : Equiv.Perm (Fin 6), ∀ i j,R i j→p i=j := by
  have c6_extend_matching (R : Fin 6→Fin 6→Prop)
      (hleft : ∀ i j k,R i j→R i k→j=k)
      (hright : ∀ i j k,R i k→R j k→i=j) :
      ∃ p : Equiv.Perm (Fin 6), ∀ i j,R i j→p i=j := by
    classical
    let P := fun i : Fin 6=>∃ j,R i j
    let Q := fun j : Fin 6=>∃ i,R i j
    let f : {i // P i}→{j // Q j} := fun i=>⟨Classical.choose i.property,⟨i,Classical.choose_spec i.property⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨?_,?_⟩
      · intro i j h
        apply Subtype.ext
        have he : (f i).val=(f j).val := congrArg Subtype.val h
        exact hright i j (f i) (Classical.choose_spec i.property)
          (he.symm ▸ Classical.choose_spec j.property)
      · intro j
        obtain ⟨i,hi⟩:=j.property
        let a : {i // P i} := ⟨i,⟨j,hi⟩⟩
        refine ⟨a,Subtype.ext ?_⟩
        exact hleft i (f a) j (Classical.choose_spec a.property) hi
    let e := Equiv.ofBijective f hf
    refine ⟨e.extendSubtype,?_⟩
    intro i j hij
    have hi : P i := ⟨j,hij⟩
    rw [e.extendSubtype_apply_of_mem i hi]
    exact hleft i _ j (Classical.choose_spec hi) hij
  exact c6_extend_matching

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_crown_inj :
  let c6_crownMap (i : Fin 11) : Fin 12 := Fin.ofNat 12 (7302406699041/16^i.val%16)
  Function.Injective c6_crownMap := by
  let c6_crownMap (i : Fin 11) : Fin 12 := Fin.ofNat 12 (7302406699041/16^i.val%16)
  have c6_crown_inj : Function.Injective c6_crownMap := closed_cycle_twin_crown.2.2.2.2.2.1
  exact c6_crown_inj

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_crown_ok :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  let c6_crownMap (i : Fin 11) : Fin 12 := Fin.ofNat 12 (7302406699041/16^i.val%16)
  ∀ (i j : Fin 11), c6_edgeCrown (c6_crownMap i) (c6_crownMap j)=true→f5_mask i j=true := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  let c6_crownMap (i : Fin 11) : Fin 12 := Fin.ofNat 12 (7302406699041/16^i.val%16)
  have c6_crown_ok (i j : Fin 11) : c6_edgeCrown (c6_crownMap i) (c6_crownMap j)=true→f5_mask i j=true := closed_cycle_twin_crown.2.2.2.2.2.2.1 i j
  exact c6_crown_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_crown_symm :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  ∀ (i j : Fin 12), c6_edgeCrown i j=c6_edgeCrown j i := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  have c6_crown_symm (i j : Fin 12) : c6_edgeCrown i j=c6_edgeCrown j i := by unfold c6_edgeCrown; rw [min_comm i j,max_comm i j]
  exact c6_crown_symm

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_crown_base :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  ∀ (i j : Fin 6), c6_edgeCrown (Fin.castAdd 6 i) (Fin.castAdd 6 j)=c6_cyc i j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  have c6_crown_base (i j : Fin 6) : c6_edgeCrown (Fin.castAdd 6 i) (Fin.castAdd 6 j)=c6_cyc i j := closed_cycle_twin_crown.2.2.2.2.2.2.2.1 i j
  exact c6_crown_base

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_crown_cross :
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  ∀ (i j : Fin 6), c6_edgeCrown (Fin.castAdd 6 i) (Fin.natAdd 6 j)=true↔i=j := by
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  have c6_crown_cross (i j : Fin 6) : c6_edgeCrown (Fin.castAdd 6 i) (Fin.natAdd 6 j)=true↔i=j := closed_cycle_twin_crown.2.2.2.2.2.2.2.2 i j
  exact c6_crown_cross

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_lift_crown :
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  ∀ (C : SimpleGraph (Fin 21)) (x y : Fin 6 ↪ Fin 21)
      (hxy : ∀ i j,x i≠y j)
      (hc : ∀ i j,C.Adj (x i) (x j)→c6_cyc i j=true)
      (hy : ∀ i j,¬C.Adj (y i) (y j))
      (hl : ∀ i j k,C.Adj (x i) (y j)→C.Adj (x i) (y k)→j=k)
      (hr : ∀ i j k,C.Adj (x i) (y k)→C.Adj (x j) (y k)→i=j), target ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_joinEmb {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) : Fin (a+b) ↪ Fin 21 := by
    let f : Fin (a+b)→Fin 21 := Fin.addCases x y
    have hL (i : Fin a) : f (Fin.castAdd b i)=x i := Fin.addCases_left _
    have hR (i : Fin b) : f (Fin.natAdd a i)=y i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (motive:=fun i=>f i=f j → i=j) ?_ ?_ i
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd b u)=f j → Fin.castAdd b u=j) ?_ ?_ j
      · intro v h
        rw [hL,hL] at h
        exact congrArg (Fin.castAdd b) (x.injective h)
      · intro v h
        rw [hL,hR] at h
        exact (hd u v h).elim
    · intro u
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd a u)=f j → Fin.natAdd a u=j) ?_ ?_ j
      · intro v h
        rw [hR,hL] at h
        exact (hd v u h.symm).elim
      · intro v h
        rw [hR,hR] at h
        exact congrArg (Fin.natAdd a) (y.injective h)
  let c6_edgeCrown (i j : Fin 12) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then decide (b=6+a)
    else false
  let c6_crownMap (i : Fin 11) : Fin 12 := Fin.ofNat 12 (7302406699041/16^i.val%16)
  have c6_join_left : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin a), c6_joinEmb x y hd (Fin.castAdd b i)=x i := packed_c6_join_left
  have c6_join_right : ∀ {a b : Nat} (x : Fin a ↪ Fin 21) (y : Fin b ↪ Fin 21)
      (hd : ∀ i j,x i≠y j) (i : Fin b), c6_joinEmb x y hd (Fin.natAdd a i)=y i := packed_c6_join_right
  have c6_lift_mask : ∀ {n : Nat} (C : SimpleGraph (Fin 21)) (g : Fin n ↪ Fin 21)
      (ed : Fin n→Fin n→Bool) (f : Fin 11→Fin n) (hi : Function.Injective f)
      (hm : ∀ i j : Fin 11, ed (f i) (f j)=true→f5_mask i j=true)
      (he : ∀ i j,C.Adj (g i) (g j)→ed i j=true), target ⊑ Cᶜ := packed_c6_lift_mask
  have c6_extend_matching : ∀ (R : Fin 6→Fin 6→Prop)
      (hleft : ∀ i j k,R i j→R i k→j=k)
      (hright : ∀ i j k,R i k→R j k→i=j), ∃ p : Equiv.Perm (Fin 6), ∀ i j,R i j→p i=j := packed_c6_extend_matching
  have c6_crown_inj : Function.Injective c6_crownMap := packed_c6_crown_inj
  have c6_crown_ok : ∀ (i j : Fin 11), c6_edgeCrown (c6_crownMap i) (c6_crownMap j)=true→f5_mask i j=true := packed_c6_crown_ok
  have c6_crown_symm : ∀ (i j : Fin 12), c6_edgeCrown i j=c6_edgeCrown j i := packed_c6_crown_symm
  have c6_crown_base : ∀ (i j : Fin 6), c6_edgeCrown (Fin.castAdd 6 i) (Fin.castAdd 6 j)=c6_cyc i j := packed_c6_crown_base
  have c6_crown_cross : ∀ (i j : Fin 6), c6_edgeCrown (Fin.castAdd 6 i) (Fin.natAdd 6 j)=true↔i=j := packed_c6_crown_cross
  have c6_lift_crown (C : SimpleGraph (Fin 21)) (x y : Fin 6 ↪ Fin 21)
      (hxy : ∀ i j,x i≠y j)
      (hc : ∀ i j,C.Adj (x i) (x j)→c6_cyc i j=true)
      (hy : ∀ i j,¬C.Adj (y i) (y j))
      (hl : ∀ i j k,C.Adj (x i) (y j)→C.Adj (x i) (y k)→j=k)
      (hr : ∀ i j k,C.Adj (x i) (y k)→C.Adj (x j) (y k)→i=j) :
      target ⊑ Cᶜ := by
    obtain ⟨p,hp⟩:=c6_extend_matching (fun i j=>C.Adj (x i) (y j)) hl hr
    let z := p.toEmbedding.trans y
    have hxz (i j : Fin 6) : x i≠z j := hxy i (p j)
    let w := c6_joinEmb x z hxz
    have hL (i : Fin 6) : w (Fin.castAdd 6 i)=x i := c6_join_left x z hxz i
    have hR (i : Fin 6) : w (Fin.natAdd 6 i)=y (p i) := c6_join_right x z hxz i
    have he (i : Fin 6) (j : Fin 12) : C.Adj (w (Fin.castAdd 6 i)) (w j)→c6_edgeCrown (Fin.castAdd 6 i) j=true := by
      refine Fin.addCases (motive:=fun j=>C.Adj (w (Fin.castAdd 6 i)) (w j)→c6_edgeCrown (Fin.castAdd 6 i) j=true) ?_ ?_ j
      · intro a h
        rw [hL,hL] at h
        rw [c6_crown_base]
        exact hc i a h
      · intro a h
        rw [hL,hR] at h
        exact (c6_crown_cross i a).mpr (p.injective (hp i (p a) h))
    apply c6_lift_mask C w c6_edgeCrown c6_crownMap c6_crown_inj c6_crown_ok
    intro i j
    refine Fin.addCases (motive:=fun i=>C.Adj (w i) (w j)→c6_edgeCrown i j=true) ?_ ?_ i
    · exact fun a=>he a j
    · intro a
      refine Fin.addCases (motive:=fun j=>C.Adj (w (Fin.natAdd 6 a)) (w j)→c6_edgeCrown (Fin.natAdd 6 a) j=true) ?_ ?_ j
      · intro b h;rw [c6_crown_symm];exact he b _ h.symm
      · intro b h;rw [hR,hR] at h;exact (hy _ _ h).elim
  exact c6_lift_crown

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_c6_cycle_embeds :
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)), target ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let c6_side (i : Fin 6) : Bool := i.val%2==0
  let c6_baseEdge (i j : Fin 15) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if b<6 then c6_cyc (Fin.ofNat 6 a) (Fin.ofNat 6 b)
    else if a<6 then
      if b<9 then c6_side (Fin.ofNat 6 a)
      else if b<12 then !c6_side (Fin.ofNat 6 a)
      else decide (a%3=b-12)
    else false
  let c6_memS (m : Fin 512) (j : Fin 9) : Bool := m.val.testBit j.val
  let c6_coreS (k : Fin 6) (j : Fin 9) : Bool := c6_baseEdge (Fin.castAdd 9 k) (Fin.natAdd 6 j)
  let c6_size (m : Fin 512) : Nat := (univ.filter (fun j : Fin 9=>c6_memS m j=true)).card
  let c6_admissible (m : Fin 512) : Bool :=
    decide (4 ≤ c6_size m) && decide (∀ k : Fin 6, ∃ j : Fin 9, c6_memS m j≠c6_coreS k j)
  let c6_compatible (m : Fin 512) (k : Fin 6) : Bool :=
    decide (∀ j : Fin 9, c6_memS m j=true→c6_coreS k j=false)
  let c6_antiSize (m : Fin 512) : Nat := (univ.filter (fun j : Fin 3=>c6_memS m (Fin.natAdd 6 j)=true)).card
  let c6_allCommon (m : Fin 512) : Bool := decide (∀ j : Fin 6,c6_memS m (Fin.castAdd 3 j)=true)
  let c6_gate (k : Fin 7) (m : Fin 512) : Bool :=
    c6_admissible m && if k.val=6 then decide (c6_antiSize m≤1) && !c6_allCommon m
      else decide (c6_size m=4) && c6_compatible m (Fin.ofNat 6 k.val)
  let c6_setS (m : Fin 512) : Finset (Fin 9) := univ.filter (fun j=>c6_memS m j=true)
  have c6_core_exact : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)), ∀ i j,c6_cyc i j=true ↔ C.Adj (x i) (x j) := packed_c6_core_exact
  have c6_actual_base : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)), ∃ g : Fin 15 ↪ Fin 21, (∀ i : Fin 6,g (Fin.castAdd 9 i)=x i) ∧
        (∀ i : Fin 9,g (Fin.natAdd 6 i)∈S) ∧
        ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j) := packed_c6_actual_base
  have c6_failure_leaf_card : ∀ (m : Fin 512) (i : Fin 6), c6_admissible m=true → c6_compatible m i=true → c6_gate (Fin.castAdd 1 i) m=false →
        ∀ j : Fin 9,c6_memS m j= !c6_coreS i j := packed_c6_failure_leaf_card
  have c6_fail_none_pair : ∀ (m n : Fin 512) (hm : c6_admissible m=true) (hn : c6_admissible n=true)
      (hmf : c6_gate 6 m=false) (hnf : c6_gate 6 n=false), ¬Disjoint (c6_setS m) (c6_setS n) := packed_c6_fail_none_pair
  have c6_fail_leaf_pair : ∀ (m n : Fin 512) (i : Fin 6) (hm : c6_admissible m=true)
      (hmi : c6_compatible m i=true) (hmf : c6_gate (Fin.castAdd 1 i) m=false)
      (hn : c6_admissible n=true), ¬Disjoint (c6_setS m) (c6_setS n) := packed_c6_fail_leaf_pair
  have c6_outside_profile : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (g : Fin 15 ↪ Fin 21) (hcore : ∀ i : Fin 6,g (Fin.castAdd 9 i)∉S)
      (hSg : ∀ i : Fin 9,g (Fin.natAdd 6 i)∈S)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (y : Fin 21) (hy : y∉S) (hyc : ∀ i : Fin 6,y≠g (Fin.castAdd 9 i)), ∃ (k : Fin 7) (m : Fin 512), c6_admissible m=true ∧
        (∀ j : Fin 9,c6_memS m j=true ↔ C.Adj y (g (Fin.natAdd 6 j))) ∧
        (∀ i : Fin 6,C.Adj y (g (Fin.castAdd 9 i)) ↔ i.val=k.val) ∧
        (∀ i : Fin 6,k.val=i.val→c6_compatible m i=true) := packed_c6_outside_profile
  have c6_lift_one : ∀ (C : SimpleGraph (Fin 21)) (g : Fin 15 ↪ Fin 21)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (y : Fin 21) (hy : ∀ i : Fin 15,g i≠y)
      (k : Fin 7) (m : Fin 512)
      (hm : ∀ j : Fin 9,c6_memS m j=true ↔ C.Adj y (g (Fin.natAdd 6 j)))
      (hk : ∀ i : Fin 6,C.Adj y (g (Fin.castAdd 9 i)) ↔ i.val=k.val)
      (hgate : c6_gate k m=true), target ⊑ Cᶜ := packed_c6_lift_one
  have c6_lift_twins : ∀ (C : SimpleGraph (Fin 21)) (g : Fin 15 ↪ Fin 21)
      (hbase : ∀ i j,c6_baseEdge i j=true ↔ C.Adj (g i) (g j))
      (z : Fin 2 ↪ Fin 21) (hz : ∀ i j,g i≠z j)
      (k : Fin 6)
      (hcore : ∀ i : Fin 6,∀ j : Fin 2,C.Adj (z j) (g (Fin.castAdd 9 i))→i=k)
      (hS : ∀ i : Fin 9,∀ j : Fin 2,C.Adj (z j) (g (Fin.natAdd 6 i))→c6_coreS k i=false)
      (hZ : ∀ i j : Fin 2,¬ C.Adj (z i) (z j)), target ⊑ Cᶜ := packed_c6_lift_twins
  have c6_lift_crown : ∀ (C : SimpleGraph (Fin 21)) (x y : Fin 6 ↪ Fin 21)
      (hxy : ∀ i j,x i≠y j)
      (hc : ∀ i j,C.Adj (x i) (x j)→c6_cyc i j=true)
      (hy : ∀ i j,¬C.Adj (y i) (y j))
      (hl : ∀ i j k,C.Adj (x i) (y j)→C.Adj (x i) (y k)→j=k)
      (hr : ∀ i j k,C.Adj (x i) (y k)→C.Adj (x j) (y k)→i=j), target ⊑ Cᶜ := packed_c6_lift_crown
  have c6_cycle_embeds (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j,c6_cyc i j=true→C.Adj (x i) (x j)) : target ⊑ Cᶜ := by
    classical
    obtain ⟨g,hgx,hgs,hbase⟩:=c6_actual_base C ht hα S hS hI hg x hx hc
    let T := (univ : Finset (Fin 21))\S
    let X := univ.image x
    let U := T\X
    have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
    have hX : X.card=6 := by simp [X,card_image_of_injective _ x.injective]
    have hXT : X⊆T := by
      intro a ha;obtain ⟨i,_,rfl⟩:=mem_image.mp ha
      exact mem_sdiff.mpr ⟨mem_univ _,(hx i).1⟩
    have hU : U.card=6 := by rw [card_sdiff_of_subset hXT,hT,hX]
    have huS (u : U) : (u:Fin 21)∉S := (mem_sdiff.mp (mem_sdiff.mp u.property).1).2
    have huX (u : U) (i : Fin 6) : (u:Fin 21)≠x i := by
      intro h
      exact (mem_sdiff.mp u.property).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    have hgcore (i : Fin 6) : g (Fin.castAdd 9 i)∉S := by rw [hgx];exact (hx i).1
    have hgu (u : U) (i : Fin 15) : g i≠(u:Fin 21) := by
      refine Fin.addCases (m:=6) (n:=9) (motive:=fun i=>g i≠(u:Fin 21)) ?_ ?_ i
      · intro j;rw [hgx];exact (huX u j).symm
      · intro j h;exact huS u (h ▸ hgs j)
    have hp (u : U) := c6_outside_profile C ht hα S hS hI hg g hgcore hgs hbase u (huS u)
      (fun i=>(hgu u (Fin.castAdd 9 i)).symm)
    choose k m hm hmem hcore hcompat using hp
    by_contra hno
    have hf (u : U) : c6_gate (k u) (m u)=false := by
      by_contra hh
      have he : c6_gate (k u) (m u)=true := by cases e:c6_gate (k u) (m u) <;> simp_all
      exact hno (c6_lift_one C g hbase u (hgu u) (k u) (m u) (hmem u) (hcore u) he)
    have hUU (u v : U) : ¬C.Adj (u:Fin 21) (v:Fin 21) := by
      intro hadj
      have hd : Disjoint (c6_setS (m u)) (c6_setS (m v)) := by
        apply Finset.disjoint_left.mpr
        intro j hj hl
        exact (C.isIndepSet_neighborSet_of_triangleFree ht (g (Fin.natAdd 6 j)))
          ((hmem u j).mp (mem_filter.mp hj).2).symm
          ((hmem v j).mp (mem_filter.mp hl).2).symm hadj.ne hadj
      by_cases hu : k u=6
      · by_cases hv : k v=6
        · have hfu := hf u;have hfv := hf v
          rw [hu] at hfu;rw [hv] at hfv
          exact c6_fail_none_pair _ _ (hm u) (hm v) hfu hfv hd
        · let j : Fin 6 := ⟨(k v).val,by
            have h1 : (k v).val≠6 := fun h=>hv (Fin.ext h)
            omega⟩
          have hj : k v=Fin.castAdd 1 j := by apply Fin.ext;rfl
          have hfv:=hf v;rw [hj] at hfv
          exact c6_fail_leaf_pair _ _ j (hm v) (hcompat v j rfl) hfv (hm u) hd.symm
      · let j : Fin 6 := ⟨(k u).val,by
          have h1 : (k u).val≠6 := fun h=>hu (Fin.ext h)
          omega⟩
        have hj : k u=Fin.castAdd 1 j := by apply Fin.ext;rfl
        have hfu:=hf u;rw [hj] at hfu
        exact c6_fail_leaf_pair _ _ j (hm u) (hcompat u j rfl) hfu (hm v) hd
    have hright (u : U) (i j : Fin 6) (hi : C.Adj (x i) (u:Fin 21)) (hj : C.Adj (x j) (u:Fin 21)) : i=j := by
      have he := (hcore u i).mp (by rw [hgx];exact hi.symm)
      have hf' := (hcore u j).mp (by rw [hgx];exact hj.symm)
      exact Fin.ext (he.trans hf'.symm)
    have hleft (i : Fin 6) (u v : U) (hu : C.Adj (x i) (u:Fin 21)) (hv : C.Adj (x i) (v:Fin 21)) : u=v := by
      by_contra hne
      have hval : (u:Fin 21)≠(v:Fin 21) := Subtype.val_injective.ne hne
      let z : Fin 2 ↪ Fin 21 := ⟨![u.val,v.val],by
        intro a b h
        fin_cases a <;> fin_cases b
        · rfl
        · exact (hval h).elim
        · exact (hval h.symm).elim
        · rfl⟩
      have hz (a : Fin 15) (b : Fin 2) : g a≠z b := by
        fin_cases b
        · exact hgu u a
        · exact hgu v a
      have hku : k u=Fin.castAdd 1 i := by apply Fin.ext;exact ((hcore u i).mp (by rw [hgx];exact hu.symm)).symm
      have hkv : k v=Fin.castAdd 1 i := by apply Fin.ext;exact ((hcore v i).mp (by rw [hgx];exact hv.symm)).symm
      have hfu := hf u;rw [hku] at hfu
      have hfv := hf v;rw [hkv] at hfv
      have hmu := c6_failure_leaf_card _ i (hm u) (hcompat u i (congrArg Fin.val hku)) hfu
      have hmv := c6_failure_leaf_card _ i (hm v) (hcompat v i (congrArg Fin.val hkv)) hfv
      have hcore' (j : Fin 6) (b : Fin 2) : C.Adj (z b) (g (Fin.castAdd 9 j))→j=i := by
        fin_cases b
        · intro h;have he :=(hcore u j).mp h;rw [hku] at he;exact Fin.ext he
        · intro h;have he :=(hcore v j).mp h;rw [hkv] at he;exact Fin.ext he
      have hS' (j : Fin 9) (b : Fin 2) : C.Adj (z b) (g (Fin.natAdd 6 j))→c6_coreS i j=false := by
        fin_cases b
        · intro h;have he :=(hmem u j).mpr h;rw [hmu] at he;cases h':c6_coreS i j
          · rfl
          · rw [h'] at he;exact Bool.noConfusion he
        · intro h;have he :=(hmem v j).mpr h;rw [hmv] at he;cases h':c6_coreS i j
          · rfl
          · rw [h'] at he;exact Bool.noConfusion he
      have hZ (a b : Fin 2) : ¬C.Adj (z a) (z b) := by
        fin_cases a <;> fin_cases b
        · exact hUU u u
        · exact hUU u v
        · exact hUU v u
        · exact hUU v v
      exact hno (c6_lift_twins C g hbase z hz i hcore' hS' hZ)
    let E : Fin 6 ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe];exact hU.symm)
    let y : Fin 6 ↪ Fin 21 := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hxy (i j : Fin 6) : x i≠y j := (huX (E j) i).symm
    have hc' := c6_core_exact C ht hα S hS hI hg x hx hc
    exact hno (c6_lift_crown C x y hxy (fun i j=> (hc' i j).mpr)
      (fun i j=>hUU (E i) (E j))
      (fun i j k hj hk=>E.injective (hleft i (E j) (E k) hj hk))
      (fun i j k hj hk=>hright (E k) i j hj hk))
  exact c6_cycle_embeds

theorem cycle_gate (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hgate : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬
      (let x := (S.filter (C.Adj a)).card
       let y := (S.filter (C.Adj b)).card
       let d := (S.filter (fun u=>C.Adj a u ∧ C.Adj b u)).card
       (x≤3 ∧ y≤3) ∨ (decide (C.Adj a b)=false ∧
         ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨ (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨ (x=4 ∧ y=4 ∧ d=4)))))
    (x : Fin 6 ↪ Fin 21)
    (hx : ∀ i, x i∉S ∧ (∃ b∈(univ : Finset (Fin 21))\S,∃ c∈(univ : Finset (Fin 21))\S,
      b≠c ∧ C.Adj (x i) b ∧ C.Adj (x i) c))
    (hc : ∀ i j : Fin 6, ((i.val+1)%6==j.val || (j.val+1)%6==i.val)=true→C.Adj (x i) (x j)) :
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  classical
  have hall (a b : Fin 21) (ha : a∉S) (hb : b∉S) (hab : a≠b) : ¬graphGate C S a b := by
    intro hg
    exact hgate a b ha hb hab hg
  exact packed_c6_cycle_embeds C ht hα S hS hI hall x hx hc

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_old_encode :
  let f5_rawEncode (p : Fin 10→Bool) : Fin 1024 :=
    Fin.ofNat 1024 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0))
  ∀ (p : Fin 10→Bool) (i : Fin 10), (f5_rawEncode p).val.testBit i.val=p i := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk0 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[288896,288897,288001,288898,279937,281730,273666,288899,214529,217218,209154,231555,143746,167043,101635,288900,286993,288786,287778,288906,288901,288902,288006,288906,231557,231558,230662,288906,288903,288904,288008,288906,278929,281618,281733,281734,279602,281738,279942,281738,167045,167046,281735,281736,165254,281738,279944,281738,265490,288787,286998,288906,278934,281738,288011,288906,217111,217112,288905,288906,281737,281738,288011,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (0*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk1 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[213521,217106,217221,217222,159877,159878,217223,217224,214082,217226,214534,217226,157190,217226,214536,217226,200978,231443,229654,288906,281623,281624,231561,288906,213526,217226,230667,288906,217225,217226,230667,288906,135570,166931,288791,288792,164246,281738,167049,281738,156182,217226,159881,217226,165259,281738,165259,281738,36115,288788,287000,288906,278936,281738,288011,288906,213528,217226,230667,288906,165259,281738,288011,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (1*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk2 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[270753,273669,273442,273670,272434,272774,273674,273674,101637,273671,101638,273672,100742,272776,273674,273674,265378,265494,287779,288906,270758,288907,273674,288906,208935,288009,208936,288906,273673,288907,273674,288906,264370,264598,263590,281739,279603,281738,273674,281738,143415,279945,272777,281739,143416,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,265498,288906,265498,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (2*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk3 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[36117,265495,200871,287001,135351,278937,273674,273674,68935,217226,205353,217226,139833,217226,273674,217226,36118,265496,200872,288906,264601,288907,273674,288906,198185,217226,230667,288906,272780,217226,273674,288906,35222,264600,265497,281739,135352,281738,273674,281738,132665,217226,273676,217226,165259,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,265498,288906,265498,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (3*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk4 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[205345,209157,208930,209158,94469,209159,94470,209160,206914,207366,209162,209162,92678,207368,209162,209162,200866,200982,230435,288906,273447,230665,273448,288906,205350,231563,209162,288906,209161,231563,209162,288906,28949,200983,265383,229657,69943,281738,270761,281738,134343,213529,209162,209162,82489,281738,209162,281738,28950,200984,265384,288906,263593,281738,288011,288906,199193,231563,209162,288906,279948,281738,209162,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (4*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk5 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[198850,199190,198182,217227,142407,214537,207369,217227,214083,217226,209162,217226,142408,217226,209162,217226,200986,200986,200986,288906,200986,200986,200986,288906,200986,217226,209162,288906,200986,217226,209162,288906,27158,199192,200985,217227,17977,281738,209164,281738,134344,217226,209162,217226,165259,281738,209162,281738,200986,200986,200986,288906,200986,281738,200986,288906,200986,217226,209162,288906,200986,281738,209162,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (5*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk6 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[70050,287783,101411,287784,98726,101641,273674,273674,90662,94473,209162,209162,100747,100747,273674,273674,36003,286888,287780,288906,270760,288907,273674,288906,205352,231563,209162,288906,100747,288907,273674,288906,34214,36121,263592,281739,69944,281738,273674,281738,68153,281740,209162,209162,100747,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,209162,288906,265498,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (6*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk7 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[26150,28953,198184,217227,10809,217228,273674,273674,68936,217226,209162,217226,100747,217226,273674,217226,200986,200986,200986,288906,200986,200986,273674,288906,200986,217226,209162,288906,200986,217226,273674,288906,35227,35227,35227,281739,35227,281738,273674,281738,35227,217226,209162,217226,165259,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,209162,288906,265498,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (7*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk8 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[139825,143749,86405,143751,143410,143750,86406,143752,142402,142854,85510,142856,143754,143754,143754,143754,20885,135575,70055,288906,264375,164249,98729,288906,198855,156185,90665,288906,143754,143754,143754,288906,135346,135574,272439,165257,164915,281738,272440,281738,139830,167051,143753,167051,143754,281738,143754,281738,20886,135576,34217,288906,264376,281738,288011,288906,134681,167051,288012,288906,143754,281738,143754,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (8*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk9 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[134338,134678,206919,157193,132662,159883,142857,159883,156739,217226,206920,217226,143754,217226,143754,217226,19990,134680,26153,288906,135577,159883,230668,288906,198856,217226,230667,288906,143754,217226,143754,288906,135578,135578,135578,135578,135578,281738,135578,281738,135578,217226,135578,217226,143754,281738,143754,281738,135578,135578,135578,288906,135578,281738,135578,288906,135578,217226,135578,288906,143754,281738,143754,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (9*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk10 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[69938,279607,70054,100745,100403,279608,273674,273674,82486,86409,101643,101643,143754,143754,273674,273674,12710,35225,70056,288906,263480,288907,273674,288906,69161,288908,101643,288906,143754,143754,273674,288906,34995,278712,270648,281739,279604,281738,273674,281738,139832,167051,101643,281739,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,265498,288906,143754,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (10*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk11 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[17974,20889,11817,159884,132664,159883,273674,273674,68040,217226,101643,217226,143754,217226,273674,217226,36123,36123,36123,288906,36123,288907,273674,288906,36123,217226,230667,288906,143754,217226,273674,288906,135578,135578,135578,135578,135578,281738,273674,281738,135578,217226,135578,217226,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,265498,288906,143754,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (11*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk12 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[68930,214087,69158,92681,68150,85513,94475,94475,92227,214088,209162,209162,143754,143754,209162,209162,11814,27161,69160,288906,70057,231564,94475,288906,197960,231563,209162,288906,143754,143754,209162,288906,10806,19993,12713,167052,68152,281738,94475,281738,132552,167051,209162,209162,143754,281738,209162,281738,28955,28955,28955,288906,28955,281738,288011,288906,28955,231563,209162,288906,143754,281738,209162,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (12*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk13 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[26819,213192,205128,217227,139720,159883,94475,217227,214084,217226,209162,217226,143754,217226,209162,217226,200986,200986,200986,288906,200986,200986,200986,288906,200986,217226,209162,288906,143754,217226,209162,288906,135578,135578,135578,135578,135578,281738,135578,281738,135578,217226,209162,217226,143754,281738,209162,281738,200986,200986,200986,288906,200986,281738,200986,288906,200986,217226,209162,288906,143754,281738,209162,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (13*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk14 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[70058,70058,70058,70058,70058,70058,273674,273674,70058,70058,209162,209162,143754,143754,273674,273674,70058,70058,70058,288906,70058,70058,273674,288906,70058,70058,209162,288906,143754,143754,273674,288906,70058,70058,70058,70058,70058,281738,273674,281738,70058,70058,209162,209162,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,209162,288906,143754,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (14*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f5_chunk15 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let ts (j : Fin 64) : Nat := (#[70058,70058,70058,70058,70058,70058,273674,273674,70058,217226,209162,217226,143754,217226,273674,217226,200986,200986,200986,288906,200986,200986,273674,288906,200986,217226,209162,288906,143754,217226,273674,288906,135578,135578,135578,135578,135578,281738,273674,281738,135578,217226,209162,217226,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,209162,288906,143754,281738,273674,288906] : Array Nat)[j.val]!
  ∀ j : Fin 64, f5_rawGood (Fin.ofNat 1024 (15*64+j.val)) (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_new_encode :
  let f6_encode5 (p : Fin 5→Bool) : Fin 32 :=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  ∀ (p : Fin 5→Bool) (i : Fin 5), (f6_encode5 p).val.testBit i.val=p i := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk0 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820672,4623617,4621601,4622498,4605249,4608162,4592034,4622499,4474209,4479138,4463010,4507811,4332194,4378787,4247971,4622500,3425665,3432610,3416482,3475619,3285666,3346595,3215779,3704996,2237346,2300067,2169251,2672804,1120931,1626276,577956,4622501] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 0 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk1 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820673,4630786,4630562,4630804,4614662,4609287,4592935,4630804,4483846,4480263,4463911,4630804,4622504,4622505,4620713,4630804,3435526,3433735,3417383,4630804,3705000,3705001,3703209,4630804,2672808,2672809,2671017,4630804,4622506,4622507,4620715,4630804] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 1 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk2 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820674,4673795,4630791,4630804,4614663,4614676,4630805,4630804,4483848,4480265,4508940,4630804,4379916,4614676,4630805,4630804,3435528,3433737,3476748,4630804,3347724,4614676,4630805,4630804,2301197,2301198,4622511,4630804,4608175,4614676,4630805,4630804] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 2 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk3 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820675,4903172,4630793,4630804,4614665,4614676,4630805,4630804,4483849,4483860,4516117,4630804,4385301,4614676,4630805,4630804,3435530,3433739,3476751,4630804,3347727,4614676,4630805,4630804,2301199,4483860,4516117,4630804,4385301,4614676,4630805,4630804] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 3 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk4 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820676,5820677,4630795,4630804,4614667,4614676,4630805,4630804,4483851,4483860,4516117,4630804,4385301,4614676,4630805,4630804,3435531,3435540,3483925,4630804,3353109,4614676,4630805,4630804,2304789,4483860,4516117,4630804,4385301,4614676,4630805,4630804] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 4 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk5 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820678,4903176,4888616,4630796,4872264,4614668,4598324,4598324,4854120,4483860,4467500,4483860,4336460,4483860,4598324,4483860,3498256,3706129,2671921,4622514,1623377,4608178,4598324,4598324,560497,4483860,4463026,4483860,4332210,4483860,4598324,4483860] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 5 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk6 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820679,4903177,4888617,4630804,4672012,4673813,4598324,4630804,4539180,4483860,4516117,4630804,4673814,4483860,4598324,4630804,3498257,3483922,2566194,4630804,3691795,4673813,4598324,4630804,2628915,4483860,4516117,4630804,4673814,4483860,4598324,4630804] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 6 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk7 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820680,5820682,4673805,4630799,4672013,4614671,4598324,4598324,4885265,4483860,4516115,4483860,4385299,4483860,4598324,4483860,3836945,3435540,3483923,3435540,3353107,3435540,4598324,3435540,2304789,4483860,2304789,4483860,2304789,4483860,4598324,4483860] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 7 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk8 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820681,5820683,4673806,4630804,4672015,4673813,4598324,4630804,4544786,4483860,4516117,4630804,4673814,4483860,4598324,4630804,3498258,3435540,3483925,4630804,3756310,3435540,4598324,4630804,2304789,4483860,4516117,4630804,2304789,4483860,4598324,4630804] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 8 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_f6_chunk9 :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let ts (j : Fin 32) : Nat := (#[5820684,5820687,5705775,4672021,5818450,4614676,4598324,4614676,4885267,4901398,4467508,4467508,4254261,4614676,4598324,4614676,3834931,3435540,3754518,3435540,3353109,4614676,4598324,4614676,4901399,3435540,4467508,3435540,3353109,4614676,4598324,4614676] : Array Nat)[j.val]!
  ∀ j : Fin 32, f6_rawGood 9 j (ts j) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_0 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_12 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_13 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows0 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows1 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows2 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows3 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows4 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,2),7377298405415)],[],[],[],[],[],[]] a
  (∀ (a : Fin 7), f6_listGood 0 a (f6_listRows0 a)) ∧
  (∀ (a : Fin 7), f6_listGood 1 a (f6_listRows1 a)) ∧
  (∀ (a : Fin 7), f6_listGood 2 a (f6_listRows2 a)) ∧
  (∀ (a : Fin 7), f6_listGood 3 a (f6_listRows3 a)) ∧
  (∀ (a : Fin 7), f6_listGood 4 a (f6_listRows4 a)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_1 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_14 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_15 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows5 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,1),12805789148961),((1,1,1,1,2),7232784378455),((1,1,1,2,1),7374518233415),((1,1,2,1,1),7374537041975),((1,2,1,1,1),7374536980265),((2,1,1,1,1),9573560170009)],[((1,1,1,1,1),7377219975201)],[],[],[],[],[]] a
  let f6_listRows6 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows7 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,2,2),7377298921264)],[],[],[],[],[],[]] a
  let f6_listRows8 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,2),7089302423600)],[],[],[],[],[],[]] a
  let f6_listRows9 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,2),12664369141281),((0,1,1,1,3),7166975244889),((0,1,1,2,2),7377263794504),((0,1,2,1,2),7377298397239),((0,2,1,1,2),8157662576899),((1,1,1,1,2),7089302423600)],[((0,1,1,1,2),7235815757601)],[],[],[],[],[]] a
  (∀ (a : Fin 7), f6_listGood 5 a (f6_listRows5 a)) ∧
  (∀ (a : Fin 7), f6_listGood 6 a (f6_listRows6 a)) ∧
  (∀ (a : Fin 7), f6_listGood 7 a (f6_listRows7 a)) ∧
  (∀ (a : Fin 7), f6_listGood 8 a (f6_listRows8 a)) ∧
  (∀ (a : Fin 7), f6_listGood 9 a (f6_listRows9 a)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_2 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_16 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_17 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows10 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,1),12805789148961),((1,1,1,1,2),7089804032600),((1,1,1,2,1),7089570199880),((1,1,2,1,1),7089301768250),((1,2,1,1,1),7157484374585),((2,1,1,1,1),9283224750649)],[((1,1,1,1,1),7377219975201)],[],[],[],[],[]] a
  let f6_listRows11 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7397435535619),((0,1,1,1,2),12664369141281),((0,1,1,1,3),7164063849049),((0,1,1,2,1),12805834556961),((0,1,1,2,2),7374486714439),((0,1,1,3,1),7374517180744),((0,1,2,1,1),12805600654881),((0,1,2,1,2),7374486652729),((0,1,2,2,1),7301471164219),((0,1,3,1,1),7374537037879),((0,2,1,1,1),12805332173601),((0,2,1,1,2),8157662576899),((0,2,1,2,1),8153084559619),((0,2,2,1,1),8148504387844),((0,3,1,1,1),9304436674819),((1,1,1,1,1),12805789148961),((1,1,1,1,2),7089804032600),((1,1,1,2,1),7089570199880),((1,1,2,1,1),7089301768250),((1,2,1,1,1),7157484374585),((2,1,1,1,1),8256464655875)],[((0,1,1,1,1),12805789152786),((0,1,1,1,2),7235815757601),((0,1,1,2,1),7377281173281),((0,1,2,1,1),7377047271201),((0,2,1,1,1),7376778793761),((1,1,1,1,1),7377219975201)],[((0,1,1,1,1),8476731606546)],[],[],[],[]] a
  let f6_listRows12 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,1,1,2),7397969510688),((0,0,1,1,3),12595632351576),((0,0,1,1,4),12822728754976),((0,0,1,2,2),12805852309041),((0,0,1,2,3),9224366197337),((0,0,1,3,2),10494657572897),((0,0,2,1,2),12805834418240),((0,0,2,1,3),8266570668633),((0,0,2,2,2),8158732362048),((0,0,3,1,2),9326158233888),((0,1,1,1,2),12663616255521),((0,1,1,1,3),7164928924249),((0,1,1,2,2),7375392675904),((0,1,2,1,2),7375694595889),((0,2,1,1,2),8476810053139),((1,0,1,1,2),12663347835411),((1,0,1,1,3),7094082218585),((1,0,1,2,2),7093597382720),((1,0,2,1,2),7377281034560),((1,1,1,1,2),7162316867360),((2,0,1,1,2),8158346619200)],[((0,0,1,1,2),12590333395460),((0,0,1,1,3),7167078902361),((0,0,1,2,2),7377298925361),((0,0,2,1,2),7235062867761),((0,1,1,1,2),7235062871841),((1,0,1,1,2),7234794455571)],[((0,0,1,1,2),8158631831601)],[],[],[],[]] a
  let f6_listRows13 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7398470277184),((0,1,1,1,2),12663616255521),((0,1,1,1,3),12822494852641),((0,1,1,2,1),12805332284961),((0,1,1,2,2),10392614103632),((0,1,1,3,1),11650020161057),((0,1,2,1,1),12518356900160),((0,1,2,1,2),9305871501648),((0,1,2,2,1),9305603005248),((0,1,3,1,1),10478480874048),((0,2,1,1,1),12660072929600),((0,2,1,1,2),8146231380304),((0,2,1,2,1),8145962883904),((0,2,2,1,1),8476487362609),((0,3,1,1,1),9306006182464),((1,1,1,1,1),12805789152786),((1,1,1,1,2),7162783484240),((1,1,1,2,1),7162514987840),((1,1,2,1,1),7089803516480),((1,2,1,1,1),7231519545920),((2,1,1,1,1),8331003583040)],[((0,1,1,1,1),12659192075780),((0,1,1,1,2),7235062871841),((0,1,1,2,1),7376778901281),((0,1,2,1,1),7377047267121),((0,2,1,1,1),7376778770721),((1,1,1,1,1),7377219979026)],[((0,1,1,1,1),8476497819681)],[],[],[],[]] a
  let f6_listRows14 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7397435520769),((0,1,1,1,2),12663616255521),((0,1,1,1,3),12821406566416),((0,1,1,2,1),12805332284961),((0,1,1,2,2),10675812382502),((0,1,1,3,1),11648880499472),((0,1,2,1,1),12518356900160),((0,1,2,1,2),9325893658113),((0,1,2,2,1),9321315640833),((0,1,3,1,1),10476962719233),((0,2,1,1,1),12660072929600),((0,2,1,1,2),8157662558209),((0,2,1,2,1),8153084540929),((0,2,2,1,1),8330190805834),((0,3,1,1,1),9304436652289),((1,1,1,1,1),12805789152786),((1,1,1,1,2),7162783484240),((1,1,1,2,1),7162514987840),((1,1,2,1,1),7089803516480),((1,2,1,1,1),7231519545920),((2,1,1,1,1),8331003583040)],[((0,1,1,1,1),12659192075780),((0,1,1,1,2),7235062871841),((0,1,1,2,1),7376778901281),((0,1,2,1,1),7377047267121),((0,2,1,1,1),7376778770721),((1,1,1,1,1),7377219979026)],[((0,1,1,1,1),8476497819681)],[],[],[],[]] a
  (∀ (a : Fin 7), f6_listGood 10 a (f6_listRows10 a)) ∧
  (∀ (a : Fin 7), f6_listGood 11 a (f6_listRows11 a)) ∧
  (∀ (a : Fin 7), f6_listGood 12 a (f6_listRows12 a)) ∧
  (∀ (a : Fin 7), f6_listGood 13 a (f6_listRows13 a)) ∧
  (∀ (a : Fin 7), f6_listGood 14 a (f6_listRows14 a)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_15 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_18 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_19 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows15 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,1,1,1),12822716360241),((0,0,1,1,2),7398471247953),((0,0,1,1,3),12595632351576),((0,0,1,1,4),12822728754976),((0,0,1,2,1),7398237415233),((0,0,1,2,2),12805852309041),((0,0,1,2,3),9221330139737),((0,0,1,3,1),12805817313351),((0,0,1,3,2),12519864903751),((0,0,1,4,1),11649934252832),((0,0,2,1,1),8496947140098),((0,0,2,1,2),12663616251441),((0,0,2,1,3),8263552428633),((0,0,2,2,1),12805332280881),((0,0,2,2,2),8158731839553),((0,0,2,3,1),8474005760328),((0,0,3,1,1),12805600650801),((0,0,3,1,2),9325893654018),((0,0,3,2,1),9321315636738),((0,0,4,1,1),10476962715138),((0,1,1,1,1),7398470277184),((0,1,1,1,2),12663616255521),((0,1,1,1,3),12822745531936),((0,1,1,2,1),12805332284961),((0,1,1,2,2),10494657181217),((0,1,1,3,1),11651024770592),((0,1,2,1,1),12805600650801),((0,1,2,1,2),9326962951713),((0,1,2,2,1),9323187033633),((0,1,3,1,1),10471695820548),((0,2,1,1,1),12805600654881),((0,2,1,1,2),8146231380304),((0,2,1,2,1),8145962883904),((0,2,2,1,1),8476487362609),((0,3,1,1,1),9306006182464),((1,0,1,1,1),7397872861700),((1,0,1,1,2),12663347835411),((1,0,1,1,3),7094082218585),((1,0,1,2,1),12805063864851),((1,0,1,2,2),7374503508035),((1,0,1,3,1),7093865163080),((1,0,2,1,1),12805789152786),((1,0,2,1,2),7161744730970),((1,0,2,2,1),7161779333705),((1,0,3,1,1),7376908625975),((1,1,1,1,1),12805789152786),((1,1,1,1,2),7162818472535),((1,1,1,2,1),7162584639815),((1,1,2,1,1),7230767254055),((1,2,1,1,1),7231304124455),((2,0,1,1,1),12805332173331),((2,0,1,1,2),8260458751490),((2,0,1,2,1),8260759623170),((2,0,2,1,1),8157639778820),((2,1,1,1,1),8329479095810),((3,0,1,1,1),9305377317380)],[((0,0,1,1,1),7398442149681),((0,0,1,1,2),12552114874161),((0,0,1,1,3),7167078902361),((0,0,1,2,1),12548372440881),((0,0,1,2,2),7377298925361),((0,0,1,3,1),7377263864136),((0,0,2,1,1),12805555365681),((0,0,2,1,2),7235062867761),((0,0,2,2,1),7376778897201),((0,0,3,1,1),7377047267121),((0,1,1,1,1),12805555369761),((0,1,1,1,2),7235062871841),((0,1,1,2,1),7376778901281),((0,1,2,1,1),7377047267121),((0,2,1,1,1),7377047271201),((1,0,1,1,1),12805286953491),((1,0,1,1,2),7234794455571),((1,0,1,2,1),7376510485011),((1,0,2,1,1),7377219979026),((1,1,1,1,1),7377219979026),((2,0,1,1,1),7376778793491)],[((0,0,1,1,1),12604211996721),((0,0,1,1,2),8158631831601),((0,0,1,2,1),8154889398321),((0,0,2,1,1),8476497815601),((0,1,1,1,1),8476497819681),((1,0,1,1,1),8476229407251)],[((0,0,1,1,1),9305946597681)],[],[],[]] a
  ∀ (a : Fin 7), f6_listGood 15 a (f6_listRows15 a) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_16 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_18 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_19 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows16 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[((1,1,1,1,1),7376927750721)],[],[],[],[],[]] a
  ∀ (a : Fin 7), f6_listGood 16 a (f6_listRows16 a) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_17 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_18 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_19 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows17 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7397871737104),((0,1,1,1,2),12805851932466),((0,1,1,1,3),9293070473552),((0,1,1,2,1),12732603590450),((0,1,1,2,2),10473062472272),((0,1,1,3,1),12591336851521),((0,1,2,1,1),12805600274226),((0,1,2,1,2),7160943286864),((0,1,2,2,1),7161245206849),((0,1,3,1,1),7375549999159),((0,2,1,1,1),12805331846691),((0,2,1,1,2),9286951049808),((0,2,1,2,1),9287252969793),((0,2,2,1,1),8153076357904),((0,3,1,1,1),10674084816678),((1,1,1,1,1),12805497907521),((1,1,1,1,2),7235815242320),((1,1,1,2,1),7374631434290),((1,1,2,1,1),7304050145330),((1,2,1,1,1),7303781717795),((2,1,1,1,1),8158899636530)],[((0,1,1,1,1),12732483463760),((0,1,1,1,2),7233183840306),((0,1,1,2,1),7377280727361),((0,1,2,1,1),7377046829106),((0,2,1,1,1),7376778401571),((1,1,1,1,1),7376927750721)],[((0,1,1,1,1),8154888898866)],[],[],[],[]] a
  ∀ (a : Fin 7), f6_listGood 17 a (f6_listRows17 a) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_18 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_18 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_19 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows18 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,1,1,1),12822496297521),((0,0,1,1,2),7397126969688),((0,0,1,1,3),12593751796056),((0,0,1,1,4),12821675059216),((0,0,1,2,1),7240006346823),((0,0,1,2,2),12804213450561),((0,0,1,2,3),9224367118937),((0,0,1,3,1),12804136986695),((0,0,1,3,2),10321489405697),((0,0,1,4,1),11649691234562),((0,0,2,1,1),9439012890422),((0,0,2,1,2),12804515370546),((0,0,2,1,3),8266571590233),((0,0,2,2,1),12731801863730),((0,0,2,2,2),8148763024218),((0,0,2,3,1),8476688476488),((0,0,3,1,1),12804388591414),((0,0,3,1,2),9432145962498),((0,0,3,2,1),11774669788982),((0,0,4,1,1),10478222131713),((0,1,1,1,1),7397871737104),((0,1,1,1,2),12805851932466),((0,1,1,1,3),9293069818457),((0,1,1,2,1),12805834172481),((0,1,1,2,2),10494121490177),((0,1,1,3,1),11649484470017),((0,1,2,1,1),12805600274226),((0,1,2,1,2),7160943286864),((0,1,2,2,1),7161245206849),((0,1,3,1,1),7375549999159),((0,2,1,1,1),12805331846691),((0,2,1,1,2),8262285269584),((0,2,1,2,1),8262018992449),((0,2,2,1,1),8153076357904),((0,3,1,1,1),9305376185104),((1,0,1,1,1),7398155835680),((1,0,1,1,2),12805834172481),((1,0,1,1,3),8266571590233),((1,0,1,2,1),12805834172481),((1,0,1,2,2),7233656793680),((1,0,1,3,1),7375298394440),((1,0,2,1,1),12805600274226),((1,0,2,1,2),9325890324738),((1,0,2,2,1),7302981093170),((1,0,3,1,1),10476958337538),((1,1,1,1,1),12805497907521),((1,1,1,1,2),7162782849620),((1,1,1,2,1),7302394107680),((1,1,2,1,1),8329192232464),((1,2,1,1,1),7303781717795),((2,0,1,1,1),12805314090516),((2,0,1,1,2),8335298603600),((2,0,1,2,1),8144235879200),((2,0,2,1,1),8403484477490),((2,1,1,1,1),9429522097684),((3,0,1,1,1),9305660283680)],[((0,0,1,1,1),7398237880881),((0,0,1,1,2),12805851936291),((0,0,1,1,3),7164929976921),((0,0,1,2,1),12805821638721),((0,0,1,2,2),7375392680001),((0,0,1,3,1),11649682682117),((0,0,2,1,1),12805555361586),((0,0,2,1,2),7375694599986),((0,0,2,2,1),9321844945413),((0,0,3,1,1),10477207925253),((0,1,1,1,1),12548372002866),((0,1,1,1,2),7377298487346),((0,1,1,2,1),7377280727361),((0,1,2,1,1),7377046829106),((0,2,1,1,1),7376778401571),((1,0,1,1,1),12544076052801),((1,0,1,1,2),7377280727361),((1,0,1,2,1),7377280727361),((1,0,2,1,1),7377046829106),((1,1,1,1,1),7376927750721),((2,0,1,1,1),7376760645396)],[((0,0,1,1,1),12617091483171),((0,0,1,1,2),8476810118691),((0,0,1,2,1),8476764088641),((0,0,2,1,1),8476497811506),((0,1,1,1,1),8154888898866),((1,0,1,1,1),8150592948801)],[((0,0,1,1,1),9323120006691)],[],[],[]] a
  ∀ (a : Fin 7), f6_listGood 18 a (f6_listRows18 a) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem closed_forest_list_19 :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_18 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_19 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows19 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,0,1,1),7398485022512),((0,0,0,1,2),12822227927841),((0,0,0,1,3),10478546011681),((0,0,0,1,4),12822742517281),((0,0,0,1,5),12822742517281),((0,0,0,2,1),12822746911280),((0,0,0,2,2),8497963087952),((0,0,0,2,3),12174742284632),((0,0,0,2,4),12822490850881),((0,0,0,3,1),9306020927792),((0,0,0,3,2),12109830264646),((0,0,0,3,3),8876475837017),((0,0,0,4,1),12749443848752),((0,0,0,4,2),10478479882832),((0,0,0,5,1),11649932221232),((0,0,1,1,1),12822715254561),((0,0,1,1,2),7398471313488),((0,0,1,1,3),12593684703576),((0,0,1,1,4),12822229815346),((0,0,1,2,1),7398237415233),((0,0,1,2,2),12804213450561),((0,0,1,2,3),8876459063897),((0,0,1,3,1),12552316135233),((0,0,1,3,2),10494657173042),((0,0,1,4,1),11651022738992),((0,0,2,1,1),8158983497793),((0,0,2,1,2),12804515370546),((0,0,2,1,3),8266505152848),((0,0,2,2,1),12604022990913),((0,0,2,2,2),8158731839553),((0,0,2,3,1),8158833092673),((0,0,3,1,1),12676232128833),((0,0,3,1,2),9306007218768),((0,0,3,2,1),9305773320513),((0,0,4,1,1),10477225650753),((0,1,0,1,1),12822429980720),((0,1,0,1,2),7398471317584),((0,1,0,1,3),12539715467344),((0,1,0,1,4),12822490859041),((0,1,0,2,1),7398237419329),((0,1,0,2,2),12662209132880),((0,1,0,2,3),12818720032291),((0,1,0,3,1),12803885328455),((0,1,0,3,2),12110031595591),((0,1,0,4,1),11649691222307),((0,1,1,1,1),7398488102704),((0,1,1,1,2),12804230235681),((0,1,1,1,3),12662007335206),((0,1,1,2,1),12730929665840),((0,1,1,2,2),10494122591777),((0,1,1,3,1),11772662782007),((0,1,2,1,1),12804528674871),((0,1,2,1,2),9434819619408),((0,1,2,2,1),9327064196673),((0,1,3,1,1),10478299399713),((0,2,0,1,1),8158965741904),((0,2,0,1,2),12604256893264),((0,2,0,1,3),8146232424784),((0,2,0,2,1),12731801863715),((0,2,0,2,2),8150644243024),((0,2,0,3,1),8476705777729),((0,2,1,1,1),12731801601830),((0,2,1,1,2),8150527391824),((0,2,1,2,1),8476755724609),((0,2,2,1,1),8154822301744),((0,3,0,1,1),12676214372944),((0,3,0,1,2),9306007222864),((0,3,0,2,1),9305773324609),((0,3,1,1,1),9306024007984),((0,4,0,1,1),10477207894864),((1,0,0,1,1),12822716364306),((1,0,0,1,2),7398471774800),((1,0,0,1,3),12595630324056),((1,0,0,1,4),12822229823506),((1,0,0,2,1),7398488494640),((1,0,0,2,2),12805765949511),((1,0,0,2,3),9212758030937),((1,0,0,3,1),12805765949511),((1,0,0,3,2),10478479882832),((1,0,0,4,1),11649932221232),((1,0,1,1,1),7398488494640),((1,0,1,1,2),12804515378706),((1,0,1,1,3),12814306674196),((1,0,1,2,1),12804226623816),((1,0,1,2,2),8332614773328),((1,0,1,3,1),8474340239688),((1,0,2,1,1),12732532434741),((1,0,2,1,2),9326157664788),((1,0,2,2,1),9325726963218),((1,0,3,1,1),10477225681428),((1,1,0,1,1),7398155770160),((1,1,0,1,2),12805851932451),((1,1,0,1,3),8266572249424),((1,1,0,2,1),12730661053731),((1,1,0,2,2),7233388362320),((1,1,0,3,1),7375046736200),((1,1,1,1,1),12804529731606),((1,1,1,1,2),7089786231380),((1,1,1,2,1),7302108895280),((1,1,2,1,1),7304050145330),((1,2,0,1,1),12805600274211),((1,2,0,1,2),9305383975504),((1,2,0,2,1),7302981093155),((1,2,1,1,1),7302980765735),((1,3,0,1,1),10478178155344),((2,0,0,1,1),8497970565680),((2,0,0,1,2),12804515378706),((2,0,0,1,3),8266506594905),((2,0,0,2,1),12803894445846),((2,0,0,2,2),8150644830800),((2,0,0,3,1),8476755700040),((2,0,1,1,1),12805314090516),((2,0,1,1,2),8158463431730),((2,0,1,2,1),8154956452400),((2,0,2,1,1),8403561769010),((2,1,0,1,1),12804530779926),((2,1,0,1,2),8335298542160),((2,1,0,2,1),8153081207600),((2,1,1,1,1),8404018026800),((2,2,0,1,1),8403484477475),((3,0,0,1,1),12677243228720),((3,0,0,1,2),9306007810640),((3,0,0,2,1),9306024530480),((3,0,1,1,1),9306024530480),((3,1,0,1,1),9305660218160),((4,0,0,1,1),10478489457200)],[((0,0,0,1,1),12822432261635),((0,0,0,1,2),7397969511201),((0,0,0,1,3),12595565193560),((0,0,0,1,4),12822725740321),((0,0,0,2,1),7398237872961),((0,0,0,2,2),12663479364185),((0,0,0,2,3),12822725732161),((0,0,0,3,1),12805814298695),((0,0,0,3,2),12507250534471),((0,0,0,4,1),11649691230467),((0,0,1,1,1),7398441044001),((0,0,1,1,2),12803408102450),((0,0,1,1,3),7164846111321),((0,0,1,2,1),12732603590450),((0,0,1,2,2),7375392680001),((0,0,1,3,1),8476756092993),((0,0,2,1,1),12732603590450),((0,0,2,1,2),7375694599986),((0,0,2,2,1),9305936505153),((0,0,3,1,1),10478462315073),((0,1,0,1,1),7398237881121),((0,1,0,1,2),12662224206425),((0,1,0,1,3),8263619525209),((0,1,0,2,1),12731801871875),((0,1,0,2,2),8474082228289),((0,1,0,3,1),11645822940677),((0,1,1,1,1),12731801609990),((0,1,1,1,2),7375409465121),((0,1,1,2,1),7162514487621),((0,1,2,1,1),7375707838776),((0,2,0,1,1),12805545891620),((0,2,0,1,2),9316886488579),((0,2,0,2,1),9321844945669),((0,2,1,1,1),7376778401571),((0,3,0,1,1),10477207925509),((1,0,0,1,1),7398442153746),((1,0,0,1,2),12551396275986),((1,0,0,1,3),7167076874841),((1,0,0,2,1),12615537731075),((1,0,0,2,2),7377195727176),((1,0,0,3,1),8476755700040),((1,0,1,1,1),12805555369746),((1,0,1,1,2),7375694608146),((1,0,1,2,1),7375405787721),((1,0,2,1,1),7303978989621),((1,1,0,1,1),12732558812675),((1,1,0,1,2),8332913949530),((1,1,0,2,1),8402492728835),((1,1,1,1,1),7375708895511),((1,2,0,1,1),8476487297060),((2,0,0,1,1),12805555369746),((2,0,0,1,2),7375694608146),((2,0,0,2,1),7375056836631),((2,0,1,1,1),7376760645396),((2,1,0,1,1),7375709943831),((3,0,0,1,1),10478188570115)],[((0,0,0,1,1),8497703240481),((0,0,0,1,2),12662413301510),((0,0,0,1,3),8266571725401),((0,0,0,2,1),12731801871875),((0,0,0,2,2),8158732362561),((0,0,0,3,1),8476707350856),((0,0,1,1,1),12731801609990),((0,0,1,1,2),8157661448481),((0,0,1,2,1),8476764088641),((0,0,2,1,1),8476497811506),((0,1,0,1,1),12732298667525),((0,1,0,1,2),8158732370721),((0,1,0,2,1),8154150712611),((0,1,1,1,1),8476765145121),((0,2,0,1,1),8476558452771),((1,0,0,1,1),12732307154435),((1,0,0,1,2),9432598947590),((1,0,0,2,1),9502004291075),((1,0,1,1,1),9502004029190),((1,1,0,1,1),9502500042245),((2,0,0,1,1),8476497819666)],[((0,0,0,1,1),12676975903521),((0,0,0,1,2),9305505547041),((0,0,0,2,1),9305773908801),((0,0,1,1,1),9305945492001),((0,1,0,1,1),9305773916961),((1,0,0,1,1),9305946601746)],[((0,0,0,1,1),10478222132001)],[],[]] a
  ∀ (a : Fin 7), f6_listGood 19 a (f6_listRows19 a) := by
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f5_cycle_bound :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  ∀ (A : Fin 5 → Finset (Fin 21)) (S : Finset (Fin 21))
      (hs : S.card=9) (hsub : ∀ i, A i⊆S)
      (hd : ∀ i j, f5_cyc i j=true → Disjoint (A i) (A j))
      (hlo : ∀ i, 3≤(A i).card)
      (hp : ∀ i j, i≠j → 4≤(A i).card ∨ 4≤(A j).card), False := by
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  have f5_cycle_bound (A : Fin 5 → Finset (Fin 21)) (S : Finset (Fin 21))
      (hs : S.card=9) (hsub : ∀ i, A i⊆S)
      (hd : ∀ i j, f5_cyc i j=true → Disjoint (A i) (A j))
      (hlo : ∀ i, 3≤(A i).card)
      (hp : ∀ i j, i≠j → 4≤(A i).card ∨ 4≤(A j).card) : False := by
    classical
    have hcount (s : Fin 21) : (univ.filter (fun i : Fin 5 => s∈A i)).card≤2 := by
      have hh : ∀ p : Fin 5→Bool, (∀ i j, f5_cyc i j=true → ¬(p i=true ∧ p j=true)) →
          (univ.filter (fun i : Fin 5=>p i=true)).card≤2 := by decide
      simpa only [decide_eq_true_eq] using hh (fun i=>decide (s∈A i)) (by
        intro i j hij h
        exact Finset.disjoint_left.mp (hd i j hij) (of_decide_eq_true h.1) (of_decide_eq_true h.2))
    have hsum : ∑ i : Fin 5, (A i).card ≤ 18 := by
      have heq : ∑ i : Fin 5, (A i).card = ∑ s∈S, (univ.filter (fun i : Fin 5 => s∈A i)).card := by
        calc
          _ = ∑ i : Fin 5, ∑ s∈S, if s∈A i then 1 else 0 := by
            apply sum_congr rfl
            intro i _
            rw [←sum_filter]
            have he : S.filter (fun s=>s∈A i)=A i := by ext s; simp; exact fun hm => hsub i hm
            simp [he]
          _ = _ := by rw [sum_comm]; simp [←sum_filter]
      rw [heq]
      exact (sum_le_sum fun s _=>hcount s).trans (by simp [hs])
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hsum
    have h01 := hp 0 1 (by decide)
    have h02 := hp 0 2 (by decide)
    have h03 := hp 0 3 (by decide)
    have h04 := hp 0 4 (by decide)
    have h12 := hp 1 2 (by decide)
    have h13 := hp 1 3 (by decide)
    have h14 := hp 1 4 (by decide)
    have h23 := hp 2 3 (by decide)
    have h24 := hp 2 4 (by decide)
    have h34 := hp 3 4 (by decide)
    have h0 := hlo 0; have h1 := hlo 1; have h2 := hlo 2; have h3 := hlo 3; have h4 := hlo 4
    change (A 0).card+((A 1).card+((A 2).card+((A 3).card+(A 4).card)))≤18 at hsum
    omega
  exact f5_cycle_bound

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f5_no_branch_cycle5 :
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 5 ↪ Fin 21)
      (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j, f5_cyc i j=true → C.Adj (x i) (x j)), False := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  have large_attachment_not_branch : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ graphGate C S a b)
      (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card), ¬ branch C ((univ : Finset (Fin 21)) \ S) x := packed_large_attachment_not_branch
  have adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := packed_adj_attach_disjoint
  have f5_cycle_bound : ∀ (A : Fin 5 → Finset (Fin 21)) (S : Finset (Fin 21))
      (hs : S.card=9) (hsub : ∀ i, A i⊆S)
      (hd : ∀ i j, f5_cyc i j=true → Disjoint (A i) (A j))
      (hlo : ∀ i, 3≤(A i).card)
      (hp : ∀ i j, i≠j → 4≤(A i).card ∨ 4≤(A j).card), False := packed_f5_cycle_bound
  have f5_no_branch_cycle5 (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 5 ↪ Fin 21)
      (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j, f5_cyc i j=true → C.Adj (x i) (x j)) : False := by
    classical
    let A := fun i : Fin 5=>S.filter (C.Adj (x i))
    have hhi (i : Fin 5) : (A i).card≤4 := by
      by_contra hh
      exact large_attachment_not_branch C ht S hS hg (x i) (hx i).1 (by change 5≤(A i).card; omega) (hx i).2
    have hp (i j : Fin 5) (hne : i≠j) : 4≤(A i).card ∨ 4≤(A j).card := by
      by_contra hh
      apply hg (x i) (x j) (hx i).1 (hx j).1 (x.injective.ne hne)
      unfold graphGate gate
      exact Or.inl ⟨by change (A i).card≤3; omega,by change (A j).card≤3; omega⟩
    have hlo (i : Fin 5) : 3≤(A i).card := by
      by_contra hh
      let j := i+2
      have hij : i≠j := by fin_cases i <;> decide
      have hnj : ¬ C.Adj (x i) (x j) := by
        intro hij'
        let k := i+1
        have hki : f5_cyc k i=true := by fin_cases i <;> decide
        have hkj : f5_cyc k j=true := by fin_cases i <;> decide
        exact (C.isIndepSet_neighborSet_of_triangleFree ht (x k))
          (hc k i hki) (hc k j hkj) (x.injective.ne hij) hij'
      apply hg (x i) (x j) (hx i).1 (hx j).1 (x.injective.ne hij)
      unfold graphGate gate
      refine Or.inr ⟨?_,Or.inl ⟨?_,hhi j⟩⟩
      · simp [hnj]
      · change (A i).card≤2; omega
    exact f5_cycle_bound A S hS (fun i=>filter_subset _ _) (fun i j h=>adj_attach_disjoint C ht S _ _ (hc i j h)) hlo hp
  exact f5_no_branch_cycle5

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f5_raw_encode_spec :
  let f5_rawEncode (p : Fin 10→Bool) : Fin 1024 :=
    Fin.ofNat 1024 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0))
  ∀ (p : Fin 10→Bool) (i : Fin 10), (f5_rawEncode p).val.testBit i.val=p i := by
  let f5_rawEncode (p : Fin 10→Bool) : Fin 1024 :=
    Fin.ofNat 1024 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0))
  have f5_raw_encode_spec (p : Fin 10→Bool) (i : Fin 10) : (f5_rawEncode p).val.testBit i.val=p i := closed_old_encode p i
  exact f5_raw_encode_spec

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f5_checked_code :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  ∀ (r : Fin 1024), ∃ t : Nat, f5_rawGood r t := by
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  have f5_raw_chunk_0 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (0*64+i.val)) t := ⟨(#[288896,288897,288001,288898,279937,281730,273666,288899,214529,217218,209154,231555,143746,167043,101635,288900,286993,288786,287778,288906,288901,288902,288006,288906,231557,231558,230662,288906,288903,288904,288008,288906,278929,281618,281733,281734,279602,281738,279942,281738,167045,167046,281735,281736,165254,281738,279944,281738,265490,288787,286998,288906,278934,281738,288011,288906,217111,217112,288905,288906,281737,281738,288011,288906] : Array Nat)[i.val]!, closed_f5_chunk0 i⟩
  have f5_raw_chunk_1 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (1*64+i.val)) t := ⟨(#[213521,217106,217221,217222,159877,159878,217223,217224,214082,217226,214534,217226,157190,217226,214536,217226,200978,231443,229654,288906,281623,281624,231561,288906,213526,217226,230667,288906,217225,217226,230667,288906,135570,166931,288791,288792,164246,281738,167049,281738,156182,217226,159881,217226,165259,281738,165259,281738,36115,288788,287000,288906,278936,281738,288011,288906,213528,217226,230667,288906,165259,281738,288011,288906] : Array Nat)[i.val]!, closed_f5_chunk1 i⟩
  have f5_raw_chunk_2 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (2*64+i.val)) t := ⟨(#[270753,273669,273442,273670,272434,272774,273674,273674,101637,273671,101638,273672,100742,272776,273674,273674,265378,265494,287779,288906,270758,288907,273674,288906,208935,288009,208936,288906,273673,288907,273674,288906,264370,264598,263590,281739,279603,281738,273674,281738,143415,279945,272777,281739,143416,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,265498,288906,265498,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk2 i⟩
  have f5_raw_chunk_3 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (3*64+i.val)) t := ⟨(#[36117,265495,200871,287001,135351,278937,273674,273674,68935,217226,205353,217226,139833,217226,273674,217226,36118,265496,200872,288906,264601,288907,273674,288906,198185,217226,230667,288906,272780,217226,273674,288906,35222,264600,265497,281739,135352,281738,273674,281738,132665,217226,273676,217226,165259,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,265498,288906,265498,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk3 i⟩
  have f5_raw_chunk_4 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (4*64+i.val)) t := ⟨(#[205345,209157,208930,209158,94469,209159,94470,209160,206914,207366,209162,209162,92678,207368,209162,209162,200866,200982,230435,288906,273447,230665,273448,288906,205350,231563,209162,288906,209161,231563,209162,288906,28949,200983,265383,229657,69943,281738,270761,281738,134343,213529,209162,209162,82489,281738,209162,281738,28950,200984,265384,288906,263593,281738,288011,288906,199193,231563,209162,288906,279948,281738,209162,288906] : Array Nat)[i.val]!, closed_f5_chunk4 i⟩
  have f5_raw_chunk_5 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (5*64+i.val)) t := ⟨(#[198850,199190,198182,217227,142407,214537,207369,217227,214083,217226,209162,217226,142408,217226,209162,217226,200986,200986,200986,288906,200986,200986,200986,288906,200986,217226,209162,288906,200986,217226,209162,288906,27158,199192,200985,217227,17977,281738,209164,281738,134344,217226,209162,217226,165259,281738,209162,281738,200986,200986,200986,288906,200986,281738,200986,288906,200986,217226,209162,288906,200986,281738,209162,288906] : Array Nat)[i.val]!, closed_f5_chunk5 i⟩
  have f5_raw_chunk_6 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (6*64+i.val)) t := ⟨(#[70050,287783,101411,287784,98726,101641,273674,273674,90662,94473,209162,209162,100747,100747,273674,273674,36003,286888,287780,288906,270760,288907,273674,288906,205352,231563,209162,288906,100747,288907,273674,288906,34214,36121,263592,281739,69944,281738,273674,281738,68153,281740,209162,209162,100747,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,209162,288906,265498,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk6 i⟩
  have f5_raw_chunk_7 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (7*64+i.val)) t := ⟨(#[26150,28953,198184,217227,10809,217228,273674,273674,68936,217226,209162,217226,100747,217226,273674,217226,200986,200986,200986,288906,200986,200986,273674,288906,200986,217226,209162,288906,200986,217226,273674,288906,35227,35227,35227,281739,35227,281738,273674,281738,35227,217226,209162,217226,165259,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,209162,288906,265498,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk7 i⟩
  have f5_raw_chunk_8 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (8*64+i.val)) t := ⟨(#[139825,143749,86405,143751,143410,143750,86406,143752,142402,142854,85510,142856,143754,143754,143754,143754,20885,135575,70055,288906,264375,164249,98729,288906,198855,156185,90665,288906,143754,143754,143754,288906,135346,135574,272439,165257,164915,281738,272440,281738,139830,167051,143753,167051,143754,281738,143754,281738,20886,135576,34217,288906,264376,281738,288011,288906,134681,167051,288012,288906,143754,281738,143754,288906] : Array Nat)[i.val]!, closed_f5_chunk8 i⟩
  have f5_raw_chunk_9 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (9*64+i.val)) t := ⟨(#[134338,134678,206919,157193,132662,159883,142857,159883,156739,217226,206920,217226,143754,217226,143754,217226,19990,134680,26153,288906,135577,159883,230668,288906,198856,217226,230667,288906,143754,217226,143754,288906,135578,135578,135578,135578,135578,281738,135578,281738,135578,217226,135578,217226,143754,281738,143754,281738,135578,135578,135578,288906,135578,281738,135578,288906,135578,217226,135578,288906,143754,281738,143754,288906] : Array Nat)[i.val]!, closed_f5_chunk9 i⟩
  have f5_raw_chunk_10 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (10*64+i.val)) t := ⟨(#[69938,279607,70054,100745,100403,279608,273674,273674,82486,86409,101643,101643,143754,143754,273674,273674,12710,35225,70056,288906,263480,288907,273674,288906,69161,288908,101643,288906,143754,143754,273674,288906,34995,278712,270648,281739,279604,281738,273674,281738,139832,167051,101643,281739,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,265498,288906,143754,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk10 i⟩
  have f5_raw_chunk_11 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (11*64+i.val)) t := ⟨(#[17974,20889,11817,159884,132664,159883,273674,273674,68040,217226,101643,217226,143754,217226,273674,217226,36123,36123,36123,288906,36123,288907,273674,288906,36123,217226,230667,288906,143754,217226,273674,288906,135578,135578,135578,135578,135578,281738,273674,281738,135578,217226,135578,217226,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,265498,288906,143754,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk11 i⟩
  have f5_raw_chunk_12 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (12*64+i.val)) t := ⟨(#[68930,214087,69158,92681,68150,85513,94475,94475,92227,214088,209162,209162,143754,143754,209162,209162,11814,27161,69160,288906,70057,231564,94475,288906,197960,231563,209162,288906,143754,143754,209162,288906,10806,19993,12713,167052,68152,281738,94475,281738,132552,167051,209162,209162,143754,281738,209162,281738,28955,28955,28955,288906,28955,281738,288011,288906,28955,231563,209162,288906,143754,281738,209162,288906] : Array Nat)[i.val]!, closed_f5_chunk12 i⟩
  have f5_raw_chunk_13 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (13*64+i.val)) t := ⟨(#[26819,213192,205128,217227,139720,159883,94475,217227,214084,217226,209162,217226,143754,217226,209162,217226,200986,200986,200986,288906,200986,200986,200986,288906,200986,217226,209162,288906,143754,217226,209162,288906,135578,135578,135578,135578,135578,281738,135578,281738,135578,217226,209162,217226,143754,281738,209162,281738,200986,200986,200986,288906,200986,281738,200986,288906,200986,217226,209162,288906,143754,281738,209162,288906] : Array Nat)[i.val]!, closed_f5_chunk13 i⟩
  have f5_raw_chunk_14 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (14*64+i.val)) t := ⟨(#[70058,70058,70058,70058,70058,70058,273674,273674,70058,70058,209162,209162,143754,143754,273674,273674,70058,70058,70058,288906,70058,70058,273674,288906,70058,70058,209162,288906,143754,143754,273674,288906,70058,70058,70058,70058,70058,281738,273674,281738,70058,70058,209162,209162,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,209162,288906,143754,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk14 i⟩
  have f5_raw_chunk_15 (i : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (15*64+i.val)) t := ⟨(#[70058,70058,70058,70058,70058,70058,273674,273674,70058,217226,209162,217226,143754,217226,273674,217226,200986,200986,200986,288906,200986,200986,273674,288906,200986,217226,209162,288906,143754,217226,273674,288906,135578,135578,135578,135578,135578,281738,273674,281738,135578,217226,209162,217226,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,209162,288906,143754,281738,273674,288906] : Array Nat)[i.val]!, closed_f5_chunk15 i⟩
  have f5_checked_code (r : Fin 1024) : ∃ t : Nat, f5_rawGood r t := by
    let a : Fin 16 := ⟨r.val/64,by omega⟩
    let b : Fin 64 := ⟨r.val%64,by omega⟩
    have hr : r=Fin.ofNat 1024 (a.val*64+b.val) := by
      apply Fin.ext
      change r.val=(a.val*64+b.val)%1024
      simp only [a,b]
      omega
    have h (u : Fin 16) (v : Fin 64) : ∃ t : Nat, f5_rawGood (Fin.ofNat 1024 (u.val*64+v.val)) t := by
      fin_cases u
      · exact f5_raw_chunk_0 v
      · exact f5_raw_chunk_1 v
      · exact f5_raw_chunk_2 v
      · exact f5_raw_chunk_3 v
      · exact f5_raw_chunk_4 v
      · exact f5_raw_chunk_5 v
      · exact f5_raw_chunk_6 v
      · exact f5_raw_chunk_7 v
      · exact f5_raw_chunk_8 v
      · exact f5_raw_chunk_9 v
      · exact f5_raw_chunk_10 v
      · exact f5_raw_chunk_11 v
      · exact f5_raw_chunk_12 v
      · exact f5_raw_chunk_13 v
      · exact f5_raw_chunk_14 v
      · exact f5_raw_chunk_15 v
    rw [hr]
    exact h a b
  exact f5_checked_code

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f5_raw_exists :
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  ∀ (C : SimpleGraph (Fin 21)) (x : Fin 5 ↪ Fin 21), ∃ r : Fin 1024, ∀ i j : Fin 5, f5_rawCore r i j=true ↔ C.Adj (x i) (x j) := by
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_rawEncode (p : Fin 10→Bool) : Fin 1024 :=
    Fin.ofNat 1024 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0))
  have f5_raw_encode_spec : ∀ (p : Fin 10→Bool) (i : Fin 10), (f5_rawEncode p).val.testBit i.val=p i := packed_f5_raw_encode_spec
  have f5_raw_exists (C : SimpleGraph (Fin 21)) (x : Fin 5 ↪ Fin 21) :
      ∃ r : Fin 1024, ∀ i j : Fin 5, f5_rawCore r i j=true ↔ C.Adj (x i) (x j) := by
    classical
    let p : Fin 10→Bool := ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
    refine ⟨f5_rawEncode p,?_⟩
    intro i j
    have he : f5_rawCore (f5_rawEncode p) i j = if i=j then false else p (f5_pairBit i j) := by
      unfold f5_rawCore
      rw [f5_raw_encode_spec p (f5_pairBit i j)]
    rw [he]
    fin_cases i <;> fin_cases j <;> simp [p,f5_pairBit,Fin.ofNat] <;> exact adj_comm C _ _
  exact f5_raw_exists

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_gen_complete :
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  ∀ (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true), (b,c,d,f,q)∈f6_gen e a := by
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  have f6_gen_complete (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true) :
      (b,c,d,f,q)∈f6_gen e a := by
    have hh := h
    simp only [f6_eligible,Bool.and_eq_true,decide_eq_true_eq] at hh
    rcases hh with ⟨⟨⟨⟨⟨⟨hs,ha⟩,hb⟩,hc⟩,hd⟩,hf⟩,hq⟩
    apply List.mem_filter.mpr
    refine ⟨?_,h⟩
    apply List.mem_flatMap.mpr
    refine ⟨b.val,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨c.val,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨d.val,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨f.val,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨q.val,List.mem_range.mpr (by omega),?_⟩
    simp [Fin.ofNat,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt c.isLt,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt q.isLt]
  exact f6_gen_complete

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_list_complete :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_21 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_22 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  ∀ (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true)
      (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) (ok : f6_listGood e a rows), ∃ n, f6_good e a b c d f q n := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_21 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_22 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  have f6_gen_complete : ∀ (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true), (b,c,d,f,q)∈f6_gen e a := packed_f6_gen_complete
  have f6_list_complete (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true)
      (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) (ok : f6_listGood e a rows) :
      ∃ n, f6_good e a b c d f q n := by
    obtain ⟨he,ha⟩:=ok
    have hm := f6_gen_complete e a b c d f q h
    rw [←he] at hm
    obtain ⟨r,hr,heq⟩:=List.mem_map.mp hm
    have hg:=List.all_eq_true.mp ha r hr
    have hg' : f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2 := of_decide_eq_true hg
    exact ⟨r.2,by simpa only [heq] using hg'⟩
  exact f6_list_complete

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_complete :
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_21 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  ∀ (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true), ∃ n, f6_good e a b c d f q n := by
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_21 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  let f6_gen (e : Fin 20) (a : Fin 7) : List (Fin 7×Fin 7×Fin 7×Fin 7×Fin 7) :=
    (((List.range (7-a.val)).flatMap fun b =>
      (List.range (7-a.val-b)).flatMap fun c =>
      (List.range (7-a.val-b-c)).flatMap fun d =>
      (List.range (7-a.val-b-c-d)).flatMap fun f =>
      (List.range (7-a.val-b-c-d-f)).map fun q =>
        (Fin.ofNat 7 b,Fin.ofNat 7 c,Fin.ofNat 7 d,Fin.ofNat 7 f,Fin.ofNat 7 q))).filter
          (fun (b,c,d,f,q)=>f6_eligible e a b c d f q)
  let f6_listGood (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) : Prop :=
    rows.map Prod.fst=f6_gen e a ∧
    rows.all (fun r=>decide (f6_good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2 r.2))=true
  letI inst_22 (e : Fin 20) (a : Fin 7) (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) :
      Decidable (f6_listGood e a rows) := by unfold f6_listGood;infer_instance
  let f6_listRows0 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows1 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows2 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows3 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows4 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,2),7377298405415)],[],[],[],[],[],[]] a
  let f6_listRows5 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,1),12805789148961),((1,1,1,1,2),7232784378455),((1,1,1,2,1),7374518233415),((1,1,2,1,1),7374537041975),((1,2,1,1,1),7374536980265),((2,1,1,1,1),9573560170009)],[((1,1,1,1,1),7377219975201)],[],[],[],[],[]] a
  let f6_listRows6 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[],[],[],[],[],[]] a
  let f6_listRows7 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,2,2),7377298921264)],[],[],[],[],[],[]] a
  let f6_listRows8 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,2),7089302423600)],[],[],[],[],[],[]] a
  let f6_listRows9 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,2),12664369141281),((0,1,1,1,3),7166975244889),((0,1,1,2,2),7377263794504),((0,1,2,1,2),7377298397239),((0,2,1,1,2),8157662576899),((1,1,1,1,2),7089302423600)],[((0,1,1,1,2),7235815757601)],[],[],[],[],[]] a
  let f6_listRows10 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((1,1,1,1,1),12805789148961),((1,1,1,1,2),7089804032600),((1,1,1,2,1),7089570199880),((1,1,2,1,1),7089301768250),((1,2,1,1,1),7157484374585),((2,1,1,1,1),9283224750649)],[((1,1,1,1,1),7377219975201)],[],[],[],[],[]] a
  let f6_listRows11 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7397435535619),((0,1,1,1,2),12664369141281),((0,1,1,1,3),7164063849049),((0,1,1,2,1),12805834556961),((0,1,1,2,2),7374486714439),((0,1,1,3,1),7374517180744),((0,1,2,1,1),12805600654881),((0,1,2,1,2),7374486652729),((0,1,2,2,1),7301471164219),((0,1,3,1,1),7374537037879),((0,2,1,1,1),12805332173601),((0,2,1,1,2),8157662576899),((0,2,1,2,1),8153084559619),((0,2,2,1,1),8148504387844),((0,3,1,1,1),9304436674819),((1,1,1,1,1),12805789148961),((1,1,1,1,2),7089804032600),((1,1,1,2,1),7089570199880),((1,1,2,1,1),7089301768250),((1,2,1,1,1),7157484374585),((2,1,1,1,1),8256464655875)],[((0,1,1,1,1),12805789152786),((0,1,1,1,2),7235815757601),((0,1,1,2,1),7377281173281),((0,1,2,1,1),7377047271201),((0,2,1,1,1),7376778793761),((1,1,1,1,1),7377219975201)],[((0,1,1,1,1),8476731606546)],[],[],[],[]] a
  let f6_listRows12 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,1,1,2),7397969510688),((0,0,1,1,3),12595632351576),((0,0,1,1,4),12822728754976),((0,0,1,2,2),12805852309041),((0,0,1,2,3),9224366197337),((0,0,1,3,2),10494657572897),((0,0,2,1,2),12805834418240),((0,0,2,1,3),8266570668633),((0,0,2,2,2),8158732362048),((0,0,3,1,2),9326158233888),((0,1,1,1,2),12663616255521),((0,1,1,1,3),7164928924249),((0,1,1,2,2),7375392675904),((0,1,2,1,2),7375694595889),((0,2,1,1,2),8476810053139),((1,0,1,1,2),12663347835411),((1,0,1,1,3),7094082218585),((1,0,1,2,2),7093597382720),((1,0,2,1,2),7377281034560),((1,1,1,1,2),7162316867360),((2,0,1,1,2),8158346619200)],[((0,0,1,1,2),12590333395460),((0,0,1,1,3),7167078902361),((0,0,1,2,2),7377298925361),((0,0,2,1,2),7235062867761),((0,1,1,1,2),7235062871841),((1,0,1,1,2),7234794455571)],[((0,0,1,1,2),8158631831601)],[],[],[],[]] a
  let f6_listRows13 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7398470277184),((0,1,1,1,2),12663616255521),((0,1,1,1,3),12822494852641),((0,1,1,2,1),12805332284961),((0,1,1,2,2),10392614103632),((0,1,1,3,1),11650020161057),((0,1,2,1,1),12518356900160),((0,1,2,1,2),9305871501648),((0,1,2,2,1),9305603005248),((0,1,3,1,1),10478480874048),((0,2,1,1,1),12660072929600),((0,2,1,1,2),8146231380304),((0,2,1,2,1),8145962883904),((0,2,2,1,1),8476487362609),((0,3,1,1,1),9306006182464),((1,1,1,1,1),12805789152786),((1,1,1,1,2),7162783484240),((1,1,1,2,1),7162514987840),((1,1,2,1,1),7089803516480),((1,2,1,1,1),7231519545920),((2,1,1,1,1),8331003583040)],[((0,1,1,1,1),12659192075780),((0,1,1,1,2),7235062871841),((0,1,1,2,1),7376778901281),((0,1,2,1,1),7377047267121),((0,2,1,1,1),7376778770721),((1,1,1,1,1),7377219979026)],[((0,1,1,1,1),8476497819681)],[],[],[],[]] a
  let f6_listRows14 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7397435520769),((0,1,1,1,2),12663616255521),((0,1,1,1,3),12821406566416),((0,1,1,2,1),12805332284961),((0,1,1,2,2),10675812382502),((0,1,1,3,1),11648880499472),((0,1,2,1,1),12518356900160),((0,1,2,1,2),9325893658113),((0,1,2,2,1),9321315640833),((0,1,3,1,1),10476962719233),((0,2,1,1,1),12660072929600),((0,2,1,1,2),8157662558209),((0,2,1,2,1),8153084540929),((0,2,2,1,1),8330190805834),((0,3,1,1,1),9304436652289),((1,1,1,1,1),12805789152786),((1,1,1,1,2),7162783484240),((1,1,1,2,1),7162514987840),((1,1,2,1,1),7089803516480),((1,2,1,1,1),7231519545920),((2,1,1,1,1),8331003583040)],[((0,1,1,1,1),12659192075780),((0,1,1,1,2),7235062871841),((0,1,1,2,1),7376778901281),((0,1,2,1,1),7377047267121),((0,2,1,1,1),7376778770721),((1,1,1,1,1),7377219979026)],[((0,1,1,1,1),8476497819681)],[],[],[],[]] a
  let f6_listRows15 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,1,1,1),12822716360241),((0,0,1,1,2),7398471247953),((0,0,1,1,3),12595632351576),((0,0,1,1,4),12822728754976),((0,0,1,2,1),7398237415233),((0,0,1,2,2),12805852309041),((0,0,1,2,3),9221330139737),((0,0,1,3,1),12805817313351),((0,0,1,3,2),12519864903751),((0,0,1,4,1),11649934252832),((0,0,2,1,1),8496947140098),((0,0,2,1,2),12663616251441),((0,0,2,1,3),8263552428633),((0,0,2,2,1),12805332280881),((0,0,2,2,2),8158731839553),((0,0,2,3,1),8474005760328),((0,0,3,1,1),12805600650801),((0,0,3,1,2),9325893654018),((0,0,3,2,1),9321315636738),((0,0,4,1,1),10476962715138),((0,1,1,1,1),7398470277184),((0,1,1,1,2),12663616255521),((0,1,1,1,3),12822745531936),((0,1,1,2,1),12805332284961),((0,1,1,2,2),10494657181217),((0,1,1,3,1),11651024770592),((0,1,2,1,1),12805600650801),((0,1,2,1,2),9326962951713),((0,1,2,2,1),9323187033633),((0,1,3,1,1),10471695820548),((0,2,1,1,1),12805600654881),((0,2,1,1,2),8146231380304),((0,2,1,2,1),8145962883904),((0,2,2,1,1),8476487362609),((0,3,1,1,1),9306006182464),((1,0,1,1,1),7397872861700),((1,0,1,1,2),12663347835411),((1,0,1,1,3),7094082218585),((1,0,1,2,1),12805063864851),((1,0,1,2,2),7374503508035),((1,0,1,3,1),7093865163080),((1,0,2,1,1),12805789152786),((1,0,2,1,2),7161744730970),((1,0,2,2,1),7161779333705),((1,0,3,1,1),7376908625975),((1,1,1,1,1),12805789152786),((1,1,1,1,2),7162818472535),((1,1,1,2,1),7162584639815),((1,1,2,1,1),7230767254055),((1,2,1,1,1),7231304124455),((2,0,1,1,1),12805332173331),((2,0,1,1,2),8260458751490),((2,0,1,2,1),8260759623170),((2,0,2,1,1),8157639778820),((2,1,1,1,1),8329479095810),((3,0,1,1,1),9305377317380)],[((0,0,1,1,1),7398442149681),((0,0,1,1,2),12552114874161),((0,0,1,1,3),7167078902361),((0,0,1,2,1),12548372440881),((0,0,1,2,2),7377298925361),((0,0,1,3,1),7377263864136),((0,0,2,1,1),12805555365681),((0,0,2,1,2),7235062867761),((0,0,2,2,1),7376778897201),((0,0,3,1,1),7377047267121),((0,1,1,1,1),12805555369761),((0,1,1,1,2),7235062871841),((0,1,1,2,1),7376778901281),((0,1,2,1,1),7377047267121),((0,2,1,1,1),7377047271201),((1,0,1,1,1),12805286953491),((1,0,1,1,2),7234794455571),((1,0,1,2,1),7376510485011),((1,0,2,1,1),7377219979026),((1,1,1,1,1),7377219979026),((2,0,1,1,1),7376778793491)],[((0,0,1,1,1),12604211996721),((0,0,1,1,2),8158631831601),((0,0,1,2,1),8154889398321),((0,0,2,1,1),8476497815601),((0,1,1,1,1),8476497819681),((1,0,1,1,1),8476229407251)],[((0,0,1,1,1),9305946597681)],[],[],[]] a
  let f6_listRows16 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[],[((1,1,1,1,1),7376927750721)],[],[],[],[],[]] a
  let f6_listRows17 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,1,1,1,1),7397871737104),((0,1,1,1,2),12805851932466),((0,1,1,1,3),9293070473552),((0,1,1,2,1),12732603590450),((0,1,1,2,2),10473062472272),((0,1,1,3,1),12591336851521),((0,1,2,1,1),12805600274226),((0,1,2,1,2),7160943286864),((0,1,2,2,1),7161245206849),((0,1,3,1,1),7375549999159),((0,2,1,1,1),12805331846691),((0,2,1,1,2),9286951049808),((0,2,1,2,1),9287252969793),((0,2,2,1,1),8153076357904),((0,3,1,1,1),10674084816678),((1,1,1,1,1),12805497907521),((1,1,1,1,2),7235815242320),((1,1,1,2,1),7374631434290),((1,1,2,1,1),7304050145330),((1,2,1,1,1),7303781717795),((2,1,1,1,1),8158899636530)],[((0,1,1,1,1),12732483463760),((0,1,1,1,2),7233183840306),((0,1,1,2,1),7377280727361),((0,1,2,1,1),7377046829106),((0,2,1,1,1),7376778401571),((1,1,1,1,1),7376927750721)],[((0,1,1,1,1),8154888898866)],[],[],[],[]] a
  let f6_listRows18 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,1,1,1),12822496297521),((0,0,1,1,2),7397126969688),((0,0,1,1,3),12593751796056),((0,0,1,1,4),12821675059216),((0,0,1,2,1),7240006346823),((0,0,1,2,2),12804213450561),((0,0,1,2,3),9224367118937),((0,0,1,3,1),12804136986695),((0,0,1,3,2),10321489405697),((0,0,1,4,1),11649691234562),((0,0,2,1,1),9439012890422),((0,0,2,1,2),12804515370546),((0,0,2,1,3),8266571590233),((0,0,2,2,1),12731801863730),((0,0,2,2,2),8148763024218),((0,0,2,3,1),8476688476488),((0,0,3,1,1),12804388591414),((0,0,3,1,2),9432145962498),((0,0,3,2,1),11774669788982),((0,0,4,1,1),10478222131713),((0,1,1,1,1),7397871737104),((0,1,1,1,2),12805851932466),((0,1,1,1,3),9293069818457),((0,1,1,2,1),12805834172481),((0,1,1,2,2),10494121490177),((0,1,1,3,1),11649484470017),((0,1,2,1,1),12805600274226),((0,1,2,1,2),7160943286864),((0,1,2,2,1),7161245206849),((0,1,3,1,1),7375549999159),((0,2,1,1,1),12805331846691),((0,2,1,1,2),8262285269584),((0,2,1,2,1),8262018992449),((0,2,2,1,1),8153076357904),((0,3,1,1,1),9305376185104),((1,0,1,1,1),7398155835680),((1,0,1,1,2),12805834172481),((1,0,1,1,3),8266571590233),((1,0,1,2,1),12805834172481),((1,0,1,2,2),7233656793680),((1,0,1,3,1),7375298394440),((1,0,2,1,1),12805600274226),((1,0,2,1,2),9325890324738),((1,0,2,2,1),7302981093170),((1,0,3,1,1),10476958337538),((1,1,1,1,1),12805497907521),((1,1,1,1,2),7162782849620),((1,1,1,2,1),7302394107680),((1,1,2,1,1),8329192232464),((1,2,1,1,1),7303781717795),((2,0,1,1,1),12805314090516),((2,0,1,1,2),8335298603600),((2,0,1,2,1),8144235879200),((2,0,2,1,1),8403484477490),((2,1,1,1,1),9429522097684),((3,0,1,1,1),9305660283680)],[((0,0,1,1,1),7398237880881),((0,0,1,1,2),12805851936291),((0,0,1,1,3),7164929976921),((0,0,1,2,1),12805821638721),((0,0,1,2,2),7375392680001),((0,0,1,3,1),11649682682117),((0,0,2,1,1),12805555361586),((0,0,2,1,2),7375694599986),((0,0,2,2,1),9321844945413),((0,0,3,1,1),10477207925253),((0,1,1,1,1),12548372002866),((0,1,1,1,2),7377298487346),((0,1,1,2,1),7377280727361),((0,1,2,1,1),7377046829106),((0,2,1,1,1),7376778401571),((1,0,1,1,1),12544076052801),((1,0,1,1,2),7377280727361),((1,0,1,2,1),7377280727361),((1,0,2,1,1),7377046829106),((1,1,1,1,1),7376927750721),((2,0,1,1,1),7376760645396)],[((0,0,1,1,1),12617091483171),((0,0,1,1,2),8476810118691),((0,0,1,2,1),8476764088641),((0,0,2,1,1),8476497811506),((0,1,1,1,1),8154888898866),((1,0,1,1,1),8150592948801)],[((0,0,1,1,1),9323120006691)],[],[],[]] a
  let f6_listRows19 (a : Fin 7) : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat) := ![[((0,0,0,1,1),7398485022512),((0,0,0,1,2),12822227927841),((0,0,0,1,3),10478546011681),((0,0,0,1,4),12822742517281),((0,0,0,1,5),12822742517281),((0,0,0,2,1),12822746911280),((0,0,0,2,2),8497963087952),((0,0,0,2,3),12174742284632),((0,0,0,2,4),12822490850881),((0,0,0,3,1),9306020927792),((0,0,0,3,2),12109830264646),((0,0,0,3,3),8876475837017),((0,0,0,4,1),12749443848752),((0,0,0,4,2),10478479882832),((0,0,0,5,1),11649932221232),((0,0,1,1,1),12822715254561),((0,0,1,1,2),7398471313488),((0,0,1,1,3),12593684703576),((0,0,1,1,4),12822229815346),((0,0,1,2,1),7398237415233),((0,0,1,2,2),12804213450561),((0,0,1,2,3),8876459063897),((0,0,1,3,1),12552316135233),((0,0,1,3,2),10494657173042),((0,0,1,4,1),11651022738992),((0,0,2,1,1),8158983497793),((0,0,2,1,2),12804515370546),((0,0,2,1,3),8266505152848),((0,0,2,2,1),12604022990913),((0,0,2,2,2),8158731839553),((0,0,2,3,1),8158833092673),((0,0,3,1,1),12676232128833),((0,0,3,1,2),9306007218768),((0,0,3,2,1),9305773320513),((0,0,4,1,1),10477225650753),((0,1,0,1,1),12822429980720),((0,1,0,1,2),7398471317584),((0,1,0,1,3),12539715467344),((0,1,0,1,4),12822490859041),((0,1,0,2,1),7398237419329),((0,1,0,2,2),12662209132880),((0,1,0,2,3),12818720032291),((0,1,0,3,1),12803885328455),((0,1,0,3,2),12110031595591),((0,1,0,4,1),11649691222307),((0,1,1,1,1),7398488102704),((0,1,1,1,2),12804230235681),((0,1,1,1,3),12662007335206),((0,1,1,2,1),12730929665840),((0,1,1,2,2),10494122591777),((0,1,1,3,1),11772662782007),((0,1,2,1,1),12804528674871),((0,1,2,1,2),9434819619408),((0,1,2,2,1),9327064196673),((0,1,3,1,1),10478299399713),((0,2,0,1,1),8158965741904),((0,2,0,1,2),12604256893264),((0,2,0,1,3),8146232424784),((0,2,0,2,1),12731801863715),((0,2,0,2,2),8150644243024),((0,2,0,3,1),8476705777729),((0,2,1,1,1),12731801601830),((0,2,1,1,2),8150527391824),((0,2,1,2,1),8476755724609),((0,2,2,1,1),8154822301744),((0,3,0,1,1),12676214372944),((0,3,0,1,2),9306007222864),((0,3,0,2,1),9305773324609),((0,3,1,1,1),9306024007984),((0,4,0,1,1),10477207894864),((1,0,0,1,1),12822716364306),((1,0,0,1,2),7398471774800),((1,0,0,1,3),12595630324056),((1,0,0,1,4),12822229823506),((1,0,0,2,1),7398488494640),((1,0,0,2,2),12805765949511),((1,0,0,2,3),9212758030937),((1,0,0,3,1),12805765949511),((1,0,0,3,2),10478479882832),((1,0,0,4,1),11649932221232),((1,0,1,1,1),7398488494640),((1,0,1,1,2),12804515378706),((1,0,1,1,3),12814306674196),((1,0,1,2,1),12804226623816),((1,0,1,2,2),8332614773328),((1,0,1,3,1),8474340239688),((1,0,2,1,1),12732532434741),((1,0,2,1,2),9326157664788),((1,0,2,2,1),9325726963218),((1,0,3,1,1),10477225681428),((1,1,0,1,1),7398155770160),((1,1,0,1,2),12805851932451),((1,1,0,1,3),8266572249424),((1,1,0,2,1),12730661053731),((1,1,0,2,2),7233388362320),((1,1,0,3,1),7375046736200),((1,1,1,1,1),12804529731606),((1,1,1,1,2),7089786231380),((1,1,1,2,1),7302108895280),((1,1,2,1,1),7304050145330),((1,2,0,1,1),12805600274211),((1,2,0,1,2),9305383975504),((1,2,0,2,1),7302981093155),((1,2,1,1,1),7302980765735),((1,3,0,1,1),10478178155344),((2,0,0,1,1),8497970565680),((2,0,0,1,2),12804515378706),((2,0,0,1,3),8266506594905),((2,0,0,2,1),12803894445846),((2,0,0,2,2),8150644830800),((2,0,0,3,1),8476755700040),((2,0,1,1,1),12805314090516),((2,0,1,1,2),8158463431730),((2,0,1,2,1),8154956452400),((2,0,2,1,1),8403561769010),((2,1,0,1,1),12804530779926),((2,1,0,1,2),8335298542160),((2,1,0,2,1),8153081207600),((2,1,1,1,1),8404018026800),((2,2,0,1,1),8403484477475),((3,0,0,1,1),12677243228720),((3,0,0,1,2),9306007810640),((3,0,0,2,1),9306024530480),((3,0,1,1,1),9306024530480),((3,1,0,1,1),9305660218160),((4,0,0,1,1),10478489457200)],[((0,0,0,1,1),12822432261635),((0,0,0,1,2),7397969511201),((0,0,0,1,3),12595565193560),((0,0,0,1,4),12822725740321),((0,0,0,2,1),7398237872961),((0,0,0,2,2),12663479364185),((0,0,0,2,3),12822725732161),((0,0,0,3,1),12805814298695),((0,0,0,3,2),12507250534471),((0,0,0,4,1),11649691230467),((0,0,1,1,1),7398441044001),((0,0,1,1,2),12803408102450),((0,0,1,1,3),7164846111321),((0,0,1,2,1),12732603590450),((0,0,1,2,2),7375392680001),((0,0,1,3,1),8476756092993),((0,0,2,1,1),12732603590450),((0,0,2,1,2),7375694599986),((0,0,2,2,1),9305936505153),((0,0,3,1,1),10478462315073),((0,1,0,1,1),7398237881121),((0,1,0,1,2),12662224206425),((0,1,0,1,3),8263619525209),((0,1,0,2,1),12731801871875),((0,1,0,2,2),8474082228289),((0,1,0,3,1),11645822940677),((0,1,1,1,1),12731801609990),((0,1,1,1,2),7375409465121),((0,1,1,2,1),7162514487621),((0,1,2,1,1),7375707838776),((0,2,0,1,1),12805545891620),((0,2,0,1,2),9316886488579),((0,2,0,2,1),9321844945669),((0,2,1,1,1),7376778401571),((0,3,0,1,1),10477207925509),((1,0,0,1,1),7398442153746),((1,0,0,1,2),12551396275986),((1,0,0,1,3),7167076874841),((1,0,0,2,1),12615537731075),((1,0,0,2,2),7377195727176),((1,0,0,3,1),8476755700040),((1,0,1,1,1),12805555369746),((1,0,1,1,2),7375694608146),((1,0,1,2,1),7375405787721),((1,0,2,1,1),7303978989621),((1,1,0,1,1),12732558812675),((1,1,0,1,2),8332913949530),((1,1,0,2,1),8402492728835),((1,1,1,1,1),7375708895511),((1,2,0,1,1),8476487297060),((2,0,0,1,1),12805555369746),((2,0,0,1,2),7375694608146),((2,0,0,2,1),7375056836631),((2,0,1,1,1),7376760645396),((2,1,0,1,1),7375709943831),((3,0,0,1,1),10478188570115)],[((0,0,0,1,1),8497703240481),((0,0,0,1,2),12662413301510),((0,0,0,1,3),8266571725401),((0,0,0,2,1),12731801871875),((0,0,0,2,2),8158732362561),((0,0,0,3,1),8476707350856),((0,0,1,1,1),12731801609990),((0,0,1,1,2),8157661448481),((0,0,1,2,1),8476764088641),((0,0,2,1,1),8476497811506),((0,1,0,1,1),12732298667525),((0,1,0,1,2),8158732370721),((0,1,0,2,1),8154150712611),((0,1,1,1,1),8476765145121),((0,2,0,1,1),8476558452771),((1,0,0,1,1),12732307154435),((1,0,0,1,2),9432598947590),((1,0,0,2,1),9502004291075),((1,0,1,1,1),9502004029190),((1,1,0,1,1),9502500042245),((2,0,0,1,1),8476497819666)],[((0,0,0,1,1),12676975903521),((0,0,0,1,2),9305505547041),((0,0,0,2,1),9305773908801),((0,0,1,1,1),9305945492001),((0,1,0,1,1),9305773916961),((1,0,0,1,1),9305946601746)],[((0,0,0,1,1),10478222132001)],[],[]] a
  have f6_list_complete : ∀ (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true)
      (rows : List ((Fin 7×Fin 7×Fin 7×Fin 7×Fin 7)×Nat)) (ok : f6_listGood e a rows), ∃ n, f6_good e a b c d f q n := packed_f6_list_complete
  have f6_listCheck0 (a : Fin 7) : f6_listGood 0 a (f6_listRows0 a) := closed_forest_list_0.1 a
  have f6_listCheck1 (a : Fin 7) : f6_listGood 1 a (f6_listRows1 a) := closed_forest_list_0.2.1 a
  have f6_listCheck2 (a : Fin 7) : f6_listGood 2 a (f6_listRows2 a) := closed_forest_list_0.2.2.1 a
  have f6_listCheck3 (a : Fin 7) : f6_listGood 3 a (f6_listRows3 a) := closed_forest_list_0.2.2.2.1 a
  have f6_listCheck4 (a : Fin 7) : f6_listGood 4 a (f6_listRows4 a) := closed_forest_list_0.2.2.2.2 a
  have f6_listCheck5 (a : Fin 7) : f6_listGood 5 a (f6_listRows5 a) := closed_forest_list_1.1 a
  have f6_listCheck6 (a : Fin 7) : f6_listGood 6 a (f6_listRows6 a) := closed_forest_list_1.2.1 a
  have f6_listCheck7 (a : Fin 7) : f6_listGood 7 a (f6_listRows7 a) := closed_forest_list_1.2.2.1 a
  have f6_listCheck8 (a : Fin 7) : f6_listGood 8 a (f6_listRows8 a) := closed_forest_list_1.2.2.2.1 a
  have f6_listCheck9 (a : Fin 7) : f6_listGood 9 a (f6_listRows9 a) := closed_forest_list_1.2.2.2.2 a
  have f6_listCheck10 (a : Fin 7) : f6_listGood 10 a (f6_listRows10 a) := closed_forest_list_2.1 a
  have f6_listCheck11 (a : Fin 7) : f6_listGood 11 a (f6_listRows11 a) := closed_forest_list_2.2.1 a
  have f6_listCheck12 (a : Fin 7) : f6_listGood 12 a (f6_listRows12 a) := closed_forest_list_2.2.2.1 a
  have f6_listCheck13 (a : Fin 7) : f6_listGood 13 a (f6_listRows13 a) := closed_forest_list_2.2.2.2.1 a
  have f6_listCheck14 (a : Fin 7) : f6_listGood 14 a (f6_listRows14 a) := closed_forest_list_2.2.2.2.2 a
  have f6_listCheck15 (a : Fin 7) : f6_listGood 15 a (f6_listRows15 a) := closed_forest_list_15 a
  have f6_listCheck16 (a : Fin 7) : f6_listGood 16 a (f6_listRows16 a) := closed_forest_list_16 a
  have f6_listCheck17 (a : Fin 7) : f6_listGood 17 a (f6_listRows17 a) := closed_forest_list_17 a
  have f6_listCheck18 (a : Fin 7) : f6_listGood 18 a (f6_listRows18 a) := closed_forest_list_18 a
  have f6_listCheck19 (a : Fin 7) : f6_listGood 19 a (f6_listRows19 a) := closed_forest_list_19 a
  have f6_complete (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true) : ∃ n, f6_good e a b c d f q n := by
    fin_cases e
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck0 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck1 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck2 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck3 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck4 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck5 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck6 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck7 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck8 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck9 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck10 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck11 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck12 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck13 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck14 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck15 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck16 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck17 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck18 a)
    · exact f6_list_complete _ _ _ _ _ _ _ h _ (f6_listCheck19 a)
  exact f6_complete

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6p_partition :
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (x : Fin 6 ↪ Fin 21)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  have no_branch : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
      (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c), b=c := packed_no_branch
  have f6p_partition (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (x : Fin 6 ↪ Fin 21)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 6 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
    have hU (w : Fin 21) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
      refine ⟨(mem_sdiff.mp hw).1,?_⟩
      intro i h
      exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    have hL (i : Fin 6) (w : Fin 21) (hw : w∈L i) :
        w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
    change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro w hwi hwj
      have hw := hU w (hL i w hwi).1
      exact (x.injective.ne hij) (no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
        (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
    · intro w hw v hv hadj
      have hex : ∃ i : Fin 6, w∈L i := by
        rcases mem_union.mp hw with h|h
        · rcases mem_union.mp h with h|h
          · rcases mem_union.mp h with h|h
            · rcases mem_union.mp h with h|h
              · rcases mem_union.mp h with h|h
                · exact ⟨0,h⟩
                · exact ⟨1,h⟩
              · exact ⟨2,h⟩
            · exact ⟨3,h⟩
          · exact ⟨4,h⟩
        · exact ⟨5,h⟩
      obtain ⟨i,hi⟩:=hex
      have hh := hU w (hL i w hi).1
      exact (hU v hv).2 i (no_branch C T w v (x i) (hn w hh.1 hh.2)
        (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
    · intro w hw i hadj
      have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
      apply (mem_sdiff.mp hw).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hh)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hh)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hh))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hh)))
      · exact mem_union_left _ (mem_union_right _ (hh))
      · exact mem_union_right _ (hh)
    · intro w y z hw hy hz hwy hwz
      have hh := hU w (mem_sdiff.mp hw).1
      exact no_branch C T w y z (hn w hh.1 hh.2)
        (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz
  exact f6p_partition

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_indexed :
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 20) (hc : ∀ i j : Fin 6, f6_core e i j=true ↔ C.Adj (x i) (x j)), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      ∃ a b c d f q : Fin 7, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧ q.val=(L 5).card ∧
          f6_eligible e a b c d f q=true ∧
          ∃ g : Fin 12 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → f6_edge e a b c d f q i j=true := by
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  have pair_order : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z), ∃ l : List (Fin 21), l.Nodup ∧ l.toFinset=T ∧
        ∀ i j : Nat, (hi : i<l.length) → (hj : j<l.length) →
          C.Adj l[i] l[j] → i/2=j/2 := packed_pair_order
  have f6p_partition : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (x : Fin 6 ↪ Fin 21)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := packed_f6p_partition
  have f6_indexed (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 20) (hc : ∀ i j : Fin 6, f6_core e i j=true ↔ C.Adj (x i) (x j)) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      ∃ a b c d f q : Fin 7, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧ q.val=(L 5).card ∧
          f6_eligible e a b c d f q=true ∧
          ∃ g : Fin 12 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → f6_edge e a b c d f q i j=true := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 6 => U.filter (C.Adj (x i))
    let V := L 0∪L 1∪L 2∪L 3∪L 4∪L 5
    let R := U\V
    obtain ⟨hdis,hleaf,hres,hm⟩ := f6p_partition C T x (fun i=>(hx i).1) hn
    change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
    change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
    change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
    change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
    have hB : B.card=6 := by simp [B,card_image_of_injective _ x.injective]
    have hBT : B⊆T := by
      intro u hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact (hx i).1
    have hU : U.card=6 := by rw [card_sdiff_of_subset hBT,hB,hT]
    have hLU (i : Fin 6) : L i⊆U := filter_subset _ _
    have hVU : V⊆U := union_subset (union_subset (union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)) (hLU 4)) (hLU 5)
    have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card+(L 5).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 5 (by decide),hdis 1 5 (by decide)⟩,hdis 2 5 (by decide)⟩,hdis 3 5 (by decide)⟩,hdis 4 5 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 4 (by decide),hdis 1 4 (by decide)⟩,hdis 2 4 (by decide)⟩,hdis 3 4 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
        card_union_of_disjoint (hdis 0 1 (by decide))]
    have hR : R.card=6-V.card := by rw [card_sdiff_of_subset hVU,hU]
    have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card+(L 5).card ≤ 6 := by
      have h:=card_le_card hVU
      omega
    let a : Fin 7 := ⟨(L 0).card,by omega⟩
    let b : Fin 7 := ⟨(L 1).card,by omega⟩
    let c : Fin 7 := ⟨(L 2).card,by omega⟩
    let d : Fin 7 := ⟨(L 3).card,by omega⟩
    let f : Fin 7 := ⟨(L 4).card,by omega⟩
    let q : Fin 7 := ⟨(L 5).card,by omega⟩
    have hdeg (i : Fin 6) :
        2 ≤ (L i).card+((univ : Finset (Fin 6)).filter (fun j=>f6_core e i j=true)).card := by
      let D := (univ : Finset (Fin 6)).filter (fun j=>f6_core e i j=true)
      have hsub : T.filter (C.Adj (x i))⊆L i∪D.image x := by
        intro u hu
        obtain ⟨huT,ha⟩:=mem_filter.mp hu
        by_cases h : u∈B
        · obtain ⟨j,_,rfl⟩:=mem_image.mp h
          exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hc i j).mpr ha⟩,rfl⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huT,h⟩,ha⟩)
      obtain ⟨v,hv,w,hw,hn,hiav,hiaw⟩:=(hx i).2
      have hpair : ({v,w}:Finset (Fin 21))⊆T.filter (C.Adj (x i)) := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact mem_filter.mpr ⟨hv,hiav⟩
        · exact mem_filter.mpr ⟨hw,hiaw⟩
      have h2:=card_le_card hpair
      rw [card_insert_of_notMem (by simp [hn]),card_singleton] at h2
      have h3:=card_le_card hsub
      have h4:=card_union_le (L i) (D.image x)
      rw [card_image_of_injective _ x.injective] at h4
      exact h2.trans (h3.trans h4)
    have hcard : ∀ (e : Fin 20) (i : Fin 6) (n : Fin 7),
        2≤n.val+((univ : Finset (Fin 6)).filter (fun j=>f6_core e i j=true)).card →
        f6_need e i≤n.val := by decide
    have hel : f6_eligible e a b c d f q=true := by
      simp only [f6_eligible,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨hsum,hcard e 0 a (hdeg 0)⟩,hcard e 1 b (hdeg 1)⟩,hcard e 2 c (hdeg 2)⟩,hcard e 3 d (hdeg 3)⟩,hcard e 4 f (hdeg 4)⟩,hcard e 5 q (hdeg 5)⟩
    obtain ⟨r,hrn,hr,hord⟩:=pair_order C R hm
    have hrl : r.length=R.card := by rw [←List.toFinset_card_of_nodup hrn,hr]
    have hrmem (u : Fin 21) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
    have hbmem (u : Fin 21) : u∈B ↔ ∃ i : Fin 6, x i=u := by simp [B]
    have hUB (u : Fin 21) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
    have hLR (i : Fin 6) (u : Fin 21) (hu : u∈L i) : u∉R := by
      intro h
      apply (mem_sdiff.mp h).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hu)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hu)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hu))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hu)))
      · exact mem_union_left _ (mem_union_right _ (hu))
      · exact mem_union_right _ (hu)
    let p := [x 0,x 1,x 2,x 3,x 4,x 5]
    let p0 := p++(L 0).toList
    let p1 := p0++(L 1).toList
    let p2 := p1++(L 2).toList
    let p3 := p2++(L 3).toList
    let p4 := p3++(L 4).toList
    let p5 := p4++(L 5).toList
    let l := p5++r
    have hp : p.length=6 := rfl
    have hp0 : p0.length=6+a.val := by simp [p0,hp,a]
    have hp1 : p1.length=6+a.val+b.val := by simp [p1,hp0,b]
    have hp2 : p2.length=6+a.val+b.val+c.val := by simp [p2,hp1,c]
    have hp3 : p3.length=6+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
    have hp4 : p4.length=6+a.val+b.val+c.val+d.val+f.val := by simp [p4,hp3,f]
    have hp5 : p5.length=6+a.val+b.val+c.val+d.val+f.val+q.val := by simp [p5,hp4,q]
    have hl : l.length=12 := by
      simp only [l,List.length_append,hp5,hrl,hR,hV,a,b,c,d,f,q]
      omega
    have hpn : p.Nodup := by
      simp [p,x.injective.ne (show (0:Fin 6)≠1 by decide),
        x.injective.ne (show (0:Fin 6)≠2 by decide),x.injective.ne (show (1:Fin 6)≠2 by decide),x.injective.ne (show (0:Fin 6)≠3 by decide),x.injective.ne (show (1:Fin 6)≠3 by decide),x.injective.ne (show (2:Fin 6)≠3 by decide),x.injective.ne (show (0:Fin 6)≠4 by decide),x.injective.ne (show (1:Fin 6)≠4 by decide),x.injective.ne (show (2:Fin 6)≠4 by decide),x.injective.ne (show (3:Fin 6)≠4 by decide),x.injective.ne (show (0:Fin 6)≠5 by decide),x.injective.ne (show (1:Fin 6)≠5 by decide),x.injective.ne (show (2:Fin 6)≠5 by decide),x.injective.ne (show (3:Fin 6)≠5 by decide),x.injective.ne (show (4:Fin 6)≠5 by decide)]
    have hpmem (u : Fin 21) (hu : u∈p) : u∈B := by
      simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have pL (i : Fin 6) (u : Fin 21) (hu : u∈p) (v : Fin 21) (hv : v∈(L i).toList) : u≠v := by
      intro h
      exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
    have LL (i j : Fin 6) (hne : i≠j) (u : Fin 21) (hu : u∈(L i).toList)
        (v : Fin 21) (hv : v∈(L j).toList) : u≠v := by
      intro h
      exact Finset.disjoint_left.mp (hdis i j hne) (mem_toList.mp hu) (h.symm ▸ mem_toList.mp hv)
    have hp0n : p0.Nodup := List.nodup_append.mpr ⟨hpn,(L 0).nodup_toList,pL 0⟩
    have hp1n : p1.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp0n,(L 1).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · exact pL 1 u h v hv
      · exact LL 0 1 (by decide) u h v hv
    have hp2n : p2.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp1n,(L 2).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · exact pL 2 u h v hv
        · exact LL 0 2 (by decide) u h v hv
      · exact LL 1 2 (by decide) u h v hv
    have hp3n : p3.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp2n,(L 3).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact pL 3 u h v hv
          · exact LL 0 3 (by decide) u h v hv
        · exact LL 1 3 (by decide) u h v hv
      · exact LL 2 3 (by decide) u h v hv
    have hp4n : p4.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp3n,(L 4).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · exact pL 4 u h v hv
            · exact LL 0 4 (by decide) u h v hv
          · exact LL 1 4 (by decide) u h v hv
        · exact LL 2 4 (by decide) u h v hv
      · exact LL 3 4 (by decide) u h v hv
    have hp5n : p5.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp4n,(L 5).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · rcases List.mem_append.mp h with h|h
              · exact pL 5 u h v hv
              · exact LL 0 5 (by decide) u h v hv
            · exact LL 1 5 (by decide) u h v hv
          · exact LL 2 5 (by decide) u h v hv
        · exact LL 3 5 (by decide) u h v hv
      · exact LL 4 5 (by decide) u h v hv
    have hln : l.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp5n,hrn,?_⟩
      intro u hu v hv he
      have hvr: v∈R := (hrmem v).mp hv
      subst v
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · rcases List.mem_append.mp h with h|h
              · rcases List.mem_append.mp h with h|h
                · exact hUB u (mem_sdiff.mp hvr).1 (hpmem u h)
                · exact hLR 0 u (mem_toList.mp h) hvr
              · exact hLR 1 u (mem_toList.mp h) hvr
            · exact hLR 2 u (mem_toList.mp h) hvr
          · exact hLR 3 u (mem_toList.mp h) hvr
        · exact hLR 4 u (mem_toList.mp h) hvr
      · exact hLR 5 u (mem_toList.mp h) hvr
    let g : Fin 12 ↪ Fin 21 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
    have g0 (i : Fin 12) (hi : i.val < 6) : g i=x ⟨i.val,hi⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_left (show i.val < p.length by omega)]
      interval_cases hv : i.val  <;> simp [p,hv]
    have gL0 (i : Fin 12) (h0 : 6 ≤ i.val) (h1 : i.val < 6+a.val) : g i∈L 0 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_right (show p.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL1 (i : Fin 12) (h0 : 6+a.val ≤ i.val) (h1 : i.val < 6+a.val+b.val) : g i∈L 1 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_right (show p0.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL2 (i : Fin 12) (h0 : 6+a.val+b.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val) : g i∈L 2 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_right (show p1.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL3 (i : Fin 12) (h0 : 6+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val+d.val) : g i∈L 3 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_right (show p2.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL4 (i : Fin 12) (h0 : 6+a.val+b.val+c.val+d.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val+d.val+f.val) : g i∈L 4 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_right (show p3.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL5 (i : Fin 12) (h0 : 6+a.val+b.val+c.val+d.val+f.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val+d.val+f.val+q.val) : g i∈L 5 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_right (show p4.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have hsuml : l.length=p5.length+r.length := List.length_append
    have hrl' : r.length=12-(6+a.val+b.val+c.val+d.val+f.val+q.val) := by omega
    have gR (i : Fin 12) (h0 : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ i.val) :
        g i=r[i.val-(6+a.val+b.val+c.val+d.val+f.val+q.val)]'(by omega) := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_right (show p5.length ≤ i.val by omega)]
      congr 1
      omega
    have gRm (i : Fin 12) (h0 : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ i.val) : g i∈R := by
      rw [gR i h0]
      exact (hrmem _).mp (List.getElem_mem _)
    have gU (i : Fin 12) (hi : 6 ≤ i.val) : g i∈U := by
      by_cases h0 : i.val < 6+a.val
      · exact hLU _ (gL0 i hi h0)
      by_cases h1 : i.val < 6+a.val+b.val
      · exact hLU _ (gL1 i (by omega) h1)
      by_cases h2 : i.val < 6+a.val+b.val+c.val
      · exact hLU _ (gL2 i (by omega) h2)
      by_cases h3 : i.val < 6+a.val+b.val+c.val+d.val
      · exact hLU _ (gL3 i (by omega) h3)
      by_cases h4 : i.val < 6+a.val+b.val+c.val+d.val+f.val
      · exact hLU _ (gL4 i (by omega) h4)
      by_cases h5 : i.val < 6+a.val+b.val+c.val+d.val+f.val+q.val
      · exact hLU _ (gL5 i (by omega) h5)
      exact (mem_sdiff.mp (gRm i (by omega))).1
    refine ⟨a,b,c,d,f,q,rfl,rfl,rfl,rfl,rfl,rfl,hel,g,?_⟩
    have symm : ∀ i j : Fin 12, f6_edge e a b c d f q i j=f6_edge e a b c d f q j i := by
      intro i j
      by_cases h : i=j
      · subst j; rfl
      · simp only [f6_edge,if_neg h,if_neg (Ne.symm h)]
        rw [min_comm j i,max_comm j i]
    suffices hh : ∀ i j : Fin 12, i < j → C.Adj (g i) (g j) → f6_edge e a b c d f q i j=true by
      intro i j hadj
      rcases lt_trichotomy i j with hi|rfl|hj
      · exact hh i j hi hadj
      · exact (hadj.ne rfl).elim
      · rw [symm]
        exact hh j i hj hadj.symm
    intro i j hij ha
    have hv : i.val < j.val := hij
    have hne : i≠j := ne_of_lt hij
    simp only [f6_edge,if_neg hne,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    by_cases hj : j.val < 6
    · rw [if_pos hj]
      have hi : i.val < 6 := by omega
      rw [g0 i hi,g0 j hj] at ha
      have hfi : Fin.ofNat 6 i.val = (⟨i.val,hi⟩ : Fin 6) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
      have hfj : Fin.ofNat 6 j.val = (⟨j.val,hj⟩ : Fin 6) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
      rw [hfi,hfj]
      exact (hc _ _).mpr ha
    rw [if_neg hj]
    by_cases hi : i.val < 6
    · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
      have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
      have f0 (k : Fin 6) (h : g j∈L k) (u : Fin 6) (hu : g j∈L u) : k=u := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis k u hne) h hu
      by_cases h0 : j.val < 6+a.val
      · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
        have eq0 := congrArg Fin.val he
        change i.val=0 at eq0
        simp [eq0,h0]
      by_cases h1 : j.val < 6+a.val+b.val
      · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
        have eq1 := congrArg Fin.val he
        change i.val=1 at eq1
        simp [eq1,h0,h1]
        omega
      by_cases h2 : j.val < 6+a.val+b.val+c.val
      · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
        have eq2 := congrArg Fin.val he
        change i.val=2 at eq2
        simp [eq2,h0,h1,h2]
        omega
      by_cases h3 : j.val < 6+a.val+b.val+c.val+d.val
      · have he := f0 _ hLj 3 (gL3 j (by omega) h3)
        have eq3 := congrArg Fin.val he
        change i.val=3 at eq3
        simp [eq3,h0,h1,h2,h3]
        omega
      by_cases h4 : j.val < 6+a.val+b.val+c.val+d.val+f.val
      · have he := f0 _ hLj 4 (gL4 j (by omega) h4)
        have eq4 := congrArg Fin.val he
        change i.val=4 at eq4
        simp [eq4,h0,h1,h2,h3,h4]
        omega
      by_cases h5 : j.val < 6+a.val+b.val+c.val+d.val+f.val+q.val
      · have he := f0 _ hLj 5 (gL5 j (by omega) h5)
        have eq5 := congrArg Fin.val he
        change i.val=5 at eq5
        simp [eq5,h0,h1,h2,h3,h4,h5]
        omega
      · exact (hres _ (gRm j (by omega)) _ had).elim
    have hji : 6 ≤ j.val := by omega
    have hi3 : 6 ≤ i.val := by omega
    have hiR : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ i.val := by
      by_contra hh
      by_cases h0 : i.val < 6+a.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 h0)))))) _ (gU j hji) ha
      by_cases h1 : i.val < 6+a.val+b.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) h1)))))) _ (gU j hji) ha
      by_cases h2 : i.val < 6+a.val+b.val+c.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) h2))))) _ (gU j hji) ha
      by_cases h3 : i.val < 6+a.val+b.val+c.val+d.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL3 i (by omega) h3)))) _ (gU j hji) ha
      by_cases h4 : i.val < 6+a.val+b.val+c.val+d.val+f.val
      · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL4 i (by omega) h4))) _ (gU j hji) ha
      exact hleaf _ (mem_union_right _ (gL5 i (by omega) (by omega))) _ (gU j hji) ha
    have hjR : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ j.val := by omega
    have ha' := ha
    rw [gR i hiR,gR j hjR] at ha'
    have hpair := hord _ _ _ _ ha' 
    simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,show i.val≠3 by omega,show i.val≠4 by omega,show i.val≠5 by omega,hiR,hjR,hpair]
  exact f6_indexed

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_encode5_spec :
  let f6_encode5 (p : Fin 5→Bool) : Fin 32 :=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  ∀ (p : Fin 5→Bool) (i : Fin 5), (f6_encode5 p).val.testBit i.val=p i := by
  let f6_encode5 (p : Fin 5→Bool) : Fin 32 :=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  have f6_encode5_spec (p : Fin 5→Bool) (i : Fin 5) : (f6_encode5 p).val.testBit i.val=p i := closed_new_encode p i
  exact f6_encode5_spec

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_checked_code :
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  ∀ (e : Fin 10) (m : Fin 32), ∃ t : Nat, f6_rawGood e m t := by
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  have f6_checked_code (e : Fin 10) (m : Fin 32) : ∃ t : Nat, f6_rawGood e m t := by
    fin_cases e
    · exact ⟨(#[5820672,4623617,4621601,4622498,4605249,4608162,4592034,4622499,4474209,4479138,4463010,4507811,4332194,4378787,4247971,4622500,3425665,3432610,3416482,3475619,3285666,3346595,3215779,3704996,2237346,2300067,2169251,2672804,1120931,1626276,577956,4622501] : Array Nat)[m.val]!, closed_f6_chunk0 m⟩
    · exact ⟨(#[5820673,4630786,4630562,4630804,4614662,4609287,4592935,4630804,4483846,4480263,4463911,4630804,4622504,4622505,4620713,4630804,3435526,3433735,3417383,4630804,3705000,3705001,3703209,4630804,2672808,2672809,2671017,4630804,4622506,4622507,4620715,4630804] : Array Nat)[m.val]!, closed_f6_chunk1 m⟩
    · exact ⟨(#[5820674,4673795,4630791,4630804,4614663,4614676,4630805,4630804,4483848,4480265,4508940,4630804,4379916,4614676,4630805,4630804,3435528,3433737,3476748,4630804,3347724,4614676,4630805,4630804,2301197,2301198,4622511,4630804,4608175,4614676,4630805,4630804] : Array Nat)[m.val]!, closed_f6_chunk2 m⟩
    · exact ⟨(#[5820675,4903172,4630793,4630804,4614665,4614676,4630805,4630804,4483849,4483860,4516117,4630804,4385301,4614676,4630805,4630804,3435530,3433739,3476751,4630804,3347727,4614676,4630805,4630804,2301199,4483860,4516117,4630804,4385301,4614676,4630805,4630804] : Array Nat)[m.val]!, closed_f6_chunk3 m⟩
    · exact ⟨(#[5820676,5820677,4630795,4630804,4614667,4614676,4630805,4630804,4483851,4483860,4516117,4630804,4385301,4614676,4630805,4630804,3435531,3435540,3483925,4630804,3353109,4614676,4630805,4630804,2304789,4483860,4516117,4630804,4385301,4614676,4630805,4630804] : Array Nat)[m.val]!, closed_f6_chunk4 m⟩
    · exact ⟨(#[5820678,4903176,4888616,4630796,4872264,4614668,4598324,4598324,4854120,4483860,4467500,4483860,4336460,4483860,4598324,4483860,3498256,3706129,2671921,4622514,1623377,4608178,4598324,4598324,560497,4483860,4463026,4483860,4332210,4483860,4598324,4483860] : Array Nat)[m.val]!, closed_f6_chunk5 m⟩
    · exact ⟨(#[5820679,4903177,4888617,4630804,4672012,4673813,4598324,4630804,4539180,4483860,4516117,4630804,4673814,4483860,4598324,4630804,3498257,3483922,2566194,4630804,3691795,4673813,4598324,4630804,2628915,4483860,4516117,4630804,4673814,4483860,4598324,4630804] : Array Nat)[m.val]!, closed_f6_chunk6 m⟩
    · exact ⟨(#[5820680,5820682,4673805,4630799,4672013,4614671,4598324,4598324,4885265,4483860,4516115,4483860,4385299,4483860,4598324,4483860,3836945,3435540,3483923,3435540,3353107,3435540,4598324,3435540,2304789,4483860,2304789,4483860,2304789,4483860,4598324,4483860] : Array Nat)[m.val]!, closed_f6_chunk7 m⟩
    · exact ⟨(#[5820681,5820683,4673806,4630804,4672015,4673813,4598324,4630804,4544786,4483860,4516117,4630804,4673814,4483860,4598324,4630804,3498258,3435540,3483925,4630804,3756310,3435540,4598324,4630804,2304789,4483860,4516117,4630804,2304789,4483860,4598324,4630804] : Array Nat)[m.val]!, closed_f6_chunk8 m⟩
    · exact ⟨(#[5820684,5820687,5705775,4672021,5818450,4614676,4598324,4614676,4885267,4901398,4467508,4467508,4254261,4614676,4598324,4614676,3834931,3435540,3754518,3435540,3353109,4614676,4598324,4614676,4901399,3435540,4467508,3435540,3353109,4614676,4598324,4614676] : Array Nat)[m.val]!, closed_f6_chunk9 m⟩
  exact f6_checked_code

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_raw_base :
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  ∀ (e : Fin 10) (m : Fin 32) (i j : Fin 5), f6_rawCore e m (Fin.castAdd 1 i) (Fin.castAdd 1 j)=f5_core e i j := by
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  have f6_raw_base (e : Fin 10) (m : Fin 32) (i j : Fin 5) :
      f6_rawCore e m (Fin.castAdd 1 i) (Fin.castAdd 1 j)=f5_core e i j := by
    fin_cases i <;> fin_cases j <;> rfl
  exact f6_raw_base

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_raw_last :
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  ∀ (e : Fin 10) (m : Fin 32) (i : Fin 5), f6_rawCore e m (Fin.castAdd 1 i) 5=m.val.testBit i.val := by
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  have f6_raw_last (e : Fin 10) (m : Fin 32) (i : Fin 5) :
      f6_rawCore e m (Fin.castAdd 1 i) 5=m.val.testBit i.val := by
    fin_cases i <;> rfl
  exact f6_raw_last

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_raw_symm :
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  ∀ (e : Fin 10) (m : Fin 32) (i j : Fin 6), f6_rawCore e m i j=f6_rawCore e m j i := by
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  have f6_raw_symm (e : Fin 10) (m : Fin 32) (i j : Fin 6) :
      f6_rawCore e m i j=f6_rawCore e m j i := by
    by_cases h:i=j
    · subst j; rfl
    · have h' : j≠i := Ne.symm h
      unfold f6_rawCore
      rw [min_comm i j,max_comm i j]
      simp only [h,h',if_false]
  exact f6_raw_symm

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_raw_exists :
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  ∀ (C : SimpleGraph (Fin 21)) (x : Fin 6 ↪ Fin 21) (e : Fin 10)
      (h : ∀ i j : Fin 5,f5_core e i j=true↔C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j))), ∃ m : Fin 32,∀ i j : Fin 6,f6_rawCore e m i j=true↔C.Adj (x i) (x j) := by
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_encode5 (p : Fin 5→Bool) : Fin 32 :=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  have f6_encode5_spec : ∀ (p : Fin 5→Bool) (i : Fin 5), (f6_encode5 p).val.testBit i.val=p i := packed_f6_encode5_spec
  have f6_raw_base : ∀ (e : Fin 10) (m : Fin 32) (i j : Fin 5), f6_rawCore e m (Fin.castAdd 1 i) (Fin.castAdd 1 j)=f5_core e i j := packed_f6_raw_base
  have f6_raw_last : ∀ (e : Fin 10) (m : Fin 32) (i : Fin 5), f6_rawCore e m (Fin.castAdd 1 i) 5=m.val.testBit i.val := packed_f6_raw_last
  have f6_raw_symm : ∀ (e : Fin 10) (m : Fin 32) (i j : Fin 6), f6_rawCore e m i j=f6_rawCore e m j i := packed_f6_raw_symm
  have f6_raw_exists (C : SimpleGraph (Fin 21)) (x : Fin 6 ↪ Fin 21) (e : Fin 10)
      (h : ∀ i j : Fin 5,f5_core e i j=true↔C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j))) :
      ∃ m : Fin 32,∀ i j : Fin 6,f6_rawCore e m i j=true↔C.Adj (x i) (x j) := by
    classical
    let m := f6_encode5 (fun i=>decide (C.Adj (x (Fin.castAdd 1 i)) (x 5)))
    refine ⟨m,?_⟩
    intro i j
    refine Fin.addCases (m:=5) (n:=1) (motive:=fun i=>f6_rawCore e m i j=true↔C.Adj (x i) (x j)) ?_ ?_ i
    · intro a
      refine Fin.addCases (m:=5) (n:=1) (motive:=fun j=>f6_rawCore e m (Fin.castAdd 1 a) j=true↔C.Adj (x (Fin.castAdd 1 a)) (x j)) ?_ ?_ j
      · intro b;rw [f6_raw_base e m a b];exact h a b
      · intro b;have hb : Fin.natAdd 5 b=(5:Fin 6) := by fin_cases b;decide
        rw [hb,f6_raw_last e m a,show m.val.testBit a.val=decide (C.Adj (x (Fin.castAdd 1 a)) (x 5)) from f6_encode5_spec (fun i=>decide (C.Adj (x (Fin.castAdd 1 i)) (x 5))) a,decide_eq_true_eq]
    · intro a
      have ha : Fin.natAdd 5 a=(5:Fin 6) := by fin_cases a;decide
      rw [ha]
      refine Fin.addCases (m:=5) (n:=1) (motive:=fun j=>f6_rawCore e m 5 j=true↔C.Adj (x 5) (x j)) ?_ ?_ j
      · intro b;rw [f6_raw_symm e m 5 (Fin.castAdd 1 b),f6_raw_last e m b,show m.val.testBit b.val=decide (C.Adj (x (Fin.castAdd 1 b)) (x 5)) from f6_encode5_spec (fun i=>decide (C.Adj (x (Fin.castAdd 1 i)) (x 5))) b,decide_eq_true_eq,adj_comm]
      · intro b;have hb : Fin.natAdd 5 b=(5:Fin 6) := by fin_cases b;decide
        simp [hb,f6_rawCore]
  exact f6_raw_exists

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_choose_six :
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (h : (T.filter (branch C T)).card=6), ∃ x : Fin 6 ↪ Fin 21,
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        ∀ w∈T,(∀ i,w≠x i)→¬branch C T w := by
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  have f6_choose_six (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (h : (T.filter (branch C T)).card=6) :
      ∃ x : Fin 6 ↪ Fin 21,
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        ∀ w∈T,(∀ i,w≠x i)→¬branch C T w := by
    classical
    let B := T.filter (branch C T)
    let E : Fin 6 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe];exact h.symm)
    let x : Fin 6 ↪ Fin 21 := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    refine ⟨x,?_,?_⟩
    · intro i;exact mem_filter.mp (E i).property
    · intro w hw hn hb
      let v : B := ⟨w,mem_filter.mpr ⟨hw,hb⟩⟩
      exact hn (E.symm v) (congrArg Subtype.val (E.apply_symm_apply v).symm)
  exact f6_choose_six

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_extend5_left :
  let f6_extend5 (p : Fin 5→Fin 5) (hp : Function.Injective p) : Fin 6 ↪ Fin 6 := by
    let f : Fin 6→Fin 6 := Fin.addCases (m:=5) (n:=1) (motive:=fun _=>Fin 6) (fun i=>Fin.castAdd 1 (p i)) (fun j=>Fin.natAdd 5 j)
    have hL (i : Fin 5) : f (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := Fin.addCases_left _
    have hR (i : Fin 1) : f (Fin.natAdd 5 i)=Fin.natAdd 5 i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (m:=5) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd 1 a)=f j→Fin.castAdd 1 a=j) ?_ ?_ j
      · intro b h;rw [hL,hL] at h
        exact congrArg (Fin.castAdd 1) (hp (Fin.castAdd_injective 5 1 h))
      · intro b h;rw [hL,hR] at h
        have hh:=congrArg Fin.val h
        change (p a).val=5+b.val at hh
        omega
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd 5 a)=f j→Fin.natAdd 5 a=j) ?_ ?_ j
      · intro b h;rw [hR,hL] at h
        have hh:=congrArg Fin.val h
        change 5+a.val=(p b).val at hh
        omega
      · intro b h;rw [hR,hR] at h;exact h
  ∀ (p : Fin 5→Fin 5) (hp : Function.Injective p) (i : Fin 5), f6_extend5 p hp (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := by
  let f6_extend5 (p : Fin 5→Fin 5) (hp : Function.Injective p) : Fin 6 ↪ Fin 6 := by
    let f : Fin 6→Fin 6 := Fin.addCases (m:=5) (n:=1) (motive:=fun _=>Fin 6) (fun i=>Fin.castAdd 1 (p i)) (fun j=>Fin.natAdd 5 j)
    have hL (i : Fin 5) : f (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := Fin.addCases_left _
    have hR (i : Fin 1) : f (Fin.natAdd 5 i)=Fin.natAdd 5 i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (m:=5) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd 1 a)=f j→Fin.castAdd 1 a=j) ?_ ?_ j
      · intro b h;rw [hL,hL] at h
        exact congrArg (Fin.castAdd 1) (hp (Fin.castAdd_injective 5 1 h))
      · intro b h;rw [hL,hR] at h
        have hh:=congrArg Fin.val h
        change (p a).val=5+b.val at hh
        omega
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd 5 a)=f j→Fin.natAdd 5 a=j) ?_ ?_ j
      · intro b h;rw [hR,hL] at h
        have hh:=congrArg Fin.val h
        change 5+a.val=(p b).val at hh
        omega
      · intro b h;rw [hR,hR] at h;exact h
  have f6_extend5_left (p : Fin 5→Fin 5) (hp : Function.Injective p) (i : Fin 5) :
      f6_extend5 p hp (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := by
    change Fin.addCases (m:=5) (n:=1) (motive:=fun _=>Fin 6) (fun i=>Fin.castAdd 1 (p i)) (fun j=>Fin.natAdd 5 j) _=_
    exact Fin.addCases_left _
  exact f6_extend5_left

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_canonical_or_embeds :
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (h : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=6), target ⊑ Cᶜ ∨
      (let T := (univ : Finset (Fin 21))\S
      ∃ x : Fin 6 ↪ Fin 21,∃ e : Fin 20,
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
        ∀ i j,f6_core e i j=true↔C.Adj (x i) (x j)) := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let f6_extend5 (p : Fin 5→Fin 5) (hp : Function.Injective p) : Fin 6 ↪ Fin 6 := by
    let f : Fin 6→Fin 6 := Fin.addCases (m:=5) (n:=1) (motive:=fun _=>Fin 6) (fun i=>Fin.castAdd 1 (p i)) (fun j=>Fin.natAdd 5 j)
    have hL (i : Fin 5) : f (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := Fin.addCases_left _
    have hR (i : Fin 1) : f (Fin.natAdd 5 i)=Fin.natAdd 5 i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (m:=5) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd 1 a)=f j→Fin.castAdd 1 a=j) ?_ ?_ j
      · intro b h;rw [hL,hL] at h
        exact congrArg (Fin.castAdd 1) (hp (Fin.castAdd_injective 5 1 h))
      · intro b h;rw [hL,hR] at h
        have hh:=congrArg Fin.val h
        change (p a).val=5+b.val at hh
        omega
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd 5 a)=f j→Fin.natAdd 5 a=j) ?_ ?_ j
      · intro b h;rw [hR,hL] at h
        have hh:=congrArg Fin.val h
        change 5+a.val=(p b).val at hh
        omega
      · intro b h;rw [hR,hR] at h;exact h
  have no_branch_square : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x), False := packed_no_branch_square
  have f5_no_branch_cycle5 : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 5 ↪ Fin 21)
      (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j, f5_cyc i j=true → C.Adj (x i) (x j)), False := packed_f5_no_branch_cycle5
  have f5_checked_code : ∀ (r : Fin 1024), ∃ t : Nat, f5_rawGood r t := packed_f5_checked_code
  have f5_raw_exists : ∀ (C : SimpleGraph (Fin 21)) (x : Fin 5 ↪ Fin 21), ∃ r : Fin 1024, ∀ i j : Fin 5, f5_rawCore r i j=true ↔ C.Adj (x i) (x j) := packed_f5_raw_exists
  have f6_checked_code : ∀ (e : Fin 10) (m : Fin 32), ∃ t : Nat, f6_rawGood e m t := packed_f6_checked_code
  have f6_raw_exists : ∀ (C : SimpleGraph (Fin 21)) (x : Fin 6 ↪ Fin 21) (e : Fin 10)
      (h : ∀ i j : Fin 5,f5_core e i j=true↔C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j))), ∃ m : Fin 32,∀ i j : Fin 6,f6_rawCore e m i j=true↔C.Adj (x i) (x j) := packed_f6_raw_exists
  have f6_choose_six : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (h : (T.filter (branch C T)).card=6), ∃ x : Fin 6 ↪ Fin 21,
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        ∀ w∈T,(∀ i,w≠x i)→¬branch C T w := packed_f6_choose_six
  have f6_extend5_left : ∀ (p : Fin 5→Fin 5) (hp : Function.Injective p) (i : Fin 5), f6_extend5 p hp (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := packed_f6_extend5_left
  have f6_canonical_or_embeds (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (h : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=6) :
      target ⊑ Cᶜ ∨
      (let T := (univ : Finset (Fin 21))\S
      ∃ x : Fin 6 ↪ Fin 21,∃ e : Fin 20,
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
        ∀ i j,f6_core e i j=true↔C.Adj (x i) (x j)) := by
    classical
    let T := (univ : Finset (Fin 21))\S
    obtain ⟨x,hx,hn⟩:=f6_choose_six C T h
    let x5 : Fin 5 ↪ Fin 21 := ⟨fun i=>x (Fin.castAdd 1 i),x.injective.comp (Fin.castAdd_injective 5 1)⟩
    obtain ⟨r,hr⟩:=f5_raw_exists C x5
    obtain ⟨t,hgood⟩:=f5_checked_code r
    unfold f5_rawGood at hgood
    obtain ⟨hp,hcert⟩:=hgood
    let y5 : Fin 5 ↪ Fin 21 := ⟨x5 ∘ f5_perm t,x5.injective.comp hp⟩
    have hy5 (i : Fin 5) : y5 i∈T ∧ branch C T (y5 i) := hx _
    have hyn (i : Fin 5) : y5 i∉S := (mem_sdiff.mp (hy5 i).1).2
    split at hcert
    · let p := f6_extend5 (f5_perm t) hp
      let y := p.trans x
      have hy (i : Fin 6) : y i∈T ∧ branch C T (y i) := hx _
      have hys : ∀ i : Fin 6,y i∉S := fun i=>(mem_sdiff.mp (hy i).1).2
      have hyn' (w : Fin 21) (hw : w∈T) (hn' : ∀ i,w≠y i) : ¬branch C T w := by
        apply hn w hw
        intro j
        obtain ⟨i,hi⟩:=Finite.surjective_of_injective p.injective j
        exact fun he=>hn' i (by change w=x (p i);rw [hi];exact he)
      let e : Fin 10 := Fin.ofNat 10 (f5_kind t)
      have hraw (i j : Fin 5) : f5_core e i j=true↔C.Adj (y (Fin.castAdd 1 i)) (y (Fin.castAdd 1 j)) := by
        change f5_core _ i j=true↔C.Adj (x (p _)) (x (p _))
        rw [f6_extend5_left (f5_perm t) hp i,f6_extend5_left (f5_perm t) hp j,←hcert i j]
        exact hr _ _
      obtain ⟨m,hm⟩:=f6_raw_exists C y e hraw
      obtain ⟨t6,hgood6⟩:=f6_checked_code e m
      unfold f6_rawGood at hgood6
      obtain ⟨hp6,hcert6⟩:=hgood6
      let w : Fin 6 ↪ Fin 21 := ⟨y ∘ f6_perm t6,y.injective.comp hp6⟩
      have hw (i : Fin 6) : w i∈T ∧ branch C T (w i) := hy _
      have hwn (i : Fin 6) : w i∉S := (mem_sdiff.mp (hw i).1).2
      split at hcert6
      · right
        refine ⟨w,Fin.ofNat 20 (f6_kind t6),hw,?_,?_⟩
        · intro v hv hnw
          apply hyn' v hv
          intro j
          obtain ⟨i,hi⟩:=Finite.surjective_of_injective hp6 j
          exact fun he=>hnw i (by change v=y (f6_perm t6 i);rw [hi];exact he)
        · intro i j
          rw [←hcert6 i j]
          exact hm _ _
      · split at hcert6
        · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (w 0))
            ((hm _ _).mp hcert6.1) ((hm _ _).mp hcert6.2.1)
            (w.injective.ne (by decide)) ((hm _ _).mp hcert6.2.2)).elim
        · split at hcert6
          · exact (no_branch_square C ht hα S hS hI hg (w 0) (w 1) (w 2) (w 3)
              (hwn 0) (hwn 1) (hwn 2) (hwn 3) (w.injective.ne (by decide)) (w.injective.ne (by decide))
              (hw 0).2 (hw 1).2 (hw 2).2 (hw 3).2 ((hm _ _).mp hcert6.1) ((hm _ _).mp hcert6.2.1)
              ((hm _ _).mp hcert6.2.2.1) ((hm _ _).mp hcert6.2.2.2)).elim
          · split at hcert6
            · let v : Fin 5 ↪ Fin 21 := ⟨fun i=>w (Fin.castAdd 1 i),w.injective.comp (Fin.castAdd_injective 5 1)⟩
              exact (f5_no_branch_cycle5 C ht hα S hS hI hg v (fun i=>⟨hwn _,(hw _).2⟩)
                (fun i j h=>(hm _ _).mp (hcert6 i j h))).elim
            · exact Or.inl (cycle_gate C ht hα S hS hI hg w
                (fun i=>⟨hwn i,(hw i).2⟩) (fun i j h=>(hm _ _).mp (hcert6 i j h)))
    · split at hcert
      · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (y5 0))
          ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
          (y5.injective.ne (by decide)) ((hr _ _).mp hcert.2.2)).elim
      · split at hcert
        · exact (no_branch_square C ht hα S hS hI hg (y5 0) (y5 1) (y5 2) (y5 3)
            (hyn 0) (hyn 1) (hyn 2) (hyn 3) (y5.injective.ne (by decide)) (y5.injective.ne (by decide))
            (hy5 0).2 (hy5 1).2 (hy5 2).2 (hy5 3).2 ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
            ((hr _ _).mp hcert.2.2.1) ((hr _ _).mp hcert.2.2.2)).elim
        · exact (f5_no_branch_cycle5 C ht hα S hS hI hg y5 (fun i=>⟨hyn i,(hy5 i).2⟩)
            (fun i j h=>(hr _ _).mp (hcert i j h))).elim
  exact f6_canonical_or_embeds

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_f6_six_branches :
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
    ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hB : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=6), target ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
    ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b
  let f5_mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_need (e : Fin 20) : Fin 6→Nat := ![![2,2,2,2,2,2],![1,1,2,2,2,2],![0,1,1,2,2,2],![0,1,1,1,2,2],![0,1,1,1,1,2],![0,1,1,1,1,1],![1,1,1,1,2,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,2],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![1,1,1,1,1,1],![0,0,1,1,1,1],![0,0,0,1,1,1],![0,0,0,0,1,1]] e
  let f6_eligible (e : Fin 20) (a b c d f q : Fin 7) : Bool :=
    decide (a.val+b.val+c.val+d.val+f.val+q.val≤6) &&
    decide (f6_need e 0≤a.val) && decide (f6_need e 1≤b.val) && decide (f6_need e 2≤c.val) && decide (f6_need e 3≤d.val) && decide (f6_need e 4≤f.val) && decide (f6_need e 5≤q.val)
  let f6_edge (e : Fin 20) (a b c d f q : Fin 7) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then f6_core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
  let f6_decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
  let f6_good (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Prop :=
    Function.Injective (fun i : Fin 11=>f6_decode n i.val) ∧
    ∀ i j : Fin 11, f6_edge e a b c d f q (f6_decode n i.val) (f6_decode n j.val)=true → f5_mask i j=true
  letI inst_21 (e : Fin 20) (a b c d f q : Fin 7) (n : Nat) : Decidable (f6_good e a b c d f q n) := by unfold f6_good;infer_instance
  have c6_lift_mask : ∀ {n : Nat} (C : SimpleGraph (Fin 21)) (g : Fin n ↪ Fin 21)
      (ed : Fin n→Fin n→Bool) (f : Fin 11→Fin n) (hi : Function.Injective f)
      (hm : ∀ i j : Fin 11, ed (f i) (f j)=true→f5_mask i j=true)
      (he : ∀ i j,C.Adj (g i) (g j)→ed i j=true), target ⊑ Cᶜ := packed_c6_lift_mask
  have f6_complete : ∀ (e : Fin 20) (a b c d f q : Fin 7) (h : f6_eligible e a b c d f q=true), ∃ n, f6_good e a b c d f q n := packed_f6_complete
  have f6_indexed : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 20) (hc : ∀ i j : Fin 6, f6_core e i j=true ↔ C.Adj (x i) (x j)), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      ∃ a b c d f q : Fin 7, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧ q.val=(L 5).card ∧
          f6_eligible e a b c d f q=true ∧
          ∃ g : Fin 12 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → f6_edge e a b c d f q i j=true := packed_f6_indexed
  have f6_canonical_or_embeds : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬graphGate C S a b)
      (h : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=6), target ⊑ Cᶜ ∨
      (let T := (univ : Finset (Fin 21))\S
      ∃ x : Fin 6 ↪ Fin 21,∃ e : Fin 20,
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
        ∀ i j,f6_core e i j=true↔C.Adj (x i) (x j)) := packed_f6_canonical_or_embeds
  have f6_six_branches (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hB : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=6) :
      target ⊑ Cᶜ := by
    classical
    let T := (univ : Finset (Fin 21))\S
    have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
    rcases f6_canonical_or_embeds C ht hα S hS hI (hgate S hS hI) hB with h|⟨x,e,hx,hn,hc⟩
    · exact h
    · obtain ⟨a,b,c,d,f,q,ha,hb,hd,hf,hz,hq,hel,g,hs⟩:=f6_indexed C T hT x hx hn e hc
      obtain ⟨n,hi,hm⟩:=f6_complete e a b c d f q hel
      exact c6_lift_mask C g (f6_edge e a b c d f q) (fun i=>f6_decode n i.val) hi hm hs
  exact f6_six_branches

theorem six_branch_gate (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y →
      ¬ (let a := (S.filter (C.Adj x)).card
      let b := (S.filter (C.Adj y)).card
      let d := (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4))))))
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hB : (((univ : Finset (Fin 21)) \ S).filter (fun a=>2≤(((univ : Finset (Fin 21)) \ S).filter (C.Adj a)).card)).card=6) :
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance
  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
    ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b
  classical
  have hall : allNoGate C := by
    intro S hS hi a b ha hb hab hg
    apply hgate S a b hS hi ha hb hab
    unfold graphGate gate at hg
    simpa only [decide_eq_false_iff_not] using hg
  apply packed_f6_six_branches C ht hα hall S hS hI
  let T := (univ : Finset (Fin 21)) \ S
  have hEq : T.filter (branch C T) =
      T.filter (fun a=>2≤(T.filter (C.Adj a)).card) := by
    rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.branch_count_eq]
    <;> (ext v; simp [branch])
  change (T.filter (branch C T)).card=6
  rw [hEq]
  exact hB
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∃ v, 6≤(univ.filter (C.Adj v)).card) →
    (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y →
      ¬ (let a := (S.filter (C.Adj x)).card
      let b := (S.filter (C.Adj y)).card
      let d := (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4))))) →
    (∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      ∀ x : Fin 6 ↪ Fin 21, (∀ i,x i∉S) → ¬ (∀ i,C.Adj (x i) (x (i+1)))) →
    (∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      let T := (univ : Finset (Fin 21)) \ S
      7≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=7)) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∃ v, 6≤(univ.filter (C.Adj v)).card) →
    (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y →
      ¬ (let a := (S.filter (C.Adj x)).card
      let b := (S.filter (C.Adj y)).card
      let d := (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4))))) →
    (∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      ∀ x : Fin 6 ↪ Fin 21, (∀ i,x i∉S) → ¬ (∀ i,C.Adj (x i) (x (i+1)))) →
    (∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      let T := (univ : Finset (Fin 21)) \ S
      8≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 C ht hd ha he hdeg hgate hmin
  by_cases hcyc : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      ∃ x : Fin 6 ↪ Fin 21, (∀ i,x i∉S) ∧ (∀ i,C.Adj (x i) (x (i+1)))
  · obtain ⟨S,hS,hI,x,hx,hc⟩:=hcyc
    have hcx (i j : Fin 6) (h : ((i.val+1)%6==j.val || (j.val+1)%6==i.val)=true) : C.Adj (x i) (x j) := by
      have hh : ∀ i j : Fin 6,((i.val+1)%6==j.val || (j.val+1)%6==i.val)=true→j=i+1∨i=j+1 := by decide
      rcases hh i j h with rfl|rfl
      · exact hc i
      · exact (hc j).symm
    have hb (i : Fin 6) : (∃ b∈(univ : Finset (Fin 21))\S,∃ c∈(univ : Finset (Fin 21))\S,b≠c ∧ C.Adj (x i) b ∧ C.Adj (x i) c) := by
      exact ⟨x (i+1),mem_sdiff.mpr ⟨mem_univ _,hx _⟩,x (i+5),mem_sdiff.mpr ⟨mem_univ _,hx _⟩,
        x.injective.ne (by fin_cases i <;> decide),
        hcx i (i+1) (by fin_cases i <;> decide),hcx i (i+5) (by fin_cases i <;> decide)⟩
    apply cycle_gate C ht ha S hS hI _ x (fun i=>⟨hx i,hb i⟩) hcx
    intro a b ha hb hab hg
    apply hgate S a b hS hI ha hb hab
    simpa only [decide_eq_false_iff_not] using hg
  have hnc (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S) : ¬ ∀ i,C.Adj (x i) (x (i+1)) := by
    intro hc;exact hcyc ⟨S,hS,hI,x,hx,hc⟩
  by_cases h6 : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=6)
  · obtain ⟨S,hS,hI,hB⟩:=h6
    exact six_branch_gate C ht ha hgate S hS hI hB
  have h7 (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21))) :
      let T := (univ : Finset (Fin 21))\S
      7≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card) := by
    have hh:=hmin S hS hI
    dsimp at hh ⊢
    by_contra h
    exact h6 ⟨S,hS,hI,by dsimp;omega⟩
  by_cases hseven : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21))\S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=7)
  · exact h1 C ht hd ha he hdeg hgate hnc h7 hseven
  · apply h2 C ht hd ha he hdeg hgate hnc
    intro S hS hI
    have hh:=h7 S hS hI
    dsimp at hh ⊢
    by_contra h
    exact hseven ⟨S,hS,hI,by dsimp;omega⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
