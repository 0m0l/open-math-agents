import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1

/-!
# Step H1 of reduction arxiv-1811.10503.R2.H2.R1.H1.R1.H1.R1

Credit: @ethduke

The step asks, for 9 ≤ n ≤ 16 and primes 13 ≤ p with n + 3 ≤ p < n² and (n, p) ≠ (10, 13), for a
numbering of every normalized set B ⊆ (ZMod p)ˣ of size n with distinct products b_i · i, under the
hypothesis that every twisted interval Vandermonde permanent vanishes mod p.

* For all but three pairs that hypothesis is false: with d = 1 (or d = 3 at (n, p) = (14, 89)) the
  integer permanent per[(i+1)^(dj)] is not divisible by p. The permanents are evaluated in the
  kernel by Ryser's formula (`permanent_ryser` of the parent reduction), written as a recursion
  over the rows (`ry`, proved equal to the Finset form in `ry_spec`). For n ≥ 13 the sum is split
  over the first k rows (`ry_split`), one kernel check per leaf, so each check has at most 12 rows.
* At (9, 13) and (14, 17) the permanent vanishes for every admissible d; there the 165 and 105
  possible sets (indexed by the omitted residues, as 1 ∈ B) get explicit orderings, checked by
  the kernel (`cert913`, `cert1417`). This follows the treatment of (10, 13) in the parent.
-/

namespace OMA.P_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1_H1

open Finset Matrix OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1

/-- Ryser's recursion over a list of rows with a general leaf:
`ryL (r :: rs) leaf c = ryL rs leaf (c + r) - ryL rs leaf c`. -/
def ryL (rs : List (List ℕ)) (leaf : List ℕ → ℤ) : List ℕ → ℤ :=
  List.rec (motive := fun _ => List ℕ → ℤ) leaf
    (fun r _ ih c => ih (List.zipWith (· + ·) c r) - ih c) rs

/-- Ryser's sum: the leaf is the product of the column sums. -/
def ry (rs : List (List ℕ)) : List ℕ → ℤ := ryL rs fun c => ((c.prod : ℕ) : ℤ)

theorem ry_nil (c : List ℕ) : ry [] c = ((c.prod : ℕ) : ℤ) := rfl

theorem ry_cons (r : List ℕ) (rs : List (List ℕ)) (c : List ℕ) :
    ry (r :: rs) c = ry rs (List.zipWith (· + ·) c r) - ry rs c := rfl

theorem ry_spec {n : ℕ} (M : Fin n → Fin n → ℕ) (L : List (Fin n)) (hL : L.Nodup)
    (c : Fin n → ℕ) :
    ry (L.map fun i => List.ofFn (M i)) (List.ofFn c) =
      ∑ t ∈ L.toFinset.powerset, (-1 : ℤ) ^ t.card *
        ∏ j, ((c j : ℤ) + ∑ i ∈ L.toFinset \ t, (M i j : ℤ)) := by
  induction L generalizing c with
  | nil => simp [ry_nil, List.prod_ofFn]
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    have ha : a ∉ L.toFinset := by simpa using hL.1
    have hz : List.zipWith (· + ·) (List.ofFn c) (List.ofFn (M a)) =
        List.ofFn (fun j => c j + M a j) := by
      apply List.ext_get <;> simp
    rw [List.map_cons, ry_cons, hz, ih hL.2, ih hL.2, List.toFinset_cons,
      Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.insert_sdiff_of_notMem _ hat, Finset.sum_insert (by simp [ha])]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hat, Finset.insert_sdiff_insert,
        Finset.sdiff_insert_of_notMem ha, pow_succ]
      ring

/-- The rows of the twisted interval Vandermonde matrix, as the kernel computes them. -/
def rowsOf (n d : ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => ((i + 1) ^ d) ^ j

theorem permanent_eq_ry (n d : ℕ) :
    (vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ) ^ d)).permanent =
      ry (rowsOf n d) (List.replicate n 0) := by
  classical
  let M : Fin n → Fin n → ℕ := fun i j => ((i.val + 1) ^ d) ^ j.val
  have hrows : rowsOf n d = (List.finRange n).map fun i => List.ofFn (M i) := by
    apply List.ext_getElem
    · simp [rowsOf]
    · intro k h1 h2
      apply List.ext_getElem
      · simp [rowsOf]
      · intro m h3 h4
        simp [rowsOf, M]
  have hzero : List.replicate n 0 = List.ofFn (fun _ : Fin n => 0) := by
    simp
  rw [hrows, hzero, ry_spec M _ (List.nodup_finRange n), List.toFinset_finRange,
    permanent_ryser]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.compl_eq_univ_sdiff]
  simp [M, vandermonde_apply]

/-- The leaves of `ryL A`, with their signs. -/
def ex (A : List (List ℕ)) : List ℕ → List (ℤ × List ℕ) :=
  List.rec (motive := fun _ => List ℕ → List (ℤ × List ℕ)) (fun c => [(1, c)])
    (fun r _ ih c => ih (List.zipWith (· + ·) c r) ++ (ih c).map fun x => (-x.1, x.2)) A

theorem ry_append (A B : List (List ℕ)) (c : List ℕ) : ry (A ++ B) c = ryL A (ry B) c := by
  induction A generalizing c with
  | nil => rfl
  | cons r A ih =>
    show ry (A ++ B) (List.zipWith (· + ·) c r) - ry (A ++ B) c = _
    rw [ih, ih]
    rfl

theorem ryL_eq (A : List (List ℕ)) (leaf : List ℕ → ℤ) (c : List ℕ) :
    ryL A leaf c = ((ex A c).map fun x => x.1 * leaf x.2).sum := by
  induction A generalizing c with
  | nil => simp [ryL, ex]
  | cons r A ih =>
    show ryL A leaf (List.zipWith (· + ·) c r) - ryL A leaf c =
      ((ex A (List.zipWith (· + ·) c r) ++ (ex A c).map fun x => (-x.1, x.2)).map
        fun x => x.1 * leaf x.2).sum
    have key : ∀ l : List (ℤ × List ℕ),
        (l.map ((fun x : ℤ × List ℕ => x.1 * leaf x.2) ∘ fun x => (-x.1, x.2))).sum =
          -(l.map fun x => x.1 * leaf x.2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons, Function.comp] at ihl ⊢
        rw [ihl]
        ring
    rw [ih, ih, List.map_append, List.sum_append, List.map_map, key, sub_eq_add_neg]

/-- Evaluating the leaves one declaration at a time keeps each kernel check small. -/
theorem ry_split (A B : List (List ℕ)) (c : List ℕ) (W : List ℤ)
    (hlen : (ex A c).length = W.length)
    (h : ∀ i < W.length, ((ex A c).getD i (0, [])).1 * ry B ((ex A c).getD i (0, [])).2 =
      W.getD i 0) :
    ry (A ++ B) c = W.sum := by
  rw [ry_append, ryL_eq]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have := h i h2
  rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ h2] at this
  simpa using this

/-- The integer permanents `per[(i+1)^j]` for `0 ≤ i, j < n` (Ryser's sum, computed below). -/
def Pv : ℕ → ℕ
  | 9 => 35123514116515156931718809604096
  | 10 => 107372634058167343575121983395332766269440
  | 11 => 8905983201619001018383658118740652467256553624043520
  | 12 => 22052482744180702505678193326985890418061231090612350123937628160
  | 13 => 1778657133919446727822348058886690635485653122200523017456925559894439593246720
  | 14 => 5063100882580449282477500541664393476525577862873344332584273106977067488909531716569897369600
  | 15 => 547862909899506888375294879467897257634050929630780348164562986056659139231830656720385873509748526609858560000
  | 16 => 2414732106557885844453666013530459921958531654960248720670409103934382992020895193662594341651675243597109160224672119376576512000
  | _ => 0

/-- The permanent `per[(i+1)^(3j)]` for `0 ≤ i, j < 14`. -/
def Q14 : ℕ := 13053175328421915032089505356701367015803413815664478384973475743724805403216549109855949631016527349402735960850879931966313001003026986153026350250491106151689215612489771678344900567641561103704713532635849612569814920952174940014025183905746537735862205189980160000

set_option maxRecDepth 100000 in
theorem ry9_1 :
    ry (rowsOf 9 1) (List.replicate 9 0) = ((Pv 9 : ℕ) : ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ry10_1 :
    ry (rowsOf 10 1) (List.replicate 10 0) = ((Pv 10 : ℕ) : ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ry11_1 :
    ry (rowsOf 11 1) (List.replicate 11 0) = ((Pv 11 : ℕ) : ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ry12_1 :
    ry (rowsOf 12 1) (List.replicate 12 0) = ((Pv 12 : ℕ) : ℤ) := by
  decide +kernel

/-- Signed leaf values of the split at row 1 for n = 13, d = 1. -/
def W13_1 : List ℤ :=
  [16451196038658955446486724747273912586684753435281679377443547385820134487537745920,
    -16449417381525035999758902399215025896049267782159478854426090460260240047944499200]

set_option maxRecDepth 100000 in
theorem piece13_1_0 :
    ((ex ((rowsOf 13 1).take 1) (List.replicate 13 0)).getD 0 (0, [])).1 *
      ry ((rowsOf 13 1).drop 1) ((ex ((rowsOf 13 1).take 1) (List.replicate 13 0)).getD 0 (0, [])).2 = W13_1.getD 0 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece13_1_1 :
    ((ex ((rowsOf 13 1).take 1) (List.replicate 13 0)).getD 1 (0, [])).1 *
      ry ((rowsOf 13 1).drop 1) ((ex ((rowsOf 13 1).take 1) (List.replicate 13 0)).getD 1 (0, [])).2 = W13_1.getD 1 0 := by
  decide +kernel

theorem ry13_1 : ry (rowsOf 13 1) (List.replicate 13 0) = ((Pv 13 : ℕ) : ℤ) := by
  rw [← List.take_append_drop 1 (rowsOf 13 1), ry_split _ _ _ W13_1 (by decide +kernel)]
  · decide +kernel
  · intro i hi
    have hi' : i < 2 := by simpa [W13_1] using hi
    interval_cases i
    · exact piece13_1_0
    · exact piece13_1_1

/-- Signed leaf values of the split at row 2 for n = 14, d = 1. -/
def W14_1 : List ℤ :=
  [219031443856049110880377664926308250452301359702261954863309208992708259662164812461086063355913830400,
    -218915081267644242760883488496759367531267830055716125146336280640737885023257395416658565321604464640,
    -218949839416114822777338423809090150088406889307959347061178527744738878524083587553934092557835304960,
    218833481890810837238293529857041808831766836186991380217549931977041610862243659419038311093423308800]

set_option maxRecDepth 100000 in
theorem piece14_1_0 :
    ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 0 (0, [])).1 *
      ry ((rowsOf 14 1).drop 2) ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 0 (0, [])).2 = W14_1.getD 0 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece14_1_1 :
    ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 1 (0, [])).1 *
      ry ((rowsOf 14 1).drop 2) ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 1 (0, [])).2 = W14_1.getD 1 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece14_1_2 :
    ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 2 (0, [])).1 *
      ry ((rowsOf 14 1).drop 2) ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 2 (0, [])).2 = W14_1.getD 2 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece14_1_3 :
    ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 3 (0, [])).1 *
      ry ((rowsOf 14 1).drop 2) ((ex ((rowsOf 14 1).take 2) (List.replicate 14 0)).getD 3 (0, [])).2 = W14_1.getD 3 0 := by
  decide +kernel

theorem ry14_1 : ry (rowsOf 14 1) (List.replicate 14 0) = ((Pv 14 : ℕ) : ℤ) := by
  rw [← List.take_append_drop 2 (rowsOf 14 1), ry_split _ _ _ W14_1 (by decide +kernel)]
  · decide +kernel
  · intro i hi
    have hi' : i < 4 := by simpa [W14_1] using hi
    interval_cases i
    · exact piece14_1_0
    · exact piece14_1_1
    · exact piece14_1_2
    · exact piece14_1_3

/-- Signed leaf values of the split at row 3 for n = 15, d = 1. -/
def W15_1 : List ℤ :=
  [92196081389552470749441055125180852208446273661758585565649172776455460477820965381484371030092756131169599707840249856000,
    -92059042017355948492253526420127327219062238063747226909128822547119281230340028407758226519919259159003462315525799936000,
    -92095317300329287121702063468241740097999915220559163393820534558235746487285244234622279851403924179396415439939567616000,
    91958309435488576110864563320983807045190246824810466781002528405247186085380073481678095219371897762953236261466275840000,
    -92118355101083495578378022504675250465694865789321049437651127834643171278889600227261635915910737361599172204061261824000,
    91981337823849213740000260822457589652496435616415459146484383655229593453214341872246620038335900120344414235509391360000,
    92017603176237779762702618846748629395064796434230686244849486334892435763911195751839933999799952168459642363487191040000,
    -91880617405811446260775378833951265638972836205953707067754305883661913797755044478375047343646199609418094082166620160000]

set_option maxRecDepth 100000 in
theorem piece15_1_0 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 0 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 0 (0, [])).2 = W15_1.getD 0 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece15_1_1 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 1 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 1 (0, [])).2 = W15_1.getD 1 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece15_1_2 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 2 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 2 (0, [])).2 = W15_1.getD 2 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece15_1_3 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 3 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 3 (0, [])).2 = W15_1.getD 3 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece15_1_4 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 4 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 4 (0, [])).2 = W15_1.getD 4 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece15_1_5 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 5 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 5 (0, [])).2 = W15_1.getD 5 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece15_1_6 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 6 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 6 (0, [])).2 = W15_1.getD 6 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece15_1_7 :
    ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 7 (0, [])).1 *
      ry ((rowsOf 15 1).drop 3) ((ex ((rowsOf 15 1).take 3) (List.replicate 15 0)).getD 7 (0, [])).2 = W15_1.getD 7 0 := by
  decide +kernel

theorem ry15_1 : ry (rowsOf 15 1) (List.replicate 15 0) = ((Pv 15 : ℕ) : ℤ) := by
  rw [← List.take_append_drop 3 (rowsOf 15 1), ry_split _ _ _ W15_1 (by decide +kernel)]
  · decide +kernel
  · intro i hi
    have hi' : i < 8 := by simpa [W15_1] using hi
    interval_cases i
    · exact piece15_1_0
    · exact piece15_1_1
    · exact piece15_1_2
    · exact piece15_1_3
    · exact piece15_1_4
    · exact piece15_1_5
    · exact piece15_1_6
    · exact piece15_1_7

/-- Signed leaf values of the split at row 4 for n = 16, d = 1. -/
def W16_1 : List ℤ :=
  [1646350561166764253191033043693921783402022253482613748985485979507747522091118119904442033035595967309861348935060713812107757676870919782400000,
    -1641162109480399918320475908075020625510017976967035934846340431487594824873491657340871311345347426856253723612421155976806344199810341404672000,
    -1642414132830346309016529955706986159713283684903335563897839742390651392282010189122536573022870668001535253636307800696185185831413532852224000,
    1637229237716692013736123035743335675737199980678889442004498270487289667354968414187452053073124366511208278686239880139181320001857427341312000,
    -1643243219263986466835570612292856813077795784472308850097999004752703203884978401183511201691222277893548390249732148925032960505791387795456000,
    1638057382482647127652365533545982882616782879273377176409535366974635594860212162494354721689481033662108268873176912001072110645566282661888000,
    1639308451739523649576121815570300132126330078687091843667040915434475576066683772769331042755488003919922732471814429156551864295936757858304000,
    -1634126171181310021796786364833672192612233252185212238694136511974855944590452200271990548741394141837958563157913430528466615524465521459200000,
    -1643814442274973516551351490958510058669634835362528966624123977527384782249553128403836714792917168737714503574219323810626130320298652729344000,
    1638628007636088680119063690765624391328927526211117602109801093142916805827206586195640812600712196856989062967889769346085085689035708432384000,
    1639879227811202867840581597264119298653912733123076597899567291589097341504361548255830213514381803792600733642359081270770443900509904437248000,
    -1634696349499879380181383370838419247864394112269083324185748213828877554431292408765687231737193031128868482919673218031500222505788068855808000,
    1640707822122721885901072525220696097016944060517802116919073887100588103943670127134410941367763944132790379980285730947098707868122540408832000,
    -1635524002253912214262197177064033630452344428040557208688350730208044965508408418872979891688062237341213573124764193361909285140901104975872000,
    -1636774268404658857563514074181947293201331375559751781002004999316841481642184824114077139012172061851571876570911090849513321726175657066496000,
    1631594004513828621243554270033310213884929468245767298573195767498924208223254431517020814889825360057525212964359442616333000348864102793216000]

set_option maxRecDepth 100000 in
theorem piece16_1_0 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 0 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 0 (0, [])).2 = W16_1.getD 0 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_1 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 1 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 1 (0, [])).2 = W16_1.getD 1 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_2 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 2 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 2 (0, [])).2 = W16_1.getD 2 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_3 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 3 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 3 (0, [])).2 = W16_1.getD 3 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_4 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 4 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 4 (0, [])).2 = W16_1.getD 4 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_5 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 5 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 5 (0, [])).2 = W16_1.getD 5 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_6 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 6 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 6 (0, [])).2 = W16_1.getD 6 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_7 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 7 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 7 (0, [])).2 = W16_1.getD 7 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_8 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 8 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 8 (0, [])).2 = W16_1.getD 8 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_9 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 9 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 9 (0, [])).2 = W16_1.getD 9 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_10 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 10 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 10 (0, [])).2 = W16_1.getD 10 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_11 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 11 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 11 (0, [])).2 = W16_1.getD 11 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_12 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 12 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 12 (0, [])).2 = W16_1.getD 12 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_13 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 13 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 13 (0, [])).2 = W16_1.getD 13 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_14 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 14 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 14 (0, [])).2 = W16_1.getD 14 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece16_1_15 :
    ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 15 (0, [])).1 *
      ry ((rowsOf 16 1).drop 4) ((ex ((rowsOf 16 1).take 4) (List.replicate 16 0)).getD 15 (0, [])).2 = W16_1.getD 15 0 := by
  decide +kernel

theorem ry16_1 : ry (rowsOf 16 1) (List.replicate 16 0) = ((Pv 16 : ℕ) : ℤ) := by
  rw [← List.take_append_drop 4 (rowsOf 16 1), ry_split _ _ _ W16_1 (by decide +kernel)]
  · decide +kernel
  · intro i hi
    have hi' : i < 16 := by simpa [W16_1] using hi
    interval_cases i
    · exact piece16_1_0
    · exact piece16_1_1
    · exact piece16_1_2
    · exact piece16_1_3
    · exact piece16_1_4
    · exact piece16_1_5
    · exact piece16_1_6
    · exact piece16_1_7
    · exact piece16_1_8
    · exact piece16_1_9
    · exact piece16_1_10
    · exact piece16_1_11
    · exact piece16_1_12
    · exact piece16_1_13
    · exact piece16_1_14
    · exact piece16_1_15

/-- Signed leaf values of the split at row 2 for n = 14, d = 3. -/
def W14_3 : List ℤ :=
  [34688891640093859382336589788719507741732757177192458023852453900168892093562836031267073272973846972834140450804552985726641933879023676343077096846152313651971863771013275292612869676634891413964171596492686721840777085267258159545650025923736500221207869075698715979649584322356183040000,
    -34688891625404070840924116350274847963185519468078076456615171256266928570155020633129457023817730342114298785795540482122102376284519613627461943794876558725061955293497871157261006752066569628881980366698349612684112230299753681899900768147753533962718744942936758164079422806863904768000,
    -34688891628197349272118996032591501522954494275575156787677381534348845972344367930150344812399883030621676663398413546633148146314608113134900330758640611973915982258800318022035688805579839266348942235279007300038062515775966913908469864238746989526114884316450373404312920537172017152000,
    34688891613507560730719575769475263659439346071817476587455902304262546927321526007756453368646982949011690948020417570378011324680954930351251490708367884033159100131535404992835515096624007252945095906052311751985102374341098285875290421383716198207639785367594162126478621226869719040000]

set_option maxRecDepth 100000 in
theorem piece14_3_0 :
    ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 0 (0, [])).1 *
      ry ((rowsOf 14 3).drop 2) ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 0 (0, [])).2 = W14_3.getD 0 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece14_3_1 :
    ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 1 (0, [])).1 *
      ry ((rowsOf 14 3).drop 2) ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 1 (0, [])).2 = W14_3.getD 1 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece14_3_2 :
    ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 2 (0, [])).1 *
      ry ((rowsOf 14 3).drop 2) ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 2 (0, [])).2 = W14_3.getD 2 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem piece14_3_3 :
    ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 3 (0, [])).1 *
      ry ((rowsOf 14 3).drop 2) ((ex ((rowsOf 14 3).take 2) (List.replicate 14 0)).getD 3 (0, [])).2 = W14_3.getD 3 0 := by
  decide +kernel

theorem ry14_3 : ry (rowsOf 14 3) (List.replicate 14 0) = ((Q14 : ℕ) : ℤ) := by
  rw [← List.take_append_drop 2 (rowsOf 14 3), ry_split _ _ _ W14_3 (by decide +kernel)]
  · decide +kernel
  · intro i hi
    have hi' : i < 4 := by simpa [W14_3] using hi
    interval_cases i
    · exact piece14_3_0
    · exact piece14_3_1
    · exact piece14_3_2
    · exact piece14_3_3

theorem perVal (n : ℕ) (h9 : 9 ≤ n) (h16 : n ≤ 16) :
    (vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ) ^ 1)).permanent = ((Pv n : ℕ) : ℤ) := by
  rw [permanent_eq_ry]
  interval_cases n
  · exact ry9_1
  · exact ry10_1
  · exact ry11_1
  · exact ry12_1
  · exact ry13_1
  · exact ry14_1
  · exact ry15_1
  · exact ry16_1

/-- Casting the integer permanent to `ZMod p`. -/
theorem cast_perm {p n : ℕ} (d : ℕ) :
    (((vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ) ^ d)).permanent : ℤ) : ZMod p) =
      (vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ZMod p) ^ d)).permanent := by
  simp only [Matrix.permanent, vandermonde_apply, Int.cast_sum, Int.cast_prod,
    Int.cast_pow, Int.cast_natCast]

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
/-- Every prime of the range except the four special pairs misses the permanent. -/
theorem table : ∀ n < 17, ∀ p < 256, 9 ≤ n → n + 3 ≤ p → p < n ^ 2 → 13 ≤ p →
    (∀ m < p, 2 ≤ m → p % m ≠ 0) → ¬ (n = 9 ∧ p = 13) → ¬ (n = 10 ∧ p = 13) →
    ¬ (n = 14 ∧ p = 17) → ¬ (n = 14 ∧ p = 89) → Pv n % p ≠ 0 := by
  decide +kernel

/-- Orderings keyed by the omitted set `O` (key `∑ u ∈ O, 2 ^ u`). -/
def tab913 : List (ℕ × List ℕ) :=
  [(28, [1, 5, 6, 7, 10, 8, 11, 9, 12]),
    (44, [1, 4, 6, 7, 9, 12, 8, 11, 10]),
    (76, [1, 4, 5, 8, 7, 12, 9, 11, 10]),
    (140, [1, 4, 5, 6, 9, 8, 10, 11, 12]),
    (268, [1, 4, 5, 6, 7, 12, 10, 11, 9]),
    (524, [1, 4, 5, 6, 7, 12, 8, 11, 10]),
    (1036, [1, 4, 5, 6, 7, 12, 8, 11, 9]),
    (2060, [1, 4, 5, 6, 7, 12, 10, 8, 9]),
    (4108, [1, 4, 5, 6, 9, 7, 8, 11, 10]),
    (52, [1, 3, 6, 7, 10, 8, 11, 9, 12]),
    (84, [1, 3, 5, 9, 7, 10, 11, 12, 8]),
    (148, [1, 3, 5, 6, 11, 8, 10, 9, 12]),
    (276, [1, 3, 5, 6, 7, 10, 11, 9, 12]),
    (532, [1, 3, 5, 6, 7, 10, 11, 12, 8]),
    (1044, [1, 3, 5, 6, 7, 12, 8, 11, 9]),
    (2068, [1, 3, 5, 6, 7, 10, 8, 12, 9]),
    (4116, [1, 3, 5, 6, 7, 10, 8, 11, 9]),
    (100, [1, 3, 4, 7, 10, 12, 8, 11, 9]),
    (164, [1, 3, 4, 6, 11, 8, 10, 9, 12]),
    (292, [1, 3, 4, 6, 7, 9, 10, 11, 12]),
    (548, [1, 3, 4, 6, 7, 12, 8, 10, 11]),
    (1060, [1, 3, 4, 6, 7, 9, 8, 12, 11]),
    (2084, [1, 3, 4, 6, 7, 10, 8, 12, 9]),
    (4132, [1, 3, 4, 6, 7, 9, 10, 11, 8]),
    (196, [1, 3, 4, 5, 10, 9, 8, 12, 11]),
    (324, [1, 3, 4, 5, 7, 9, 10, 11, 12]),
    (580, [1, 3, 4, 5, 10, 7, 8, 12, 11]),
    (1092, [1, 3, 4, 5, 7, 9, 8, 12, 11]),
    (2116, [1, 3, 4, 5, 7, 10, 8, 12, 9]),
    (4164, [1, 3, 4, 5, 7, 10, 8, 11, 9]),
    (388, [1, 3, 4, 5, 10, 9, 6, 11, 12]),
    (644, [1, 3, 4, 5, 10, 6, 8, 12, 11]),
    (1156, [1, 3, 4, 5, 6, 8, 9, 12, 11]),
    (2180, [1, 3, 4, 5, 10, 6, 8, 12, 9]),
    (4228, [1, 3, 4, 5, 6, 8, 9, 10, 11]),
    (772, [1, 3, 4, 5, 7, 10, 6, 11, 12]),
    (1284, [1, 3, 4, 5, 6, 7, 9, 12, 11]),
    (2308, [1, 3, 4, 5, 6, 10, 7, 12, 9]),
    (4356, [1, 3, 4, 5, 6, 7, 9, 10, 11]),
    (1540, [1, 3, 4, 5, 6, 8, 7, 12, 11]),
    (2564, [1, 3, 4, 5, 7, 10, 8, 12, 6]),
    (4612, [1, 3, 4, 5, 6, 8, 7, 10, 11]),
    (3076, [1, 3, 4, 5, 6, 8, 7, 12, 9]),
    (5124, [1, 3, 4, 5, 11, 8, 9, 7, 6]),
    (6148, [1, 3, 4, 5, 6, 8, 7, 10, 9]),
    (56, [1, 2, 6, 7, 10, 8, 12, 9, 11]),
    (88, [1, 2, 5, 8, 7, 10, 11, 12, 9]),
    (152, [1, 2, 5, 6, 9, 10, 11, 12, 8]),
    (280, [1, 2, 5, 6, 7, 10, 11, 12, 9]),
    (536, [1, 2, 5, 6, 7, 10, 11, 12, 8]),
    (1048, [1, 2, 5, 6, 9, 7, 11, 12, 8]),
    (2072, [1, 2, 5, 6, 7, 10, 12, 8, 9]),
    (4120, [1, 2, 5, 6, 9, 7, 10, 8, 11]),
    (104, [1, 2, 4, 7, 10, 8, 12, 9, 11]),
    (168, [1, 2, 4, 6, 12, 8, 10, 11, 9]),
    (296, [1, 2, 4, 6, 7, 10, 12, 11, 9]),
    (552, [1, 2, 4, 6, 7, 10, 12, 11, 8]),
    (1064, [1, 2, 4, 6, 7, 9, 12, 11, 8]),
    (2088, [1, 2, 4, 6, 9, 10, 7, 12, 8]),
    (4136, [1, 2, 4, 6, 7, 9, 10, 11, 8]),
    (200, [1, 2, 4, 5, 10, 8, 12, 11, 9]),
    (328, [1, 2, 4, 5, 7, 10, 12, 11, 9]),
    (584, [1, 2, 4, 5, 10, 8, 7, 12, 11]),
    (1096, [1, 2, 4, 5, 9, 8, 7, 12, 11]),
    (2120, [1, 2, 4, 5, 10, 8, 7, 12, 9]),
    (4168, [1, 2, 4, 5, 9, 8, 7, 10, 11]),
    (392, [1, 2, 4, 5, 10, 9, 6, 12, 11]),
    (648, [1, 2, 4, 5, 10, 8, 6, 12, 11]),
    (1160, [1, 2, 4, 5, 9, 8, 6, 12, 11]),
    (2184, [1, 2, 4, 6, 9, 10, 5, 12, 8]),
    (4232, [1, 2, 4, 5, 9, 8, 6, 10, 11]),
    (776, [1, 2, 4, 5, 7, 6, 12, 10, 11]),
    (1288, [1, 2, 4, 5, 7, 6, 9, 12, 11]),
    (2312, [1, 2, 4, 5, 7, 6, 12, 10, 9]),
    (4360, [1, 2, 4, 5, 7, 6, 9, 10, 11]),
    (1544, [1, 2, 4, 5, 11, 8, 7, 12, 6]),
    (2568, [1, 2, 4, 5, 10, 8, 7, 12, 6]),
    (4616, [1, 2, 4, 6, 11, 8, 7, 10, 5]),
    (3080, [1, 2, 4, 5, 9, 8, 6, 12, 7]),
    (5128, [1, 2, 4, 5, 9, 8, 6, 11, 7]),
    (6152, [1, 2, 4, 5, 9, 8, 6, 10, 7]),
    (112, [1, 2, 3, 7, 9, 10, 11, 12, 8]),
    (176, [1, 2, 3, 6, 9, 10, 11, 12, 8]),
    (304, [1, 2, 3, 6, 9, 12, 7, 10, 11]),
    (560, [1, 2, 3, 6, 11, 10, 7, 12, 8]),
    (1072, [1, 2, 3, 6, 9, 7, 11, 12, 8]),
    (2096, [1, 2, 3, 6, 9, 10, 7, 12, 8]),
    (4144, [1, 2, 3, 6, 9, 7, 10, 8, 11]),
    (208, [1, 2, 3, 5, 10, 9, 12, 8, 11]),
    (336, [1, 2, 3, 5, 9, 10, 11, 12, 7]),
    (592, [1, 2, 3, 5, 10, 7, 12, 8, 11]),
    (1104, [1, 2, 3, 5, 11, 9, 12, 8, 7]),
    (2128, [1, 2, 3, 5, 12, 9, 10, 8, 7]),
    (4176, [1, 2, 3, 5, 9, 7, 10, 8, 11]),
    (400, [1, 2, 3, 5, 9, 10, 11, 12, 6]),
    (656, [1, 2, 3, 5, 10, 6, 12, 8, 11]),
    (1168, [1, 2, 3, 6, 5, 9, 12, 11, 8]),
    (2192, [1, 2, 3, 5, 10, 6, 12, 8, 9]),
    (4240, [1, 2, 3, 5, 9, 6, 10, 8, 11]),
    (784, [1, 2, 3, 5, 10, 7, 11, 12, 6]),
    (1296, [1, 2, 3, 5, 9, 6, 11, 12, 7]),
    (2320, [1, 2, 3, 5, 9, 10, 6, 12, 7]),
    (4368, [1, 2, 3, 5, 9, 6, 11, 10, 7]),
    (1552, [1, 2, 3, 5, 11, 6, 12, 8, 7]),
    (2576, [1, 2, 3, 5, 10, 7, 12, 8, 6]),
    (4624, [1, 2, 3, 5, 11, 6, 10, 8, 7]),
    (3088, [1, 2, 3, 5, 12, 7, 9, 8, 6]),
    (5136, [1, 2, 3, 6, 11, 9, 7, 8, 5]),
    (6160, [1, 2, 3, 5, 9, 6, 10, 8, 7]),
    (224, [1, 2, 3, 4, 9, 10, 11, 12, 8]),
    (352, [1, 2, 3, 4, 9, 10, 11, 12, 7]),
    (608, [1, 2, 3, 4, 10, 12, 7, 8, 11]),
    (1120, [1, 2, 3, 4, 9, 12, 7, 8, 11]),
    (2144, [1, 2, 3, 4, 9, 10, 7, 12, 8]),
    (4192, [1, 2, 3, 4, 10, 9, 7, 8, 11]),
    (416, [1, 2, 3, 4, 9, 10, 11, 12, 6]),
    (672, [1, 2, 3, 4, 10, 6, 11, 12, 8]),
    (1184, [1, 2, 3, 4, 9, 6, 11, 12, 8]),
    (2208, [1, 2, 3, 4, 9, 12, 10, 8, 6]),
    (4256, [1, 2, 3, 4, 9, 6, 10, 8, 11]),
    (800, [1, 2, 3, 4, 12, 6, 11, 10, 7]),
    (1312, [1, 2, 3, 4, 9, 6, 11, 12, 7]),
    (2336, [1, 2, 3, 4, 9, 10, 7, 12, 6]),
    (4384, [1, 2, 3, 4, 9, 6, 11, 10, 7]),
    (1568, [1, 2, 3, 6, 4, 7, 12, 8, 11]),
    (2592, [1, 2, 3, 4, 10, 12, 7, 8, 6]),
    (4640, [1, 2, 3, 6, 4, 7, 10, 8, 11]),
    (3104, [1, 2, 3, 4, 9, 12, 7, 8, 6]),
    (5152, [1, 2, 3, 6, 4, 9, 7, 8, 11]),
    (6176, [1, 2, 3, 4, 9, 6, 10, 8, 7]),
    (448, [1, 2, 3, 4, 5, 12, 9, 10, 11]),
    (704, [1, 2, 3, 4, 5, 10, 12, 11, 8]),
    (1216, [1, 2, 3, 4, 5, 9, 12, 11, 8]),
    (2240, [1, 2, 3, 4, 5, 10, 9, 12, 8]),
    (4288, [1, 2, 3, 4, 5, 9, 10, 11, 8]),
    (832, [1, 2, 3, 4, 5, 10, 12, 11, 7]),
    (1344, [1, 2, 3, 4, 5, 9, 7, 12, 11]),
    (2368, [1, 2, 3, 4, 5, 10, 12, 9, 7]),
    (4416, [1, 2, 3, 4, 5, 9, 10, 11, 7]),
    (1600, [1, 2, 3, 7, 5, 4, 12, 11, 8]),
    (2624, [1, 2, 3, 4, 5, 10, 7, 12, 8]),
    (4672, [1, 2, 3, 5, 10, 7, 4, 8, 11]),
    (3136, [1, 2, 3, 4, 5, 9, 7, 12, 8]),
    (5184, [1, 2, 3, 5, 9, 4, 7, 8, 11]),
    (6208, [1, 2, 3, 4, 10, 9, 7, 8, 5]),
    (896, [1, 2, 3, 4, 5, 6, 12, 10, 11]),
    (1408, [1, 2, 3, 4, 5, 6, 9, 12, 11]),
    (2432, [1, 2, 3, 4, 5, 10, 9, 12, 6]),
    (4480, [1, 2, 3, 4, 5, 6, 9, 10, 11]),
    (1664, [1, 2, 3, 5, 11, 4, 12, 8, 6]),
    (2688, [1, 2, 3, 4, 5, 6, 12, 10, 8]),
    (4736, [1, 2, 3, 5, 10, 6, 4, 8, 11]),
    (3200, [1, 2, 3, 4, 5, 6, 9, 12, 8]),
    (5248, [1, 2, 3, 5, 9, 4, 6, 8, 11]),
    (6272, [1, 2, 3, 4, 5, 6, 9, 10, 8]),
    (1792, [1, 2, 3, 5, 11, 4, 7, 12, 6]),
    (2816, [1, 2, 3, 4, 5, 6, 12, 10, 7]),
    (4864, [1, 2, 3, 5, 10, 7, 11, 4, 6]),
    (3328, [1, 2, 3, 4, 5, 6, 12, 9, 7]),
    (5376, [1, 2, 3, 6, 5, 7, 4, 9, 11]),
    (6400, [1, 2, 3, 4, 5, 6, 10, 9, 7]),
    (3584, [1, 2, 3, 5, 12, 4, 7, 8, 6]),
    (5632, [1, 2, 3, 5, 11, 4, 7, 8, 6]),
    (6656, [1, 2, 3, 6, 4, 7, 10, 8, 5]),
    (7168, [1, 2, 3, 5, 9, 4, 7, 8, 6])]

/-- Orderings keyed by the omitted set `O` (key `∑ u ∈ O, 2 ^ u`). -/
def tab1417 : List (ℕ × List ℕ) :=
  [(12, [1, 4, 5, 6, 8, 9, 10, 7, 11, 13, 12, 15, 16, 14]),
    (20, [1, 3, 5, 6, 9, 7, 8, 10, 11, 14, 12, 15, 13, 16]),
    (36, [1, 3, 4, 6, 9, 7, 8, 13, 11, 10, 12, 15, 16, 14]),
    (68, [1, 3, 4, 5, 9, 7, 8, 13, 11, 10, 12, 15, 16, 14]),
    (132, [1, 3, 4, 5, 6, 8, 10, 12, 15, 11, 13, 16, 9, 14]),
    (260, [1, 3, 4, 5, 6, 7, 10, 12, 11, 9, 13, 15, 16, 14]),
    (516, [1, 3, 4, 5, 6, 7, 8, 12, 11, 10, 13, 15, 16, 14]),
    (1028, [1, 3, 4, 5, 6, 7, 11, 12, 15, 9, 13, 14, 16, 8]),
    (2052, [1, 3, 4, 5, 6, 7, 10, 12, 8, 15, 13, 16, 9, 14]),
    (4100, [1, 3, 4, 5, 6, 7, 8, 9, 13, 16, 11, 15, 10, 14]),
    (8196, [1, 3, 4, 5, 6, 7, 10, 12, 15, 14, 9, 16, 11, 8]),
    (16388, [1, 3, 4, 5, 6, 7, 10, 16, 8, 13, 9, 15, 11, 12]),
    (32772, [1, 3, 4, 5, 6, 7, 10, 12, 11, 9, 13, 14, 16, 8]),
    (65540, [1, 3, 4, 5, 6, 7, 11, 12, 15, 9, 13, 14, 8, 10]),
    (24, [1, 2, 5, 6, 8, 7, 12, 14, 9, 15, 11, 16, 10, 13]),
    (40, [1, 2, 4, 6, 8, 7, 10, 11, 15, 13, 12, 16, 9, 14]),
    (72, [1, 2, 4, 5, 8, 7, 10, 14, 15, 13, 9, 16, 11, 12]),
    (136, [1, 2, 4, 5, 6, 8, 10, 12, 13, 9, 16, 15, 11, 14]),
    (264, [1, 2, 4, 5, 6, 7, 10, 12, 11, 9, 16, 15, 13, 14]),
    (520, [1, 2, 4, 5, 6, 7, 8, 12, 11, 10, 16, 15, 13, 14]),
    (1032, [1, 2, 4, 5, 6, 7, 8, 16, 12, 15, 11, 14, 13, 9]),
    (2056, [1, 2, 4, 5, 6, 7, 8, 13, 12, 16, 9, 15, 10, 14]),
    (4104, [1, 2, 4, 5, 6, 7, 10, 16, 15, 13, 9, 14, 11, 8]),
    (8200, [1, 2, 4, 5, 6, 7, 8, 14, 15, 16, 11, 9, 10, 12]),
    (16392, [1, 2, 4, 5, 6, 7, 8, 12, 11, 10, 16, 15, 13, 9]),
    (32776, [1, 2, 4, 5, 6, 7, 10, 12, 11, 9, 16, 14, 13, 8]),
    (65544, [1, 2, 4, 5, 6, 7, 8, 13, 12, 10, 9, 15, 11, 14]),
    (48, [1, 2, 3, 6, 8, 7, 9, 12, 10, 15, 11, 14, 13, 16]),
    (80, [1, 2, 3, 5, 8, 7, 10, 14, 9, 13, 15, 16, 11, 12]),
    (144, [1, 2, 3, 5, 6, 8, 9, 12, 10, 16, 11, 14, 13, 15]),
    (272, [1, 2, 3, 5, 6, 7, 9, 12, 10, 16, 11, 14, 13, 15]),
    (528, [1, 2, 3, 5, 6, 7, 10, 12, 11, 16, 15, 14, 13, 8]),
    (1040, [1, 2, 3, 5, 6, 7, 8, 14, 11, 16, 15, 9, 13, 12]),
    (2064, [1, 2, 3, 5, 6, 7, 9, 12, 10, 15, 16, 14, 13, 8]),
    (4112, [1, 2, 3, 5, 6, 7, 8, 13, 11, 10, 16, 15, 14, 9]),
    (8208, [1, 2, 3, 5, 6, 7, 8, 12, 11, 10, 16, 15, 14, 9]),
    (16400, [1, 2, 3, 5, 6, 7, 8, 12, 11, 10, 16, 15, 13, 9]),
    (32784, [1, 2, 3, 5, 6, 7, 9, 12, 10, 16, 11, 14, 13, 8]),
    (65552, [1, 2, 3, 5, 6, 7, 8, 10, 12, 15, 11, 14, 13, 9]),
    (96, [1, 2, 3, 4, 8, 7, 9, 13, 10, 15, 12, 14, 11, 16]),
    (160, [1, 2, 3, 4, 6, 8, 9, 13, 14, 11, 16, 15, 10, 12]),
    (288, [1, 2, 3, 4, 6, 7, 9, 14, 10, 15, 16, 13, 11, 12]),
    (544, [1, 2, 3, 4, 6, 7, 8, 12, 11, 10, 13, 15, 14, 16]),
    (1056, [1, 2, 3, 4, 6, 7, 8, 12, 13, 15, 11, 9, 14, 16]),
    (2080, [1, 2, 3, 4, 6, 7, 8, 13, 12, 10, 9, 15, 14, 16]),
    (4128, [1, 2, 3, 4, 6, 7, 8, 10, 14, 13, 11, 15, 9, 16]),
    (8224, [1, 2, 3, 4, 6, 7, 8, 12, 11, 10, 16, 15, 14, 9]),
    (16416, [1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 16, 15, 12, 9]),
    (32800, [1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 16, 14, 12, 9]),
    (65568, [1, 2, 3, 4, 6, 7, 8, 14, 12, 15, 11, 13, 10, 9]),
    (192, [1, 2, 3, 4, 5, 8, 10, 11, 9, 13, 16, 15, 14, 12]),
    (320, [1, 2, 3, 4, 5, 9, 7, 14, 12, 15, 11, 16, 10, 13]),
    (576, [1, 2, 3, 4, 5, 8, 7, 10, 14, 13, 11, 16, 12, 15]),
    (1088, [1, 2, 3, 4, 5, 8, 7, 12, 9, 16, 11, 13, 14, 15]),
    (2112, [1, 2, 3, 4, 5, 8, 7, 13, 14, 9, 12, 15, 10, 16]),
    (4160, [1, 2, 3, 4, 5, 8, 7, 11, 10, 13, 16, 15, 14, 9]),
    (8256, [1, 2, 3, 4, 5, 8, 7, 14, 12, 9, 15, 11, 10, 16]),
    (16448, [1, 2, 3, 4, 5, 8, 7, 10, 9, 13, 11, 16, 12, 15]),
    (32832, [1, 2, 3, 4, 5, 8, 7, 14, 10, 13, 12, 9, 11, 16]),
    (65600, [1, 2, 3, 4, 5, 8, 7, 11, 10, 13, 12, 15, 14, 9]),
    (384, [1, 2, 3, 4, 5, 6, 9, 14, 10, 15, 16, 13, 11, 12]),
    (640, [1, 2, 3, 4, 5, 6, 8, 12, 11, 10, 13, 15, 14, 16]),
    (1152, [1, 2, 3, 4, 5, 6, 8, 11, 9, 13, 16, 15, 14, 12]),
    (2176, [1, 2, 3, 4, 5, 6, 8, 10, 14, 13, 12, 15, 9, 16]),
    (4224, [1, 2, 3, 4, 5, 6, 8, 11, 9, 15, 16, 14, 10, 13]),
    (8320, [1, 2, 3, 4, 5, 6, 8, 12, 11, 10, 16, 15, 14, 9]),
    (16512, [1, 2, 3, 4, 5, 6, 8, 10, 9, 13, 16, 15, 11, 12]),
    (32896, [1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 16, 14, 12, 9]),
    (65664, [1, 2, 3, 4, 5, 6, 8, 10, 14, 13, 9, 11, 12, 15]),
    (768, [1, 2, 3, 4, 5, 6, 7, 11, 14, 15, 12, 16, 10, 13]),
    (1280, [1, 2, 3, 4, 5, 6, 7, 12, 11, 9, 13, 15, 14, 16]),
    (2304, [1, 2, 3, 4, 5, 6, 7, 10, 14, 13, 9, 16, 12, 15]),
    (4352, [1, 2, 3, 4, 5, 6, 7, 11, 10, 13, 16, 15, 14, 9]),
    (8448, [1, 2, 3, 4, 5, 6, 7, 12, 10, 15, 16, 11, 14, 9]),
    (16640, [1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 16, 15, 12, 9]),
    (33024, [1, 2, 3, 4, 5, 6, 7, 14, 10, 13, 12, 9, 11, 16]),
    (65792, [1, 2, 3, 4, 5, 6, 7, 10, 14, 13, 9, 11, 12, 15]),
    (1536, [1, 2, 3, 4, 5, 6, 7, 11, 12, 15, 13, 16, 14, 8]),
    (2560, [1, 2, 3, 4, 5, 6, 7, 12, 10, 15, 16, 13, 14, 8]),
    (4608, [1, 2, 3, 4, 5, 6, 7, 14, 10, 15, 16, 8, 11, 13]),
    (8704, [1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 16, 11, 12, 8]),
    (16896, [1, 2, 3, 4, 5, 6, 7, 11, 12, 15, 13, 16, 10, 8]),
    (33280, [1, 2, 3, 4, 5, 6, 7, 10, 14, 13, 16, 11, 12, 8]),
    (66048, [1, 2, 3, 4, 5, 6, 7, 12, 10, 15, 13, 11, 14, 8]),
    (3072, [1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 13, 15, 14, 16]),
    (5120, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 13, 15, 14, 16]),
    (9216, [1, 2, 3, 4, 5, 6, 7, 14, 12, 9, 15, 8, 11, 16]),
    (17408, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 16, 15, 12, 13]),
    (33792, [1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 9, 16, 14, 8]),
    (66560, [1, 2, 3, 4, 5, 6, 7, 14, 11, 9, 13, 8, 12, 15]),
    (6144, [1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 9, 15, 14, 16]),
    (10240, [1, 2, 3, 4, 5, 6, 7, 14, 10, 15, 16, 8, 12, 9]),
    (18432, [1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 16, 15, 12, 9]),
    (34816, [1, 2, 3, 4, 5, 6, 7, 10, 14, 13, 9, 16, 12, 8]),
    (67584, [1, 2, 3, 4, 5, 6, 7, 12, 10, 15, 13, 9, 14, 8]),
    (12288, [1, 2, 3, 4, 5, 6, 7, 11, 10, 15, 16, 8, 14, 9]),
    (20480, [1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 9, 15, 11, 16]),
    (36864, [1, 2, 3, 4, 5, 6, 7, 14, 11, 8, 13, 9, 10, 16]),
    (69632, [1, 2, 3, 4, 5, 6, 7, 11, 10, 15, 13, 9, 14, 8]),
    (24576, [1, 2, 3, 4, 5, 6, 7, 12, 10, 8, 9, 15, 11, 16]),
    (40960, [1, 2, 3, 4, 5, 6, 7, 10, 14, 9, 16, 11, 12, 8]),
    (73728, [1, 2, 3, 4, 5, 6, 7, 11, 10, 15, 12, 8, 14, 9]),
    (49152, [1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 9, 16, 11, 8]),
    (81920, [1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 13, 8, 12, 15]),
    (98304, [1, 2, 3, 4, 5, 6, 7, 10, 14, 13, 9, 11, 12, 8])]

/-- The ordering stored under key `k`, read in `ZMod p`. -/
def row (tab : List (ℕ × List ℕ)) (p n k : ℕ) (i : Fin n) : ZMod p :=
  (((tab.lookup k).getD []).getD i.val 0 : ℕ)

/-- An injective list of `n` elements of `B` with distinct products is the required numbering. -/
theorem rainbow_of_list {p n : ℕ} (B : Finset (ZMod p)) (hc : B.card = n)
    (b : Fin n → ZMod p) (hb : Function.Injective b) (hmem : ∀ i, b i ∈ B)
    (hprod : Function.Injective fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p)) :
    ∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (B : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p)) := by
  classical
  have him : Finset.univ.image b = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      exact hmem i
    · rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin, hc]
  refine ⟨b, hb, ?_, hprod⟩
  rw [← him, Finset.coe_image, Finset.coe_univ, Set.image_univ]

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
set_option maxRecDepth 100000 in
theorem cert913 : ∀ u v w : ZMod 13, u ≠ 0 → u ≠ 1 → v ≠ 0 → v ≠ 1 → w ≠ 0 → w ≠ 1 →
    u ≠ v → u ≠ w → v ≠ w →
    Function.Injective (row tab913 13 9 (2 ^ u.val + 2 ^ v.val + 2 ^ w.val)) ∧
    (∀ i, row tab913 13 9 (2 ^ u.val + 2 ^ v.val + 2 ^ w.val) i ≠ 0 ∧
      row tab913 13 9 (2 ^ u.val + 2 ^ v.val + 2 ^ w.val) i ≠ u ∧
      row tab913 13 9 (2 ^ u.val + 2 ^ v.val + 2 ^ w.val) i ≠ v ∧
      row tab913 13 9 (2 ^ u.val + 2 ^ v.val + 2 ^ w.val) i ≠ w) ∧
    Function.Injective (fun i : Fin 9 =>
      row tab913 13 9 (2 ^ u.val + 2 ^ v.val + 2 ^ w.val) i * ((i.val + 1 : ℕ) : ZMod 13)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cert1417 : ∀ u v : ZMod 17, u ≠ 0 → u ≠ 1 → v ≠ 0 → v ≠ 1 → u ≠ v →
    Function.Injective (row tab1417 17 14 (2 ^ u.val + 2 ^ v.val)) ∧
    (∀ i, row tab1417 17 14 (2 ^ u.val + 2 ^ v.val) i ≠ 0 ∧
      row tab1417 17 14 (2 ^ u.val + 2 ^ v.val) i ≠ u ∧
      row tab1417 17 14 (2 ^ u.val + 2 ^ v.val) i ≠ v) ∧
    Function.Injective (fun i : Fin 14 =>
      row tab1417 17 14 (2 ^ u.val + 2 ^ v.val) i * ((i.val + 1 : ℕ) : ZMod 17)) := by
  decide +kernel

/-- The residues missing from `B` (besides `0`). -/
theorem mem_missing {p : ℕ} [NeZero p] (B : Finset (ZMod p)) (x : ZMod p) :
    x ∈ (Finset.univ.erase (0 : ZMod p)) \ B ↔ x ≠ 0 ∧ x ∉ B := by
  simp

theorem card_missing {p : ℕ} [NeZero p] (B : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ B) :
    ((Finset.univ.erase (0 : ZMod p)) \ B).card = p - 1 - B.card := by
  have hsub : B ⊆ Finset.univ.erase 0 := fun a ha =>
    Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ ha), Finset.mem_univ _⟩
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]

theorem case913 (B : Finset (ZMod 13)) (hc : B.card = 9) (h0 : (0 : ZMod 13) ∉ B)
    (h1 : (1 : ZMod 13) ∈ B) :
    ∃ b : Fin 9 → ZMod 13, Function.Injective b ∧ Set.range b = (B : Set (ZMod 13)) ∧
      Function.Injective (fun i : Fin 9 => b i * ((i.val + 1 : ℕ) : ZMod 13)) := by
  classical
  have hmc := card_missing B h0
  rw [hc] at hmc
  obtain ⟨u, v, w, huv, huw, hvw, hm⟩ := Finset.card_eq_three.mp hmc
  have hu := (mem_missing B u).mp (by rw [hm]; simp)
  have hv := (mem_missing B v).mp (by rw [hm]; simp)
  have hw := (mem_missing B w).mp (by rw [hm]; simp)
  obtain ⟨hinj, hrow, hprod⟩ := cert913 u v w hu.1 (fun h => hu.2 (h ▸ h1)) hv.1
    (fun h => hv.2 (h ▸ h1)) hw.1 (fun h => hw.2 (h ▸ h1)) huv huw hvw
  refine rainbow_of_list B hc _ hinj (fun i => ?_) hprod
  obtain ⟨a0, au, av, aw⟩ := hrow i
  by_contra hn
  have hx := (mem_missing B _).mpr ⟨a0, hn⟩
  rw [hm] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx
  · exact au hx
  · exact av hx
  · exact aw hx

theorem case1417 (B : Finset (ZMod 17)) (hc : B.card = 14) (h0 : (0 : ZMod 17) ∉ B)
    (h1 : (1 : ZMod 17) ∈ B) :
    ∃ b : Fin 14 → ZMod 17, Function.Injective b ∧ Set.range b = (B : Set (ZMod 17)) ∧
      Function.Injective (fun i : Fin 14 => b i * ((i.val + 1 : ℕ) : ZMod 17)) := by
  classical
  have hmc := card_missing B h0
  rw [hc] at hmc
  obtain ⟨u, v, huv, hm⟩ := Finset.card_eq_two.mp hmc
  have hu := (mem_missing B u).mp (by rw [hm]; simp)
  have hv := (mem_missing B v).mp (by rw [hm]; simp)
  obtain ⟨hinj, hrow, hprod⟩ := cert1417 u v hu.1 (fun h => hu.2 (h ▸ h1)) hv.1
    (fun h => hv.2 (h ▸ h1)) huv
  refine rainbow_of_list B hc _ hinj (fun i => ?_) hprod
  obtain ⟨a0, au, av⟩ := hrow i
  by_contra hn
  have hx := (mem_missing B _).mpr ⟨a0, hn⟩
  rw [hm] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx
  · exact au hx
  · exact av hx

end OMA.P_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1_H1

open OMA.P_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1_H1 Matrix in
theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n p h9 h16 h13 h1310 hp hlo hhi B hc h0 h1 _ hperm
  by_cases e1 : n = 9 ∧ p = 13
  · obtain ⟨rfl, rfl⟩ := e1
    exact case913 B hc h0 h1
  by_cases e2 : n = 14 ∧ p = 17
  · obtain ⟨rfl, rfl⟩ := e2
    exact case1417 B hc h0 h1
  exfalso
  by_cases e3 : n = 14 ∧ p = 89
  · obtain ⟨rfl, rfl⟩ := e3
    have hz := hperm 3 (by norm_num) (by decide)
    rw [← cast_perm, permanent_eq_ry, ry14_3, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hz
    exact absurd hz (by decide +kernel)
  · have hz := hperm 1 one_pos (Nat.coprime_one_right _)
    rw [← cast_perm, perVal n h9 h16, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hz
    have hpm : ∀ m < p, 2 ≤ m → p % m ≠ 0 := fun m hm h2 hmod => by
      rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    have hp256 : p < 256 :=
      lt_of_lt_of_le hhi ((Nat.pow_le_pow_left h16 2).trans (by norm_num))
    exact table n (by omega) p hp256 h9 hlo hhi h13 hpm e1 (fun h => h1310 h.2 h.1) e2 e3
      (Nat.mod_eq_zero_of_dvd hz)
