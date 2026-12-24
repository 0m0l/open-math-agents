import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @vincentkoc

/-!
# Cycle covers on two odd cycles with three consecutive crossing edges

The construction is the two-factor argument of Hägglund and Markström, Theorem 4.1
in "Shortest cycle covers and cycle double covers with large 2-regular subgraphs" (2013). The three pairs of crossing edges
give three circuits using between them every edge of both original cycles. An
alternating choice of the remaining cycle arcs is completed by the unused matching.
For the three registered length pairs the tables check every arrangement of the
three specified endpoints on the second cycle after rotation. Their parity tests
cover every way to complete the cubic graph.

The cycle indexing adapts Open Math Agents PR 254130 for the smaller two-cycle
profiles. The target and its division by cycle lengths are due to @sovrana
(Open Math Agents PRs 251193 and 254917).
-/

section
/-! Completing a partial cover of a cubic graph with the unused edges. -/
open Finset SimpleGraph
namespace RingArcCover

def incidence {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) (v : V) : ℕ :=
  (S.filter (v ∈ ·)).card

def Cover {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) : Prop :=
  ∃ rows : List (Finset (Sym2 V)),
    (∀ S∈rows,S⊆E ∧ ∀ v,Even (incidence S v)) ∧
    (∀ e∈E,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*E.card

structure PartialCover {V : Type*} [DecidableEq V] (B T : Finset (Sym2 V))
    (rows : List (Finset (Sym2 V))) (q : ℕ) : Prop where
  rows_ok : ∀ S∈rows,S⊆B ∧ ∀v,Even (incidence S v)
  covered : ∀ e∈B,∃ S∈rows,e∈S
  thin : T⊆B
  parity : ∀ v,Even (incidence T v + (3-incidence B v))
  budget : 5*((rows.map Finset.card).sum+(T.card+(q-B.card)))≤7*q

theorem fill {V : Type*} [DecidableEq V] {E B T : Finset (Sym2 V)}
    {rows : List (Finset (Sym2 V))} (h : PartialCover B T rows E.card)
    (sub : B⊆E) (cubic : ∀ v,incidence E v=3) : Cover E := by
  classical
  have dj : Disjoint T (E \ B) := Finset.disjoint_left.mpr (fun _ ht he => (mem_sdiff.mp he).2 (h.thin ht))
  let S := T ∪ (E \ B)
  have card : S.card=T.card+(E.card-B.card) := by
    rw [show S=T∪(E\B) by rfl,card_union_of_disjoint dj,card_sdiff_of_subset sub]
  have valid : S⊆E ∧ ∀v,Even (incidence S v) := by
    refine ⟨Finset.union_subset (h.thin.trans sub) sdiff_subset,?_⟩
    intro v
    have df : Disjoint (T.filter (v ∈ ·)) ((E\B).filter (v ∈ ·)) := dj.mono (filter_subset ..) (filter_subset ..)
    have fb : B.filter (v ∈ ·) ⊆ E.filter (v ∈ ·) := by
      intro x hx; exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    have cut : (E\B).filter (v ∈ ·) = E.filter (v ∈ ·) \ B.filter (v ∈ ·) := by
      ext e; simp only [mem_filter,mem_sdiff]; tauto
    rw [incidence,show S=T∪(E\B) by rfl,filter_union,card_union_of_disjoint df,cut,
      card_sdiff_of_subset fb]
    have hp := h.parity v
    rw [← cubic v] at hp
    exact hp
  refine ⟨S::rows,?_,?_,?_⟩
  · intro D hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact valid
    · exact ⟨(h.rows_ok D hd).1.trans sub,(h.rows_ok D hd).2⟩
  · intro e he
    by_cases hb : e∈B
    · obtain ⟨D,hd,he⟩ := h.covered e hb
      exact ⟨D,List.mem_cons_of_mem _ hd,he⟩
    · exact ⟨S,List.mem_cons_self ..,mem_union_right _ (mem_sdiff.mpr ⟨he,hb⟩)⟩
  · simp only [List.map_cons,List.sum_cons,card]
    have hb := h.budget
    omega

end RingArcCover
end

section
/-! Three cross edges, their six cycle arcs, and the row completed by the unused matching. -/

open Finset
namespace RingArcCover

abbrev Vertex (a b : ℕ) := Fin a ⊕ Fin b

def marks (a b : ℕ) := ((List.finRange a).map Sum.inl : List (Vertex a b)) ++
    (List.finRange b).map Sum.inr

theorem mem_marks (v : Vertex a b) : v∈marks a b := by cases v <;> simp [marks]

def next {a b : ℕ} [NeZero a] [NeZero b] : Vertex a b → Vertex a b :=
  Sum.map (·+1) (·+1)

def baseList (a b : ℕ) [NeZero a] [NeZero b] (j k : Fin b) : List (Sym2 (Vertex a b)) :=
  ((marks a b).map fun v => s(v,next v)) ++
    [s(.inl 0,.inr 0),s(.inl 1,.inr j),s(.inl 2,.inr k)]

def select {U : Type*} [DecidableEq U] (es : List U) (mask : ℕ) : Finset U :=
  ((es.zipIdx.filter fun p => mask.testBit p.2).map Prod.fst).toFinset

def row {U : Type*} [DecidableEq U] (es : List U) (w s : ℕ) :=
  select es ((w >>> (22*s)) % (2^22))

def checkArc (a b : ℕ) [NeZero a] [NeZero b] (j k : Fin b) (w : ℕ) : Bool :=
  let es := baseList a b j k
  let B := es.toFinset
  let rs := ([0,1,2] : List ℕ).map (row es w)
  let T := row es w 3
  let q := 3*(a+b)/2
  (rs.all fun S => decide (S⊆B) && ((marks a b).all fun v => decide (Even (incidence S v)))) &&
    (es.all fun e => rs.any fun S => decide (e∈S)) && decide (T⊆B) &&
    ((marks a b).all fun v => decide (Even (incidence T v+(3-incidence B v)))) &&
    decide (5*((rs.map Finset.card).sum + (T.card + (q-B.card)))≤7*q)

def HasArc (a b : ℕ) [NeZero a] [NeZero b] (j k : Fin b) : Prop :=
  ∃ T rs,PartialCover (baseList a b j k).toFinset T rs (3*(a+b)/2)

theorem has_of_check {a b : ℕ} [NeZero a] [NeZero b] {j k : Fin b}
    {w : ℕ} (h : checkArc a b j k w=true) : HasArc a b j k := by
  simp only [checkArc,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨valid,cover⟩,thin⟩,parity⟩,budget⟩ := h
  refine ⟨_,_,⟨?_,?_,thin,?_,budget⟩⟩
  · intro S hS
    exact ⟨(valid S hS).1,fun v => (valid S hS).2 v (mem_marks v)⟩
  · intro e he
    exact cover e (List.mem_toFinset.mp he)
  · intro v
    exact parity v (mem_marks v)

end RingArcCover
end

section
namespace RingArcCover
def witness5_11 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1606201818677798846529569, 1615646553895337413771297, 1596757092467457386545185, 1634536033337611655512097, 1558978187626091546607649, 1710093951106708622475297, 1407862568260628186857505, 2012325622183096490328097, 803400090798774747856929,
  0, 1606201818677524639776641, 0, 3214167607220812411764833, 1601479457824427124916321, 3195278154800129491796065, 1563700552983061284978785, 3119720345117397811920993, 1412584933617597925228641, 2817489106386471092420705, 808122456155744486228065,
  0, 1615646553895063743889153, 3214167607220539010318081, 0, 1592034722606888020803809, 1629813663477042289770721, 1554255817765522180866273, 1705371581246139256733921, 1403140198400058821116129, 2007603252322527124586721, 798677720938205382115553,
  0, 1596757092467184790404609, 1601479457824154797211137, 1592034722606616229969409, 0, 3185833415078990760313313, 1573145279193401134350817, 3110275605396259080438241, 1422029659827937774600673, 2808044366665332360937953, 817567182366084335600097,
  0, 1634536033337341206854657, 3195278154799859311574017, 1629813663476772646419457, 3185833415078722190703617, 0, 1535366338323244717900769, 1686482101803861793768417, 1384250718957781358150625, 1988713772880249661621217, 779788241495927919150049,
  0, 1558978187625825392916481, 1563700552982795399723009, 1554255817765256832481281, 1573145279193136859707393, 1535366338322982590740481, 0, 3072496646511704154507233, 1459808564669297172088801, 2770265407780777435006945, 855346087207443733088225,
  0, 1710093951106451058716673, 3119720345117140516597761, 1705371581245882498281473, 3110275605396003395727361, 1686482101803608256540673, 3072496646511454912245761, 0, 1308692801188671506288609, 1913155855111139809759201, 704230323726818067288033,
  0, 1407862568260387802963969, 1412584933617357809770497, 1403140198399819242528769, 1422029659827699269754881, 1384250718957545000787969, 1459808564669065109692417, 1308692801188448033824769, 0, 2619149572242557731282913, 1006461706572881323040737,
  0, 2012325622182890466164737, 2817489106386265336692737, 2007603252322321905729537, 2808044366665128215822337, 1988713772880047663988737, 2770265407780579732340737, 1913155855110950697025537, 2619149572242385798414337, 0, 401998652650378659839969,
  0, 803400090798637443153921, 808122456155607449960449, 798677720938068882718721, 817567182365948909944833, 779788241495794640977921, 855346087207314749882369, 704230323726697674014721, 1006461706572778109632513, 401998652650309806161921, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_0 : ∀ k : Fin 11, (0:Fin 11)≠0 → k≠0 → k≠0 → checkArc 5 11 0 k (witness5_11[0+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_1 : ∀ k : Fin 11, (0:Fin 11)≠1 → k≠0 → k≠1 → checkArc 5 11 1 k (witness5_11[11+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_2 : ∀ k : Fin 11, (0:Fin 11)≠2 → k≠0 → k≠2 → checkArc 5 11 2 k (witness5_11[22+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_3 : ∀ k : Fin 11, (0:Fin 11)≠3 → k≠0 → k≠3 → checkArc 5 11 3 k (witness5_11[33+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_4 : ∀ k : Fin 11, (0:Fin 11)≠4 → k≠0 → k≠4 → checkArc 5 11 4 k (witness5_11[44+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_5 : ∀ k : Fin 11, (0:Fin 11)≠5 → k≠0 → k≠5 → checkArc 5 11 5 k (witness5_11[55+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_6 : ∀ k : Fin 11, (0:Fin 11)≠6 → k≠0 → k≠6 → checkArc 5 11 6 k (witness5_11[66+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_7 : ∀ k : Fin 11, (0:Fin 11)≠7 → k≠0 → k≠7 → checkArc 5 11 7 k (witness5_11[77+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_8 : ∀ k : Fin 11, (0:Fin 11)≠8 → k≠0 → k≠8 → checkArc 5 11 8 k (witness5_11[88+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_9 : ∀ k : Fin 11, (0:Fin 11)≠9 → k≠0 → k≠9 → checkArc 5 11 9 k (witness5_11[99+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_11_10 : ∀ k : Fin 11, (0:Fin 11)≠10 → k≠0 → k≠10 → checkArc 5 11 10 k (witness5_11[110+k.val]!)=true := by decide +kernel
theorem has5_11 (j k : Fin 11) (hj : j≠0) (hk : k≠0) (hjk : k≠j) : HasArc 5 11 j k := by
  apply has_of_check (w:=witness5_11[j.val*11+k.val]!)
  fin_cases j
  · exact check5_11_0 k (Ne.symm hj) hk hjk
  · exact check5_11_1 k (Ne.symm hj) hk hjk
  · exact check5_11_2 k (Ne.symm hj) hk hjk
  · exact check5_11_3 k (Ne.symm hj) hk hjk
  · exact check5_11_4 k (Ne.symm hj) hk hjk
  · exact check5_11_5 k (Ne.symm hj) hk hjk
  · exact check5_11_6 k (Ne.symm hj) hk hjk
  · exact check5_11_7 k (Ne.symm hj) hk hjk
  · exact check5_11_8 k (Ne.symm hj) hk hjk
  · exact check5_11_9 k (Ne.symm hj) hk hjk
  · exact check5_11_10 k (Ne.symm hj) hk hjk
def witness5_13 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 6441925849728346271514657, 6451370584945884838756385, 6432481123518004811530273, 6470260064388159080497185, 6394702218676638971592737, 6545817982157256047460385, 6243586599311175611842593, 6848049653233643915313185, 5639124121849322172842017, 8056976337539195386724385, 3221274212001908416839713,
  0, 6441925849727247431237505, 0, 12885594916729876535574625, 6437203488874974549901409, 12866705464309193615605857, 6399424584033608709963873, 12791147654626461935730785, 6248308964668145350213729, 12488916415895535216230497, 5643846487206291911213153, 11279991460971828338229345, 3225996577358878155210849,
  0, 6451370584944786535350017, 12885594916728778500603649, 0, 6427758753657435445788897, 6465537694527589714755809, 6389979848816069605851361, 6541095612296686681719009, 6238864229450606246101217, 6843327283373074549571809, 5634401751988752807100641, 8052253967678626020983009, 3216551842141339051098337,
  0, 6432481123516907581865473, 6437203488873877588672001, 6427758753656339021430273, 0, 12857260724588054884123105, 6408869310243948559335905, 12781702914905323204248033, 6257753690878485199585761, 12479471676174396484747745, 5653291213416631760585185, 11270546721250689606746593, 3235441303569218004582881,
  0, 6470260064387063998315521, 12866705464308098801859585, 6465537694526495437880321, 12857260724586961680989185, 0, 6371090369373792142885857, 6522206132854409218753505, 6219974750008328783135713, 6824437803930797086606305, 5615512272546475344135137, 8033364488236348558017505, 3197662362699061588132833,
  0, 6394702218675548184377345, 6399424584032518191183873, 6389979848814979623942145, 6408869310242859651168257, 6371090369372705382201345, 0, 12743923956020768278317025, 6295532595719844597073889, 12441692717289841558816737, 5691070118257991158073313, 11232767762366134680815585, 3273220208410577402071009,
  0, 6545817982156173850177537, 12791147654625380006883329, 6541095612295605289742337, 12781702914904242886012929, 6522206132853331048001537, 12743923956019694402531329, 0, 6144416832239218931273697, 6748879886161687234744289, 5539954354777365492273121, 7957806570467238706155489, 3122104444929951736270817,
  0, 6243586599310110594424833, 6248308964667080601231361, 6238864229449542033989633, 6257753690877422061215745, 6219974750007267792248833, 6295532595718787901153281, 6144416832238170825285633, 0, 12290576881751621855092705, 5842185737623428748025825, 11081651926827914977091553, 3424335827776014992023521,
  0, 6848049653232613257625601, 12488916415894504826978305, 6843327283372044697190401, 12479471676173367706107905, 6824437803929770455449601, 12441692717288819222626305, 6748879886160673488486401, 12290576881750625288699905, 0, 5237722683700926084825057, 7655574899390799298707425, 2819872773853512328822753,
  0, 5639124121848360234614785, 5643846487205330241421313, 5634401751987791674179585, 5653291213415671701405697, 5615512272545517432438785, 5691070118257037541343233, 5539954354776420465475585, 5842185737622500901093377, 5237722683700032597622785, 0, 10477188584675036162195425, 4028798305237765351833569,
  0, 8056976337538370887417857, 11279991460971004107358209, 8052253967677802326982657, 11270546721249866986487809, 8033364488235528085241857, 11232767762365318503006209, 7957806570466431118278657, 11081651926827124569079809, 7655574899390043250425857, 10477188584674348833374209, 0, 1610946089547754699030497,
  0, 3221274212001358795374593, 3225996577358328802181121, 3216551842140790234939393, 3235441303568670262165505, 3197662362698515993198593, 3273220208410036102103041, 3122104444929419026235393, 3424335827775499461853185, 2819872773853031158382593, 4028798305237352900853761, 1610946089547479686971393, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_0 : ∀ k : Fin 13, (0:Fin 13)≠0 → k≠0 → k≠0 → checkArc 5 13 0 k (witness5_13[0+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_1 : ∀ k : Fin 13, (0:Fin 13)≠1 → k≠0 → k≠1 → checkArc 5 13 1 k (witness5_13[13+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_2 : ∀ k : Fin 13, (0:Fin 13)≠2 → k≠0 → k≠2 → checkArc 5 13 2 k (witness5_13[26+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_3 : ∀ k : Fin 13, (0:Fin 13)≠3 → k≠0 → k≠3 → checkArc 5 13 3 k (witness5_13[39+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_4 : ∀ k : Fin 13, (0:Fin 13)≠4 → k≠0 → k≠4 → checkArc 5 13 4 k (witness5_13[52+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_5 : ∀ k : Fin 13, (0:Fin 13)≠5 → k≠0 → k≠5 → checkArc 5 13 5 k (witness5_13[65+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_6 : ∀ k : Fin 13, (0:Fin 13)≠6 → k≠0 → k≠6 → checkArc 5 13 6 k (witness5_13[78+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_7 : ∀ k : Fin 13, (0:Fin 13)≠7 → k≠0 → k≠7 → checkArc 5 13 7 k (witness5_13[91+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_8 : ∀ k : Fin 13, (0:Fin 13)≠8 → k≠0 → k≠8 → checkArc 5 13 8 k (witness5_13[104+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_9 : ∀ k : Fin 13, (0:Fin 13)≠9 → k≠0 → k≠9 → checkArc 5 13 9 k (witness5_13[117+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_10 : ∀ k : Fin 13, (0:Fin 13)≠10 → k≠0 → k≠10 → checkArc 5 13 10 k (witness5_13[130+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_11 : ∀ k : Fin 13, (0:Fin 13)≠11 → k≠0 → k≠11 → checkArc 5 13 11 k (witness5_13[143+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5_13_12 : ∀ k : Fin 13, (0:Fin 13)≠12 → k≠0 → k≠12 → checkArc 5 13 12 k (witness5_13[156+k.val]!)=true := by decide +kernel
theorem has5_13 (j k : Fin 13) (hj : j≠0) (hk : k≠0) (hjk : k≠j) : HasArc 5 13 j k := by
  apply has_of_check (w:=witness5_13[j.val*13+k.val]!)
  fin_cases j
  · exact check5_13_0 k (Ne.symm hj) hk hjk
  · exact check5_13_1 k (Ne.symm hj) hk hjk
  · exact check5_13_2 k (Ne.symm hj) hk hjk
  · exact check5_13_3 k (Ne.symm hj) hk hjk
  · exact check5_13_4 k (Ne.symm hj) hk hjk
  · exact check5_13_5 k (Ne.symm hj) hk hjk
  · exact check5_13_6 k (Ne.symm hj) hk hjk
  · exact check5_13_7 k (Ne.symm hj) hk hjk
  · exact check5_13_8 k (Ne.symm hj) hk hjk
  · exact check5_13_9 k (Ne.symm hj) hk hjk
  · exact check5_13_10 k (Ne.symm hj) hk hjk
  · exact check5_13_11 k (Ne.symm hj) hk hjk
  · exact check5_13_12 k (Ne.symm hj) hk hjk
def witness7_7 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0,
  0, 0, 380742531602816744603777, 418521472472971013570689, 342963626761450904666241, 494079390242067980533889, 191848007395987544916097,
  0, 380742531602750709497345, 0, 767976587701725132013953, 361853088189329858150785, 692418778018993452138881, 210737468823866498400641,
  0, 418521472472907125947393, 767976587701662318132225, 0, 324074147319173441700737, 475189910799790517568385, 172958527953710081950593,
  0, 342963626761391312009217, 361853088189271339235329, 324074147319117070268417, 0, 654639819134438526207873, 248516373665225895888769,
  0, 494079390242016977809409, 692418778018943523155969, 475189910799742736068609, 654639819134395039674369, 0, 97400610184600230088577,
  0, 191848007395953722056705, 210737468823833749282817, 172958527953679480315905, 248516373665199589220353, 97400610184582513352705, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_7_0 : ∀ k : Fin 7, (0:Fin 7)≠0 → k≠0 → k≠0 → checkArc 7 7 0 k (witness7_7[0+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_7_1 : ∀ k : Fin 7, (0:Fin 7)≠1 → k≠0 → k≠1 → checkArc 7 7 1 k (witness7_7[7+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_7_2 : ∀ k : Fin 7, (0:Fin 7)≠2 → k≠0 → k≠2 → checkArc 7 7 2 k (witness7_7[14+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_7_3 : ∀ k : Fin 7, (0:Fin 7)≠3 → k≠0 → k≠3 → checkArc 7 7 3 k (witness7_7[21+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_7_4 : ∀ k : Fin 7, (0:Fin 7)≠4 → k≠0 → k≠4 → checkArc 7 7 4 k (witness7_7[28+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_7_5 : ∀ k : Fin 7, (0:Fin 7)≠5 → k≠0 → k≠5 → checkArc 7 7 5 k (witness7_7[35+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_7_6 : ∀ k : Fin 7, (0:Fin 7)≠6 → k≠0 → k≠6 → checkArc 7 7 6 k (witness7_7[42+k.val]!)=true := by decide +kernel
theorem has7_7 (j k : Fin 7) (hj : j≠0) (hk : k≠0) (hjk : k≠j) : HasArc 7 7 j k := by
  apply has_of_check (w:=witness7_7[j.val*7+k.val]!)
  fin_cases j
  · exact check7_7_0 k (Ne.symm hj) hk hjk
  · exact check7_7_1 k (Ne.symm hj) hk hjk
  · exact check7_7_2 k (Ne.symm hj) hk hjk
  · exact check7_7_3 k (Ne.symm hj) hk hjk
  · exact check7_7_4 k (Ne.symm hj) hk hjk
  · exact check7_7_5 k (Ne.symm hj) hk hjk
  · exact check7_7_6 k (Ne.symm hj) hk hjk
end RingArcCover
end

section
/-! Transport the three-spoke certificate to any cubic simple graph containing its labelled edges. -/
open Finset SimpleGraph
namespace RingArcCover

theorem incidence_map {U V : Type*} [DecidableEq U] [DecidableEq V] (e : U≃V)
    (S : Finset (Sym2 U)) (v : U) : incidence (S.map e.toEmbedding.sym2Map) (e v)=incidence S v := by
  have hm (z : Sym2 U) : e v ∈ e.toEmbedding.sym2Map z ↔ v∈z := by
    change e v ∈ Sym2.map e z ↔ v∈z
    simp [Sym2.mem_map]
  simp [incidence,Finset.filter_map,hm]

theorem fill_equiv {U V : Type*} [DecidableEq U] [DecidableEq V] (e : U≃V)
    (E : Finset (Sym2 V)) {B T : Finset (Sym2 U)} {rs : List (Finset (Sym2 U))}
    (h : PartialCover B T rs E.card) (sub : B.map e.toEmbedding.sym2Map⊆E)
    (cubic : ∀ v,incidence E v=3) : Cover E := by
  classical
  let lift := fun S : Finset (Sym2 U) => S.map e.toEmbedding.sym2Map
  apply fill (B:=lift B) (T:=lift T) (rows:=rs.map lift) _ sub cubic
  constructor
  · intro S hS
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hS
    refine ⟨map_subset_map.mpr (h.rows_ok D hD).1,?_⟩
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    exact (incidence_map e D w).symm ▸ (h.rows_ok D hD).2 w
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hf
    obtain ⟨D,hD,gd⟩ := h.covered g hg
    exact ⟨lift D,List.mem_map.mpr ⟨D,hD,rfl⟩,mem_map.mpr ⟨g,gd,rfl⟩⟩
  · exact map_subset_map.mpr h.thin
  · intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    simpa only [lift,incidence_map] using h.parity w
  · simpa [lift,List.map_map,Function.comp_def] using h.budget

theorem from_layout {a b : ℕ} [NeZero a] [NeZero b] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Vertex a b ≃ V) (j k : Fin b)
    (ok : HasArc a b j k) (deg : ∀ v,G.degree v=3) (cycle : ∀i,G.Adj (e i) (e (next i)))
    (s0 : G.Adj (e (.inl 0)) (e (.inr 0))) (s1 : G.Adj (e (.inl 1)) (e (.inr j)))
    (s2 : G.Adj (e (.inl 2)) (e (.inr k))) : Cover G.edgeFinset := by
  classical
  have count : Fintype.card V=a+b := by simpa [Vertex] using (Fintype.card_congr e).symm
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp [count,deg] at handshake
  have budget : 3*(a+b)/2=G.edgeFinset.card := by omega
  obtain ⟨T,rs,h⟩ := ok
  rw [budget] at h
  apply fill_equiv e _ h
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    rcases List.mem_append.mp (List.mem_toFinset.mp hu) with h|h
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact mem_edgeFinset.mpr (cycle v)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact mem_edgeFinset.mpr s0
      · exact mem_edgeFinset.mpr s1
      · exact mem_edgeFinset.mpr s2
  · intro v
    rw [incidence,←G.incidenceFinset_eq_filter v,G.card_incidenceFinset_eq_degree,deg]

end RingArcCover
end

section
/-! Rotate both cycles to place three consecutive crossing endpoints at their standard indices. -/
open SimpleGraph
namespace RingArcCover

def Cross {a b : ℕ} (e : Vertex a b ≃ V) (mate : V → V) (i : Fin a) :=
  ∃ j : Fin b,mate (e (.inl i)) = e (.inr j)

theorem three_spokes {a b : ℕ} [NeZero a] [NeZero b] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Vertex a b ≃ V) (mate : V→V)
    (hcase : ∀ j k : Fin b,j≠0 → k≠0 → k≠j → HasArc a b j k)
    (inv : Function.Involutive mate) (matchEdge : ∀v,G.Adj v (mate v))
    (cycle : ∀ v,G.Adj (e v) (e (next v))) (deg : ∀v,G.degree v=3) (i : Fin a)
    (ne : i+1≠i ∧ i+2≠i ∧ i+2≠i+1) (cross : Cross e mate i ∧ Cross e mate (i+1) ∧ Cross e mate (i+2)) :
    Cover G.edgeFinset := by
  obtain ⟨⟨j₀,h₀⟩,⟨j₁,h₁⟩,⟨j₂,h₂⟩⟩ := cross
  have diff {x y : Fin a} {s t : Fin b} (nx : x≠y)
      (xs : mate (e (.inl x))=e (.inr s)) (yt : mate (e (.inl y))=e (.inr t)) : s≠t := by
    intro eq; subst t
    exact nx (Sum.inl.inj (e.injective (inv.injective (xs.trans yt.symm))))
  have n₁ := diff ne.1 h₁ h₀
  have n₂ := diff ne.2.1 h₂ h₀
  have n₃ := diff ne.2.2 h₂ h₁
  let rot := (Equiv.addLeft i).sumCongr (Equiv.addLeft j₀)
  let e' := rot.trans e
  have ce (v) : G.Adj (e' v) (e' (next v)) := by
    cases v with
    | inl x => simpa [e',rot,next,add_assoc] using cycle (.inl (i+x))
    | inr x => simpa [e',rot,next,add_assoc] using cycle (.inr (j₀+x))
  apply from_layout G e' (j₁-j₀) (j₂-j₀)
    (hcase _ _ (sub_ne_zero.mpr n₁) (sub_ne_zero.mpr n₂) (fun eq => n₃ (sub_left_inj.mp eq))) deg ce
  · have h := matchEdge (e (.inl i)); rw [h₀] at h
    simpa [e',rot] using h
  · have h := matchEdge (e (.inl (i+1))); rw [h₁] at h
    simpa [e',rot,add_comm j₀ (j₁-j₀)] using h
  · have h := matchEdge (e (.inl (i+2))); rw [h₂] at h
    simpa [e',rot,add_comm j₀ (j₂-j₀)] using h

end RingArcCover
end

section
/-! A matching pairs all vertices on the same side that are not cut endpoints. -/
open Finset
namespace RingArcCover

theorem even_closed {V : Type*} [DecidableEq V] (f : V → V) (inv : Function.Involutive f)
    (fixed : ∀x,f x≠x) (s : Finset V) (closed : ∀ x∈s,f x∈s) : Even s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      have hfx : f x∈s.erase x := mem_erase.mpr ⟨fixed x,closed x hx⟩
      let t := (s.erase x).erase (f x)
      have ht : t⊂s := (erase_subset ..).trans_ssubset (erase_ssubset hx)
      have hcard : t.card+2=s.card := by
        have h := Finset.card_erase_add_one hfx
        have j := Finset.card_erase_add_one hx
        dsimp [t]; omega
      have hclosed : ∀ y∈t,f y∈t := by
        intro y hy
        simp only [t,mem_erase] at hy ⊢
        exact ⟨fun h => hy.2.1 (inv.injective h),fun h => hy.1 ((inv y).symm.trans (congrArg f h)),
          closed y hy.2.2⟩
      obtain ⟨k,hk⟩ := ih t ht hclosed
      exact ⟨k+1,by omega⟩
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem run_of_five : ∀ X : Finset (Fin 7), 5≤X.card → ∃ i:Fin 7,i∈X ∧ i+1∈X ∧ i+2∈X := by
  decide +kernel

end RingArcCover
end

section
/-! The cyclic cut on one seven-cycle forces a run of three crossing edges. -/
open Finset SimpleGraph
namespace RingArcCover

def leftSide {a b : ℕ} (e : Vertex a b ≃ V) : Set V := Set.range (fun i : Fin a => e (.inl i))

def cutSet {V : Type*} (G : SimpleGraph V) (L : Set V) : Set (Sym2 V) :=
  {z | ∃ x y,z=s(x,y) ∧ x∈L ∧ y∉L ∧ G.Adj x y}

theorem cross_of_outside {a b : ℕ} {e : Vertex a b ≃ V} {mate : V→V} {i : Fin a}
    (out : mate (e (.inl i))∉leftSide e) : Cross e mate i := by
  obtain ⟨u|j,h⟩ := e.surjective (mate (e (.inl i)))
  · exact (out ⟨u,h⟩).elim
  · exact ⟨j,h.symm⟩

theorem even_inside {a b : ℕ} {V : Type} [DecidableEq V] (e : Vertex a b≃V)
    (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (X : Finset (Fin a)) (hx : ∀ i,i∈X ↔ Cross e mate i) : Even (a-X.card) := by
  classical
  let Y := (univ : Finset (Fin a)) \ X
  let f : Fin a → V := fun i => e (.inl i)
  have fi : Function.Injective f := fun i j h => Sum.inl.inj (e.injective h)
  have hc : ∀v∈Y.image f,mate v∈Y.image f := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j|j,h⟩ := e.surjective (mate (f i))
    · have hrev : mate (f j)=f i := (congrArg mate h).trans (inv _)
      have n : j∉X := by
        intro hj
        obtain ⟨k,hk⟩ := (hx j).mp hj
        have clash := e.injective (hrev.symm.trans hk)
        cases clash
      exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,n⟩,h⟩
    · exact ((mem_sdiff.mp hi).2 ((hx i).mpr ⟨j,h.symm⟩)).elim
  have h := even_closed mate inv fixed _ hc
  simpa [Y,Finset.card_image_of_injective _ fi,Finset.card_sdiff_of_subset (subset_univ X)] using h

theorem third_neighbor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x a b c y : V} (dg : G.degree x=3)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hy : G.Adj x y) (ya : y≠a) (yb : y≠b) : y=c := by
  have sub : ({a,b,c}:Finset V)⊆G.neighborFinset x := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simpa using ‹G.Adj x _›
  have eq := eq_of_subset_of_card_le sub (by simp [ab,ac,bc,dg])
  have m : y∈({a,b,c}:Finset V) := eq.symm ▸ ((G.mem_neighborFinset x y).mpr hy)
  simpa [ya,yb] using m

theorem seven_run {V : Type} [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj]
    (e : Vertex 7 7 ≃ V) (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (outside : ∀v,¬F.Adj v (mate v)) (incl : F≤G) (matchEdge : ∀v,G.Adj v (mate v))
    (leftStep : ∀ i : Fin 7,F.Adj (e (.inl i)) (e (.inl (i+1)))) (deg : ∀v,G.degree v=3)
    (cut : 4≤(cutSet G (leftSide e)).ncard) :
    ∃i : Fin 7,Cross e mate i ∧ Cross e mate (i+1) ∧ Cross e mate (i+2) := by
  classical
  let X := univ.filter (Cross e mate)
  have hx (i : Fin 7) : i∈X ↔ Cross e mate i := by simp [X]
  let edge := fun i : Fin 7 => s(e (.inl i),mate (e (.inl i)))
  have sub : cutSet G (leftSide e) ⊆ (↑(X.image edge) : Set (Sym2 V)) := by
    rintro z ⟨x,y,rfl,⟨i,rfl⟩,yn,hy⟩
    have hp : F.Adj (e (.inl i)) (e (.inl (i-1))) := by simpa using (leftStep (i-1)).symm
    have nums : ∀i : Fin 7,i+1≠i-1 := by decide
    have np : e (.inl (i+1))≠e (.inl (i-1)) := fun h => nums i (Sum.inl.inj (e.injective h))
    have h := third_neighbor G (deg _) np
      (fun h => outside _ (h ▸ leftStep i)) (fun h => outside _ (h ▸ hp))
      (incl (leftStep i)) (incl hp) (matchEdge _) hy
      (fun h => yn ⟨i+1,h.symm⟩) (fun h => yn ⟨i-1,h.symm⟩)
    subst y
    exact mem_image.mpr ⟨i,(hx i).mpr (cross_of_outside yn),rfl⟩
  have lower : 4≤X.card := calc
    4≤(cutSet G (leftSide e)).ncard := cut
    _≤(↑(X.image edge) : Set (Sym2 V)).ncard := Set.ncard_le_ncard sub
    _=(X.image edge).card := Set.ncard_coe_finset _
    _≤X.card := card_image_le
  obtain ⟨d,hd⟩ := even_inside e mate inv fixed X hx
  have upper : X.card≤7 := (Finset.card_le_univ X).trans_eq (Fintype.card_fin 7)
  obtain ⟨i,hi,hj,hk⟩ := run_of_five X (by omega)
  exact ⟨i,(hx _).mp hi,(hx _).mp hj,(hx _).mp hk⟩

end RingArcCover
end

section
/-! Index both components of the 2-factor. Based on the cycle-index proof in OMA PR 254130. -/
open SimpleGraph
namespace RingArcCover

variable {V : Type*} {F : SimpleGraph V} {a b : V} {n : ℕ}

def cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) : Fin n ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) h

theorem range_cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) :
    Set.range (cycleIndex p hp hlen) = p.toSubgraph.verts := by
  ext x
  rw [p.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i.val
  · intro hx
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases he : i = p.length
    · have h0 : 0 < n := by have := hp.three_le_length; omega
      refine ⟨⟨0, h0⟩, ?_⟩
      change p.getVert 0 = x
      simpa [he] using hi
    · exact ⟨⟨i, by omega⟩, hi⟩

theorem cycleIndex_step [NeZero n] (p : F.Walk a a) (hp : p.IsCycle)
    (hlen : p.length = n) (i : Fin n) :
    F.Adj (cycleIndex p hp hlen i) (cycleIndex p hp hlen (i+1)) := by
  have hn : 1 < n := by have := hp.three_le_length; omega
  have hv : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt hn
  have hs := p.adj_getVert_succ (i := i.val) (by omega)
  change F.Adj (p.getVert i.val) (p.getVert (i+1 : Fin n).val)
  rw [Fin.val_add, hv]
  by_cases hb : i.val + 1 < n
  · rwa [Nat.mod_eq_of_lt hb]
  · have he : i.val + 1 = p.length := by omega
    rw [he, p.getVert_length] at hs
    simpa [he, ← hlen] using hs

theorem twoCycleEquiv {m : ℕ} (p : F.Walk a a) (q : F.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (lp : p.length = m) (lq : q.length = n)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hc : ∀ v, v ∈ p.toSubgraph.verts ∨ v ∈ q.toSubgraph.verts) :
    ∃ e : (Fin m ⊕ Fin n) ≃ V,
      (∀ i, e (.inl i) = cycleIndex p hp lp i) ∧
      (∀ i, e (.inr i) = cycleIndex q hq lq i) := by
  let f := Sum.elim (cycleIndex p hp lp) (cycleIndex q hq lq)
  rw [← range_cycleIndex p hp lp, ← range_cycleIndex q hq lq] at hd hc
  have hi : Function.Injective f := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl ((cycleIndex p hp lp).injective h)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, rfl⟩ ⟨_, h.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, h.symm⟩ ⟨_, rfl⟩)
    · exact congrArg Sum.inr ((cycleIndex q hq lq).injective h)
  have hs : Function.Surjective f := by
    intro x
    rcases hc x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl, fun _ => rfl⟩

def ringAdjacent {m : ℕ} [NeZero m] (i j : Fin m) : Prop := j = i+1 ∨ i = j+1

theorem five_diameter : ∀ i j : Fin 5, i = j ∨ ringAdjacent i j ∨
    ∃ k : Fin 5, ringAdjacent i k ∧ ringAdjacent j k := by
  unfold ringAdjacent
  decide

theorem adjacent_of_ringAdjacent {m : ℕ} [NeZero m] (f : Fin m → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) {i j : Fin m} (h : ringAdjacent i j) :
    F.Adj (f i) (f j) := by
  rcases h with rfl | rfl
  · exact step _
  · exact (step _).symm

theorem five_cycle_mates_outside {G : SimpleGraph V} (mate : V → V) (f : Fin 5 → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) (hFG : F ≤ G)
    (noLoop : ∀ v, mate v ≠ v) (outside : ∀ v, ¬ F.Adj v (mate v))
    (matching : ∀ v, G.Adj v (mate v)) (ht : G.CliqueFree 3) :
    ∀ i j, mate (f i) ≠ f j := by
  classical
  intro i j he
  obtain rfl | hj | ⟨k, hk, hk'⟩ := five_diameter i j
  · exact noLoop _ he
  · exact outside _ (he ▸ adjacent_of_ringAdjacent f step hj)
  · have h := matching (f i)
    rw [he] at h
    exact ht _ (is3Clique_triple_iff.mpr ⟨h, hFG (adjacent_of_ringAdjacent f step hk),
      hFG (adjacent_of_ringAdjacent f step hk')⟩)

end RingArcCover
end

section
/-! Recover consecutive spokes from the two cycles and apply their finite certificates. -/
open Finset SimpleGraph
namespace RingArcCover

def HasCycleIn {V : Type} (G : SimpleGraph V) (L : Set V) :=
  ∃ x,∃ p : G.Walk x x,p.IsCycle ∧ p.toSubgraph.verts⊆L

theorem consecutive_five : ∀i : Fin 5,i+1≠i ∧ i+2≠i ∧ i+2≠i+1 := by decide

theorem consecutive_seven : ∀i : Fin 7,i+1≠i ∧ i+2≠i ∧ i+2≠i+1 := by decide

theorem from_cycles {m n : ℕ} [NeZero m] [NeZero n]
    (lengths : m=5 ∨ (m=7 ∧ n=7))
    (cases : ∀ j k : Fin n,j≠0 → k≠0 → k≠j → HasArc m n j k)
    {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (lp : p.length=m) (lq : q.length=n) (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (covers : ∀v,v∈p.toSubgraph.verts ∨ v∈q.toSubgraph.verts)
    (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (outside : ∀v,¬F.Adj v (mate v)) (edge : ∀ x y,G.Adj x y ↔ F.Adj x y ∨ mate x=y)
    (tri : G.CliqueFree 3) (deg : ∀v,G.degree v=3)
    (cuts : ∀ L,HasCycleIn G L → HasCycleIn G Lᶜ → 4≤(cutSet G L).ncard) : Cover G.edgeFinset := by
  obtain ⟨e,l,r⟩ := twoCycleEquiv p q hp hq lp lq hd covers
  have incl : F≤G := fun _ _ h => (edge _ _).2 (.inl h)
  have ma : ∀v,G.Adj v (mate v) := fun _ => (edge _ _).2 (.inr rfl)
  have ls (i : Fin m) : F.Adj (e (.inl i)) (e (.inl (i+1))) := by simpa only [l] using cycleIndex_step p hp lp i
  have rs (i : Fin n) : F.Adj (e (.inr i)) (e (.inr (i+1))) := by simpa only [r] using cycleIndex_step q hq lq i
  have side : leftSide e=p.toSubgraph.verts := by
    simp only [leftSide,l]
    exact range_cycleIndex p hp lp
  have verts {z : V} (w : F.Walk z z) : (w.mapLe incl).toSubgraph.verts=w.toSubgraph.verts := by
    ext y
    simp only [Walk.mem_verts_toSubgraph,Walk.support_mapLe_eq_support]
  have lower : 4≤(cutSet G (leftSide e)).ncard := by
    apply cuts
    · exact ⟨u,p.mapLe incl,(Walk.isCycle_mapLe incl).mpr hp,by rw [verts,side]⟩
    · refine ⟨v,q.mapLe incl,(Walk.isCycle_mapLe incl).mpr hq,?_⟩
      rw [verts,side]
      exact fun x hx h => Set.disjoint_left.mp hd h hx
  have run : ∃i : Fin m,Cross e mate i ∧ Cross e mate (i+1) ∧ Cross e mate (i+2) := by
    rcases lengths with rfl|⟨rfl,rfl⟩
    · have all (i : Fin 5) : Cross e mate i := by
        apply cross_of_outside
        rintro ⟨j,hj⟩
        exact five_cycle_mates_outside mate _ ls incl fixed outside ma tri i j hj.symm
      exact ⟨0,all _,all _,all _⟩
    · exact seven_run G F e mate inv fixed outside incl ma ls deg lower
  obtain ⟨i,h⟩ := run
  have ne : ∀i : Fin m,i+1≠i ∧ i+2≠i ∧ i+2≠i+1 := by
    rcases lengths with rfl|⟨rfl,_⟩
    · exact consecutive_five
    · exact consecutive_seven
  exact three_spokes G e mate cases inv ma (fun w => by cases w <;> first | exact incl (ls _) | exact incl (rs _)) deg i (ne i) h

theorem original :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G F _ mate rs cycles sep covers _ inv loop outside edge tri deg cut _ lens
  cases rs with
  | nil => simp at lens
  | cons p rs =>
    cases rs with
    | nil => simp at lens
    | cons q rest =>
      cases rest with
      | cons r tail => simp at lens
      | nil =>
        have hp := cycles p (by simp)
        have hq := cycles q (by simp)
        have hd := (List.pairwise_cons.mp sep).1 q (by simp)
        have hc (v : V) : v∈p.2.toSubgraph.verts ∨ v∈q.2.toSubgraph.verts := by
          obtain ⟨r,hr,hv⟩ := covers v
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl|rfl
          · exact Or.inl hv
          · exact Or.inr hv
        simp at lens
        rcases lens with ⟨lp,lq⟩|⟨lp,lq⟩|⟨lp,lq⟩
        · exact from_cycles (.inl rfl) has5_11 _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg cut
        · exact from_cycles (.inl rfl) has5_13 _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg cut
        · exact from_cycles (.inr ⟨rfl,rfl⟩) has7_7 _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg cut

end RingArcCover
end

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := RingArcCover.original
